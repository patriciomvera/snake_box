import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857371365406) (lf 155655) (lf 155655)) (lf 1417379) (lf 129207314784459) (lf 1666395641519685682)) (node (node (lf 87420906365063) (lf 12483076154) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 14832836821) (lf 3227907)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 16443154611) (lf 120410617757850) (lf 3547567)) (node (lf 86322065875085) (lf 8389107757) (lf 6912794663) (lf 3375485))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 783718705347707014) (lf 7315496973) (lf 68727597867061)) (node (node (lf 44533509398537) (lf 119861129461846) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 972895731106496662) (lf 3424537)) (node (lf 1253401) (lf 1396146674501730326) (lf 139103322218715) (lf 3359063)) (node (lf 88521357582479) (lf 1499295) (lf 7315742763) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 123709622509781) (lf 3309861)) (node (lf 50029859676187) (lf 8120639513) (lf 9298167940976408625308) (lf 3490145)) (node (lf 6509830175) (lf 1679561) (lf 139104127639757) (lf 117657945423896))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 1089990970819895442) (lf 1711436585663037532)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3408183)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 128658163130530) (lf 3359091)) (node (lf 123705863938193) (lf 5436416071) (lf 7584194641) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 10604036126) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 15772246155) (lf 134706483585203)) (node (node (lf 11745239183) (lf 131953878499386) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 16443416725) (lf 3326211)) (node (lf 100615582834823) (lf 12685058197) (lf 68725987057755) (lf 3260741)) (node (lf 121508719763613) (lf 139100906021045) (lf 66527500754985) (lf 3506557))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 15906611405) (lf 136905641320661)) (node (node (lf 792721505079378060) (lf 14362132566) (lf 792721505079378060) (lf 792721505079378060)) (lf 7583703087) (lf 1777753) (lf 3490077)) (node (lf 84122774184073) (lf 12282388631) (lf 139103053766861) (lf 3539287)) (node (lf 10671546511) (lf 1441184869865881632) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 63225610018867) (lf 136904298930391) (lf 3424553)) (node (lf 50029859659795) (lf 136901614280857) (lf 1585320401323098192) (lf 3195235)) (node (lf 6509830173) (lf 1876173) (lf 132507057627309) (lf 10201382936))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 6241820755) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 16913309820) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 1794139) (lf 3359035)) (node (lf 120409073901723) (lf 103916399648923) (lf 893029) (lf 3539315)) (node (lf 319523) (lf 7047159881) (lf 7583965233) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 136350046027806) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 5436448843) (lf 134156727763122)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (lf 3154436111) (lf 1540279456911474758) (lf 3514795)) (node (lf 118209782145171) (lf 1499191) (lf 68725718605853) (lf 3211591)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 136905372803241) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 1654926) (lf 139104933028053)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 53332287348761) (lf 3440927)) (node (lf 6789122479188201341064) (lf 3825655849) (lf 123709890928797) (lf 3440987)) (node (lf 18144022470673) (lf 175925618933792) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 133605361361107) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 136903762043033) (lf 3359023)) (node (lf 50031738707987) (lf 1116994424628740248) (lf 123709890961569) (lf 3211625)) (node (lf 6509830161) (lf 56630687883271) (lf 925799) (lf 136349643374616))) (node (node (node (lf 17043571204107) (lf 131953610063926) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 7852466261) (lf 139104597410012)) (node (node (lf 30238650343447) (lf 16643981414) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 1558295504352788506) (lf 3522875)) (node (lf 8043492070650799079562) (lf 1548349) (lf 1941733) (lf 3375481)) (node (lf 1368227) (lf 13490512009) (lf 132506990739632) (lf 138548935098396)))) (node (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 6241787981) (lf 68727597867123)) (node (node (lf 9346855575561) (lf 16107044931) (lf 9346855575561) (lf 9346855575561)) (lf 11879702671) (lf 119311441748167) (lf 3244303)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 68725987057693) (lf 3342667)) (node (lf 1302559) (lf 1532087) (lf 1117020815994978472) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 16241680498) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 53331750363153) (lf 9150688575524852891828)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 66526963769417) (lf 3178789)) (node (lf 7969822190145161576584) (lf 66524279136281) (lf 139103053717661) (lf 3318163)) (node (lf 2214846489) (lf 811075) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 133605092909203) (lf 136904768684216)) (node (node (lf 10182981059645553156114) (lf 15705350250) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602810945683) (lf 136904298930377) (lf 3162419)) (node (lf 120407194837147) (lf 33539064487963) (lf 15101296800) (lf 3342701)) (node (lf 123705863954585) (lf 118210990497927) (lf 843823) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 12482797626) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 136355146301546) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 120960977617098) (lf 3408193)) (node (lf 51131384569877) (lf 8389107771) (lf 7047274535) (lf 3506553)) (node (lf 368681) (lf 12175328511995280900106) (lf 64329148555315) (lf 100066161770526))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155906297886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 120410282221707) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 15369453626) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488486540) (lf 16443449557) (lf 3260675)) (node (node (lf 87421443301511) (lf 136355683172466) (lf 87421443301511) (lf 87421443301511)) (lf 12685090997) (lf 1810525) (lf 3178821)) (node (lf 121506572230805) (lf 8389107741) (lf 1908841) (lf 3391869))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 819747502366670982) (lf 14832738507) (lf 112434528969722038816768052)) (node (node (lf 97317584773263) (lf 123159664394326) (lf 97317584773263) (lf 97317584773263)) (lf 3288719405) (lf 118761685926038) (lf 3490073)) (node (lf 31338296188951) (lf 1396146124410372118) (lf 123709890977949) (lf 3408215)) (node (lf 10805829783) (lf 1433759) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 63228026216531) (lf 1693419988130267224)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 797232803100295312) (lf 136903762043093) (lf 3326245)) (node (lf 50029725442067) (lf 136901614297269) (lf 1843297) (lf 3514795)) (node (lf 18143888220177) (lf 1745097) (lf 139104127639725) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 1089990970954113170) (lf 1711436585663037500)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273753084066) (lf 8265118743802991411352) (lf 3424567)) (node (lf 120409073885339) (lf 12685107379) (lf 133056209641634) (lf 3391859)) (node (lf 123705863905425) (lf 5973352521) (lf 7584194609) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 128653464518686) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 129207314768011) (lf 133605898215603)) (node (node (lf 10671480971) (lf 133053390143546) (lf 10671480971) (lf 10671480971)) (lf 3288719375) (lf 1761367) (lf 3350935)) (node (lf 118207768879239) (lf 16443220149) (lf 53332555816989) (lf 3293509)) (node (lf 121506572181645) (lf 103916399599773) (lf 108807751488355205487820872) (lf 3539325))) (node (node (node (lf 10134610055) (lf 835619) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 15906480269) (lf 136905641320629)) (node (node (lf 792721505079378056) (lf 128657222615126) (lf 792721505079378056) (lf 792721505079378056)) (lf 3288702993) (lf 53332287348821) (lf 3522845)) (node (lf 101715094462613) (lf 828762948696850582) (lf 121510733389981) (lf 3293529)) (node (lf 720663361889681550) (lf 175925887434800) (lf 129758144512202) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 120410953392339) (lf 136905641238745)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 32439284424723) (lf 123709622509721) (lf 3244331)) (node (lf 32437673615371) (lf 136901614182553) (lf 1585320401323098144) (lf 3309923)) (node (lf 2214797329) (lf 1876181) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 7852433491) (lf 139104664527037)) (node (node (lf 1237015) (lf 15704342630) (lf 1237015) (lf 1237015)) (lf 3825639475) (lf 1558296054712647754) (lf 3391803)) (node (lf 120409073868947) (lf 12550824107) (lf 958565) (lf 3309941)) (node (lf 352291) (lf 7047028745) (lf 132507057856689) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 11745353871) (lf 14630469699) (lf 11745353871) (lf 11745353871)) (lf 11142049619144025096206) (lf 1540279456911474710) (lf 3547567)) (node (lf 118208171532423) (lf 31339772796967) (lf 68725987057749) (lf 3293511)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 132506789159081) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678582280) (lf 1622158) (lf 139104933028021)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 7583703057) (lf 66526426882073) (lf 3473695)) (node (lf 7969714099905612644488) (lf 3825655833) (lf 139103322218701) (lf 3490139)) (node (lf 2214846493) (lf 581699) (lf 129207784521898) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 11677777966) (lf 9597722763) (lf 9597722763)) (lf 129205167038635) (lf 133604958691475) (lf 136905574121688)) (node (node (lf 15944596496403) (lf 835685) (lf 15944596496403) (lf 15944596496403)) (lf 92487031319405306755432466) (lf 136904298930389) (lf 3457327)) (node (lf 50031738707979) (lf 1116994424628641944) (lf 15101296856) (lf 3342697)) (node (lf 88521357631633) (lf 12027736542807803314182) (lf 925743) (lf 138548666662936))) (node (node (node (lf 17043571204103) (lf 133053121708086) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 5973385237) (lf 139104597409980)) (node (node (lf 47830836387863) (lf 16912449638) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 121510733439179) (lf 3277117)) (node (lf 8043618171440365453450) (lf 4094124085) (lf 2007269) (lf 3408249)) (node (lf 1400995) (lf 15638143177) (lf 16175169712) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 7315529805) (lf 66528306159701)) (node (node (lf 26939175854093) (lf 16241279043) (lf 26939175854093) (lf 26939175854093)) (lf 11745452199) (lf 119311441748119) (lf 3178773)) (node (lf 7895918115861830975622) (lf 11437233557518980268054) (lf 105180088500219139439820828) (lf 3211601)) (node (lf 1288047087694594070) (lf 1532079) (lf 1925227) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 62128917192721) (lf 9298262528114529304756)) (node (node (lf 5570224147) (lf 14630568026) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 53332287234073) (lf 3195173)) (node (lf 7969822190145161560200) (lf 3825639449) (lf 139103053652125) (lf 3375457)) (node (lf 53328528793625) (lf 630857) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 133605361344659) (lf 1121530463204868280)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 123709622395033) (lf 3277107)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 15101264032) (lf 3211631)) (node (lf 123705863954577) (lf 14430036103) (lf 1648379043383132206) (lf 100066027552796))) (node (node (node (lf 9961448974183116652550) (lf 117660227125306) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15906250925) (lf 14832804051) (lf 3162371)) (node (node (lf 47832447049751) (lf 138554169589866) (lf 47832447049751) (lf 47832447049751)) (lf 12416622771) (lf 990912328639266970) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 57731273252903) (lf 3539321)) (node (lf 434221) (lf 14698520779) (lf 64329148424243) (lf 102265185058846))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 15772377291) (lf 134706483716307)) (node (node (lf 9731956871) (lf 12483084346) (lf 9731956871) (lf 9731956871)) (lf 1433647) (lf 16443482325) (lf 3285391)) (node (node (lf 100615985504407) (lf 138554706460786) (lf 100615985504407) (lf 100615985504407)) (lf 12416622741) (lf 53332555817045) (lf 3195205)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 4765048839) (lf 14630469667) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 15906480331) (lf 112434676543674628493180980)) (node (node (lf 97317584773261) (lf 14362124374) (lf 97317584773261) (lf 97317584773261)) (lf 3288719401) (lf 118761685827734) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 12416639155) (lf 139103053766869) (lf 3424599)) (node (lf 10805829775) (lf 102266796621982) (lf 7181459499) (lf 15369109520))) (node (node (node (lf 2885787659) (lf 102266258800686) (lf 2885787659) (lf 2885787659)) (lf 32438747504683) (lf 50033618214931) (lf 1693419988130267192)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 119311441764505) (lf 3162407)) (node (lf 50031738724379) (lf 136901614297257) (lf 53332555800657) (lf 3539297)) (node (lf 2214830105) (lf 1876169) (lf 139104396091597) (lf 123155503644696))) (node (node (node (lf 42333143965709) (lf 119858981978166) (lf 42333143965709) (lf 42333143965709)) (lf 3020251149) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 117110136348821) (lf 16644874360) (lf 117110136348821) (lf 117110136348821)) (lf 8929061900174174208146) (lf 9150562459341049888920) (lf 3506487)) (node (lf 120407194820755) (lf 12685107371) (lf 827491) (lf 3424627)) (node (lf 725166411895472272) (lf 7047094345) (lf 7584161873) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 131951999451166) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 1053962173263995018) (lf 134156727894226)) (node (node (lf 11745222795) (lf 136351925076026) (lf 11745222795) (lf 11745222795)) (lf 3154468903) (lf 48934106587159) (lf 3449251)) (node (lf 118209782161559) (lf 16443154581) (lf 68725718605909) (lf 3342661)) (node (lf 121508719730837) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1335398) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 13624729743) (lf 139104664576213)) (node (node (lf 792721505079361672) (lf 131955757547606) (lf 792721505079361672) (lf 792721505079361672)) (lf 7583703085) (lf 53332287348809) (lf 3359007)) (node (lf 101715094462601) (lf 1515577) (lf 139103053766813) (lf 3359067)) (node (lf 1318945) (lf 175925887434784) (lf 129758144512170) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 136905641238713)) (node (node (lf 14161240211) (lf 133055940280416) (lf 14161240211) (lf 14161240211)) (lf 63225878470707) (lf 136903762043081) (lf 3309867)) (node (lf 50029859659787) (lf 833265998702641304) (lf 1585320401323032608) (lf 3342691)) (node (lf 53328528744465) (lf 125358554317000) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 918828891648401546) (lf 12214648886) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 5704933397) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 16107044966) (lf 17044108140563) (lf 17044108140563)) (lf 4094074931) (lf 1558296054712647706) (lf 3440955)) (node (lf 120409073868939) (lf 12550758555) (lf 1876195) (lf 3342709)) (node (lf 417827) (lf 14564270279) (lf 16175169768) (lf 133051376877596)))) (node (node (node (node (lf 1006706695) (lf 11677319203) (lf 1006706695) (lf 1006706695)) (lf 56628540153895) (lf 7315497035) (lf 133605831098546)) (node (node (lf 6420178585566483398790) (lf 835651) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702699) (lf 1540279456911376406) (lf 3383707)) (node (lf 118209782210711) (lf 31339772796951) (lf 68725987057741) (lf 3342663)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 136904835670185) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 16107462768) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 13557612686) (lf 136905641074869)) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 66526963769429) (lf 3490079)) (node (lf 7969822190145161576596) (lf 8120639543) (lf 123709890863261) (lf 3539291)) (node (lf 53328528793629) (lf 614467) (lf 1941613) (lf 86871619387416))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 133605361377491) (lf 136905574121656)) (node (node (lf 46731190542357) (lf 1876070) (lf 46731190542357) (lf 46731190542357)) (lf 133602945179827) (lf 123709622493337) (lf 3211569)) (node (lf 87421711769747) (lf 1531963) (lf 123709823844512) (lf 3244397)) (node (lf 123705863954589) (lf 14430052551) (lf 876647) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 136351656640566) (lf 25840603766799) (lf 25840603766799)) (lf 12684992683) (lf 6241820693) (lf 139104597278908)) (node (node (lf 47832447000599) (lf 131957099724906) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 121510733373595) (lf 3350935)) (node (lf 8043618172539877081226) (lf 4094124077) (lf 57731273482279) (lf 3424633)) (node (lf 1466531) (lf 1044953874296258696) (lf 16175136944) (lf 10940039198)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 88859811084653856798556166) (lf 5436448781) (lf 68727329415253)) (node (node (lf 44531361898505) (lf 16643981379) (lf 44531361898505) (lf 44531361898505)) (lf 11745452175) (lf 118211661586583) (lf 3277077)) (node (lf 7896026202252887867526) (lf 1396146674501828646) (lf 123709890978005) (lf 3162451)) (node (lf 1288047087694594062) (lf 1532063) (lf 7315742819) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 12396716465226405969936) (lf 9298276040562678857908)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 66526963769369) (lf 3227941)) (node (lf 1269787) (lf 8120639541) (lf 8265136760400524181660) (lf 3408225)) (node (lf 2214846481) (lf 696393) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 981902380739747986) (lf 2072701)) (node (node (lf 99516071190675) (lf 16108003440) (lf 99516071190675) (lf 99516071190675)) (lf 133602945163411) (lf 136904298930329) (lf 3309875)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 1859683) (lf 3285391)) (node (lf 88521223381137) (lf 117661167575174) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 87420906365067) (lf 119859250413626) (lf 87420906365067) (lf 87420906365067)) (lf 12684992653) (lf 16443416787) (lf 3187075)) (node (node (lf 87421443301523) (lf 133057014022256) (lf 87421443301523) (lf 87421443301523)) (lf 12685058227) (lf 120960977617050) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 8389107765) (lf 6913024071) (lf 3187075)) (node (lf 10773348927599370633250) (lf 15772262603) (lf 1666395641519816786) (lf 10603749406))))) (node (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 14698504331) (lf 134706483716275)) (node (node (lf 10671497359) (lf 128655343566906) (lf 10671497359) (lf 10671497359)) (lf 3288719403) (lf 14832803989) (lf 3293443)) (node (node (lf 118208171548823) (lf 138555109113976) (lf 118208171548823) (lf 118208171548823)) (lf 16443187381) (lf 53332555817037) (lf 3227973)) (node (lf 121506572230797) (lf 103916399665309) (lf 66527500755017) (lf 3441021))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 13758980237) (lf 139104933028083)) (node (node (lf 720655664502898824) (lf 15369683030) (lf 720655664502898824) (lf 720655664502898824)) (lf 3288719377) (lf 118211594469526) (lf 3391773)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 121510733455517) (lf 3490135)) (node (lf 10671579279) (lf 4094107697) (lf 130307900334283) (lf 9664512016))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 58827831877675) (lf 102157552558725185994768402) (lf 1693419988130136120)) (node (node (lf 12013723795) (lf 15033221216) (lf 12013723795) (lf 12013723795)) (lf 32439284441139) (lf 123709622509769) (lf 3309863)) (node (lf 32437673615379) (lf 136901614297241) (lf 53332287299617) (lf 3162467)) (node (lf 2214830097) (lf 1745101) (lf 139104396091565) (lf 15369175064))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 5973385299) (lf 1711436585126035516)) (node (node (lf 954862087250813074) (lf 16912449637) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061901273685835922) (lf 9150593986187708924056) (lf 3522871)) (node (lf 120407194820747) (lf 103916399648939) (lf 860261) (lf 3506547)) (node (lf 1008894837821472912) (lf 5436416009) (lf 7584161841) (lf 10469818396)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 1679437) (lf 134156727894194)) (node (node (lf 10671480967) (lf 138550948364346) (lf 10671480967) (lf 10671480967)) (lf 3154468879) (lf 47834326425623) (lf 3482023)) (node (lf 118208171532435) (lf 9002857885867424759956) (lf 68725718605901) (lf 3162439)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 136905372803273) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 1654982) (lf 139104664576181)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 3288670225) (lf 66526963769431) (lf 3408159)) (node (lf 119307280507017) (lf 3825655861) (lf 139103322218709) (lf 3391835)) (node (lf 18144022470681) (lf 175925887369248) (lf 129758144315562) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 136905641107641)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 63225610002451) (lf 119311441666201) (lf 3326251)) (node (lf 50031738740763) (lf 1116994424628740264) (lf 1585320401054597152) (lf 3178857)) (node (lf 6509830169) (lf 1630279) (lf 925803) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 6241853525) (lf 139104127525053)) (node (node (lf 17044108140551) (lf 16241279078) (lf 17044108140551) (lf 17044108140551)) (lf 3557187605) (lf 1558296054712582170) (lf 3506491)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 1908965) (lf 3252619)) (node (lf 811043) (lf 15638012103) (lf 132506990739632) (lf 136349911810076)))) (node (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 5167996941) (lf 2007157)) (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 97318524510351) (lf 1540278906820018198) (lf 3211535)) (node (lf 118209782145159) (lf 31339772698647) (lf 53332555702301) (lf 3162443)) (node (lf 8117414155484147122316) (lf 1135011022429913260) (lf 1080992018976014504) (lf 95667175669776))) (node (node (node (lf 84122371432583) (lf 16241279011) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 53331750395921) (lf 9298276040563618513076)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 53332287332377) (lf 3522847)) (node (lf 7969822186296669536392) (lf 66524279136297) (lf 139103322218653) (lf 3244381)) (node (lf 18144022437905) (lf 680003) (lf 68726792478765) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 120410953375891) (lf 136905573990584)) (node (node (lf 10182981059645284720658) (lf 15704342629) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213615283) (lf 136903762026649) (lf 3244337)) (node (lf 87421711769739) (lf 33539064487979) (lf 123709823844512) (lf 3309933)) (node (lf 88521357598865) (lf 13490512007) (lf 876591) (lf 10940022812))) (node (node (node (lf 25840603750411) (lf 138550679928886) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 7852433429) (lf 139104060407996)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 4094074901) (lf 120410684874907) (lf 3375425)) (node (lf 1286173) (lf 4094124061) (lf 7047274567) (lf 3449251)) (node (lf 1859747) (lf 1663051) (lf 1990771) (lf 95668115193886)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 7315628109) (lf 68727329415221)) (node (node (lf 44533509398543) (lf 16912449603) (lf 44533509398543) (lf 44533509398543)) (lf 792729753094504590) (lf 118761685926086) (lf 3375385)) (node (lf 7896026205551422750854) (lf 1396146674501828630) (lf 123709890977997) (lf 3342675)) (node (lf 1288047087694561294) (lf 1499311) (lf 7315742795) (lf 117657408552976))) (node (node (node (lf 900812294652502150) (lf 16912449571) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 1728595) (lf 2039929)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 32437673631771) (lf 8120639529) (lf 9298154428528259072156) (lf 3440993)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 1089988771796639890) (lf 68727329235005)) (node (node (lf 117108257235091) (lf 16241279077) (lf 117108257235091) (lf 117108257235091)) (lf 133603213598867) (lf 136903761928345) (lf 3359031)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 123705863938201) (lf 1646665) (lf 7584194665) (lf 117658213859356))) (node (node (node (lf 9731956875) (lf 123157785346106) (lf 9731956875) (lf 9731956875)) (lf 15906349229) (lf 14295916693) (lf 3195139)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 12148170901) (lf 120960977551514) (lf 3522881)) (node (lf 121506840682651) (lf 4094009373) (lf 6913024039) (lf 3219847)) (node (lf 1384611) (lf 13758980235) (lf 1666395641519816754) (lf 117658348077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a484c455093d 0x1e9a154c2b30552 0x17442e988530112 0x23b42e988529217) (w 0x17442ec8856921b 0x1e34356490d921a 0x66c488c6f7121f 0x245625e87c89227)) (q (w 0xeba48bc78d0ded 0x12f43e649199222 0x66a48dc8ff1196 0x16404a491d829e) (w 0x24860448430923f 0xec437fc6930dfd 0x23c448a88c69247 0xec434886fc922b))) (q (q (w 0x1ddc3ba49258d6a 0x1914494c6fb124f 0x53c43f492b8762 0x24be2e888c6925b) (w 0x1b42498c4cf0799 0x1ddc39f46d18f1a 0x153a49ac7751267 0x174440449378382)) (q (w 0x22ec0a788849273 0x24f6487873a9277 0x1cea49fc5d11019 0x1e3437449418f1a) (w 0x1b024a1c73b0dd3 0x25160fe870b0e72 0x24bc4654947877e 0x25262e888a8925f)))) (q (q (q (w 0x10ca4a5c40509f1 0xffc1e6494d8056 0x253e2e888f087ff 0x1a4c35b495191fe) (w 0x22fc28587ea8d6f 0x1b4c3af86b292a7 0x255607d891c8ebf 0xddc3f549578382)) (q (w 0x256e1e7843292b3 0x257644285d11111 0x23b24afc10b0949 0x6724b0c5cf0baa) (w 0x25960e08963829e 0x259e0e081bd0f45 0x25a60fa82df0021 0x1ae436cc77d0db1))) (q (q (w 0xc72168c1fd05a2 0xde41d5496b866a 0x25be183863c92db 0x25c60dd80f1033d) (w 0x1bda4b9c2fb05c1 0x25de1ad89758dd2 0x25e60e08379075a 0x19624bdc5bb0bd9)) (q (w 0x189c308497d89a2 0xebc488819e92ff 0x260e26d855a9303 0x26163c187850e79) (w 0x1e024c3c8230021 0x1d0c3a049898d2a 0x15344c6c6fd1317 0x1b8e34686e2931f))))) (q (q (q (q (w 0x262435649918642 0x265649e854c9327 0x265e3c187850df1 0x5840084999875e) (w 0x1e34396499b82ba 0x1bba4cfc73b133b 0x1e1437549a18d22 0x1cca4d1c6af0dd7)) (q (w 0x266c43e49a19342 0x209c00849a5903e 0x58c0ad815f104f 0x26743c049a5934a) (w 0x26a64208010934f 0x42414c8290021 0x14cc2ac481f903e 0x156c26d84d5079a))) (q (q (w 0x14cc29783cc9357 0x14a41fd84fe935b 0x24c62628930935f 0x1b4a4d8c98d075d) (w 0x1e3436f468f8d1e 0x26ce49486468da7 0x1bda4dac6ff075d 0x26e619089b78da6)) (q (w 0x1b924ddc2c506b9 0x1ad419089bd8d22 0x15c42b98670937f 0x270e3bb87249383) (w 0x271e24a89c58d62 0x1dc44e4c78d0e41 0x273637186b09397 0x22c240dc81b0021)))) (q (q (q (w 0xf324e7c863066a 0x12bc43a49d18a52 0x1cea4e9c86710c6 0x1e143c149d59392) (w 0x1a4634886b493af 0x1c8235ac4d10cad 0xcd446749d9922e 0x1a1436d49db90ce)) (q (w 0x842342c6bf05a6 0xefa411c8a71046 0x15cc33949dd8e06 0x210410849df8ae2) (w 0x1a2c361484191d2 0xbcc4a2468b83fa 0x1c8424a42f3877e 0x1c8631386568d87))) (q (q (w 0x1b82474c0cb0021 0x189c30749458dd6 0x278e3c2872e93c3 0xf5421949e58e46) (w 0x27a622184ec93cf 0x17ca4f5c6270ca5 0xcb432b49ed8b8a 0x121c0c680e893df)) (q (w 0x16c04a40e98612 0xf320c6c433085e 0xc262ac842f0846 0x1fdc42489c7033d) (w 0x27ce22188ba93e3 0xddc3f849f591de 0xddc3f349f786f2 0xddc44549f9910a)))))) (q (q (q (q (q (w 0xe0c42e49fb8fda 0x24940cf49fd8fb2 0x280640b801093ff 0x280e2b685730c19) (w 0x1314502c44f0945 0x8860f88220940f 0x28262ea85d111e9 0x2214404813f0fcd)) (q (w 0x15bc2b986549417 0x283e1f985f4941b 0x284647a85d710ad 0x28442e985cf10a9) (w 0x2124257885a9423 0x21342eb88c89427 0x234428888b4942b 0x9fc2d74a178fc6))) (q (q (w 0x81c1a84a1984ea 0xa9c1d8435186a6 0x1d963bb876486a7 0xd3a50dc78d0ec1) (w 0xb0a50ec2050416 0x265c1d64a1f8472 0x1d82511c6651443 0x8fc1fa49899312)) (q (w 0x19943468786944b 0x43c008468d8eea 0x15c42e547758226 0x28a637b83ac944f) (w 0x19ea515c97506b9 0xc35c8a2d8efa 0x160c3224a2f83fa 0x186e30d86469463)))) (q (q (q (w 0x2042519c4bd0c8d 0x1e143b14a358c32 0x28de15085f28ec7 0x1d8634a87610bfd) (w 0xa51aca351025 0x10ca33dc67d0cf6 0x1864300467d8062 0x28ee0b288289473)) (q (w 0x1f4251ec47b0a81 0xd7a51fc333066a 0xcd44214a4192ea 0x2916199885e9487) (w 0x199a349c6930de1 0x186433246f18b6a 0x28ce19c8a32948f 0x158e0fb856d0ac5))) (q (q (w 0x16ca524c6e90f01 0x10d202ec05d00be 0xcd41d84a4b880a 0x293e2dd85ac949b) (w 0x19d2528c6170bfd 0xc72529c61706e2 0x16ec3384945928a 0x295e166860294ab)) (q (w 0x13e44e8c52513a1 0x296e4db831e94b3 0x4042504a5d875a 0xb341ae4a5f9262) (w 0x40c07e801094c3 0x29962da85ec94c7 0x1c72533c4850ced 0x29a6381871d8efa))))) (q (q (q (q (w 0x280238bc77d0e2d 0x1402535c08f0126 0x18c433a4a6d880a 0x215c15387aa94df) (w 0x13041e64a718552 0x29ce25384a307aa 0x131c53ac3d50949 0x11e423d855294ef)) (q (w 0x29dc5398a79879a 0x29f622a850094f7 0xf3253fc51f0799 0x24c2184a818902) (w 0x2a161ea842e9507 0x17b42f9823d0b31 0x130426383cc950f 0x2a2e1ed84a69513))) (q (q (w 0x28da546c4d90799 0x11ec1e64a8f8b6a 0x1964183863a9523 0x147453f4a938ca6) (w 0x2a5e2598646952b 0x194c32b823f0b2d 0x1ede3db80109533 0x1a5634a87810ccd)) (q (w 0xefc0018a2d0e05 0xb1c1658a2e8e07 0x19b4185863c8597 0x7fe0ff8010945b) (w 0x1ee254dc4830ce1 0x158254ec8430666 0x26c42a545618ada 0x2a7e21d854e9363)))) (q (q (q (w 0x128a550c05f0869 0x100427f4aa388aa 0x24c44af4aa58a52 0x2a9e242860c92bf) (w 0x19d2554c405085d 0x8fc32b4aab8a42 0xfb4251423f8ca6 0x26dc1d84aad894e)) (q (w 0x210c42d8a43063e 0x1a1634281fc936f 0x124a557c3650ce5 0x108c27e4ab1938a) (w 0x3cc0cd4ab38a02 0x2ade3c286ae956b 0xd7455cc9a30339 0xd7a55dc379037a))) (q (q (w 0x13242514abd9346 0x2b0613f8670957f 0x2b0e18f89cd033d 0xeb2562c3830759) (w 0x10a42e549b39366 0x13ac34a872c8b97 0x160c30b86428d2b 0x2ade55b872e958f)) (q (w 0x2b260a784ef123a 0x2b2e26d84d50799 0xa84566c5830be9 0xec4568c649159f) (w 0x134c5464ad38682 0x17b413d85ca951b 0x24f42a745cb8bea 0x2b5e09f819a95ab))))))) (q (q (q (q (q (q (w 0x2b663c781b10f65 0x10c256dc50909dd 0x2b7e02f8add80ae 0x13b4570c99f0a95) (w 0x1a2437a871895c7 0x16aa572c00307f2 0x2ba61fe8ae78b82 0x1c9a575c0870865)) (q (w 0xb1418f49bd937a 0x2bbe4e6831e95db 0x16ec42e4af18336 0x2bd62df821095e7) (w 0x195c11f8a9905f6 0x1c94499854a95ef 0x1b942c083229267 0x2be607d87410e86))) (q (q (w 0x124c57dc9c5033d 0x2b5656a819a95fb 0x3ec4e3c9c70335 0x8d611a822095ff) (w 0x2432580c1bb0f71 0x152c579c50915e6 0x2474356878d0e76 0x1f62581c7f7108a)) (q (w 0x1424285885d071e 0x2be43c686c2960b 0x1b0e07d854b0e76 0xefa57cc1c10fed) (w 0x4d43dc470d8e1a 0x12541968123035a 0x1cf439186470a96 0x19843c187850ee6)))) (q (q (q (w 0x18b4244885d0a12 0x128a091c6170906 0x130c30884898652 0x6ec5814b078c52) (w 0x154c4264b038fee 0x2c2e1cc8b031613 0x1ee458584bd1611 0x128c075810d022a)) (q (w 0x45642d8483090a 0x1c7c2248af315c5 0x3b400186890dea 0x1ee458181bb01de) (w 0x205442384a3098a 0x1fdc0a7848b08ca 0x2c0c3dc40ef908a 0xe8407780eb021a))) (q (q (w 0xca453940ef8082 0x4343dc471f90a2 0x12a425e84a3021b 0x4438f884d01de) (w 0x45430882dd05b6 0x17dc40b8b0710b6 0x2bd454c40ef878e 0x25cc32b4115847e)) (q (w 0xb6c16b811485b7 0x130c30884a3018e 0x15e419041158c52 0x1dcc3708a430c8a) (w 0x142433087830f0a 0x185c42988430b6a 0x2c24316885d01d6 0xb5e24184850946))))) (q (q (q (q (w 0xc7c2a589410dbd 0x250607881bb0e3f 0xeb4579c9970ccd 0x211457ac379039e) (w 0x25043fb8b03873a 0x24342dd885d0a12 0x1ee419c82c50b6a 0x184442184a9098a)) (q (w 0x70438f4b0785ae 0x217428488431486 0xb143fb890d0b76 0x21742848b028e3f) (w 0x1ee419c890d0b76 0x210c2da871f020e 0x10c238fc4a301d6 0x7045618b0380de))) (q (q (w 0x41c3fb88431486 0x3ac38f84bd0f72 0x18441628b070946 0x214408a885b05ae) (w 0x1c7e42580ef102e 0x6b40378a431585 0x210c3fb855b0862 0x22c2184b0781d6)) (q (w 0x29cc0638011160e 0xb1438f884d1512 0x45442d82d70c22 0xf1c428881701de) (w 0xf7421740ef9096 0xb5e1bc8844822b 0x192238fc7f7073a 0x3bc08a4b078672)))) (q (q (q (w 0x4563a1872681df 0x25a2393c0eb0929 0x29243334b0b84ae 0x5b4422837b06ba) (w 0x4f416280cb0022 0x184440b899b0fb2 0x140c292848510ba 0x16d4077850109f2)) (q (w 0x31c204801081df 0x123c19145258946 0x13ac42181230af6 0x1cb416e80c70c86) (w 0x1e3400887730dc2 0x1e0c3c084090f0a 0x16d440b85090cc2 0x1854162861707ee))) (q (q (w 0x18b442e862910b6 0x120c58485a70c1a 0x18344258853090a 0x284c584448f8b4e) (w 0x1214241848f1337 0x21242d3860d0c52 0x102c47484fc891f 0x120c2428525091e)) (q (w 0x169c40b860d0c2a 0x1c0437340ef81de 0x127c01884a2891f 0x23a61e7842e8dcf) (w 0x2c36218802f085d 0x2a2c1ed802b0869 0xb5e1cc82d6961f 0x48a588cb0d01dd)))))) (q (q (q (q (q (w 0x1c8c32185770e4e 0x19843c187850ee6 0x18a442d86170a12 0x214c584862d10ba) (w 0x21244cd84850906 0x120c31484850dce 0x212c58885a70c1a 0x199a077c0ef0b6a)) (q (w 0x48e3a087430f12 0x2c42393c37b06b9 0x1fda077c0ef080a 0x266e3cb8783810e) (w 0x2c262178b0d07b9 0x152a57cc08715f1 0x12a42a54b118382 0x16458582589627))) (q (q (w 0x2c562648a989617 0x243258bc4c90aa5 0x3bc58cc3cd0b7a 0x267c2a640ef90a2) (w 0xf342268b089637 0x3bc428890d0b7a 0x1e5c0df87f6963b 0x10cc0088085011e)) (q (w 0x152c24883cf0812 0x1cec3918af71426 0x1cb4397878d0f0a 0x16ec42e850909d6) (w 0x11f4424860f121a 0xf34229844d08f2 0x2c741fb85a7084a 0x3bc21f8851102e)))) (q (q (q (w 0x3ec0cd472f909a 0x212c2288b1895ef 0x1cbe07788510e5e 0x1cbc48685bd14f1) (w 0x1daa077c0ef10a2 0xefc312870b0e72 0x2c6619286568e5f 0xb5631582d50c1d)) (q (w 0x154a383c707077d 0xb42194b1d8952 0x2c861fb8b08963f 0x1c943bb873109d6) (w 0x2c8e31386708e4b 0x404580cb010fed 0x1dd640b80110eea 0xf34592c3fd1611))) (q (q (w 0x100428f84f8964f 0x2cae07987b89653 0xefa596c14f09dd 0xc0431e470b8e16) (w 0xeb2597c60d0c2a 0x18ac3084b319486 0x164413982111616 0x10c458685ed0be6)) (q (w 0x3bc40b83fd0b5e 0x2c2e4868851079a 0x266e0e081d11335 0x12f425181010f71) (w 0x3bc5434b338952 0x2c2c59ac90d10a2 0x29a653483be9617 0x16bc12b832905b5))))) (q (q (q (q (w 0x1b9c06385250022 0x149640b84c30946 0x2cde42283991085 0xeba361c14f0d86) (w 0x1cb456d86c30e3e 0x1cec3a1878d0dfa 0x1b0e284854b0e82 0x38c1ee80290265)) (q (w 0x1f6421984d714c6 0x73c0e4899b0f72 0x205c0d681c10fee 0xc7c24684ea8e83) (w 0x1bdc3c686df0e5a 0xcb419288430762 0x1d0436184a90cae 0x2c2415083f70812))) (q (q (w 0x243416286290be6 0x142407788531092 0x1b0e26b8656891b 0x13ba36fc7430e65) (w 0x5141fb835d1342 0x1f6410888451432 0xdc417e8363047e 0x19cc28184810a72)) (q (w 0x18a442888171646 0x123442e4733858a 0x123642680ef0e66 0x3ec0a086ad0335) (w 0x76437b87f70f1a 0xa840d6834d0762 0x14c42f9855b0fb2 0xc94421832d0aa6)))) (q (q (q (w 0x2a6411f865705f6 0x1494424848d151a 0x18441e380ef10a2 0x1402246cb0b0c52) (w 0x2c6416d452582da 0x13e41b580cb0902 0x1fda16dc5af0a02 0xb6a356c845073a)) (q (w 0x12344258817080a 0x2c2c314861101de 0x123648b872c85b7 0x2432396c0fb063d) (w 0xb6c59a4733950e 0x1c7c1d08b3085b7 0x51435647418fee 0x164218478d8282))) (q (q (w 0xd7248bc5af102f 0x7040a7854b1286 0x290c1a0810c9287 0x286649483ac821b) (w 0x14bc3384a638c92 0x12042ad4b0b8c5a 0x160c2f74b198ab2 0x2cd64d686709663)) (q (w 0x190a59cc3fd0799 0x29243324b3b8b06 0xb6c4288a78967b 0x15860fb856094f3) (w 0x18e2172c1f505c9 0x15cc31d46398ae6 0x9660f982588c77 0x96a12ec1f304b9)))))))) (q (q (q (q (q (q (q (w 0x7c4111425b83e6 0x88e0fa82e683e3 0xb8a173c5730c6d 0x7d417042e383ea) (w 0x18de2b9896e85c3 0x165a31ec5730c79 0x15c42e645978ade 0x16662b785988b9b)) (q (w 0x29aa4b7c1f512e5 0x121451649738116 0x9360f5824c945b 0x16322c5c5670b15) (w 0x15ac312458d8ace 0xfe61da83f88c4b 0x188a127c1eb049d 0x7b416946238ad6))) (q (q (w 0x16e62b485b885a7 0x1122223c3b7088d 0x7a410e4449876e 0xf4e1d983d2843b) (w 0x281a2afc1ef0abd 0x7b41684a078202 0x29ae1da8ae485a3 0xa184c3c10611)) (q (w 0x1a2400146878d0e 0x19fe33f80028d13 0xa340c6810005 0x1ae40fe40038d06) (w 0x1ae635d81fc8d07 0x7f235dc6bd03f9 0x1b040fe46bd8d7e 0x8ce364823283fb)))) (q (q (q (w 0xefa35fc705077d 0x1d6c2ed43bf8e12 0x1a9e3c286a68bb7 0x8ca350c7770d41) (w 0x1d0c35142338eee 0x1aa63a186a88d47 0x1aaa352c7010d49 0x1df43a346ab8e02)) (q (w 0x1b263be870e8d83 0x1d22362c77d0d89 0x1dfc33f47018efe 0x1ae63bf86b88cff) (w 0x1a0235fc77f0d7d 0x1dbc35d46818ede 0x1c163b787068d77 0x1af2001c75d0005))) (q (q (w 0x1d741df46bd8eba 0x1c1e39c8712877f 0x1a1a384c7390e55 0x1ce438546878e72) (w 0x1b3e37a86ce8e17 0x42344c6f50d11 0x7dc00842038406 0x7ce0f9801083ef)) (q (w 0x420fac1f50021 0x1fd400842018402 0x1c3e41680108deb 0x42389c8390021) (w 0x1f5c008472b906a 0x1d0e41e80108e73 0x423a3c8310021 0x2410840118f2a))))) (q (q (q (q (w 0x3600682108013 0x157a007c00f0421 0x28b2108c5650772 0xf24184455f8ae6) (w 0xf1c4288b268613 0x164500474994f2 0x16bc586875b8862 0xb6c22c80ef07fa)) (q (w 0x21523a4c74914f2 0x1bac1ae475d8baa 0x8142cc85f48edf 0x1c9a3bbca2704f6) (w 0xc9c4b74727828a 0x1df65248662864f 0x1dfe006800903e9 0x2b123c2c3770759))) (q (q (w 0x10a42f947958682 0x1fd61a083b08faf 0x161e2c38589128d 0x672416c3a10fed) (w 0x1a1c36e4831956e 0x191c4e584928dbb 0x20e61fd8b08906b 0x20f642a85d510a5)) (q (w 0x1dbc35747498e92 0x28b60a08af68edf 0x2a9a53cc5c5150d 0x11f430a4aa788f6) (w 0x27942784ae58c1e 0x2d060ce87f6967f 0x10cc217805b0819 0x17d413d8a269687)))) (q (q (q (w 0x2adc2784a278bda 0x2d1e1c0868a968b 0x51433389a709dd 0xeb25a4c37b0a22) (w 0x2b4a5a5c3790682 0x199a5a6c7b90966 0x2bcc1d74b4f8706 0x2d4e064845c96a3)) (q (w 0x15625aac0cf08b9 0x2d6629a8b5783c2 0x264e33389930339 0x2d6e1d889290c91) (w 0x17cc2f682a10b06 0x3c0048a0096bb 0x10fc3084b5f801a 0x6725b1c2c516c3))) (q (q (w 0x50455a4b6580de 0x2b1e56385ec96cf 0x17cc39a82a11369 0x13b24dac4ef0b6a) (w 0x1e342764b69934e 0x29cc08683ac96d7 0x26745b584431092 0x19943c587810dfe)) (q (w 0x216430c847b13fa 0x1f642ad81ad0e92 0x212c297885d0a62 0x120442d85030a3a) (w 0x20d2086c851079a 0x1234276483581ea 0x156c0d6878d158a 0x2b125b6c443065a)))))) (q (q (q (q (q (w 0x1e340d187f71226 0x29cc2ad80eb035a 0x195c1968b6d1092 0x11ec281874910b2) (w 0x14bc42e851d1096 0x121424085310fb2 0x4360868851079a 0x19925b6cab709d9)) (q (w 0x2da61bd814516d2 0x16c00283dd0865 0x2dc6584840d16df 0x199439385fb09d9) (w 0x2dd648883ac96e7 0x3cc24989d90761 0x1ee43fb84b30682 0x7840ef81d50552))) (q (q (w 0xe8442149d9835a 0x4342a94b778fee 0x2dee1668af096f3 0x14441c189990cc9) (w 0xe3c33a49998c32 0x2dfe13b85cc96fb 0x1ee25c0c5ab0b66 0x1e2c0f186ff0f2a)) (q (w 0xe0c4cc86650552 0x1e560d686190a22 0x3cc5bbc0f516ed 0x2e0e37b89c90926) (w 0x20d25c2c10d0ab1 0x1a3432348358672 0x1a3630c85110706 0x19d41b88b830759)))) (q (q (q (w 0x6b43ca885d0682 0x215c22189d90fb2 0x120c42487b9170a 0x2de425484c109aa) (w 0x216c0868851079a 0x2bf23cac74910b2 0x276625980f3036e 0x20d44d982d71085)) (q (w 0x191a5c1c3410c32 0x1bfc3b883ad14a6 0x1d5a5c3c7291392 0x9bc5c4c5b90e16) (w 0x1ae43a8858c9717 0x12442be85fc8ea3 0x1fdc045840c971b 0xf3c079842f0866))) (q (q (w 0x2e1c2dd84910926 0xd045ae8b8310ba 0x135442487b90886 0x6b45bc84a90982) (w 0xf342748795170a 0x216442d810d10a2 0x16c50047958e92 0x256e037895a9707)) (q (w 0x128c37380c51401 0x2e3e2028a10970b 0x13dc56f8b0d1401 0x2cde07d8b369723) (w 0x243c49386f715a5 0x252c41e4b938d62 0x1e544258b7908f2 0x4360868851079a))))) (q (q (q (q (w 0x2da23cac41514d5 0x134c5bc4b698a22 0x4360868851079a 0x2e025bcc13d09fd) (w 0x10fc2514b81880a 0xcb430b8656972b 0x14440a28b72972f 0x50428884ec96e7)) (q (w 0xaa43fa87b89733 0x18e2154c1ad03be 0x78415447f58616 0x2e6e01784a68553) (w 0x1fd633887f50ced 0x2d7a5cec4230b55 0x7244d84b5f90a2 0x17cc3ec82a1173f))) (q (q (w 0x19c4339853b06e2 0x29a42244ba18b8a 0x29a62b0860c8893 0x2c162818b050ced) (w 0xf324eac9d50921 0x13aa5d1c5390a76 0x9e433b4ba587ee 0x2a6a5d4c5f3174f)) (q (w 0x73c2a54a9b8902 0x2eb654d87f49757 0x11825d7c1cf0759 0x2ec6252849f0192) (w 0x199438fc1c10e3d 0x199413785b89767 0x1d542dc4bb58cc2 0x19842c18a648eab)))) (q (q (q (w 0x20c42774bb78c86 0x10fc2764bb98282 0x2ef61f785ec9777 0x18325dfc38103f9) (w 0x183a5e0c62d089a 0x114416d4bc38c5e 0x28025e2c851079a 0x10042d54bc782ba)) (q (w 0x42c5804bc98b7a 0x26c23bac7750226 0x2ef2580c2a106e2 0x20b45214bcb8b76) (w 0x29f40b08540905b 0x26164c2854a9487 0x2f361d6898d0a95 0x2ed638587571769))) (q (q (w 0x102c1e083c31485 0x2e7a521c45505b6 0x2ef424f4bcf86ee 0x26564ca819a97a3) (w 0x2f445e9c3f312f5 0x4045004bd18b76 0x36c0684bd58216 0x13fc066845e97af)) (q (w 0x147c2008b2917b3 0x3cc24a4bdb878e 0x2f7e544855297bb 0x18025f0c0eb1729) (w 0x249c5db4be3887e 0x8442fe4bb793ae 0x2f9e2e287f497cb 0x12a426d8b2b0925))))))) (q (q (q (q (q (q (w 0x2fa65f084ec9657 0xf325f5c5bb16b9 0x2dfa5f6c52b0a4e 0x2dfe2d585b30852) (w 0x1b2e35d86cb0499 0x195a5f7c1230a99 0x43c5004bf18952 0x2fd637384a317e7)) (q (w 0x16aa5fbc5a70bd9 0x163c1e64bf98b7a 0x133426183cc97f7 0x137c26b83cc97fb) (w 0xf0c2c78a9297ff 0x19945cb83ac9803 0x2f6427c4b9786f2 0x300e1bc83ac97b3))) (q (q (w 0xeba602c15d09f9 0x10045734c0786f2 0x18cc1c486748803 0x3026290855295cf) (w 0x2d7c605c2390be9 0x66a606c5ed0b7e 0xd0c32b4be997d2 0x3046185863a981f)) (q (w 0x304e2e183930ced 0x196260ac3450cb1 0x16ec2c885ef0472 0x306613982c2982f) (w 0x306e1e183c70219 0x18ea60ec423162d 0x2d7a2cbc597040e 0x26c231dc3910726)))) (q (q (q (w 0x53c3fb4c1f86f2 0x142c60987d89843 0xdd43414c238a06 0x303e3158c0e984b) (w 0x66a613c45b0c29 0x109427c4c2981e2 0x73c2a74c2b8852 0x30b61a387b90962)) (q (w 0x1982617c50316f1 0x2996284878114ca 0x2c8a618c5c70ce5 0x2744619c3cd0b8a) (w 0x2d543074c3588a2 0x30345134b558c1a 0x23a61fb88e8986f 0xff42b18bf91219))) (q (q (w 0x2dce1bd8b729873 0x30ee4288c3917f9 0x267424888e909d5 0x266c2184c3d9392) (w 0x135c1e683fd187f 0x2dfc1e38bd89883 0x10145844b819702 0x1ee426f8c409887)) (q (w 0x30f439d854b039e 0x212422184a910a2 0x2d02620c8591876 0x10fc280813d034e) (w 0x1cec35b89c90922 0x266c037854b0e8a 0x31162178431079e 0x101461d88490952))))) (q (q (q (q (w 0x213441e8c411096 0x10bc1f68b089877 0x311e23c894a9883 0x2d02624cc391079) (w 0x2f625a0c06f12e6 0x135c59c4c4b87f6 0xeec1e94b3989be 0x2dc3448a6b0e2a)) (q (w 0x13ac2768023009e 0x2812027c4930922 0x258c3fb8973021e 0x10c41ea806f079a) (w 0x1fda05bc851085e 0x13ac0a7843f17ea 0x2dc1fb840915b6 0x1d1439d86b7133a))) (q (q (w 0x9dc12c43bb8a96 0x28165038a008e2b 0x25c42d987b904ae 0xf540378563079a) (w 0x21442178431161a 0x86c1c08a2e84af 0xc841d682c9042a 0x2f543dc8a9d1282)) (q (w 0x10fc251885301d6 0x95c1fb840909d6 0x1fdc5f4814d0292 0x26741cc839d1086) (w 0x211437f86b7091e 0x152c1dd87450e76 0x216440a8847109e 0xf6c50283cc8777)))) (q (q (q (w 0x10245ea84a507aa 0xeec0e78c3f0f72 0x2506428883d1872 0x251a502cbf30fed) (w 0x1441b04947844e 0x2ed438b85fb07f2 0x2b24276841113ba 0x43c4b94bf3829e)) (q (w 0x213c0758bf30fee 0x25cc6104bf3908e 0x128c21f844f09da 0x1cec2a683e317e6) (w 0x243c37589e313ae 0x119421880b70d5e 0x214421783d5079a 0x25ce31a8656816f))) (q (q (w 0x1ae615a86b90da9 0x199c1908381042a 0x1abc35889d70dc6 0x3c412b809713fe) (w 0x1fdc04a87b90666 0xe7450382e91086 0x21145008b5f0732 0x2dc02c85b504ee)) (q (w 0x17442d985ab0b22 0x214c2b1890d079a 0x2c3461f83d500de 0x213c428842f0862) (w 0x166c4a08859102a 0x288a05bc83d1872 0xb242fd8687177e 0x13ac0a6801d042a)))))) (q (q (q (q (q (w 0x2fa44b88321063e 0x95e48786d3133a 0xa841b785a90be5 0x1bdc1d683b106e2) (w 0x2a7405780c704ae 0x3ac5ea81190f72 0x213c25186e7170a 0x10241fb8815108e)) (q (w 0xe743fb83991086 0xf6c4a684a484af 0x2b2412b88448dab 0x3ac08787f70eea) (w 0x1b54500844f0946 0x214c4868c01079a 0x30e405b83f70812 0x217442c8851107a))) (q (q (w 0xf1c61b890c816f 0x194c32c8a930c6a 0x2a6205bc851016e 0x16ec1e682578c62) (w 0xf542b185ab0b82 0xf0c12b4941885e 0x18c4557825884af 0x163c2d683cd04e6)) (q (w 0x24344bd85bb0be6 0x30e44a084090ac6 0x2de05b883d10a2 0x28024a0c07f0869) (w 0x21325c2c08500fe 0xfe205bcc3b016e 0x1ab238bc9dd0e2e 0x30b442182cd0382)))) (q (q (q (w 0x17f430186170cae 0x1ab62588baa8bfb 0xf3c5d5c99b0865 0x1cc44e1854b0922) (w 0x110c27589e30e7a 0xe04157868a977f 0x10f419683ad0762 0x185c30f871b0cae)) (q (w 0x213c5da870d0d7e 0x17ca30fc815108e 0x2d7c2df884f857e 0x185c32b823f0692) (w 0x10dc20d87970cc2 0x187e2cd854d0c3e 0xcb4616831d1085 0x2ecc30b85f90cae))) (q (q (w 0x187c2a385fd0afe 0x2efc25684b10f72 0x123c3b2873d0f02 0x278c4ce84650dfe) (w 0x13ac1e687350e62 0x300458483f707fa 0x2164221885110ba 0x212442985d1121a)) (q (w 0x9643198aae8a8f 0x17cc139840916be 0x16ec60b85ad0b56 0x2dc48685630a8e) (w 0x2de41e884d1876 0x151e242847d1295 0x14022fcc3c71895 0x280412c845706da))))) (q (q (q (q (w 0x17f636a843100b2 0x10142d585b304ee 0x187e4258849107a 0x2f6432986691525) (w 0x2c2421783c307de 0x21442b184050b56 0x158c30f848b0eba 0x30ec05b884b10a6)) (q (w 0x187e0cf87f6816f 0x2d42557c4051701 0x10442754b5193fa 0xc401481369703) (w 0x2fb427f402987ba 0xac0cf8a049767 0x13ac21f84a701d6 0x124401183d2940b))) (q (q (w 0x6a430f40238926 0x1fd230fc06f01d6 0x13a3fac3cd0b82 0x2cec532404f8886) (w 0x1cf45db873e94cb 0x73c5dac54b1677 0x214461c89310f72 0x2ede42c86190952)) (q (w 0x21742dd8bd3150d 0x2efe42d8851176e 0x2f661e183d51761 0x10245f4c8170b65) (w 0x2ccc3ba83ba97e7 0x2fcc500844f0946 0x16f42dd83cd10ba 0x216c42886d5150e)))) (q (q (q (w 0x2efc5ec8bbf0ac6 0x1dc453243bb9096 0x272450d8b8c8eeb 0x299622186190eea) (w 0x176c50d870117c9 0x177430c8a650eea 0x20b432445db8886 0x1cec3b885831622)) (q (w 0x176c42e8c3d12f6 0xeec4248a130886 0x216c426884b121a 0xeee2cd8859016e) (w 0x21222edc481188d 0x1c062028a13188a 0x21742028bb70bf9 0x16ac2d985bf0b76))) (q (q (w 0x2dc42d884d0ac6 0x1c0448683bb080a 0x2de05b884d0776 0x12f42528bd50f71) (w 0x179c1d843bb8952 0xff45fc45fd8c92 0x13fc0668b908e03 0x342588c4051296)) (q (w 0x24d42a540df81be 0x1c4635f8710926b 0x14f205bc0b71079 0xac43454b338786) (w 0x17ec18f42ad855a 0x2e3607d819e8563 0x180a5c8c4431879 0xb425dbc43f0b4a))))))))) (q (q (q (q (q (q (q (q (w 0xfdc2184bbf85d6 0x2f961ea82da97ab 0x2fce385876b0c45 0x2d525fac4231501) (w 0x15025fcc6610c2e 0xf041e18a43178e 0xb6c4a58b0f0a02 0x2e122a0c455080a)) (q (w 0x11c45f94a4388b6 0x10242184b0f85f2 0x30865c28a01178f 0x30b622c81110945) (w 0x198261bc6290c19 0x127a587c667161e 0xf5c6104be597ca 0x4ca610cb850866))) (q (q (w 0x5ac2804c3b81fa 0xff42184c3f88b6 0x30845c283cd188b 0x10942f64c4790a2) (w 0xb6c24c842e989b 0x313e429875d07fa 0x31464288bfd099a 0x2fe2629c47905b5)) (q (w 0x17b420285a70b6a 0x2fe61e1858f1882 0xf3c62ac3fd085d 0x10fc23c8491079a) (w 0x27244eb8bf905b6 0x2124428873b0e7a 0x1ee459c8c4097f3 0x21244288bf90d5a)))) (q (q (q (w 0x21344298c510eba 0x2ce642e890d016e 0x2fe61e6858f144d 0x3bc2d786d50eb5) (w 0x2a143adcbe508b2 0x1cec4ce84eb07ee 0x311c3cb81d10a96 0x212c21f844d08b2)) (q (w 0x1d74426854117ca 0x311e59c80b710a6 0x3032592c3c11649 0x303632986590c56) (w 0x1cec219899b0a95 0x1c942488c3d079e 0x10fc392c84b1092 0x30342c782db178a))) (q (q (w 0x2ce4623883d164a 0x266e48680b7109a 0x28042c784090eb5 0x2f9422c86d5181a) (w 0x216c2548a01907a 0xec438f83aa9673 0x195c39a832d0dfe 0x18a41fb82a109d6)) (q (w 0x2c2421f85f31096 0xb6c0778bc5079a 0x21445928c0d0b1e 0x12a459c885d107a) (w 0x2dc426899b10b6 0x19ca38fc90d10b6 0x17140e785f31602 0x21442688bfd0f72))))) (q (q (q (q (w 0x2a6c1e6499b8952 0x1d1254dc5bb17a6 0x73c35689239246 0x195415087b9065a) (w 0x1ab62c78a0f09be 0x29a2580cc0b0ca9 0x2a6c1e68b3988f2 0x189c25488511742)) (q (w 0x189c4cd88490d5a 0x295423d82da8d5b 0x103461a860c9337 0xf345b7899b0ac2) (w 0x189c4288ba11612 0x189c329858f1402 0x9e4339499b8d5a 0xd245af85c70be6))) (q (q (w 0x280442484b10f72 0x1ab432b823f1336 0x213442d871f0c4e 0x313a356c90d016e) (w 0xb6a38fc0b70782 0x266e42883cd089a 0x1bc02d83f71409 0x266c1f68433085e)) (q (w 0x1ee40e785411096 0x1d7442688511262 0x1cec35b899d10a6 0x1ee40e7854b0e8a) (w 0x2134428871f1262 0x2cba2a0c4a9016e 0xb6c1e183f317ee 0x10144258c3d087e)))) (q (q (q (w 0x31043ae84a910a2 0x21342a5873b10a6 0x2124254890d016e 0x1c7e356863f0a82) (w 0x2eaa500cc5309c1 0x120c59c4a0587da 0x1c7c50284e11402 0x1ab431f80b7109a)) (q (w 0x16841ad44e18a82 0x266a2a0c3790cce 0x10ba38fc75b07fa 0xf5436a84331706) (w 0x1d745f284590e3e 0x10943bb471f90a6 0x2c2420287248eb7 0x18fc16d843f1426))) (q (q (w 0x1dde17e82e08e4b 0x2a1a4cdcc4d144d 0x1c9441e475b8eb6 0x212c0a78b368e4b) (w 0x1bc202819d033e 0xeba500c433085e 0x3ec150884305ae 0xf3c1f784950bea)) (q (w 0xb5c500875c85af 0x1bfc42e88530e82 0x1cec4e487450d6e 0x18fc50988490a96) (w 0x30ea16bc71f0e4a 0xb045af87f701ba 0x2ef42fa85bf0382 0x6b46108bab07de)))))) (q (q (q (q (q (w 0x1e5c0e787b9007a 0x290c5a140dd83a2 0x15841f78b2f0866 0x7443cb80dd144e) (w 0xb5c1e183c110a2 0x2134270871f0e4a 0x1ab431f890d016e 0x15845e083cc81bb)) (q (w 0x214454380ef0b8a 0x2a1a16bc63f01df 0x1c7e42884e18b76 0x284c2e28ac71741) (w 0x32c5a047258c7e 0x274427e8611027a 0x18b42198b4308a2 0x29a23a0c851079a))) (q (q (w 0x1d041e78491087e 0x1c7c39283cd0c5a 0x1d1435b884910a2 0x1cfc493873b1392) (w 0x18fc16b8a130a96 0x1c9657c843285af 0x2e923a0c85114f1 0x212c391843113c6)) (q (w 0x114c2288491170a 0xf343168a69087e 0x284c39283cf0e82 0x1e5c38f80ef1092) (w 0x18fc42882d703a2 0x2a6c22a8b4281df 0x1adc30f84a5155a 0x16c1dd854b0e8a)))) (q (q (q (w 0x21441ea8433085e 0x20b216bc0ef0782 0x1adc41e8beb1402 0x18fc509854b0e8a) (w 0x1d7216bc2d71092 0xfbc42983bb92f6 0xeea16bc0ef05ae 0xb5c4298bab07de)) (q (w 0x243435680dd01de 0x2a4205bc0b7109a 0x20c427640dd8846 0xb5e257854e81df) (w 0x212c1ddc5031621 0x114e42680b70a12 0x20f21ddc3bb016d 0x2972229c85d08a6))) (q (q (w 0x301230fc379059a 0xeec3ae46ad88b6 0x175458888548e3f 0x11e4230472590a6) (w 0x16b420482588e83 0x308c582882d8b56 0x24343ae88558b76 0x213442588530ac6)) (q (w 0x2f9a500c0b708a6 0xd2c32c4a05878e 0x1d741dd8a009427 0x164c4bd43bb90a6) (w 0x19dc302863b05b6 0x140c42a85bb14aa 0x212c486850b0fb2 0x213405b84530776))))) (q (q (q (q (w 0xf5c21940b7907a 0x214c38f80b685b7 0xeee2218492816f 0x1242229c1550355) (w 0x15dc583463b8886 0x249c1cc88531086 0x67c4f888450d62 0x1fdc079885b1592)) (q (w 0x1fdc0dc85779092 0x10bc037808707ee 0xfb43dc884b0866 0x2b2c54485030a46) (w 0x1564254810d151a 0x784428855b16b2 0xff4508471f816e 0x215630c89b2909b))) (q (q (w 0x280621783cf0c75 0x290e1ea8459093d 0xfb408683fd1079 0x297605b84310866) (w 0x2b1e079844315f9 0x2b1c4248c491511 0x12a442880b70bee 0x67c5c9890c95f3)) (q (w 0x131c42d884901e6 0x2be442c874909b2 0x2dc4258a5d00de 0x27c257cc7b90952) (w 0x212421780f3079e 0x214454684c907f6 0x43257ec7f70952 0x215c15083fb141e)))) (q (q (q (w 0x58c15483b109fe 0xde43bd88450dfe 0xd0430c88550c8e 0x154c2548afd10b6) (w 0x77c3dc81d5035a 0x289c50842a98ab2 0x1d2458883c107e6 0x297403782a910b2)) (q (w 0x7540ef87f715f2 0x2dc2a98559035a 0x110c41a42a990ba 0x10fc61e48358c32) (w 0xec431e86f70c26 0xb0c4db8207058a 0x17d42df85a70542 0x20d442c890d0bda))) (q (q (w 0xe8442180f50672 0x212c281871f0aee 0x216c1f984a910ba 0x2a244248acb0f72) (w 0x1bc2918b43151a 0xfb421783f70866 0xaa429a810d0ab6 0x72c42880b71836)) (q (w 0x21442ad8acb0f72 0xaa429a871f0f2e 0x279424b4613816e 0x25a41b7479789d6) (w 0x289c2f684090b52 0x1e5c2218859121a 0x21240798ac9108a 0xf3c1ea83ef07ae))))))) (q (q (q (q (q (q (w 0x434218843307ee 0x12821ebc7b9016e 0x634003802b08c2 0x23a424b44a187aa) (w 0x1ac44f189c309d6 0x3cc221819f0d5e 0x306c2fb84a11092 0x1bc3fb884b016e)) (q (w 0xf5436a818c8943 0xeb41be82d2906b 0x210c54e86db1586 0x11140a683990006) (w 0x2b2427584ef108a 0x10bc0c683f70026 0x1abc4f18815108e 0x3cc0cf890f0dee))) (q (q (w 0x216a001c7f70f72 0x243451384b3181a 0xc1e783ef13e2 0x216441a884901e6) (w 0x1ee41eb806f0942 0x6240ea81df0fee 0x184c0d6855102fe 0x14d4291810d1096)) (q (w 0x217405b82a90a06 0x213421840038e3e 0x2dc26487328027 0x278c5b5418990a2) (w 0x2124221863b0e46 0xc2421483cf0312 0x1564254853f0782 0x144405b8c1b0ab6)))) (q (q (q (w 0xc3ec885d1096 0x214c2de875c8553 0x131c544890d0312 0x1e0a0c4c851016e) (w 0x1374538801315f2 0x16d442d85f3151a 0xebc33386190542 0x1bdc3c089fd0cca)) (q (w 0x6244248443187a 0x144442880b70952 0xc3ec885d1096 0x30e20c4c2a9035a) (w 0xc29f883d0bee 0x2dc60d81890aa6 0x158c5e4875c8313 0x2dc544890d10a6))) (q (q (w 0x10ba154c5f710a2 0x4341f68309971e 0x2dc5ed8a1087af 0xaa405b83d70bee) (w 0x2aa451343d78312 0x128608683f307da 0xf5c250851f1895 0x17dc05b8c1b0552)) (q (w 0xf5418442a98312 0xf5e05b851f021a 0x17dc2b18aaf1421 0xaa405b855307ae) (w 0x101441e43d78312 0x4341ea842f0c27 0x2d4236dc0b70a3e 0x1c7e2fa85b50542))))) (q (q (q (q (w 0x1cce42e858f0bda 0x76437f89271699 0x198448f878b0f0e 0x17d42da85b30146) (w 0x10c41f78bbd0ac6 0x17dc2028b0d085e 0x216c41e8619035a 0xf5c36d88490e66)) (q (w 0x6b4281851f021a 0x624154855b0aa6 0x62642e8003016e 0x1bc1fb81a50aed) (w 0x6b43dc8433085e 0x136426384db07da 0x14442a985590952 0x217460d884b0a7e))) (q (q (w 0x1d241e080030fb2 0xaa605b818910b2 0xf041f684a10611 0x2dc0c488590e92) (w 0x1c7c5de43098552 0x6b442e842f07de 0x1d24001890d0c26 0x156c0c488590552)) (q (w 0x2dc18485530a06 0x11541ea849e8007 0x2b1c0d287f68313 0x1ee4009806f0553) (w 0x26b42ac81ad1092 0x137405b88510006 0x214426c8a8d0992 0x1fd2009c4a9016e)))) (q (q (q (w 0x6b41544309935a 0x136c3dc84a90ab2 0x10cc03784c71092 0x2dda154c0b707da) (w 0x1cc44e184931656 0xfdc154850309d6 0x21243dc842f0886 0xc2426384db07da)) (q (w 0x2dc00188511836 0x4e42c80130952 0x2842154c3ed1685 0x20f2009c84b0026) (w 0x306c26c84c9164e 0x2d721ebc0b710a2 0x12a426587b90682 0x18e433c44a1835a))) (q (q (w 0x78c161820b04f2 0x17b411e84a109ca 0x26b42e285590be6 0xc4288c1b021a) (w 0x4361eb885b016e 0xf041f68bd31685 0xc009810d07af 0x16b40518c188027)) (q (w 0xfbc2f985630866 0x156c4bd85bb0b26 0xc0098553135a 0x20f448680b710a2) (w 0xf0454d82a88027 0x13bc41887f6821b 0x1bc0d6878d034a 0xfbc217843307ee)))))) (q (q (q (q (q (w 0x140c2ad884b12f6 0x4342a985370fb2 0x21440098749121a 0x4e41e8003016e) (w 0xc00985210e49 0x18cc32b4003816e 0x156426c89ac8027 0x3c456140b78ab6)) (q (w 0xaa632585ec821b 0x13b2250c42700d9 0xf6c25244e5828a 0x184e2e8886c8aef) (w 0x16ba36dc509183d 0x11cc179471f84aa 0x5ec116826b083a 0x55440d42f382fa))) (q (q (w 0x1cc61a088748e4b 0x301a399c1070f75 0x1cca3a4c509131e 0x150c43a89d3097a) (w 0x1d761bd86668e67 0x1c923c1c3db0865 0x2bcc603472582ae 0x1f660e387da8f1b)) (q (w 0x2f323fac40510c9 0x21b240ac4bd0682 0x175c43748318bb2 0x51c0a58688906b) (w 0xcf41be83ac907b 0xeb417a8664908b 0x290460342f586fa 0x534343484b86f2)))) (q (q (q (w 0x14c41e6484d8292 0x21462a985318a6a 0xeb2429c50b179d 0x29ba19dc3730676) (w 0xa940fe48578a72 0xff4490485d8546 0x21bc2ea886c91d3 0x3c006881a923f)) (q (w 0x143438849b790d6 0x272402780230a1e 0x17d2011c443133a 0xfb41f984330532) (w 0x176442185d110e2 0xa642f9404f90da 0x18642848bb48e23 0x26de00489b693e3))) (q (q (w 0x192c2b18b9d14a9 0x27f64bd85bb1536 0x17642d682951085 0x28462f9886d0ac6) (w 0x7343fc80870f31 0x2e4439d854b0376 0x1eec43185090866 0x2a345ff8bfd10ce)) (q (w 0x27f443b8a110b7a 0x21cc48f84a910d6 0x1dd45328022839b 0x73c3dd40238c32) (w 0xf9401188631262 0x15243c389270c86 0x14244f88b3b0cc2 0x21a440c886110d6))))) (q (q (q (q (w 0x1e02011c6190952 0x10ca2a4c6611722 0x7543fc8ac700de 0x6b42a485110fb6) (w 0x2a242ac87bb10c6 0x186401188671596 0x16ec1e688770902 0x12a443585b50b7a)) (q (w 0x21cc48f859b009e 0x21ac0e68875150e 0x108c2174023809e 0x8c5548864839b) (w 0x11e43064023923e 0x169c2f945498906 0x120c23c860d0532 0x10bc21983fd079a))) (q (q (w 0x247c011804f10d6 0x8e43685d91086 0x8c309c61310e1 0x1dd61d188428047) (w 0x27c62218ab11239 0x10c24fec08d0869 0x11e422e4a11811a 0x297617e86749483)) (q (w 0x53c31d8443167d 0x15243fc885f10e6 0xf3c25483a30736 0x2d2c3dd463b8046) (w 0xa542f94a6590ea 0x210c2de8a6f8b5e 0x21b42e885d910e2 0xfdc31d4a9d87fa)))) (q (q (q (w 0xf742ec8843161a 0x2194011886d0ac6 0x13c54e83cd0bb6 0x205231dc86310d6) (w 0x21dc42f850906f2 0x21c44218a9b0736 0x21d42e885d90376 0x2ff443688670f76)) (q (w 0x219431d8a891262 0x13c54e83cd0bb6 0x17643ba463b90d6 0x18ee31d87f910da) (w 0x2b2c4318bdd0f75 0xf3c254886b1512 0x14244a140238046 0x1bbc08a802310ce))) (q (q (w 0xb141bc814f06ba 0xe6c30887f910be 0x11e424184a90746 0x8e435804f079a) (w 0x1dd63338a8f075d 0x210c54d802310ed 0x21b42e885d910e2 0xf342ed88650c76)) (q (w 0x8e027886b153a 0x29fa027c5a10cc5 0x33427c463b8902 0xe4433a494389fe) (w 0x8e011891e94ff 0x17ca42ac37910a9 0x24c2194a8f8b7a 0x2abe23c8b52953b)))))))) (q (q (q (q (q (q (q (w 0x267e2a5899f09d5 0x124627889e50921 0x2b2a4dbc86b136d 0x9ec33b49e596b2) (w 0x8dc0f84ab184f2 0x21403f881a83e3 0x2be61f983cc958f 0x2bf640d8969184d)) (q (w 0x206a582c2790be5 0x672583c0c515be 0x2142194b118282 0x274427e4b2b87b6) (w 0x2ce6203842e966f 0x165e54985971531 0x13f2549c2b70be5 0xec254cc3cd0902))) (q (q (w 0x31c0fa49b99372 0x2cfe18082e09677 0x18525a0c6150c1a 0xc0430a4b4b88aa) (w 0x18525a6c4550c1a 0x2d3622a8b4d05c2 0x26e254ccab31531 0x71c1d749b98666)) (q (w 0x11e42524b5186ee 0x28ea5a9c3db1516 0x25141ae4a3b82ce 0x16cc38a85aa928b) (w 0x128c5568a988e2b 0x1f0408787b69533 0x2dae20285b296bf 0x19d433984290a79)))) (q (q (q (w 0x2dde16686008a7b 0x2e0e1fb85b50b5d 0x10ca5c7c2cd0639 0x15945174b918932) (w 0x17b446e45658772 0x2a642b78571173b 0xfcc1f784a49743 0x19b63368c10974b)) (q (w 0x4725d5c2a7180d 0x117a5dac0050016 0x8644634bc588f6 0xf342288b36979f) (w 0x289c1f7843297a7 0x2f765fa855897b7 0xf725f2c3ef07b9 0x34c0bd4be787da))) (q (q (w 0x163c2f640d38286 0x16b42e1877e8287 0x25bc17d856f06d6 0x2fae32b823f0ca6) (w 0x15c42798bfd16a9 0xd8c2d685b30cea 0x189c306860f06d6 0x83c57c865486c7)) (q (w 0x2fac1b182e112de 0x189c307860d019e 0x16c41b382e086c7 0x19c4339842305fa) (w 0xe3433943678b82 0xbec2b7877f0b86 0x195c11f865312de 0xdac2a4836286d7))))) (q (q (q (q (w 0x183c30680cf06ce 0x10942d943638c4e 0x2f3c43343678b5a 0x16c607d849286d7) (w 0x16b257cc5d111a9 0x3ec5614bcf8b7e 0x3400487129587 0x2440f4beb91c2)) (q (w 0x2fde0078883001a 0x201c004800d0de9 0x191a602c807001e 0x11ec22e4935926a) (w 0x18e65338638981b 0x2a4a01cc0390265 0x170c2d64a678b8e 0xb9a608c2510b87))) (q (q (w 0x142c3f842e78c72 0x142c3ee46398a12 0x16ec2f74c1b90fe 0x308629a8558983f) (w 0x2312611c44f0799 0x18e631c87e10a32 0xeea61ac6270ce5 0x185c5b049339266)) (q (w 0xf041e1853e96c3 0x18e631c8a169873 0x191c28184a90aad 0x128c3738118942f) (w 0xaec15b8c049877 0x20242ec87f6987b 0x31261288bce988f 0x1bd2625c16109fd)))) (q (q (q (w 0x3012626c07f010a 0x158a627c2bf0582 0xf40994c518c0e 0x18cc1c4867298a7) (w 0x202c2ea880898af 0x316e62b85bb18b3 0x1ed40e789230a95 0x19542548bff065a)) (q (w 0x140c31988070ca6 0x31762c88c0a9247 0x317432a86690bd9 0x17544054c5f8b22) (w 0x2c062c88b0098c3 0x318e4038a0f0799 0x318c61e85d70fed 0x17b42dd85c51016))) (q (q (w 0x1fde2c88b010c62 0x1fdc580cc0b0cb1 0x316c3fbcc050b22 0x305e60b8c589817) (w 0x19d262dc6330ca5 0x29546304c63935a 0xf8c258844898c3 0x152c166841d01aa)) (q (w 0x34c0be817b0a9a 0x1a9c4c5835d09ca 0x1be437e86e9133a 0xddc0a283ad0dee) (w 0x27445d188010faa 0x200c0e78c610a06 0xd0c3da87f918c6 0x201c19683030692)))))) (q (q (q (q (q (w 0x18cc40488050ffa 0x16ec33940d38b1e 0x316c069865681ab 0x1fec60b8c050c66) (w 0x26b463040d39816 0x192c6304c17900e 0x28dc4294c5b9012 0x20043ea83cd0b8a)) (q (w 0x316c4e88ba30902 0x192c4048c171006 0x302c3fd88070b1e 0x248a605c0d30952) (w 0x2a3440185f50542 0x248e2f688070b8a 0x34c4918c5f1809 0xc0c32a40d39816))) (q (q (w 0x34c3fb86330cea 0x275c39140d39816 0x248e28488008fef 0x10c2605c5030ced) (w 0xe4c33c4c17880a 0x110c3cb4c5b9746 0x12bc25987c48f2f 0x1f4425888ce98bf)) (q (w 0x12f43e04c5f98be 0x33c1724c619146 0x22c2304c3010c12 0x198a62fcc5f18c2) (w 0x10ac0364c619312 0x31c1948b3e8857 0x152422684a30c1a 0xf045ed432995ca)))) (q (q (q (w 0xf042068430967f 0x318e2c885f497b7 0x1c62614c1af1851 0x7444014c658d9e) (w 0x19da4b3c9670f26 0x148c2ac4c678b82 0x31ae544855a98d3 0x2ffc1a480e10275)) (q (w 0x18ee263863a98db 0x31be07e81031035 0x2aba638c1db0ab1 0x12143364aaf8936) (w 0x128602a84a08cdb 0x31325c2c0891709 0x4146374c4d810e 0x1dfe007877e98df))) (q (q (w 0x2d9a600c3c51801 0x7bc2b24b67835e 0x15965018b2e83df 0x95a224c3b70891) (w 0x15ac5f942578796 0x1c5e1da8716965f 0x31b25f9c20d18b5 0xf0441c4c5b841e)) (q (w 0x161e2b385869073 0x2052636c4cd17b1 0x1a6403d4815839e 0x220c5fb46818d02) (w 0x2b9431e860e8d33 0x2e6e0158b9a97ef 0x2482639c2bd0be9 0xe0c5114c75880a))))) (q (q (q (q (w 0x7c601981f098ef 0x31e62b785710bdd 0x10c41e783f70921 0x31ee04782da8923) (w 0x31f6048808d0de9 0x291a63fc0910cf9 0xd9c2e64c8186f6 0x3c3a145cd8b5a)) (q (w 0x1d0e4728009001a 0x239645786191165 0x4620b8c0c502e1 0xb9c6184c83818a) (w 0x14d454442e78b8e 0x3400781f69863 0x23f2642c56d0012 0x230a643c9010c32))) (q (q (w 0x1bca644c7ef0a22 0x186443a46bd8d7a 0x322e22a86e68de7 0x2a02292c40b0a49) (w 0x2a0625184a707da 0x291a646c4b30775 0x2d8433249899312 0xb3418f4b6189da)) (q (w 0x318663085fe991f 0x2d7e245811316bd 0x1d1a560cac10ce9 0x2364007800d0012) (w 0x3c00481f291b3 0x17642eb88ea9923 0x325609f87e09927 0x195264bc19d12c6)))) (q (q (q (w 0x53c64a4c998c4e 0x2a4654886e6992b 0x326e07d80f10f81 0x32760a2814f0fa9) (w 0x21ea64fc1410fb9 0x32863de87fb01e6 0x326c3dd80f310c5 0x86407887c89947)) (q (w 0x3c004870e8433 0x2faa652c8d5001a 0x115454c4beb801e 0xfbc1f98908994f) (w 0x32a607d83209213 0x170a655c13f1851 0x244457b45c384a6 0xccc0dc83ac995b))) (q (q (w 0x40408581f2995f 0xd241a181189963 0x2e62659c00b000a 0x17644634cb5956e) (w 0xa9c03a89fe996f 0x2dde2218b769973 0x194a5f8c61717e1 0x25b265dc5730ade)) (q (w 0x6e44044af395e6 0x31c2514cbd8f92 0x33060ec8982997f 0x2dea661c6a10e7d) (w 0x22b2662c8631946 0x171c663c8ab0b9e 0x6b46034cc99826 0xfb42fa855b0542))))))) (q (q (q (q (q (q (w 0x258a665c42f07de 0x228437b87ff121e 0x1bc2918ccb03aa 0xfb42ad81ad0862) (w 0xdec3c64ccb885e 0x2ef42da8ccb0fbe 0x6b42a985030542 0xfbc2fa83ed0ab6)) (q (w 0x332e453842f079a 0x2d1a666c7570b71 0x24a41d54b4786fa 0x144c38643ab8c92) (w 0xfdc5964ccf8a2a 0x334e033818e99a3 0x87266ac0eb0335 0x8466bc6830d8a))) (q (q (w 0x228435687de99b3 0x336e28185090a32 0x261a66ec4051285 0x17644544cdf961a) (w 0x338e2ea88a899c3 0x17544554ce59156 0x33a62028b0c99cf 0x1fc675c4070861)) (q (w 0x33be0a5867a99db 0x24dc2f48a8f1159 0xa8432b84a917fe 0x7044bc83af139e) (w 0x1f04377898b114e 0xd6c37486f7195e 0x291a547c86306f2 0x22c44e788e5142e)))) (q (q (q (w 0x195a472c8af0cba 0x77c4728a1789ba 0x1bb44938a8f1146 0x1bdc65787c10f02) (w 0x22bc166835b0dd2 0x2396455886306f2 0x1d52678c29d182d 0x16a421847558d76)) (q (w 0xa5414e88ad0be6 0x33ce45588a90ba2 0x156c28181ad0ee9 0xde42e888ad0aa6) (w 0x338c67947759152 0x22840a78ada99e7 0x337a67ac3f7080a 0x140c66d84ff02c2))) (q (q (w 0x10ca66dc5091142 0x1c463888a87177a 0x199c28c8cdb0fbd 0x275c67a85af0b6a) (w 0xeb437b86f9133a 0x332a66dc3790382 0x198a665cb090786 0x10fc0a784f1134e)) (q (w 0x183c30a88a10c2e 0x332c1fb85a7080a 0x228c59287110b6a 0x1ffc1bc88a719b6) (w 0x269e4a488ac8e23 0x2cb2388c9cf0e22 0x6b445083ad091a 0x156c1fb84050a06))))) (q (q (q (q (w 0x2c945468ccb0aa6 0xde44538cdb1146 0x123645485d1115a 0x16f4665c3fd0b5d) (w 0x19643148bfa99b7 0x1f0466d8bff0cae 0x22b4246832d0666 0x1ffc45488a70ba2)) (q (w 0x22ac43187111156 0x1dd456587c0891b 0x229c37b8781195e 0x1b7c67a88a306f2) (w 0x53c1ae86ef0dd2 0xd9c2d984051142 0x22bc16683790ac6 0x1ffc388c8631156))) (q (q (w 0x27942ad448d891a 0x337e3cf87df13cb 0x154a246cce30919 0x33d651184a90a06) (w 0x123643d8cf30919 0x6f40d98cdf1145 0x1f0445381ad0382 0x7642ad4cdf8372)) (q (w 0x1854572845c99e7 0x199c2d184ee99ef 0x12361d1848c8b47 0x2d8212ac2550b65) (w 0x2cba5b0c9d713c6 0x199420d83e308ee 0x152c333854d02f6 0x167c5354b2f8a32)))) (q (q (q (w 0x3dc07c804b0822 0x258c56d854d0cce 0x1b7c4c58781123a 0xd7437786e90d22) (w 0x16ba67cc509029e 0x15042da88ab080a 0x12822a0c3790cce 0xbfc0c98197014a)) (q (w 0x13fc170820b05fa 0xa542a085030d5a 0x228409e86f913ae 0xd7409f87df029e) (w 0x337c1d786f70dd2 0x123416283790542 0x338c38840a590f6 0x1ba41ad80a50486))) (q (q (w 0xa8466f83af0dee 0x21ec1bc848d058a 0x2a3c67240a58ffe 0x29b40bf894a8943) (w 0x339420285b30c16 0xc0417d84a10486 0xb141bc8cf91142 0x33920bfc82110c6)) (q (w 0xb84067815d14da 0xde467c88a102fe 0x208443d8863058a 0x1dd20bfc1df1146) (w 0xcbc59788a309ba 0x1e041d689cf066a 0x1ba4354898b0dee 0x1f7c09f835d0dde)))))) (q (q (q (q (w 0xb14431889102fe 0x5fe2fb887b06f2 0x328c1998a5b195d 0x4d2250c8630f82) (w 0x584507898718fe 0x182c4a58a6d17da 0xbec54782430b66 0x229c16c82ff0602)) (q (w 0x101416283790942 0xbfe0ae8a6c85b3 0x21ec16c82e1019e 0x12840bf8ce5091a) (w 0x337c1bc8cf91142 0x21ec431848d058a 0x33c42d942d99042 0x29416c89a68a83))) (q (q (w 0xcd459740a58ffe 0x1bdc3c083ad05ea 0x1bbc37486a91316 0x1f7c09f851906ba) (w 0xde44318891014a 0xb143ff8cdf0bee 0x28ba052c87b091a 0x3dc198832f0556)) (q (w 0x1bdc0cd83ad075e 0x1ba403980710d22 0xde41ae8abb0dde 0x53c63488a085b3) (w 0x22444f2879f05b2 0x1dd641088a7114a 0xeb44e784dd0ab5 0x4fc1ae86e90dee)))) (q (q (q (w 0x29445187750fbe 0x12844318cdf02fe 0x123416283790ffe 0x2a3c45540a590f6) (w 0x78c26e813482ff 0x273c3cf817f1146 0x4fc0d983ad05b2 0x239437487df0dee)) (q (w 0xbec388824306b6 0x338c06380c30602 0x1284052822305c6 0x218c41088a51122) (w 0x21ec1bc848d058a 0x3e433d40a58ffe 0xb66121829e82ff 0x1c0a052c3a30149))) (q (q (w 0x11dc058801b07c6 0x1534332841d0086 0x5ec0ce819b0a96 0x1a444c5878102fa) (w 0xd7437786e90d52 0x10761bd813f0a32 0x208a246c2bb134d 0x22b2388c3910726)) (q (w 0x263c1d847758b22 0x171c2f9443b8876 0x28c252dc9a711cb 0x17bc45889cf0c2e) (w 0x518cb230ce2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1139547609419415733),(17,14564114486),(20,65289890366482862352572564),(28,65289410570967669760229511),(39,14020088509751536091179),(46,129207784136843),(82,7896044233145682206806),(91,1139547610225057952),(105,9335174030106943537182),(106,1139544862318485692),(110,1026942225236975816),(111,64383048328715367900954771),(116,121508719665298),(119,27808651527870649867649038),(134,16926990841650492131713038),(138,3514711),(145,1589839395187032124),(161,136905372827849),(184,8043492070650799120522),(191,963137299869344482792256454666),(196,1094495120471548105),(198,891808394335355014),(230,14832738502),(247,29922832695026112912244742),(248,128106460790951),(249,94018043199622),(250,98416089710726),(251,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(264,194620672491619),(268,5608057922228349820951),(270,10847144907794660253702),(272,95668787273862),(273,1089973376620322962),(281,127243279689435022388150280),(282,97318457368710),(287,136905573990569),(294,10994736874783114616842),(295,10994736881380184383498),(298,1058470170803429515),(299,1139547611030290645),(300,837765199746654346),(301,1053937981860438154),(302,1053944578930204810),(340,1121531013564825817),(342,15089945614031377539106),(344,93696068076206599713513494),(357,16616688732438838669006218255830958086),(360,282280554095039643588122443794),(361,11289920815357093109778),(362,1121529913046130869),(363,12987052816778589241376),(364,792729752825872427),(365,13490045063),(368,837769598330101906),(369,1089973376620331187),(370,1089973376486105234),(371,76473708765689468830515373),(377,212523165492200682788326650029407069528578917757329434),(378,14020966716625668972576),(383,1058466323049455763),(388,626472622208501129055070486728),(403,837771247530205330),(404,1094498968695120058),(413,1441184319908610073),(424,136351858475160),(425,1441182670238515217),(433,9335174031210683580598),(435,129207784546474),(437,1008906378531954727),(469,4464580488581496635440),(477,12618090910408166268950),(479,14794739153262386675778),(489,1468229558448218118),(491,1139543211507392713),(508,1486246156249423882),(511,1026937276897755275),(512,1139539913509396685),(526,20771215915279992755492794126762762269),(533,1067447679351627914),(541,34155733486825529103613969),(547,12470404365078758055954),(548,282280555275775397087943393298),(553,5903674262249538740366),(580,972895731106373811),(582,963867638781780054),(583,3547447),(584,60149298811020685395771418),(592,64684246648819917510819871),(624,9335169526511544598728),(626,12765561280206010277917),(658,1058466323049701515),(664,1026944424931295389),(670,76473561110659443088392348),(672,1058470171944501423),(675,134705946779861),(676,133605831155925),(687,136355885326525),(688,1917155),(689,1982691),(690,9298276039463033012434),(699,118761685434503),(707,2454431560583041301546289728946210),(709,13282196226605860044872),(710,13282160193960348811304),(715,623997044361407790160098787528),(716,136355079848104),(721,7708172341677700124820318760296474),(728,12617969311018801094687),(732,13429734148749316948012),(737,1139539913509134509),(741,9298244509318241878237),(742,9298240006267967209642),(749,129207314882773),(764,1089992070801309901),(766,113650833504979999760252960),(772,134704335896755),(777,16107618358),(781,13872496542212319518776),(783,37783174879837282938126358),(785,13724918087124272185396),(786,13724936101522781667380),(795,1135043461982617785),(796,1135030266030686301),(797,8412728729038447386839),(798,1135043461982617780),(822,134706416558269),(829,14351864145614343323654),(830,10134601863),(831,14499438098204019736582),(832,163421989087055435124835434502),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,37783396492986990253768733),(839,3481903),(840,3514655),(841,3547451),(842,37782916774058281973399612),(844,837768498281513018),(848,3449113),(849,3514649),(850,3547417),(851,3416349),(852,3514653),(853,3547421),(854,1094495670428213395),(858,1121530462063755417),(859,3547423),(860,2271877479334687806636249575604240),(861,14647165183078376472610),(862,11695686131284848214050),(863,14499591248083033849922),(864,3187043),(865,1121530461929537689),(866,3186983),(868,3187015),(869,2150183021712667094620374800023562),(871,3350827),(872,3383599),(873,3383607),(874,14497276039),(876,3186995),(877,37782510941183409924735008),(878,11326598117525976858630),(879,3514715),(881,3449143),(883,118761685926023),(884,3383611),(885,3416379),(888,1711498158918041660),(889,9150404784419448447030),(890,711649014735487006),(895,3547457),(896,132506923581645),(897,2028448957264014187361744988487686),(898,14647165200672710262850),(899,3318087),(900,3318105),(901,14942313105852063088706),(902,15052993570294320398402),(903,80273610948710),(904,9335016375532414804054),(905,1089951383434608754),(906,8670987639222433071242),(907,32040223946946570214768650),(910,3187027),(911,1062978718233125003),(912,1139547611231617208),(914,6715331001493094449206),(915,11585118278274758623261),(917,1080944184179867760),(918,11437373169657520209951),(919,2515308503280075497729613917339700),(920,1116992766971658265),(921,74960116147105199498666038),(924,702641815480746012),(928,1089990971155439762),(929,1116991675178483832),(931,1053922586415644778),(932,37782510941179011878223904),(936,2271889873848535090615370251567138),(938,2271899778577775211286597128749090),(941,76171477306278366303314120),(942,14020088505352482938909),(943,2482463),(944,1860050425496748082),(945,3416435),(946,3449203),(951,1292566082363998234),(954,9187528005079620517974),(955,851282596369686674),(958,1418702609883955260),(959,1026919683100868776),(961,14429569159),(962,1441184320109936669),(966,37782916774041237999452192),(970,32947139632030936394186758),(971,34760011924705551143452694),(987,684627416971264024),(1003,132505983885488),(1004,819740897712545809),(1018,1058457525076836406),(1019,3121495),(1034,544988887400284185),(1035,13557391499),(1037,819735405792378934),(1039,837749804301860922),(1041,963869287847886934),(1043,981864992377716826),(1044,1008886590141939808),(1046,8707921672960638042284),(1048,12214255663),(1050,128655074705455),(1052,14698594509),(1054,123615100291544634567647238),(1056,1135006073687965820),(1058,1441220608355901472),(1061,4611951757196500664346),(1062,122407096840658888262115334),(1063,132506990256273),(1064,1026944424595751069),(1065,3579078226248215167005),(1066,37783396492985339040170016),(1067,1139547609218121885),(1070,14905419600110645796898),(1132,1053941280395296874),(1138,139104395591853),(1140,129206375014545),(1156,1094502817254269129),(1157,9597493264),(1158,1966254),(1159,3383583),(1160,2629919),(1161,1445673074652561430),(1162,1117015863091576921),(1163,129758144315531),(1164,157783945510944),(1165,9150666047626010296409),(1166,10551947470165694996502),(1167,15704965174),(1168,13557424273),(1169,8043492053604476100638),(1170,157783677075488),(1171,3449209),(1172,3088705),(1173,4464634540572849602592),(1174,8264979067335235330075),(1175,16107962464),(1176,1026940026482163865),(1177,284755528881373903497283764246),(1178,36574286124867380446691360),(1179,1585320401054597151),(1180,10604126238),(1181,981886980193509403),(1182,2892063),(1183,131951999377438),(1184,111063963148427),(1185,120960977551507),(1186,18136064262251954405949466),(1187,16617053857906804222948496783695994914),(1188,14362222678),(1189,129207382008018),(1190,13288792199),(1191,16643981425),(1192,16644964472),(1193,8855419025868775497821),(1194,86441553801713007995387935),(1195,86441775180671684450902047),(1196,1080949679992578107),(1197,581647),(1198,16107651130),(1199,8412683683694915035271),(1200,1966187),(1201,10551947470165694996494),(1202,10551974509357457203214),(1203,123155906691105),(1204,1094477525801844870),(1205,1396182408629731366),(1206,1441220604195176496),(1207,837771247731761298),(1208,10551974489564368805902),(1209,1121515068766748853),(1210,2629947),(1211,1445688469694595114),(1212,37782510797050629058805791),(1213,139104396075240),(1214,1121523864993988761),(1215,1139547611231568050),(1216,2213825479221526577166),(1217,123708548317337),(1218,1715924790516842528),(1219,963850593868234838),(1220,13688047119174080364604),(1221,3514721),(1222,2892097),(1223,1445708812874547232),(1224,1896046233139855382),(1225,309517654212945806846964482062),(1226,29319845686869884500394006),(1227,3121473),(1228,37783396492986987569217565),(1229,1135039612953886923),(1230,3383643),(1231,29319845736440270149992480),(1232,2842939),(1233,2580767),(1234,707150362641645626),(1235,16107880534),(1236,1134987379708313724),(1237,1139536065151107225),(1238,1139536065151606984),(1239,139102919434394),(1240,3579082729847909646368),(1241,4464634531777025081376),(1242,596720045558748568960993853466),(1243,819754099772031030),(1244,2029358041783033077782),(1245,1414228693312036890),(1246,2810167),(1247,1292563883072208918),(1248,16980418780),(1249,3449175),(1250,2810143),(1251,26599578080260235488083990),(1252,3383639),(1253,3088727),(1254,2547999),(1255,1117010367546572857),(1256,1139536064883155144),(1257,9150593984536427307062),(1258,1589819052812550214),(1259,3416445),(1260,36573216146123571549315086),(1261,1117015865104793657),(1262,14315123807345938333762),(1263,16980418748),(1264,1139547611231699122),(1265,3416411),(1266,8412728695499181465745),(1267,14430052494),(1268,12765664863547799822362),(1269,1139547611231748312),(1270,139104395829424),(1271,136905573990457),(1272,284753715345052498618726211606),(1273,981847947531182163),(1274,1089990963436904531),(1275,138548934582331),(1276,102265051201597),(1277,1089973374874959933),(1278,111063963394187),(1279,2066251526631850164238),(1280,12618482736770088370263),(1281,16309330130),(1282,9335169527061703000269),(1283,118211795427475),(1284,16108044391),(1285,837756402579324955),(1286,16711983288),(1287,132505715417264),(1288,13557424267),(1289,1121523865060974745),(1290,128657894260832),(1291,1121530462734844057),(1292,207261968826400),(1293,3383667),(1294,136351858475181),(1295,833263249520951440),(1296,209460992081952),(1297,4612208486565724749856),(1298,7969898772231695442056),(1299,1135039612953886924),(1300,226503422312480),(1301,1445688469694595098),(1302,86441553801710807428620317),(1303,2028404384168011861222355525255174),(1304,62478847853232475480276897865391276118),(1305,13872496542762679066649),(1306,9298275992726473170974),(1307,16175169585),(1308,13651153631026661179442),(1309,8265127720761850642528),(1310,9298167940976341516444),(1311,136349642858551),(1312,981904030141407378),(1313,1094493471136882835),(1314,837769590141820953),(1315,14020088512500852293692),(1316,3121467),(1317,129207314727054),(1318,1441218404903419936),(1319,1139543212648317098),(1320,1666466560019808306),(1321,139102985822269),(1322,1139544862318485724),(1323,13651108582383788974135),(1324,9335079442422691348680),(1325,1139528365281484886),(1326,1139544860908757171),(1327,68916704763853643288092819),(1328,11585073225236054728730),(1329,4464580488581496635424),(1330,792356585258758941641344991264),(1331,139104395583661),(1332,134156727959762),(1333,32039338462675541940060166),(1334,129207314825370),(1335,1085497268340605103),(1336,131953073455153),(1337,8412728725739308417174),(1338,118761685852310),(1339,123709488177302),(1340,9335169526511074648264),(1341,1026944424528674966),(1342,1094495120404332698),(1343,1139544860908757149),(1344,8412710711340798935190),(1345,13557424287),(1346,14430060745),(1347,1117025214578589896),(1348,1026944424662982860),(1349,118211594076295),(1350,1121521666642092236),(1352,68916926151810173283926151),(1353,132506990272685),(1354,1026944424931451080),(1355,13872496542762007986201),(1356,8412701704141543784598),(1357,9335137998015148269772),(1358,13288988831),(1359,12987016787981636993041),(1360,108862054187147),(1361,1094495120471548054),(1362,1139539913039519898),(1363,133605831188693),(1364,15772377286),(1365,1139544861244612796),(1366,118211594494102),(1367,119861331779735),(1368,139102986313901),(1369,120410617782426),(1370,10551929440923711389721),(1371,2842911),(1372,1418651476888338446),(1373,37781108803954884980383758),(1374,1292566082363932698),(1375,1121520016703504534),(1376,139104597278893),(1377,26296202859679909463449614),(1378,1441220603993653277),(1379,819735406262214710),(1380,27808651491856696322809878),(1381,1026944424662892697),(1382,16174678121),(1383,16174096433),(1384,13873036977466138624049),(1385,113650834045416353091026969),(1386,29319698112917294823981078),(1387,10551803340134145040406),(1388,5756068777307792465944),(1389,12765709902292852490266),(1390,13557260427),(1391,1269899),(1392,1562802403186245664),(1393,29319845736440270149648410),(1394,133605831123122),(1395,1139547609687875765),(1396,139103993348301),(1397,13288857745),(1398,1396214294534086678),(1399,1292563883072307222),(1400,16926990841650492131721238),(1401,37782916774041237999517744),(1402,37782916796576828322414617),(1403,10551929453568162258970),(1404,1876081),(1405,1544752266454679566),(1406,601707171482019217629267410998),(1407,26599578080272879938953242),(1408,1121528813937426601),(1409,1654799),(1410,132506990387373),(1411,819740354467119158),(1412,14362951880),(1413,1139544312227045589),(1414,1654919),(1415,517249969341432039186687935647780430217282),(1416,10551947455322220896270),(1417,1585386372356341792),(1418,75264635363107906382389448),(1419,136904298954967),(1420,15101239456),(1421,1562802403186180128),(1422,15101296729),(1423,13288923271),(1424,14362935371),(1425,1139547611231781084),(1426,15772336333),(1427,1058471271120666824),(1428,1058469622188753101),(1429,14429593735),(1430,12765561280205473407007),(1432,132506990280809),(1433,8265136760399987286172),(1434,9335151509363786260680),(1435,9335079442422691332250),(1436,14698463371),(1437,98416425255046),(1438,1418702609883824188),(1439,1135039612953632910),(1440,8966135548799832473746),(1441,128657491853510),(1442,1292583126337929242),(1443,15089999657227509891106),(1444,4612172457219889520669),(1445,1094498968963571890),(1446,73450582456316567458594962),(1447,1711436585126035485),(1448,1441184319573041169),(1449,118211795402887),(1450,9003105606939157643476),(1451,123709823361169),(1452,123708816728209),(1453,4464580488581228134432),(1454,8892393559566422835232),(1455,7932816107608877383704),(1456,1032515441575152628765896966170),(1457,134156726722611),(1458,1288108110657085466),(1459,10551947485558790660121),(1460,4612208486017445355549),(1461,129207784661162),(1462,1292583676697788442),(1463,117661368909963),(1464,1053962173935091912),(1465,940939013525403965817992208413),(1466,157783945576480),(1467,111829918476942290041921591),(1468,120960977551387),(1469,284744042757759830836367278102),(1470,1139544860908806301),(1471,9298240006267967611082),(1472,12765561280206010458189),(1473,129204025663563),(1474,80274080784430),(1475,103674724075314193145200672),(1476,2271899778577775247328590166507564),(1477,2271899778577775247328590166507581),(1478,10551929453568162258958),(1479,11437499272096421175334),(1480,119311441748110),(1481,10589516532345838239769),(1482,118761685434451),(1483,940931153109909574209830871072),(1484,12765709898993713274909),(1485,118211594018951),(1486,129757943210096),(1487,3579082729847909646365),(1488,8080642293663725174896),(1489,1139536064882999453),(1490,128107534688406),(1491,1139540462862213293),(1492,1139543212715376813),(1493,11806479189566281744401),(1494,9335169527061367455961),(1495,1441205211099496473),(1496,8929206035155875692742),(1497,8412701696994047139994),(1498,963870386017198219),(1499,13651540937295543025707),(1500,27808651491841852848709646),(1501,1558361475721682970),(1502,132506990485703),(1503,282280554205729115229634494482),(1504,1139544311555875029),(1505,1139544311555596466),(1506,1089992620221554834),(1507,15771746443),(1508,1085496717980950733),(1509,1139543212648112327),(1510,3579082729847909711904),(1511,1085496717980573866),(1512,9335137998014275797193),(1513,76473524235186243397812378),(1514,1163339),(1515,63475173277808086433841299),(1516,1089990971088363721),(1517,1053962173062168714),(1518,8412728726838350250144),(1519,1026944424864309452),(1520,118761684885527),(1521,1666447868389384242),(1522,128107467563142),(1523,119311374540934),(1524,129207784521867),(1525,8929251051358054056050),(1526,1026942225773822109),(1527,37782916796576829731733536),(1528,136901546647641),(1529,9335151509361906786461),(1530,1026942225639629000),(1531,9298276039463032750258),(1532,76171514199766513722491084),(1533,9187564044325960188108),(1534,1121521666105204940),(1535,1121521666105114777),(1536,9298280542513911234761),(1537,1441220604195176480),(1538,810742502202261534),(1539,1441220604195110944),(1540,139103322202328),(1541,139104060145757),(1542,995415378779332754),(1543,1121529912375042229),(1544,1139539913509036205),(1545,1139539913106366621),(1546,1121523865061089449),(1547,15772377230),(1548,797232803033186448),(1549,8264979100320718872634),(1550,1121520016703463627),(1551,1139543212648366256),(1552,123708816752797),(1553,8412683687543608770707),(1554,117269494126185788209430562),(1555,1094498968963268755),(1556,10551785325185745502233),(1557,130306826453197),(1558,1094493471136735379),(1559,120410079993883),(1560,8412728729038313152669),(1561,626472924476876542457211945160),(1562,1139547611231781052),(1563,1121529913046376658),(1564,1135028616763613340),(1565,65289927304997658451706002),(1566,8892141388779454971934),(1567,1094495119531794579),(1568,14564376778),(1569,129207314858184),(1570,15772262542),(1571,11678236702),(1572,1085496717980590253),(1573,990912328102027403),(1574,80274080784414),(1575,8892141388778314014750),(1576,16443531443),(1577,65289410570967669760229521),(1578,15772262598),(1579,1139547610761617589),(1580,15704768542),(1581,75263159357832243644145800),(1582,136905372410025),(1583,1117015867252736089),(1584,37783212025555599678210098),(1585,136905372336297),(1586,2711851),(1587,1139539913106628796),(1588,123709756276893),(1589,1026944424528674976),(1590,1121529362753708233),(1591,716156463526002742),(1592,123709823377553),(1593,132506721837201),(1594,129207314538641),(1595,4612208486565456117789),(1596,16175112368),(1597,13490184327),(1598,788216806007496734),(1600,114852565094406981989916701),(1601,6715326496793754263686),(1602,124806650757288),(1603,9298249016208954138736),(1604,9150566931049000927325),(1605,1094495120471548039),(1606,103367622207080622914215958),(1607,11437499272096421175318),(1608,8412526040113959207050),(1609,1916975),(1610,981870484633411611),(1611,86446239585456102966550542),(1612,1139547611231748280),(1613,963853886832238615),(1614,711654509138894875),(1615,6862891406993494630427),(1616,7896044219949998620695),(1617,963870386016215063),(1618,98967590600806),(1619,8966144560948835467414),(1620,11437373169657520111647),(1621,10551803352778528759833),(1622,11843201538727830872090),(1623,1441184869798633497),(1624,968367938397724810),(1625,9187311814154826997899),(1626,10588994098295986184221),(1627,15033172015),(1628,2066247023032222793745),(1629,16711983320),(1630,86871619977249),(1631,972895731106341011),(1632,123708548309145),(1633,2892057),(1634,35560540662162895937369245264870891546),(1635,131957100560470),(1636,76473302838225811004432470),(1637,129758144340138),(1638,14905473674646081077292),(1639,123315045737123898500644930),(1640,12766061180315008196639),(1641,56825417187140972093513867),(1642,1288112508703596570),(1643,2069053383298060412922936460328966),(1644,2069053383298060412922936460328983),(1645,132506923409578),(1646,129207382007955),(1647,117653515804703),(1648,14362001455),(1650,15705227350),(1651,128657222590550),(1652,15772377223),(1653,14698004619),(1654,14698029195),(1655,963137300016918435382201303046),(1657,123709554942105),(1658,68006689561807807534530592),(1659,8966135553199758000274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc4ce8bbb0c21 0xcb445083b1029e 0x19d418785030a5a 0xadc411862f01c2) (w 0xc3e24687110542 0x2a3e23384110891 0x1ee142809700f5 0x1584597c5bb0be5)) (q (w 0x1c425ddc9cf13c2 0x338e4598c7f891a 0x185c3138a331161 0x22842968ce30cea) (w 0x1bec4878927123a 0x22cc45183b10dee 0x208a671c2a10666 0x19d413d862f091a))) (q (q (w 0x14dc246cc7f0cee 0x218c63fc8b319c6 0x1bdc4878c2899c7 0x1f7c1bb813f0752) (w 0xccc3ff82a119c6 0x1bdc65743a990c6 0xddc09f8c29121e 0x21ec18789a699c7)) (q (w 0xc3e3ff80a51166 0x19c430785a70ac1 0x22b42c288a899e3 0x19ac4588a310c8a) (w 0x13fc67886170c4e 0x161609e814f1142 0x17444568c1f19cd 0xb6211bc2371152)))) (q (q (q (w 0x243c0ce835f00de 0x14b445042d98dd2 0x249c16c814f0b0a 0x8dc1d686f70df6) (w 0x2eec4d345858e22 0x101445545858b0a 0x228427f88a90baa 0x8dc16c813d029e)) (q (w 0x28c633a862f1046 0x13b459680f7151d 0x22841ef814f123a 0x14b45d1854b0a9a) (w 0x26744c58a310a06 0xeb437b86fd121e 0x296c2fb88a7114a 0x19d426f8ba29463))) (q (q (w 0xcb44e786270cae 0x218c45385851462 0xf342c985f48b0b 0x269c2c9c8a70b8a) (w 0x18b43178a319046 0x2aa547c6750cee 0x307e3cf81dd007a 0x6742a6809f00de)) (q (w 0x1bfc35b873b0762 0x269a673c735133a 0x273a678c6690be6 0x12a4673832d0cae) (w 0x184421f8ae309da 0x2e8c450814f19e2 0x296c54785030a5a 0x1616453858506e2))))) (q (q (q (q (w 0x228c29b81df0ab1 0x13fc45045858b0a 0x1612673c13d029e 0x22cc3ff887b061e) (w 0xb6c4c3430f814a 0x26bc2038451079a 0x161645384ff09fa 0x261e4318c7f0ffd)) (q (w 0x161252dca5b151d 0x4f4450806f0d5a 0x243c16c891d033e 0x1c4465782370dee) (w 0x218c43d8a5b06e2 0x328c3e080a51166 0x1f043ff8ca3130e 0x317a2c2c87b014a))) (q (q (w 0x13b42a5843f12fe 0x1abc48789e30e76 0x2284451814f123a 0x1614281852d0a6e) (w 0x1ffc43d830f1946 0x1582187c0a51166 0x142c272458594aa 0x25242c288ac930f)) (q (w 0x145c0bd45858c1e 0x19ec34d89dd01ae 0x3dc07c82c70092 0x2b5c0ce835d06be) (w 0x1be448786e90d4e 0xeb425c84b50dee 0x189c45889cf1366 0x229444885850c2e)))) (q (q (q (w 0x4fc1bb88631042 0x2b2c2a945178242 0x19c44a488ad0b8a 0x2c744d94585914e) (w 0x185c31388b1139e 0xddc28b88a30b0a 0x21ec05288b30fbe 0x8ca28bc7ff061e)) (q (w 0x1e7c4d980990b16 0x11cc23b85cf0baa 0x35c126807b077a 0x1d3c34186cd0d2e) (w 0x19ec343867f0d36 0x124163831504ca 0x5ec07b80f90632 0x6741ae835f02fa))) (q (q (w 0x243c37486a715ae 0xebc37b86f90df6 0xa1441088a51122 0x218c150813f06ee) (w 0x152a03dc5030ffe 0x1a6c45180d708e6 0xb1c450867b0a42 0x5ec07b80f90086)) (q (w 0x6741ae84e502fa 0x2674353898b15ae 0x1be437e890f0dd2 0x22b45dd83ad0dee) (w 0x2244308843f1292 0x4fc1bb88631042 0xa0a04cc5030242 0x8dc0be882300c6)))))) (q (q (q (q (q (w 0x1be416c86a70536 0x19a44e783ad0dee 0x264313862f0abe 0x1ec281813f06ee) (w 0x29445981210a2e 0x21ec18787df0ffe 0x1f7c67187c080c7 0x21ec18780630ffe)) (q (w 0x16942ff406390c6 0xdc433a88b280f7 0x15e41158cd88133 0x273c322896b191e) (w 0xb3441088a51162 0xdcc1ba8863115e 0x8ae2bf88a881af 0x52c1b080490339))) (q (q (w 0x8ce07b80f903de 0x8ac5c783230662 0x286c04c86170bfe 0x1bdc48786d30dd2) (w 0xdd443188af059a 0x8cc191409986e6 0x1ba450d85ff0456 0x22bc166890f0da6)) (q (w 0x1e7c2548a9e8457 0x8f415c88ad0cb2 0x331a119c8a30576 0x208a141c2b71826) (w 0x8ac39d82830466 0xcc433a86170c66 0x2641d8832d139e 0xdc415088b310c6)))) (q (q (q (w 0x26aa04cc37306ea 0x22cc453809903be 0x2edc455422b8ffe 0x339c450840509fa) (w 0x8ce1ad813d029e 0x1bdc3748a1b06ba 0x1ffc11582a1075e 0x8ae43188af059a)) (q (w 0x1c4433585910bdd 0x286c11982d88507 0x8ce45782cd0dd2 0x273c32a89490ee9) (w 0x8cc37b83ad065a 0x218c33a8711046e 0x10fc27e88a08467 0xd74300813d029e))) (q (q (w 0x208a11bc6e91436 0xa0c33b88e50b26 0x18cc3188949115a 0x8dc37b83ad139e) (w 0x29445982330c2e 0x21ec43188af059a 0x1dc410887608467 0x179c15686450e9a)) (q (w 0x229445889cf0762 0x8de2e885cf1042 0x22b42e785d10421 0x89434185930d82) (w 0x35c31986311046 0x1b4c50d89270bfe 0x208445286f70df6 0x218c45782cd050a))))) (q (q (q (q (w 0x35e30b837306ea 0x323c010822719ad 0xdcc1ba82cd12d6 0x1dc456686448043) (w 0x22ac2ea80210da6 0x8dc1d888ad0b76 0x208445288b1139e 0xdcc43188af059a)) (q (w 0xdc433a86170cee 0x18cc3188a308043 0x19dc66480d70042 0x21ec11983710cea) (w 0x8605288b3050a 0x17142c88bff0cb1 0x8ac01040d78696 0x18c3ff80a510f6))) (q (q (w 0x17142f488ac8043 0x228c2548bff126e 0x229c3388a170cae 0x22ac2e782b4846f) (w 0x7bc2d686d700e2 0xe5412f82750d76 0x157441088a50cee 0x35c2e3882283df)) (q (w 0x1d3410840d7914e 0x22b42e785d1055a 0x18cc2ff81ef01ae 0x3dc07c82370c2e) (w 0xcb44e78331065e 0xeb41d78ad7033a 0x22cc1428821114a 0x1bb43b2898b014a)))) (q (q (q (w 0x1bbc34886e90dee 0x218c45782cd06ba 0x21ec3ef8377027e 0x18c3ff802103df) (w 0x1f7c246822a8043 0x1bdc374835d027e 0x1ffc45982a1075e 0x1ab41c882e08457)) (q (w 0xd740a788a114b6 0x273c1d686f70dd2 0xb1405288b310f6 0xe4406b89a68507) (w 0xa0c3138b230cea 0x35e05288b30466 0xcb44e78627046d 0x262c37b83ad075e))) (q (q (w 0x4fc1ae86ef0dd2 0x8ac06b87df03de 0x1ffc05288b310f6 0x10aa06bc021058a) (w 0x64c0cb867903ba 0x32c061820b0602 0x7be11182e30016 0x65c0ee82810855)) (q (w 0x2c06580c30326 0x19dc30386091682 0xddc3ef81ef0cea 0x21ec01080d706e2) (w 0x22ba010c0a51166 0x21ec16282cd00c6 0x12843ff406390c6 0x4fc3b78caa8187))))))) (q (q (q (q (q (q (w 0x13f430b8be281af 0x53c3b188a11556 0x323c66286e1027a 0x22cc1d488af0132) (w 0x1f0419987ff1946 0xddc3ef837110c6 0x296c45940998186 0x8404c80c306e2)) (q (w 0x26643d80a500c6 0x2284662813d09f9 0x10fc3728691123a 0x1b843b186170c02) (w 0x21ec4318ca3191e 0xdc404c88af0cea 0x843e083330186 0x1ffc05288b310c6))) (q (q (w 0x1044381402180c6 0x3e4025809988ce 0x13b42a5854d01ee 0x262c48e8963165a) (w 0xd7437786910dbe 0x22841ef88a3029e 0x22442968ba30a6e 0x1ffc41088a7114a)) (q (w 0x4fc51540c38a06 0x3e4021867a83df 0x4fc56b819d01ee 0x1a440be826b0d06) (w 0xcbc1ae86ef0d52 0x22441d783ad0662 0x140c4318821114a 0x163c2fa4043827e)))) (q (q (q (w 0x1f7c0f780428447 0x10e3ff88630186 0x3dc07c80490131 0x2cb4276854b0a9a) (w 0x262c0cd819d06c2 0x1bf448786e9133a 0x2cb204cc14f0dee 0x12402583611342)) (q (w 0x67407b80f90cf6 0x12fa061c14f0336 0x1cec276854b0882 0x30c357890f13c6) (w 0x7f43848721115e 0xcd419884df0d06 0x2294448832d139e 0xf7c09088631042))) (q (q (w 0xabc60f41ef829e 0x674061806f0d06 0x53c41088a51122 0xabc21e40c38542) (w 0x1afc0fe82ad0e36 0x119c208870b0e1a 0x2cb4276854b0a9a 0x1abc48789e30e76)) (q (w 0x2640f783b10186 0x22841ef88a3029e 0x1f7c2968ba30a6e 0x10c1ba837706e6) (w 0x208445388a51122 0x10e28187ff10c6 0x152c1ba8467128d 0xec420884ed0636))))) (q (q (q (q (w 0x1b8c39d8caf0676 0x243c04c899513c6 0x247456486af0d62 0x22841ef88a3029e) (w 0x22442968ba30a6e 0x140c41088a7114a 0xddc06b40998666 0x1f0465180990fbe)) (q (w 0x21ec03180210086 0x1ffc05288b310c6 0x861d187ff19be 0x2982021c6270ce9) (w 0x194a031c6f70dd2 0x2fa438a40998cd2 0x338442440a5880a 0xf32010c0210187))) (q (q (w 0x17cc50780d78852 0x8ae0a38cee83df 0x156a0bfc0f702fd 0x8de29a8233951a) (w 0x1bc60b426b8ab2 0x1e403b86868503 0xa6e06782e08507 0x1ffa15ac62d0ce9)) (q (w 0x12040f742b99946 0xb66290855883df 0xb8e284814f16c1 0xc3e061839f0041) (w 0xb8a18dc5b518c1 0xd7a171c14f1376 0x9442d743958b46 0x9cc13d85ae8753)))) (q (q (q (w 0x17d42e48bfa877b 0x2f45df442b8be6 0x2a221ec35f06b6 0xc0c339444180d2) (w 0xfcc5d14467860e 0x11ce3908c990086 0x191432484710c49 0x12362918b5688e3)) (q (w 0x23aa250c1e30ab1 0xeb225fc9611412 0xcd43ed4517866a 0x157636e82d28a6b) (w 0x157e48385091185 0x1dc41d6865f0c8d 0xe1c1c589b68b0b 0x1c3c2ea8746870f))) (q (q (w 0x162e4e68ca88717 0x23e22c9c5d10fd5 0x176447845a38bae 0x18062ea88f88b93) (w 0x125a303c9110339 0x1572312c3b3076e 0xec205ec1ed017a 0xa2aec331055e)) (q (w 0x24e4406465f8bb2 0x19c62eb80028cd7 0x2bda120c241026d 0xe1233fc0fb15de) (w 0x176445d43858d7a 0x1aa628486648d2f 0x260235dc5d911e5 0x17643f346bd80ea)))))) (q (q (q (q (q (w 0x1b064e485b08d7f 0xa35ec2a70d79 0xfcc27145a38b46 0x195632b86550902) (w 0x17d236bc5091265 0x1eea36ec5910582 0x1ed2370ca3f0e62 0x1c262458ca301ea)) (q (w 0xa388c253179d 0x34648471b873e 0x1d3e1a486568e63 0x170466547618c66) (w 0x1dbe2098a6a8ecb 0x2faa3afc75f1719 0xcd43cc477591c2 0x248c409479f8f5e))) (q (q (w 0x1fac1c189008f83 0x1fac0a088be8fbf 0xd7c14383ae9043 0x1abc48786eb0dee) (w 0x12bc19a8bcc9047 0x218e411819c9093 0x228e374828f06bd 0x258c145828f1095)) (q (w 0xa3e1bc814f1046 0x212e2b585670c85 0x2c4a452c3771045 0x3ec43248a78a12) (w 0x106c5c548a19142 0x1102455c6610cca 0xa244c84441857e 0x22c60cf89ff0d62)))) (q (q (q (w 0x333a0cac0690329 0x1c0ba4923968e 0x53c42f4933800a 0x6561c98194926f) (w 0x149e29380e30321 0x64a4a3c0e10261 0x672070c0e10722 0x70443148a5914a)) (q (w 0x218c45186f690c7 0x218c14581c1075e 0x228e03380a690c7 0x1e424a4c5d91011) (w 0x1bd24c8c1c903a2 0x18ac32b49a781fe 0x12bc32449b38692 0x14d43f749bb866a))) (q (q (w 0x26dc19a87428a6b 0x283e2578bcc939f 0x135e26b80e30269 0x34004800f0e55) (w 0x28c62dd880c9457 0x296e47d85091179 0x9f61cb827d0321 0x183430780cf12dd)) (q (w 0x5440a98686872f 0x54e139873082a3 0x1dfc67b4a8f847a 0x223c4b18812953f) (w 0x2bbe0da8ad69557 0x2c4e0e081cf0f69 0x2a7e0078c85153d 0x3c0068009104d))))) (q (q (q (q (w 0x28ae46e8a2a9683 0x22325a0c8b91681 0x12f44834b57897a 0x2d5c3de4b8b8fa6) (w 0x1f4c25888b296af 0x2eee25887c8976f 0x27825e6c4050e29 0x16ec416477f8efe)) (q (w 0x18de2a38636905b 0x23122a3c5470c79 0x53c462463d9556 0x53c3cd4aab911e) (w 0x67c0cd80750f42 0x2f8e2048940979f 0x128c25383ed09cd 0x2fae18082e489cf))) (q (q (w 0x8825fdc14110f9 0x24743f040338066 0x7cc2d94c1f95ae 0x1f3425888ac98bf) (w 0x1ef4258887a98c3 0x31f60498c7c98ff 0x1c225afc10716bd 0x82c17347098622)) (q (w 0x2e262b48b8885cf 0x27923aac5690ea9 0x6f435e49e583ba 0x32460de8cb88d7b) (w 0xb2a20ec1b50839 0x83421541ed83da 0x10ae1bc8af28597 0xb2a0f7cc7903dd)))) (q (q (q (w 0x9dc3984af3857e 0x3266133835a98f3 0x1e42655c52116a9 0x2b643da4cb9836e) (w 0x20340d787ea95b3 0x2b640d78cb8998b 0x18963128890835f 0x32e63f381451175)) (q (w 0x15cc1e58cab1381 0x21ec257887e9957 0x23ec2ea88f290f7 0x23dc2ea88ee91f7) (w 0x234425788b291ef 0x221c2ea88849167 0x1f9c2ea87e8910f 0x22ec2ea88bc998f))) (q (q (w 0x331666287cc9993 0x332e2d782970861 0x26741ae8b6309c9 0x1bc4b14b638dd2) (w 0x13e622a84f899af 0x2e5266cc13f06b9 0x14446404b958952 0x1e6c03a8b109903)) (q (w 0x1e4a670c87d0fba 0x6bc56c87d50386 0x10fc281894a835f 0x22b425788ca8387) (w 0x21ec4464ad991fe 0x338e28588c290f7 0x339e64e8c951001 0x1732670cce10ff5)))))))) (q (q (q (q (q (q (q (w 0x120c27345cd83e6 0x30b416e81110c22 0x81c110448388b2 0x81e31b85470656) (w 0x139e39585d10e1d 0x151e28489850d51 0x18de2028b7f1285 0x2eca4c2c07f178d)) (q (w 0x7746694b7f82c2 0xf544d783cc99a7 0x41608289a6935f 0x269e06d81dd0261) (w 0x13bc276846b0e2d 0x33be22686108e2f 0x17f2678c1dd031d 0x1d1439f86ff124e))) (q (q (w 0x17a42f28b5a8bfb 0x1f522f2c5fd0a9e 0x13f22fec1c90382 0x7044044b5b8a5a) (w 0x33e60e086f499ef 0x243267dc03d014d 0xb746134cfd873e 0x33fe6498002984f)) (q (w 0xf32030c061102d 0x17543e5481794f2 0x34061cf8cfe94f3 0xc681c5d91109) (w 0xa1c152843c9a0b 0xde460383ad0546 0x1d1446986ff0d26 0x10f6284854b0bb2)))) (q (q (q (w 0x341e14783a11011 0xe6468280030bb2 0x341435d80029a0b 0x245e20489169a0b) (w 0x340467e8d050b76 0x9d41734d05873e 0x23ca13ac82d149e 0x9d42ec88851a0e)) (q (w 0x33fc1cc80030ac6 0x10f4479482d99fa 0xc18885d9110a 0xb04007443d895e) (w 0x2ef42f9818d057e 0x19cc33b862f1746 0x53c431837113f2 0x202446a870f110a))) (q (q (w 0x10f42dd83a10bb2 0x2fda21ec5f70006 0x7cc10181f5149e 0x10f4187486383ee) (w 0x33fc682839919fa 0x16f4543443d905a 0x120c5018931099e 0x218c21e8459185a)) (q (w 0x33f42a18cff105a 0x1094543443d9a0a 0x2d0c21783c10792 0x20b61fb842e8907) (w 0x10f2501c3791445 0x2d144b1443d873e 0x341e2df8a929a0b 0x10f4684c6970e35))))) (q (q (q (q (w 0x342e2ec871a887b 0x8d61958235165d 0x17ca686c5d90e1d 0x158c052466f8cde) (w 0xe7c21e839919fe 0x29761808a5c9a1f 0x4de1f683f1026d 0x1c3a688c37706bd)) (q (w 0xc2ec8c930816 0x13f427f845b073e 0x1e9a689c43d1a1e 0x12bc4c289b1054e) (w 0x29f422d830f0e1e 0x23cc1bc84050a02 0xc2ec8c93110a 0x343c68983990a06))) (q (q (w 0x10ba689c39f087a 0x345e2028d15977a 0x23542dd8aa517a6 0x343c00185d91926) (w 0xe7c67e8d13087a 0x2f4e0378b10954b 0xf72168c26105a1 0x33430a4d13826e)) (q (w 0x15c5e34d198196 0x340467e8aa510c6 0x13d41de4d1b9a1e 0x2cbc11c8c851562) (w 0x1844103862f046a 0x32c06280cd1a32 0x34045528cfd1a36 0x81e1cf843d1a1e)))) (q (q (q (w 0x8d60e881cf0f1d 0xc1d085d919ed 0x34340014207840e 0x2a960e48738887b) (w 0xf72558c15d19f1 0xe7c1034d0d807a 0x23c42ec885a840f 0x2a3242dc39f040e)) (q (w 0x11e422f4d0f87f6 0x2d4c2308a8a9a37 0x170459a4d1d800e 0x18b46774b358782) (w 0x347e02d843299df 0x29ca690c85103c9 0x205a539ca771846 0x266a260c4c1098e))) (q (q (w 0x13023adc75b0ade 0x15c42f644c18992 0x22c5e3499b8ade 0x288651086629847) (w 0x131c54385bd1511 0x1c2415c4d238aa6 0x1c260e3878e8573 0x34960e281cb0f21)) (q (w 0x1732384c7090f65 0x1420645cd8402 0xe0c30c8a229a4f 0x17360fb85cc9a53) (w 0x2fe2695c1a5182d 0x23741e64bf99336 0x1c2669287089a5b 0x3496017802b0949)))))) (q (q (q (q (q (w 0x1e460de81b30f21 0x2adc697c14f09d9 0x7044644d31923a 0x34d60e887a89a67) (w 0x1eca699cd331015 0xa3c38d4d378372 0x32bc07889129a73 0x34d669a88c89a77)) (q (w 0x8d43e281cb0f45 0x16442df8c04846b 0x2a1a69ec5f50be6 0x16445a04d3f8852) (w 0x30562c88c149a83 0xcde19b82150641 0x1e9a193c0c7064d 0x1bac1714d438566))) (q (q (w 0x2cb26a2c6af05c7 0x34da58dc1c11636 0xe8c0014d378366 0x7045708b2c9a8f) (w 0x35260f1855a95c3 0x200a514c3771451 0x352e2fe87e30366 0x4ca6a6c9bf0335)) (q (w 0x11c26a7c0db0202 0xf045994d518eda 0x354e0e487e09667 0x2dd61bb8b7515ad) (w 0x1f525b1c14516c5 0x34de69b87b5038a 0x33826aac1b30fe1 0x223c3ee87fb196a)))) (q (q (q (w 0x32fc61d4cb590fa 0x96e12d836e997f 0x1e4a0edc1db0ab5 0x1fe2670c7d5038e) (w 0x13826abc8670382 0x32143bf44e193be 0x1e463c88ce08eff 0x1c9a4efc1ad0ab5)) (q (w 0xa7a524cc811492 0xc84150806f0426 0x1adc24783b1033e 0x2adc27742138dfe) (w 0x27064e08c329903 0xae665182b90ff1 0x1324620899b1a1d 0xc96192896e9867))) (q (q (w 0x19643158239153d 0x50c2c7827b0ca6 0x17ca13dccbb0446 0x125a1dec5bf077a) (w 0x9c1fa49c5938a 0x2a3413d4027805e 0x14845aa856d135a 0xbe313852f0a66)) (q (w 0x32ec329858f1359 0xbe313802f0992 0x22a44048ac310d9 0x1f9c1bd888484f7) (w 0x328e54a855287eb 0x21b444282cd04f5 0x30ee0058c3a84f7 0x1032272c9a109c9))))) (q (q (q (q (w 0x10cc21883dd1876 0x66c48e8c9e9877 0x154c3eb853e993f 0x2f865f084f08faf) (w 0x300a1a6c3070699 0x2d42670c9631222 0x156a303c13f0c0e 0x1fc2194d0f8996)) (q (w 0x15de08b85769ab3 0x356e1e686350ee9 0x46a6aec13f0339 0x1c0a6afc0050016) (w 0x1c0a05fc469017e 0x2c12234c4750166 0x2cc0cd44758b8e 0x6aa059c0ed024a))) (q (q (w 0x1eb40aa80ed810e 0x6b40e487ed03a2 0x1c4a0aac1c1101e 0x29a381c08100fa) (w 0x160c4dd4187830e 0x846b0c5ed124e 0x24c42da86fb1206 0x1ac215896d17fe)) (q (w 0xcb405580a70542 0x21cc47081330262 0x6040534d639116 0x358e2848d629acb) (w 0x6143ba83070ce9 0x2ac22080a70582 0x35940988d63120a 0x174c47e4187830e)))) (q (q (q (w 0x230401b81870583 0x6ac0ab81590e26 0xe8c42c81550e06 0x7443d683a1073a) (w 0x73c3e781c90fda 0x5560d681c1101e 0x29a0c3c2c110b1 0x33ec5d142c18252)) (q (w 0xf3421184308eeb 0x358e47080a7007a 0x10ac37d85b51ac1 0x195c481833512da) (w 0x2a405382a1025a 0x19b44828d630902 0x6440c785030eea 0xe8c44581870582))) (q (q (w 0x22bc0338157073a 0x40c08387030e26 0xe84439815501fa 0x203c3e787ed0f5a) (w 0x7040e781c903a2 0x21620aac1ad11c2 0x14dc2ac41878ba6 0x71c6a487ac8583)) (q (w 0x14dc4d687ed09b6 0x10ae0aa88cd11c2 0x14c40de8cc1101d 0x233447081c70fda) (w 0x228a240c7ad02aa 0x174447745d380fe 0x203c1d181868e07 0x23844f287ed0366))))))) (q (q (q (q (q (q (w 0x61e2408155119a 0xa842c183350755 0xe842f985ed10e6 0x13744818acb0852) (w 0x6b42ad84a90706 0x6cc407842b120a 0x61c47e89e50fda 0x12044708155119a)) (q (w 0xeae0d68558830f 0x61e0c38155119a 0x14c40ed83ed15d5 0x203c0aa88cd11c2) (w 0x1fb40e587ad0372 0x31c40c387cf038a 0x55446681b9101e 0x61c3e781cb0f5a))) (q (q (w 0x19c0ab819082ab 0x10ae1f68aa8830f 0x323430c89cb152d 0x228e4f184ea8903) (w 0x30624b6c44309e1 0x305c2d980a3052e 0x50c5934297880a 0x17142c78b709397)) (q (w 0x2bae59785f30bea 0x2bac2f5864d0ce5 0x50c2c7809896e3 0x310204cccbb13a2) (w 0x2d0c5fe8be71a4e 0x9bc133835e9833 0x32362998a0484df 0x155a4a2c2cd1289)))) (q (q (q (w 0xc8a693c53703c2 0x7542ab4d61859a 0x18c45794d638a6e 0x3412579c5c717e6) (w 0x241c54bf3829e 0x18cc682c00f001a 0x196432985c718ba 0x31764cd897b0bda)) (q (w 0x266c2e385bb1a09 0xe2a682cc5d0b22 0x340048731149e 0x16444cd8c85001e) (w 0xadc67f400d98ba 0x11d461a8563149e 0x34142f9800d04e6 0x32cc0b8825a801b))) (q (q (w 0xe6c5758a81073a 0x16ec2f5853d08f6 0x2645d189ad0b8a 0x163c4cd8ae718ae) (w 0xc0c17d820b18ba 0x3e00686330cae 0x243c4438a29198d 0x34dc61d806f033e)) (q (w 0xe8c67f417181a6 0x2a04075817104b7 0x2645d1847b15d6 0xc0c196820b0cea) (w 0x17ac31986570686 0x266c2c785c5079a 0x343b0800f0b76 0x274433a400f98ba))))) (q (q (q (q (w 0x1b5400784668133 0x195c181809916e2 0x31742c7800d0c66 0x1754464400d9336) (w 0x327c43e400f918e 0x6e44dc4099983e 0x6e469d417181e2 0xfe4632824c84e7)) (q (w 0x98c028841308cf 0xd841ae8d2f09e2 0x1da43b386930dbe 0x2ad2131c14f0c06) (w 0xe6c00144138372 0x20c01b80aa8a7b 0xc3c1ce87fe8107 0x14c42ac476999be))) (q (q (w 0x14242a549839306 0x193c183834e9453 0x2496492819c860f 0x17ca575c2390159) (w 0xe6c0104b71857a 0x194c1a686588043 0x307e487819c869b 0x26aa61dcbff0e41)) (q (w 0x136c6a44c5d83b2 0x327e25089ad18cb 0x1d42659c2ed0d09 0x2ffc32d47518462) (w 0x260e0ef898299bf 0x17b415085831255 0x17ac66f492b8be6 0x2b9c3198c570852)))) (q (q (q (w 0x8601080c28bd7 0x30e333859f09dd 0x16ba66fc19f0ff1 0x1d741af85b50486) (w 0x12b43864d0586f6 0x1dc4569470d8956 0x17644214ad38dee 0x3526258854e9a77)) (q (w 0x2da26b2c1ef0ab1 0x8c2ab4b698c32 0x35a62ea886e9acf 0x5413482f7145d) (w 0xec40598125045e 0x2772059c19f024e 0x2fd2117c4370872 0x9a6218843307da))) (q (q (w 0x148445f882109dd 0x1abc4f182f78a06 0x35ae1d1880c945f 0xeb2059c0b30759) (w 0x45c3954d6d9226 0x174445d41118222 0x35c6134855a9adf 0x22326b9c5590112)) (q (w 0x136c5ee4d75866a 0x1f8459687dc97bb 0x2f742ad4d778faa 0x2b2c2658b2497bb) (w 0x35cc0018c930ab6 0x22fc0a788889ae7 0x275c027835a9af3 0x26f4647404f8dd6)))))) (q (q (q (q (q (w 0x326bdc495137b 0x53c5f04d7d9536 0x16a412e4be1923a 0x9de14f806104ee) (w 0x1f3c466898313f5 0xcd425984af075a 0x16a60aa835511c2 0x16441868c79053d)) (q (w 0x17cc014865703e2 0xa8419687cf0bea 0xde46038c03195e 0x240c00689051802) (w 0xd5447083a50b52 0x12a40cc83110916 0x272a14fc43302aa 0x158c13a430d8b7a))) (q (q (w 0x23362578b5c8b53 0x23be00185d911dd 0x20b456449cb8746 0x35fe4e2819a905b) (w 0x203c0a78c171181 0x7c413b4d819396 0x17d42f984310866 0x7c61cf82bd0112)) (q (w 0x9de38188fd11de 0x24142da83790ccd 0x140c296842f177a 0x10143f684ff1766) (w 0x674460813d027e 0x203c0aa88e112c6 0x275c37b890f1396 0x1dbc6974d838df2)))) (q (q (q (w 0xf3422588c117c2 0x129425183d5087e 0x1f3c2b187011262 0x3ec07880f7115e) (w 0x66c1cf80eb10e6 0x1d40388d8110b2 0x26746c1806f00e6 0x238441b86f7121e)) (q (w 0x166c4e5880f02aa 0x95620482548edf 0xf541e68a070e26 0x1e0c3808931094a) (w 0x3c445787cf0ac6 0x23840cd8af701d6 0x21cc4e5880f02aa 0xcec61248c1873e))) (q (q (w 0x281c33d87cf04e6 0x226c1ed8713015e 0x203c0aa883711be 0xa7c24a433b9396) (w 0x20de457829f81f6 0x1c041e682550676 0x21cc4e5880f11c2 0x230435889c3073e)) (q (w 0x20da19dc3cf1b02 0xf3c2b1833b07aa 0xe7c43989cb101e 0x360446086b11386) (w 0xe7c439855d0866 0x1cc03a807110b2 0x1dbc4e5880f02aa 0x1ac44e1829e8677))))) (q (q (q (q (w 0x10cc1e7839f10e6 0x272c4078d81033a 0x215c270429f82aa 0x300c1b889fb120a) (w 0x281c3e7833304e6 0xf6c1ea8713079a 0x1c0412a829f115e 0xe7c43984330ac6)) (q (w 0x1eb419d876f11c2 0x360438188fd04ee 0x272c407888b11ee 0x16a214fc8ef02aa) (w 0x16ec33b8ba30286 0xebc48287ed06e2 0xc1538bab0c0e 0x272c407815511c2))) (q (q (w 0x16446ad433b9116 0x196432b8c491802 0x1f3c481856317fe 0x300c657832d066a) (w 0x336c597890506f2 0xe7c14c829d10e6 0x1dbc14f806f0676 0x238413b87ad11ee)) (q (w 0x222c4e5880f02aa 0x2cba0aac70311fa 0xd5c1d64277852a 0xa56113822d063a) (w 0x314a14fc40517d1 0x8f44bd433b83ba 0x3c44ff423d965e 0x6e408643578666)))) (q (q (q (w 0x136c18445a98666 0x27145c644d589aa 0x28f4280460781f6 0x6e4401470389fe) (w 0x1aa2389cb130f8a 0x1af23b7c3af132e 0x23cc3f387a70706 0x1f3e63088ca8f5b)) (q (w 0xeba230c47d08c1 0x1f0440147ed8fbe 0x202435e87a6906f 0x216607a849490af) (w 0x2c7a439c2db164d 0x2312019c2210066 0xd742778d7706f6 0x325c35786eb13c6))) (q (q (w 0xf5c4d64221992a 0x266c2ad82d90ab2 0x34bc2fd86a885b3 0x278c4eb835d1117) (w 0x258c0a786af0dd6 0x224219489b8a12 0x17e629485f8915f 0x152a2cac5951425)) (q (w 0x112c59b48c1895e 0x2ff400648df8786 0x23de2b88c7891c3 0x352a481cd590319) (w 0x10fc360499796b6 0x272e0e088d08d83 0x1832082c1090209 0x14a4502460d8c4e))))))))) (q (q (q (q (q (q (q (q (w 0x61e0e9818693f7 0x2cd22b6c56d1955 0x78c6b94a058792 0xd5e0dc83569427) (w 0x172a1e5c3cb11bd 0x266c54345cb9336 0x28f65b78b0891bf 0x1b2a543c3c11a7d)) (q (w 0x33c25146cb83d6 0x159e2b38750819f 0x240a26ac4dd09a9 0xedc05f4751800a) (w 0x165e65d8596817f 0x1c5a3bac1dd0ee9 0x21c21847178ad6 0x81e31f82069207))) (q (q (w 0x33a1e4c3c9150d 0xd242f540cf818e 0xa9c48c819c8bd7 0x2e1c249491980ea) (w 0x2c7e2578934950f 0xe361c683891909 0x2cd633a84291869 0x200a59bc3350ff1)) (q (w 0x15ec1e94a0f941e 0x15ec06084968af7 0x1b6423882d30002 0x1a2c34187070eda) (w 0x89c176837f03fa 0x32a439683ad0762 0x1ac448786e30dee 0x2fea2bdc33501f6)))) (q (q (q (w 0x26943ee4707992a 0x13a4281851909fe 0xc9e193861089d3 0x259228cccf7118d) (w 0x17b24d2c3791a8a 0xd9c2de85f3151e 0x1f0c0788864951f 0x9f613e819296df)) (q (w 0x2e1e3de83411119 0x2eae22c82df0c29 0x2f202bc05702e9 0x2cdc408417585d6) (w 0x2cde6ba885e85d7 0x2f86438833511fd 0x9fe021827f1645 0x9ca5f4c3351805))) (q (q (w 0x24c46a74bfb86f2 0x34608080d0984b 0x27dc3ee8383111d 0x29fe3178a7e93ef) (w 0x14e0298057032d 0x15e3e98ad31201 0x2f1627f8bc50a01 0x16ca3c6c3790f19)) (q (w 0x2dfa47bc5ab11ee 0x17444794b7f880e 0x2432630c90118a7 0xb344824c798746) (w 0x24161af836106f2 0x325e43680fb1011 0x26443f181c70f45 0x318e15d8c629323))))) (q (q (q (q (w 0x2cec06281f70c29 0x1b9c20584a309fa 0x4ca205c4f908aa 0x1b2a373c03703ae) (w 0xd741ad804d04c2 0xbce1f182f29957 0x347e1ea8d1f1509 0x31aa5eecbdd1241)) (q (w 0xdec1ca4b5996b2 0x34be61e8d3c872b 0x1852651cc331945 0x185616e84590ac2) (w 0x202c30a8c7d0ce1 0x202e1668a488c2b 0x1a3463b84a913bd 0x2a54400850305d6))) (q (q (w 0x204429887d51026 0x203c40389ad146a 0x3162346c8091a16 0xf3421484230b56) (w 0x29264038563090a 0x310263bc347142d 0x1a3440384c917ea 0x316438887fa9a7b)) (q (w 0x1ba44ce89d716e6 0xeb460286f70df2 0x305432b832d0686 0x292463b8d371a7a) (w 0x158c4078a951002 0x14c43ea83830d1a 0x24fc40389ad1026 0x13242ad4c059012)))) (q (q (q (w 0x351669e855a9a7f 0x20246a7c5d90a79 0x1bdc4f787849ab3 0x1fec64e8a610dd2) (w 0xe0c6a281ad1ab2 0x30143fc8a491a7a 0x2a54400880f0d1a 0x14c43ea89ad1026)) (q (w 0x1d3c0f2468d900e 0xe6c69781f10c56 0x14c440485d90006 0x31642a8868d100e) (w 0x2c9c2b08b548aa3 0x34fc3468a95078e 0x154411988070aa2 0x2c9c62c462b900e))) (q (q (w 0x34fc31588070c52 0x237a2a8c68d0aa2 0x15444038b1901ae 0x204c2818b4e81af) (w 0x237c2da85310faa 0x18ae40389ad0aa2 0x1f5440982eb1589 0x1e2c37f81ad0a62)) (q (w 0x18ac2ec8003073e 0x201c4d685511012 0x154633580d781ae 0x202462c85d11461) (w 0x1a362e88d428c57 0x164e1bb859313f1 0x2be4696480f92ba 0x14be299852f135a)))))) (q (q (q (q (q (w 0x1f245b381411901 0x202445d87e71152 0xbdc55b8b6693df 0x1fac45688bf0f9a) (w 0x76c4f785d1101a 0x10cc13483f707aa 0x140c044892118ca 0xf1448685210a6e)) (q (w 0xe7c43841db8a5e 0x1cd435b8af71243 0x148429b882105ee 0xfb42ad81ad121a) (w 0xbde29783d5115a 0x17544d68bcb0f95 0x28c63e487cd0f8e 0x792524c39b110d))) (q (q (w 0x324c0018c730746 0x266c4d683ef12f6 0x2ade090853705b2 0x2adc48682f71ad5) (w 0x31744064ab787ee 0x292217bc8dd05ee 0x1cd437f83af06ee 0x331c0a0800309de)) (q (w 0x18ac1508c931992 0xfbc5de85f512f6 0x266c0d681d9135a 0x2adc51882f705b2) (w 0xfdc29085370a06 0xfbc4bd8ce48c57 0x23764cd89ad07aa 0x28c24d6c5dd0c55)))) (q (q (q (w 0xbde4d683f705ee 0x2bdc407839910d9 0x1cd437f86b7075e 0x20240a0868d09de) (w 0x1f9c45487c91982 0x140c17b85d11176 0x76c1fb85210a6e 0xfb42ad81ad07aa)) (q (w 0x27ba17bc9ad0a5e 0x48448685d10746 0x14bc1ea82f70c56 0x14dc28183f7135a) (w 0x1e142bd42f78a42 0xe7c47f887117c2 0x270c37b88fd13d6 0x1ac44878443124e))) (q (q (w 0x20344108b1101de 0x236c41988bf115a 0x14dc281865d0fd6 0xfbc1ea83df0a42) (w 0xbdc218809300de 0xfb42ad81ad121a 0xcd44ff43df8a5e 0x23c44368c970d1a)) (q (w 0x3bc4fa89eb073e 0x1f9c45488090282 0x6b41ef85d11176 0xfb403780930ab6) (w 0x76c21883d507de 0x14dc281890d0a5e 0xa1efc2f70a42 0x25ec64982998532))))) (q (q (q (q (w 0x10c42458be50bea 0xf7c17b8b0d11ba 0x1f9c5dc880885ef 0x176414c43df9176) (w 0xb640d681a507be 0x10cc59783f700de 0x14dc2818b43085e 0xfb617b85210a66)) (q (w 0x22fc4068a2f1621 0x140c1ef85d10fd6 0x243454e85210a6e 0x10cc037842f07ee) (w 0x6ba1efc3ed05ee 0x2a741ef81ad1356 0x243429781db078a 0x6be29b82f707da))) (q (q (w 0x76e40381b30fc9 0xbde4378a4d11f1 0x4ca1e2c3351255 0x1f72182c139060a) (w 0x325443e8141193a 0xfb65b6819a87bf 0x2b4a11fc627047d 0x294c5bb452f8966)) (q (w 0x15ee3b186eb14c2 0x1e62315c3330f85 0x24dc4324785837a 0x20340d987ea8fcb) (w 0x204425987b4901f 0xf4c364869a91bb 0x11b4177803501b2 0x3043508125024e)))) (q (q (q (w 0x12cc0cf89d90d62 0x643508126806b 0x4340cf80350d62 0x6619c84b301e2) (w 0xeb42a682f30a95 0x1a9c37b873b075e 0xd61bb86af121e 0xc32177c5f71801)) (q (w 0x88c1e642f3878e 0x32ec181877e861b 0xf4e0218721047e 0x11b622684c50945) (w 0x1b263e88a3f175d 0x195a15ac5390569 0x7143f14397872e 0x219c33f88028a73))) (q (q (w 0x176c21583cc91fb 0x24de1f384688bb7 0xd7a4d5c3a312cd 0x8f416149ad967a) (w 0x24400142c3965e 0x27ae22a8b9a93b3 0xf4a4f7cc651529 0x2a3432a43d384fe)) (q (w 0x19563138c3b0e42 0x20324fac5d90f4d 0x1fe2517c7ab037a 0x1e944c147858f0a) (w 0x1e960dc81bd0f1e 0x2dda518c40913f9 0x40c0d54a3f8c32 0x53c2784a4d8102))))))) (q (q (q (q (q (q (w 0x1e963d2879094a7 0x2ade3e585d50f91 0x148c2aa8d1b09f9 0x22a420987c8967b) (w 0xe0c3f344139012 0xa144864b4f91e6 0x1eac03a880c96ab 0x2cd63138b3496cf)) (q (w 0xc58683fd1925 0x163c4864b6d873e 0x18a45cdc3cd16ef 0x196432b830105ca) (w 0x28340038b6d17fe 0xd1c1cf81090656 0xe7c01942e58732 0x1c4a172c2e5043e))) (q (q (w 0x87c01943018742 0xd1c084839f0656 0x77c211853e8067 0x30dc586855b0aa6) (w 0x31443048beb0c1a 0xd1c50b84dd0066 0x108c5cd4033800e 0x324a10fc6590aa6)) (q (w 0x87c304c4d9164e 0x15cc586839f0006 0x9c690421f8c52 0x3402013c55b010a) (w 0x193c326802710e6 0xcc2b98629043e 0x9c4398a68804f 0xa10fc00708ba)))) (q (q (q (w 0x15ce10f80910c12 0x154c0f28b770a61 0x2442b986530ab6 0x9c019821f010a) (w 0x3741928610843f 0x134c32b8b0d0aa6 0x9c003821f0786 0x300c488891c804f)) (q (w 0x6e4079832d043f 0x201c2b688b91082 0x83444187c7141a 0xcc013820f0412) (w 0xfdc5864027861e 0x278c187815512da 0x342c20942098d5e 0x2ad2104c14f0412))) (q (q (w 0x83e3e988131556 0x9c40482091175 0xe7c00185d90066 0x9e1cf80031a06) (w 0x9a019c4c90aed 0x2fe2013c0330742 0x154c00688390a3a 0x9c67e8ce91866)) (q (w 0x19f2013c0330732 0x101464940338056 0x8261cf8003161a 0x104e404828f1175) (w 0x340c2ec856d8d76 0xf1c6be8c188ae7 0x266c00683d709c6 0x18262ec841289c7))))) (q (q (q (q (w 0x8241d084e30ae5 0xe7c17280030602 0x1852104c0270732 0xb1431c8cb50442) (w 0x24cc073832b0322 0x2c8c1cc82d50ca2 0xc3a085610bda 0x315421284270602)) (q (w 0xb40f383f707f6 0x374037808f0122 0x2ff426884cd087e 0x2d4c3c18b2b161a) (w 0x15dc08b83db1516 0x9c003899b0412 0x102438f402799fa 0x3240628a6c805b))) (q (q (w 0x82626589de81cf 0x34dc6a58a130f21 0x6cc39c41db83b6 0xf3c03786068443) (w 0x272437f858485ab 0x17a45f742e58e52 0x1f40d543018bc6 0x2634601415782ae)) (q (w 0x128c19386568657 0x962193c44d0c52 0x16f41de85f31996 0x2c0212cccdb07fa) (w 0x3c448e44258b22 0x16160e9815689c7 0x231a2f4c9870fd1 0xe7c43a46159776)))) (q (q (q (w 0x66c039822a8c73 0x7845ac464d833e 0x5561cd81548c9f 0x4ea328cd650ab5) (w 0x2e9c161467d8316 0x23ba161c5bb165e 0xce4190415582aa 0x16e436787588e3f)) (q (w 0x1942d0824d849a 0x5f43338265008a 0x119a2d0c6a713ae 0x13bc132804500ca) (w 0x1bac4f1817d06be 0x12cc42c40458d4e 0x9965d1867880cb 0x119e1ed80910869))) (q (q (w 0x8bc2a744b3880a 0x1bf44d8898b0a26 0x932289cc0706f2 0x13bc1338051082a) (w 0x301c37b899d0f1a 0x9362e288de80a3 0xf2469142678782 0x1b3c2e887cc8d9f)) (q (w 0x2a242648ab70f92 0x5144da46cf8f8e 0x1ce61bc85111692 0x1f221b4c3690ced) (w 0x1b8450147419a9e 0x154c2ad8503035a 0x1d043de87d30d9e 0x31c0d181188eb3)))))) (q (q (q (q (q (w 0x2a8c6458c6b0c22 0x1b3c3e3851f08aa 0x1d745b18780900f 0x14c42da87b306f6) (w 0x140c3a087bd11be 0x154c30b88070f86 0x1f4c3ac861902aa 0x1d063e386cf0fa2)) (q (w 0x1d765218d1f0f6d 0x18640aa86d50e82 0x1f443e986cf0eb2 0x1d6668587c88e83) (w 0x1d7460047418e82 0x121423d86108ebb 0x2b140a089128f6f 0x3ac0d681a30f6a))) (q (q (w 0x121455f8657065a 0x1b3c2ad855308f6 0x201e54181e48283 0x28c40385d90f71) (w 0xf343eb8c1d0862 0x14c43e187b30282 0x156c36a875d1946 0x1f1c3e487410aa6)) (q (w 0x154a051c7d30d9e 0x1b3c0518141835e 0x1b3e2e887c88147 0x1f322abc5370aad) (w 0x1f22051c0a30d9e 0x2c4c1d187b90bb2 0x2cd40aa46cf8f8a 0x2ff419383cc8e83)))) (q (q (q (w 0xd8e1b181548ebb 0x5523d9cb4b02a9 0x3c405142e385c6 0x14cc2e286788f73) (w 0x1f5e29084fc8f8f 0x1aba403c43f157d 0x140c69848418af6 0x25fc0aa457b8af6)) (q (w 0x1ee63dc8c9a90b3 0x7b2009cbfd0025 0x23c20f6c2150436 0xaf432846018c02) (w 0x278c4eb80c290e7 0x220e63180028187 0x1e3a45cc26d0ea9 0x1ed23c7c7930372))) (q (q (w 0x1e3e3c781cb037a 0x23be0a7837906b9 0x8b4166832f1955 0x115622a81549227) (w 0x552317c62f02a9 0x18440aa460f8c1e 0x24ce4b481548c23 0x552305c60b02a9)) (q (w 0x189c0aa46058c0a 0x18b631681548c4f 0x552226c44d02a9 0x17dc22f445188a2) (w 0x118e2fb846288bf 0x55222dc45b02a9 0x18a40aa445988b2 0xb7e16f81548c53))))) (q (q (q (q (w 0x55216ec2dd02a9 0x17dc2b1496994fa 0x15962b281548ac7 0x5524bfcb2302a9) (w 0x17dc5d849879616 0x266e5e08154931b 0x5524dacaa702a9 0x30b40aa4a0395ca)) (q (w 0x285e6078154941b 0x2f62521cc3f02a9 0x17dc1844a698bee 0x29f62fb8bac8613) (w 0x5522a4c54902a9 0x17dc63641898312 0x1ab63568154954f 0x165a572cb4d02a9))) (q (q (w 0x2bf40aa45978bee 0x19b62fb866c95fb 0x5524f0c9e102a9 0x322c0aa4b0197ee) (w 0xb9e2fb82e69617 0x552586c5f7190d 0xca40aa4b13986a 0x2c8e5e181548653)) (q (w 0x552593cca702a9 0x10c0aa49099212 0x1c8639081548087 0x552239c47302a9) (w 0x309c0aa4b3596c2 0x2d2e67781549693 0x27ea13ac5f704e9 0x218c0aa49fb8bee)))) (q (q (q (w 0x2d362fb8d1c90c7 0x5525a9cd1902a9 0x2d8c0aa44f989f2 0x2d862fb8c8c96b3) (w 0x55254fca9f02a9 0xbc0aa460d8c1a 0x27064e08154805f 0x17e25b1cc3b02a9)) (q (w 0x17dc26a45f98bee 0x11862fb846089ab 0x2f125b6cc3702a9 0x9fc0aa4b778bee) (w 0x1dfe3bf815484ff 0x552205c40b02a9 0x17dc4824a7f94fe 0x8fe11f8154920b))) (q (q (w 0x5525cdcbab02a9 0xad40aa49a5934a 0x195632a8154856b 0x5522fbc5f71679) (w 0xc9c0aa43d387a6 0x2a8e5518154864f 0x552236c46d02a9 0x27ac0aa4397872e)) (q (w 0x1ede3db815493d7 0x5523aec75d02a9 0x27bc25041559366 0x27be4ac88889367) (w 0x34a259ecce3119d 0x14441ca4ba7866a 0x13943934395828a 0x1c9e3be835a89cb)))))))) (q (q (q (q (q (q (q (w 0xf1c1e084c90611 0x1df664f87988613 0x1f6a154c2a90cf1 0x219c29b81c5838a) (w 0x219a33cc7bb039e 0x21ac0e481c70efa 0x219a3bec679038f 0x1df43ed853703a2)) (q (w 0xcec06d881a9757 0x19c3ba415782ae 0x2e8c0ab8c6f00fa 0x60c19d415790d6) (w 0x2e8c0ab8a4d0206 0x19c637415790d6 0x55a0c1c1ab014e 0x2eac3cc8d570046))) (q (q (w 0x19e43be87db0a6e 0x327c6ab4157835a 0x8e4183467990d6 0x31bc37381310cea) (w 0x19c3928181030a 0x21c05580a70306 0x65407089b6830b 0x61401b803b0e4a)) (q (w 0x3860ab81ad0cf2 0x38607081c70fb5 0x55e07081c50f75 0x73c43380231a4d) (w 0x3860ab80e10f76 0x8c6b141578f0a 0x1e640ab81d110ce 0x3843cc87d901c2)))) (q (q (q (w 0x6b4011855a81c3 0x1f6c0e4886702af 0x2b2c33e8554830b 0x60e0c18d56832b) (w 0x6b40988c6f1aad 0x4c40c081828263 0x29c0358067032a 0x4c60c281ad10d6)) (q (w 0x20603e80811035 0x4ee0d680230275 0x61409d80db158d 0x32c30841318262) (w 0x8e418189b68277 0x604526881a8307 0x6b4637813301b6 0x6060c280670046))) (q (q (w 0x21ac0c089e51aad 0x60c0564181830a 0x3141358cf1143a 0x21ac637881b1aae) (w 0x6040958185035a 0x29c015807f0262 0x29a056c181035a 0xd3a095c1ad0302)) (q (w 0x2046ab826b15d6 0x604098886b0256 0x2b409980db060a 0x2060c28023035a) (w 0x359a056c0871aad 0x6b443580ad0a62 0x2b6040803d030a 0x4ae43589e50309))))) (q (q (q (q (w 0xc2c4db82790151 0xeea098c7770c22 0x21d43998a470fee 0x3034098866d0cae) (w 0x19c2818bed10ca 0x31bc07e8021030e 0x4bc0968129020e 0x355c39281ab01d6)) (q (w 0x6b44358371070e 0xf40c280e110ee 0x2b4040803b006e 0x31ba01dc12b10ce) (w 0x1c940d5812919a6 0x20401b8185035a 0x4ac6ab803b015a 0x7442ac88668077))) (q (q (w 0x20601d8799035a 0x7444338cc10a61 0x1e640c2886b0f0a 0x55201dc0810076) (w 0x73c433408189ba 0xee01d87bb02ae 0x2992056c1e10ab5 0xe6c69d40e18076)) (q (w 0x324429e412990da 0x267466884308257 0x38467086f700de 0x7543fc812910be) (w 0x148c43b88650ab6 0x8c01d85030a6e 0x8c2a940e18dc2 0x14dc2a940e181c2)))) (q (q (q (w 0x4b62da878c8253 0x50c42f812f8542 0x210c070839b0446 0x154c28185310bb2) (w 0x21ac0ef812910ee 0x184c43680230076 0x198a070c0230ab6 0x4a61bc8c070bc6)) (q (w 0x4c6212858f0699 0x9fc58982790cdd 0x60648485ec82af 0x223443f8b37163d) (w 0x2ef455485608307 0x61610689d10b8e 0x168c50a8335163d 0x264452786730c2e))) (q (q (w 0xafc15b815304f2 0x171c10682050416 0x17cc290852d0a06 0x6142e383110042) (w 0x171c10689d10302 0x171c0ab85c71752 0x55e15f85f082a7 0x171c106814313a1)) (q (w 0x17bc325800c8303 0x60433b8ac104f2 0x11d417341818b8e 0x54e0a98181030b) (w 0x60665b81d113e9 0x17cc15b81878006 0x171c42741958b8e 0xf320cac195038b)))))) (q (q (q (q (q (w 0x6542ad83d70a66 0x83433b86730c5a 0x6140d681530b8e 0x26420c2c5c7160a) (w 0x72443f4195838a 0x6b405b41c58fba 0x2bcc2c78156838f 0x175c6a341578b8e)) (q (w 0x55c4b38c131a6a 0x14ec5ff800c840b 0x50c5d14205840a 0x55c10282348417) (w 0x71c0c2820d032a 0xaa20abc20d030a 0x82c1c9800d0b8e 0x33fa0c2c5c7041a))) (q (q (w 0xadc001419594ce 0xc1e285c8838f 0x55c0ca8b2f056e 0xe4c3398617030a) (w 0x324c29e41858b8e 0x29220cac8850b86 0x6542ec80031892 0x2a4c00141958ac6)) (q (w 0x82e2e385d9040b 0x1ba437b8a37075d 0x32e43f3837714c2 0x6140ab85c70416) (w 0x19120abc19502a6 0x237a0cac3351432 0x54c0ab8b331626 0x171c47282790cee)))) (q (q (q (w 0x171c5d481af030a 0x231c1d18cf682a7 0x2ffa0abc1ad05b2 0x23c43e4800d13da) (w 0x61646a83350666 0x614105c39f10d9 0x9ec4ad8d7a830b 0x329457383a3110a)) (q (w 0x21b40a980f518c6 0x11e40c2860d073e 0x2ff418687c91152 0x23544f681ef17fe) (w 0x12a433881570ac2 0x20220c2c8eb001a 0x2c8a0f7c0f10746 0x7bc18f8c8f058a))) (q (q (w 0x221447586710ac2 0x152c2818ae70416 0x1bdc37e86d31316 0x55c00684a90762) (w 0xadc15d8ca50542 0x7be4758671030a 0x23ac33883330415 0xe4465c896c8417)) (q (w 0x22a44e083f7110a 0x310457387c71176 0x30cc26484d309b2 0x231c4ce81af151a) (w 0x82c1d881ef0dee 0xa840ab800d11aa 0xadc15d8ca50c66 0x23ac33884bf030a))))) (q (q (q (q (w 0x1f9c1c8826482af 0x20e444288bb10a6 0x13442f588c70b8a 0x1f2426e84df17fe) (w 0xadc652863302ae 0x12a40c282a10576 0x19c425f88d5001a 0x6fc008415791d6)) (q (w 0x73c29c41859052 0x7243f341bf8d9e 0x1f5c4cb41c9918e 0x11545e8861283df) (w 0x2c9a105c86b13a2 0x2b943d98b53018e 0x30ac1b48ab2841b 0x132454485650a3e))) (q (q (w 0x8d62a487b308aa 0x2c2c40d8525123d 0xb7c22a8ab317fa 0x8e6435820d0f66) (w 0xec0cd80eb1515 0x1cec0b4890f0ff2 0x2bf458584a90a96 0x159411c813d02da)) (q (w 0x21ac10684550076 0x3352132c9b50a06 0x14a43a28a810d6e 0x8d443382650a96) (w 0x2bf43fc8b0b0952 0x115401d816d02d2 0x5a6281886b041a 0x8e42b2820b123d)))) (q (q (q (w 0x5a2105c455136a 0x2c2a0b4c20b027a 0x5b457e820b8046 0x21ac106816909fa) (w 0x8c551416988aa 0x17c105881b018a 0x5b622a84f909fa 0x7dc075810f19bd)) (q (w 0x5a427a8407164e 0x219c2a587450d6e 0x12a401d886b0c76 0x27ac037816d0a06) (w 0x7dc0b287f88417 0x25a409e8adf033a 0x9a403789eb0416 0x152c3a286b702d2))) (q (q (w 0xec435863b10ce 0x5b60b685030952 0x11542b08b0714d9 0x5b45518b0b02d2) (w 0x5b64c48a3e82d3 0x2e5a105c55f119d 0x2be45ce42358f02 0x2e3a11cc5710ade)) (q (w 0x12bc2f242658da6 0x45c5a64269866a 0x9e611c8c9e822f 0x1fc13dccf91051) (w 0x31f462342a992ce 0x2f1c62c42b78192 0x46a082c2b7020a 0x41606481050066))))))) (q (q (q (q (q (w 0x41424e82b70865 0x347c1ff842e820b 0x53c5a242b78472 0xafe3d0879b179e) (w 0x176464984090e1d 0xa16fcb8505b3 0x10bc1cf82e785b2 0xc1e064849b0aee)) (q (w 0x46c0158a4b1a01 0xe2a08dc3070192 0x4240fb81f316d6 0x1aea08dc0c90236) (w 0x2434442841314aa 0xe7c00185d91926 0x117423e8c0d0732 0x46e183811b0192))) (q (q (w 0x1e3c056848d1481 0xc2e06487131a6e 0x10bc23184f70bed 0x4464f826b1602) (w 0x2cec10182211052 0x6f4185810903ee 0x32408d81ad0382 0x42611c8307020a)) (q (w 0x76c63482a90869 0x46e0d68005080e 0x259c0338aa10321 0x76c0d680050552) (w 0x15402f81908443 0x6b42aa82208323 0x2904606845d08fe 0x924688411b8236)))) (q (q (q (w 0x13c445e887d0fc2 0xf7c35786eb13c6 0x1af415f42218132 0x6440cb81dd06e2) (w 0x17c1cf80030442 0x3ac1fb840900aa 0x4146af811b087e 0xe6422e847f181a)) (q (w 0x46e06483070212 0x14c1b885d910ad 0x27f40018941086a 0x17644fc885680a7) (w 0x27f4001843500fe 0x11fc1cc811b00a6 0x4240758c0d08ba 0x42459c80c9060e))) (q (q (w 0x125c0378afa80a7 0x101c1e7843f0862 0x174c4b34109861e 0x76c5bf852307e2) (w 0x42611c8109035a 0x4f40b081db1afd 0xf3c21f810909fe 0x3ac1cc830f080e)) (q (w 0x416029849d020a 0x41422e83c307b9 0x14c24e80c90062 0x7fc2318a9e820b) (w 0x4141018201093a 0x8e406480530062 0x46e33887468213 0x7dc1cc839f179a))))) (q (q (q (w 0x14c01881050212 0x22cc48340318192 0x324019811e80a7 0x35bc45f41058062) (w 0x8862ec87ac8213 0x10ba124c4af133d 0x324595843305be 0x139a15fc105093a)) (q (w 0x634064808d10c6 0x41424e810b057e 0x113415b809485bf 0x1abc28488a2860f) (w 0x16cc0cf89a907ee 0x20a441381850efe 0x7cc0ff81f70402 0xb7c1838c7d011a))) (q (q (w 0x1274064843f01d6 0x1bc082810b057e 0xadc10141858472 0x42c22680c9030a) (w 0x12742198105093a 0x1b5408c4185820a 0xc40648185057f 0xafa0c2c1050936)) (q (w 0x41424d80c90062 0xb7e1cd818c857f 0x20b20c6c2850319 0x20a44d4881f0a12) (w 0xb7c0c680031462 0x31b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,139104932995288),(7,15705309280),(8,657604719695413264),(9,76473745596112928889045173),(12,164713615011425913620837435368292778909710),(16,14362787926),(17,14564114486),(19,16711606407),(20,65289890366482862352572564),(22,129758144094347),(23,9335174030110500823154),(24,116010758946967),(25,1237127),(26,47688082829932397457917331615655370778),(28,65289410570967669760229511),(29,12214255649),(33,1139547609687883890),(34,567608602161276513951392656056229189337105),(39,126035128903319903525101618),(40,170159794802573447013452860155303324549146),(41,9298276029016866521177),(43,1020138760306157779444352876576),(46,129207784136843),(48,1400971),(49,11843327642267988451354),(50,12618117929805699014681),(61,13651113095330942828587),(64,1121520014421336178),(65,6494042131851751071879),(76,86446239720617418101612566),(81,123709487775768),(82,1058470171944370350),(86,123709554925713),(89,29233222134314316329596796922178171858345584148490),(91,1139547610225057952),(94,282270278373146871828672757766),(95,2028471242300489109506482273075206),(97,126035128862779262621941786),(103,118761685672083),(104,64987511238522682488291475),(105,9335174030106943537182),(106,1139544862318485692),(107,8892344074953620176926),(110,1026942225236975816),(111,64383048328715367900954771),(112,123707273224246),(115,129207314342035),(116,121508719665298),(118,720663361889681553),(119,27808651527870649867649038),(130,117661905436823),(132,16107913306),(134,16926990841650492131713038),(136,8855405529915917942896),(138,3514711),(139,981902928548782195),(141,1053937980115337350),(145,1589839395187032124),(148,114859759342610678389628960),(149,842203918724415505),(150,8744319691473243471904),(151,8744553896798023278624),(152,9187564034978299166872),(155,7416487435122425118868),(157,1098993768202395762),(160,16980386008),(161,136905372827849),(168,122407096840672632358789126),(169,139104395567159),(170,1121515066619011186),(171,139104932937830),(180,986406528108871734),(182,2535600816705977789725482202652727),(184,247724370334834713),(186,282270278373169389826809610246),(191,117570471175457090184601610),(192,123154966372385),(193,5030592235064979864893300176011296),(194,71032657025605213741047922),(195,123156980432929),(196,986407080079990898),(198,2810213797662164388301507066397145096821923862),(200,8117481711128026448011),(202,4464634540573118095392),(215,16980386013),(223,123155772538913),(225,129207313866835),(226,1008908581581832225),(227,132503030833198),(228,123155772129313),(230,14832738502),(237,10604478497),(246,2089335797133432116889645822042122),(247,9335038905074752634913),(248,132503634829457),(249,94018043199622),(250,98416089710726),(251,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,99515601338502),(258,132506990256174),(259,100614307520609),(260,123709487783969),(261,9298276029017134923869),(262,68917110632761708053446770),(263,5801393134317497642352485331558432),(264,194620672491619),(265,1072108970797892674968132771862),(268,5608057922228349820951),(270,10847144907794660253702),(271,37782289436121743336136726),(272,9297861653859475382294),(273,136905372541104),(277,117570471193471488694116358),(279,117269494288329120636485649),(281,1121521666641985696),(282,1020159315624173911803374821408),(283,9187505493132287672477),(284,229),(286,139104396075177),(287,1139547609419292786),(288,70427898814747242390536340),(292,299610809352798466245982240800),(294,1139547061341495496),(295,10994736881380184383498),(298,129207784300683),(299,1139547611030290645),(300,1085496716571394186),(301,1917087),(302,1053944578930204810),(305,2332739577330310856679650824142879),(306,15237528551280588808230),(307,139104865886413),(308,4464621025927757226016),(309,1121521666641625245),(311,1414190210337841178),(313,270246216292581401),(314,626472622171607639805522198643),(315,1139543212647899307),(316,139103321661585),(317,8264852994036614610977),(318,623988277582909994478114914452),(319,1139547609687761010),(320,15772377103),(321,122406174417886809864421391),(327,4612095878432226017311),(330,792375319070627035314632597536),(331,8670987648567677878433),(332,11879440430),(333,950361788171845811),(335,129207784661131),(340,8264852994036950155297),(342,15089945614031377539106),(344,93696068076206599713513494),(346,1139527816330846322),(347,118211728687243),(348,963870386419859479),(351,116009081176215),(352,139103321718941),(353,9335137998014611046544),(357,1121528812594921645),(360,2312442299146564760276648040136722),(361,11289920815357093109778),(362,60149335686491133622616095),(363,12987052816778589241376),(364,111610229211183),(365,13490045063),(366,100617327632498),(368,837769598330101906),(369,1032479775902164654429017956383),(370,103670001262959567227519008),(371,111612108357766),(373,1116992773749678110),(375,9298280541962477576307),(377,9187564045425471832269),(378,14020966716625668972576),(379,96723216208173269390852128),(383,1058466323049455763),(384,37783101264017565484982304),(386,7969808679346279465096),(388,626468692683033505402126442611),(390,9187564041576107311280),(391,14362820694),(397,71633467020665991259979826),(402,102266997989522),(403,9187451444438664429682),(404,1017931727581429874),(405,1589839391898402848),(411,11437526317883373985814),(413,65289410557456870878118033),(422,9187523502580377649304),(424,136351858475160),(425,1441182670238515217),(427,247724369865023502),(433,9335174026812032729202),(435,129207784546474),(437,1008906378531954727),(450,2515266397298923014271456770277404),(453,128652659474566),(454,1139535512979595432),(458,940939013525403961419945697309),(459,75264635300050911911919730),(468,1062978718233125037),(469,15101296673),(477,12618090910408166268950),(478,132506923385005),(479,14794739153262386675778),(484,136355616891085),(485,1139531116678127770),(489,1139547609688113266),(491,1139543211507392713),(495,8043618172539943247899),(502,27808651527870649867649046),(506,837755300987322429),(508,1486246156249423882),(512,1139539913509396685),(517,8670960626972531286130),(526,2535548817783202240660741470543901),(533,129207314882761),(541,34155733486825529103613969),(542,95667310641286),(544,8892109854235006476430),(547,12470404365078758055954),(548,282280555275775397087943393298),(550,118211795902578),(552,120410819158130),(553,5903674262249538740366),(554,120410953375858),(556,118211661160562),(557,120410684416114),(559,963886882650996851),(560,1103501769634365555),(561,981902380672106611),(563,118211057410183),(564,16617236399593237087901235419493253126),(566,968391028141899890),(568,931043344219167655751412285492),(569,76473745596098084139671666),(576,309521584070549423609117614102),(577,1117025214444290246),(580,972895731106373811),(583,3547447),(584,60149298811020685395771418),(592,123709823328401),(601,1058466323385147527),(607,1966314),(608,9335137994166656245975),(618,76473229087284363451900019),(619,75263491412736369298186390),(624,9335169526511544369340),(625,86441553675610017862246425),(626,37782326473739374294351901),(627,131951194357894),(628,542278794823679445675146977338),(636,990912328974811250),(649,64470093344386203849763572554420977681),(651,1441218405239021600),(652,123155906347041),(659,66196547657538609962229900),(663,15201202550773159034905),(664,1026944424931295389),(666,1116992773615460380),(670,1531950),(672,1058470171944501423),(675,37783211944481459865616416),(676,124259378307186),(680,1013431425616298014),(683,1139534415279685789),(686,1441182120080048145),(687,9298276025712023183453),(688,1917155),(689,1859699),(691,277330306866150144393750085666),(694,76170370127762595548356640),(697,9298140900133565751328),(699,118761685704839),(701,4650049758758457268843672161872494016852082710),(706,716158662482206859),(707,2454431560583041301546289728946210),(709,10588822942266880737311),(710,13282160193960348811304),(713,1080966175619784763),(714,1121515067961319577),(715,76171514195253017416630387),(716,136355079848104),(720,567611759483417171079223152980776848670737),(724,247725469376651278),(728,12617969311018801094687),(732,13429734148749316948012),(740,16643981359),(741,1135039612953886941),(742,9298240006262598221958),(749,1058471271456252108),(754,4464621025927824343072),(756,856725235101792191927217176635),(764,1139531116610953331),(766,86871888371745),(768,16644915320),(770,134705409843314),(771,26297162157928485549760526),(772,8043492053601925586976),(773,124808731189362),(774,1139547610090717298),(775,134155586650226),(776,134154512908402),(777,16107618358),(778,1008889886260535383),(781,13872496542212319518776),(783,37783174879837282938126358),(785,13724918087124272185396),(786,188030850195478),(787,139104933027954),(788,136905641074802),(789,981868287690743863),(791,139104664068210),(795,9298240006267967594643),(796,136351186878518),(797,8412728729038447386839),(798,708177872841491411418101317646),(806,7890565457472423925014783756255249),(807,1026944424528289937),(808,132506252083360),(810,626472923923384140555722621042),(815,1425511),(821,16107421726),(824,1425515),(829,14351864145614343323654),(831,26296202859679909463449626),(832,163421989087055435124835434502),(833,14315123789751604543522),(834,2312442300355490579888528234397714),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,9664602161),(839,3481903),(840,3514655),(841,3547451),(842,37782916774058281973399612),(843,14630469679),(844,837768498281513018),(848,3449113),(849,3514649),(850,3547417),(851,3416349),(852,14020088509750865256508),(853,3547421),(854,990912325082046578),(858,1121530462063755417),(859,3547423),(860,2271877479334687806636249575604240),(861,16912449583),(863,10469367836),(864,15237960912789815353375),(865,1121530461929537689),(866,3186983),(868,96723215838844014482128951),(869,262473513392659557448776220682),(871,123155503128600),(872,3383599),(873,3383607),(874,14497276039),(875,309519770017737215563647942678),(876,3186995),(877,37782510941183409924735008),(878,136905372278929),(879,3514715),(880,136351656902713),(881,3449143),(884,3383611),(885,3416379),(888,1711498158918041660),(889,9150404784419448447030),(890,711649014735487006),(895,3547457),(896,132506923581645),(897,76170591763467142023053466),(898,14647165200672710262850),(899,8043618171432042995739),(900,85772108693537),(901,14942313105852063088706),(902,123314123386405015691821122),(903,80273610948710),(904,1085496717980688557),(905,123155906756641),(906,8670987639222433071242),(907,7018003432872599576236663391862794),(909,1499182),(910,3187027),(911,11437526291493953937430),(912,1139547609419415666),(915,37783211994004011390222378),(917,1080944184179867760),(918,11437373169657520209951),(919,2515308503280075497729613917339700),(920,1026919682631098536),(924,72842392727668087144579101),(928,1139547608681250930),(929,1116991675178483832),(931,1053922586415644778),(932,37782510941179011878223904),(935,1121530462130839705),(936,108863329386635),(938,277331515939561726010775109666),(940,12282167320),(941,9298276038364058181832),(942,75264044954694361174982770),(943,11179118752074287013902),(944,1139547609419391129),(945,3416435),(946,139103993176234),(948,14362001441),(951,37783211944481457986469920),(961,14429569159),(966,4612172457768638611488),(967,86871620321313),(968,86871888756769),(970,32947139632030936394186758),(971,34760011924705551143452694),(975,1116992772810154000),(978,1013396787240902687),(982,76168082668447059975331862),(985,1017933926738837618),(987,121510330515570),(988,1013393482733314071),(992,9298140884736309698590),(999,8855446079355061403737),(1003,1139534415481421978),(1007,1135039057962598461),(1010,8043618185727237677083),(1014,96723363809133163582980128),(1018,1058457525076836406),(1027,1121520016703012947),(1029,37783396492986988307603485),(1031,1080950782457413665),(1034,544988887400284185),(1035,9335169526511074705608),(1037,819735405792378934),(1039,837749804301860922),(1040,8855419025868774957083),(1041,10588701346725672255514),(1043,981864992377716826),(1044,1008886590141939808),(1048,12214255663),(1050,128655074705455),(1051,9298167939323516395550),(1052,14698594509),(1054,123615100291544634567647238),(1056,5821678020403071053908916688052250),(1058,1441220608355901472),(1060,36573585126071830688751648),(1061,206716307021912),(1062,122407096840658888262115334),(1063,132506990256273),(1064,1026944424595751069),(1066,37783396492985339040170016),(1067,5829819701717679595542),(1068,1139547609016713330),(1069,136351723864161),(1070,14905419600110645796898),(1073,74962293205176722878677106),(1081,1085491216999776401),(1085,9150593984536695742522),(1089,136905372278830),(1091,15704997946),(1093,517286689366230118061172669833153459150879),(1101,2535585955985303143781221217329166),(1104,8043744286519219970071),(1106,17833389977390941477224462),(1107,12987485177736650776608),(1109,517249969260297448407461202620828797698114),(1111,13288988817),(1112,16926990828139693249576974),(1116,277331515939561726011110653986),(1120,12987052816778924843040),(1126,72846488039973085749116960),(1132,1053941280395296874),(1134,9150296712869919252510),(1135,136355617013960),(1136,9335174030110702100684),(1140,129206375014545),(1143,11585118278274758623263),(1147,1058470170803470504),(1149,16913350780),(1150,4543710409148386094868209466605594),(1153,13557293201),(1154,94909974516707936260407322),(1157,9597493264),(1158,1966254),(1159,3383583),(1160,2629919),(1161,52174531574135881641439197620817240110),(1162,1117015863091576921),(1163,15839617163),(1164,2213820975621899239441),(1165,9150666047626010296409),(1166,10551947470165694996502),(1167,15704965174),(1168,131953140301878),(1169,2535548817784198423396314847182882),(1170,2066251526631850197006),(1171,3449209),(1172,3088705),(1173,8892393559568301883424),(1174,8264979067335235330075),(1175,16107962464),(1176,1026940026482163865),(1177,842271545871089778),(1178,36574286124867380446691360),(1179,136128400686889749762659555718424179056646),(1180,10604126238),(1181,981886980193509403),(1182,2892063),(1183,131951999377438),(1185,120960977551507),(1186,34758831188952601950732314),(1187,55617266144289887205113992),(1188,10603585566),(1189,129207382008018),(1190,13288792199),(1191,16643981425),(1192,16644964472),(1193,8855419025868775497821),(1194,86441553801713007995387935),(1195,86441775180671684450902047),(1196,1080949679992578107),(1198,16107651130),(1199,8412683683694915035271),(1200,1966187),(1201,10551947470165694996494),(1202,10551974509357457203214),(1203,123155906691105),(1204,986406529451376754),(1205,1396182408629731366),(1207,837771247731761298),(1208,10551974489564368805902),(1209,1121515068766748853),(1210,2629947),(1211,1445688469694595114),(1212,37782510797050629058805791),(1213,139104396075240),(1214,1121523864993988761),(1215,1139547610761887858),(1216,2213825479221526577166),(1217,125359426347161),(1218,15771771019),(1219,1139540463198052466),(1221,3514721),(1222,8043753311868605218931),(1223,1445708812874547232),(1224,123155772473377),(1225,309517654212945806846964482062),(1226,29319845686869884500394006),(1228,37783396492986987569217565),(1229,1139534964968824946),(1230,3383643),(1232,2842939),(1233,2580767),(1234,37783138157505163081015310),(1235,55616380669045303061651592),(1236,1134987379708313724),(1237,123157047541793),(1238,37783211921946417352228890),(1239,76472970792329436978536602),(1240,3579082729847909646368),(1241,1026944424796692625),(1243,819754099772031030),(1244,2029358041783033077782),(1245,13872496536165609562167),(1246,12654984380961251581974),(1247,1292563883072208918),(1248,76473745654662473360932978),(1249,3449175),(1250,1292580927314640918),(1251,26599578080260235488083990),(1252,3383639),(1253,1135030259721445407),(1254,2547999),(1255,9150404814659709632569),(1256,1139536064883155144),(1257,9150593984536427307062),(1258,1589819052812550214),(1259,3416445),(1260,9597673518),(1261,1117015865104793657),(1262,14315123807345938333762),(1263,15101263905),(1264,1139547610090455154),(1265,3416411),(1266,1026944420635943057),(1267,14430052494),(1268,12765664863547799822362),(1271,1080966175620202557),(1272,284753715345052498618726211606),(1273,981847947531182163),(1274,9664061456),(1275,138550948626493),(1276,102265051201597),(1277,9335169526510470668403),(1279,2066251526631850164238),(1280,12618482736770088370263),(1281,124259109585010),(1282,1139544861915750605),(1283,118211795427475),(1284,16108044391),(1285,837756402579324955),(1286,972895729294139506),(1287,4543650976843788991229304192106526),(1288,13557424267),(1289,125359426314385),(1290,128657894260832),(1291,1121515066753458290),(1293,3383667),(1295,833263249520951440),(1296,4612208495361817772064),(1297,4612208486565724749856),(1298,7969898772231695442056),(1299,1135039612953886924),(1300,12987070831177367224352),(1301,1080962878159519856),(1302,86441553801710807428620317),(1303,1080950781652107297),(1304,129205905252491),(1305,13872496542762679066649),(1306,9298275992726473170974),(1307,16175169585),(1308,13651153631026661179442),(1309,8265127720761850642528),(1310,14362935435),(1312,981904030141407378),(1313,986399381619105906),(1314,837769590141820953),(1319,1139543212648317098),(1320,1666466560019808306),(1321,12765556771658043711519),(1322,1139544862318485724),(1323,13651108582383788974135),(1324,9335079442422691348680),(1325,9298212975316300472413),(1326,139102986346675),(1327,68916704763853643288092819),(1328,11585073225236054728730),(1329,4464580488581496635424),(1331,139104395583661),(1332,981903480452620403),(1333,32039338462675541940060166),(1334,129207314825370),(1335,1085497268340605103),(1336,131953073455153),(1337,8412728725738905321619),(1338,118761685852310),(1339,123709488177302),(1340,128653061840920),(1341,1026944424528674966),(1342,9335169523761758806131),(1343,1139531664151781490),(1344,8412710711340798935190),(1345,13557424287),(1346,14430060745),(1347,5131994359914411246737366922297366),(1348,1026944424662982860),(1350,1121521666642092236),(1351,8892389114799929794740),(1352,68916926151810173283926151),(1354,1026944424931451080),(1355,13872496542762007986201),(1356,8412701704141543784598),(1357,9335137998015148269772),(1358,13288988831),(1359,68916815462319288170643570),(1361,986407080079573106),(1362,5756041752418271895585),(1363,1121516168412733555),(1364,15772377286),(1365,9298140900131283918875),(1366,118211594494102),(1367,119861331779735),(1368,542265495569847111220554637345),(1370,10551929440923711389721),(1371,15704719384),(1372,1418651476888338446),(1373,37781108803954884980383758),(1374,1292566082363932698),(1375,1121520016703504534),(1377,26296202859679909463449614),(1378,1441220603993653277),(1380,27808651491856696322809878),(1381,1026944424662892697),(1382,16174678121),(1383,16174096433),(1384,13873036977466138624049),(1385,15201202550773226143769),(1386,29319698112917294823981078),(1387,10551803340134145040406),(1388,9150666047630171045977),(1389,12765709902292852490266),(1390,13557260427),(1391,1269899),(1392,29319845736440269612998687),(1393,29319845736440270149648410),(1396,139103993348301),(1398,1396214294534086678),(1399,10551974491763392094230),(1400,16926990841650492131721238),(1402,37782916796576828322414617),(1403,10551929453568162258970),(1407,26599578080272879938953242),(1409,1654799),(1412,14362951880),(1414,9298239943588489093232),(1415,517249969341432039186687935647780430217282),(1416,10551947455322220896270),(1417,1139547610761625714),(1418,75264635363107906382389448),(1419,136904298954967),(1420,15101239456),(1421,29319845736435871566487583),(1422,15101296729),(1423,36574286124867380379582496),(1424,14362935371),(1426,15772336333),(1428,1058469622188753101),(1429,14429593735),(1430,12765561280205473407007),(1431,139104396075184),(1432,132506990280809),(1433,1008927827197239452),(1434,1032495794575179479632694444058),(1435,1116994974383554617),(1436,14698463371),(1437,98416425255046),(1438,9150593986731289845789),(1439,1135039612953632910),(1440,981883686357368922),(1441,128657491853510),(1443,15089999657227509891106),(1444,1017933924591100018),(1445,1139528917520367730),(1446,981902926334189683),(1447,138548934918205),(1448,1441184319573041169),(1450,1966127),(1451,9150422813660022513722),(1452,1022612221130992629449635618845),(1453,1139531116342124698),(1454,8892393559566422835232),(1455,968361341193633816),(1456,9335169526510873321587),(1457,76473745596106880232661106),(1458,1288108110657085466),(1459,8855148803294063091727),(1460,37783396492986989851140125),(1461,129207784661162),(1462,1121520566325100658),(1463,8043600154838469697559),(1464,132506990272657),(1465,940939013525403965817992208413),(1466,2176968019871126495254),(1467,8080637785666051260531),(1468,120960977551387),(1469,284744042757759830836367278102),(1470,1139544860908806301),(1472,12765561280206010458189),(1473,129204025663563),(1475,1116994972370288697),(1476,277331515939597768003812868140),(1477,9298275989428407902297),(1478,10551929453568162258958),(1479,11437499272096421175334),(1480,119311441748110),(1481,10589516532345838239769),(1482,118207567044691),(1483,940931153109909574209830871072),(1484,12765709898993713274909),(1485,1017931725836279922),(1487,3579082729847909646365),(1488,8080642293663725174896),(1489,1139536064882999453),(1490,128107534688406),(1491,37783396492987537794793501),(1495,1441205211099496473),(1497,8412701696994047139994),(1498,963870386017198219),(1499,9298122867041077305433),(1503,282280554205729115229634494482),(1508,1085496717980950733),(1512,9335137998014275797193),(1513,10552181674938504306717),(1514,1163339),(1515,63475173277808086433841299),(1517,1053962173062168714),(1518,8412728703745720000657),(1519,1026944424864309452),(1520,1117024661197946937),(1521,129205905006731),(1522,128107467563142),(1523,119311374540934),(1524,11806479223651947700256),(1526,1026942225773822109),(1528,136901546647641),(1529,27506087995559712257204238),(1530,1026942225639629000),(1532,9298280541963685626060),(1533,4611951761044053114905),(1534,1121521666105204940),(1535,1121521666105114777),(1537,1441220604195176480),(1539,1441220604195110944),(1540,139103322202328),(1541,139104060145757),(1542,995415378779332754),(1544,1139539913509036205),(1546,1121528812863414441),(1547,15772377230),(1549,8264979100320718872634),(1551,1860004240370647054),(1552,123708816752797),(1553,15771885707),(1554,564565645203929936007949082760),(1556,10551785325185745502233),(1559,120410079993883),(1560,8412728729038313152669),(1561,1121528813467689177),(1564,1135028616763613340),(1566,8892141388779454971934),(1568,14564376778),(1569,129207314858184),(1570,15772262542),(1571,11678236702),(1572,1085496717980590253),(1573,990912328102027403),(1574,80274080784414),(1575,8892141388778314014750),(1577,16912449649),(1578,15772262598),(1579,1139547610761617589),(1580,15704768542),(1581,75263159357832243644145800),(1583,8670987639219748421766),(1584,16913399932),(1587,1139539913106628796),(1588,123709756276893),(1589,1026944424528674976),(1592,123709823377553),(1594,129207314538641),(1595,1121530462734835865),(1596,1966239),(1597,13490184327),(1599,7896044216647773003834),(1601,6715326496793754263686),(1602,124806650757288),(1604,9150566931049000927325),(1607,11437499272096421175318),(1608,252227419736555537),(1609,1916975),(1611,819742000445841431),(1612,11585046203638290464813),(1616,7896044219949998620695),(1617,9187564041576979849416),(1618,98967590600806),(1620,11437373169657520111647),(1622,11843201538727830872090),(1623,1441184869798633497),(1624,968367938397724810),(1625,2312442301262406305528384630046738),(1627,15033172015),(1628,981870487519322139),(1630,86871619977249),(1631,65289927304997659861041304),(1632,123708548309145),(1633,2892057),(1634,8855148809893817745441),(1635,15704752156),(1636,15705260122),(1637,1062978718233141423),(1638,14905473674646081077292),(1639,123315045737123898500644930),(1643,10552181674940316254239),(1644,11584825526706189361181),(1645,132506923409578),(1646,129207382007955),(1648,37782289436121743336136718),(1651,981871590654828571),(1652,15772377223),(1653,14698004619),(1654,14698029195),(1657,123709554942105),(1658,68006689561807807534530592),(1659,86868264493089),(1661,7416311777693990502540),(1662,1966263),(1664,1917111),(1665,12482723887),(1666,7708093146764150929878369727389722),(1667,132506923163821),(1668,14631231578),(1670,7896102763995906252934),(1671,123709487841433),(1673,64684873982270451391561862),(1674,132506990493897),(1675,1085497268340744393),(1679,14430052491),(1681,74962293205221808694591703),(1682,118761685377159),(1685,129207314423967),(1686,1080980472493310064),(1688,27808651527885493341773846),(1689,1053965468711075873),(1691,86871888822305),(1692,6752071330962855952415),(1696,75264524651112766155096154),(1699,1302574),(1700,12986944724889504055321),(1701,123155906789409),(1702,16926990787607296603275286),(1704,1010272715659251607974130942004),(1705,981870487184031777),(1706,1134992876326101023),(1710,10551803340134145040398),(1712,11437499272096353927190),(1716,128655075106870),(1718,2213861508018545573910),(1720,1026944424930967694),(1724,8855419042361449373723),(1725,284752808613717738307371589654),(1726,9335174030111171969228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c51886970005 0x1024273418d831a 0x102421742df885e 0xb7a0c6c18d0dea) (w 0x42c4b3818d14aa 0x32423080eb057e 0x12740c2898d08f6 0x139a0c6c1050936)) (q (w 0xdc434a42bf94aa 0x16cc1b785b507ee 0x34c409e881f0b5a 0xafc4d4850907da) (w 0x7dc59d8829104e 0x3ac0858cb10dea 0x11ec0648461087e 0x126c24e8185131a))) (q (q (w 0x2cac08c4185820a 0x4140648031030a 0x42c13d4185831a 0x1c4c0648105030a) (w 0x12740c68be3030a 0x41424e8aa9020a 0x41424e842e830b 0x324019838a831b)) (q (w 0x6360c2818d080e 0x26341e381851685 0x634082849b093a 0x127422682b6831b) (w 0xe2a0c6c18d020a 0x6340c2849d129a 0xe2a0c2c0c9020a 0x127421980c90056)))) (q (q (q (w 0xe6c40f418d820a 0x6b40f18bf3012a 0x10bc41383f718d6 0x127421f8aa918aa) (w 0xc408c806f020a 0x6140c6802b0dea 0x127421982390192 0x12743a84031820a)) (q (w 0x10ca04ac1050062 0x12740188095011a 0x2a545204031820a 0x764660855b0ab2) (w 0x25611c80c9023a 0x12742ad81a10865 0x252082c0310936 0xe8401881050066))) (q (q (w 0x32dc00140958062 0x4661d08030820b 0x4120c2c4f31819 0xcc08e41058746) (w 0xb9a08ec1190192 0x127408980c9153a 0x10ca089c031023a 0xe8c21e411d893a)) (q (w 0xf1c1fd845c831b 0x21fc0a284f08343 0x2a7a0a2c8b50fc6 0x118c10081ff0406) (w 0x40c06484050812 0x8e40188113020e 0x23e4285824883b3 0x285433888bd0fd2))))) (q (q (q (q (w 0x78c2b0839683c7 0xe741d181a30322 0x1174206847f08fa 0x25421f8aaf08c6) (w 0x61408c802107ee 0xc408981070342 0x46a0c2c1d90192 0x7640c284070746)) (q (w 0xc406481130206 0xc40d484308207 0x46e08184308227 0x7dc47b867111b1) (w 0x22c10081ff0406 0x32408d802b0126 0x82015c1030062 0x3ac1e7849d092e))) (q (q (w 0xe8c32f4103887e 0x32438780310237 0x4745da41858066 0xc40c2808b0232) (w 0x44e2038112823b 0x51433885e91aa5 0xe7439181c513c6 0xfdc0c883a30206)) (q (w 0x11fc61184310866 0x41c089845d181a 0x10fc0c2808b023a 0x6b404a80310192) (w 0x25f2015c1190056 0x8e454740318b22 0x32611c83cc812b 0x29ea081c2391261)))) (q (q (q (w 0x8e44e841138472 0x47611c8a5e8233 0x2a220a2c23912bd 0x8e458a41858472) (w 0x68611c8a8c8323 0x220d1c2391595 0x8e45fe40098472 0x71611c8a9a8353)) (q (w 0x2da0ecc23917d9 0x8e45ff40b78472 0x80611c885083c7 0x2e8a124c2391531) (w 0x8e452c42b78472 0xb7e11c8bf4857f 0x2a0206ec23901b9 0x8e454842e78472))) (q (q (w 0xc2e11c8472860f 0x9aa11bc239046d 0x8e44f2426b8472 0xda611c8730869f) (w 0x205a1c3c2391765 0x8e426043938472 0xf1611c8a72872f 0x348a1e3c239135d)) (q (w 0x8e454a43cd8472 0xfee11c8c3087e3 0x2a7a1ffc2390a61 0x8e44c144138472) (w 0x10f611c8b62884b 0x284a22ec23918d5 0x8e46be44618472 0x11ce11c84d488c7)))))) (q (q (q (q (q (w 0x328a23ac23911c1 0x8e418644798472 0x11fe11c8bdc861b 0x193a179c23905e5) (w 0x8e432a448d8472 0x127611c8d708937 0x26ca260c2390bb5 0x8e43ae44d38472)) (q (w 0x8ce11c823289ab 0xc22009c2390025 0x8e45ef43098472 0x137e11c8c2489b3) (w 0x18ea106c2390419 0x3d438f42398472 0x13ce30b861089e3 0x13d60d980fb16e9))) (q (q (w 0x10640928937024d 0x339c1bd804489ef 0x2f9a1cac511072a 0xe8c3fe44998932) (w 0xd661ac872c89fb 0x21e2292c39b10f1 0x2cba294c39b1806 0xcd4298c3b10542)) (q (w 0xedc1dc8a568a73 0xedc1da8a528a77 0x252c54281d8876b 0x225a2b2c455080a) (w 0x2554449456f8baa 0x1bc1cd8c1710f2 0xece1db83b30c0e 0x21e41da8c171125)))) (q (q (q (w 0x1e721dbc7fd0736 0xecc1db8089037a 0x1ca439186b713c6 0xe8c3fe80fb0c4a) (w 0x2cbc44f43b39122 0x6f41d885290542 0x1cd437f81f10f3a 0xede43c87fd076a)) (q (w 0x9640b780c505cd 0x1594536894b15be 0xedc449852988aa 0xece1d983a30736) (w 0x15021dbc29d0b65 0xed427e4541880a 0x1d9c36f85411126 0x14941d985630a76))) (q (q (w 0xed62ec88468767 0x22521d9c8950766 0xe6c42344fd8bb2 0xccc3df452589fa) (w 0x150619a889c8a77 0x158c166831b0b59 0xc6e32b86170c52 0xc6c128897306d1)) (q (w 0xde432c858f0192 0x21e41d9832d0772 0xeca128c1e30a4a 0x1644128431b8a82) (w 0x118c0f1889f0cb2 0x14ec1d9832d0636 0xff453742518766 0x22541da82510b7a))))) (q (q (q (q (w 0x622128c8950ade 0x115420282bf0856 0xafe04887828313 0x94444c85d11129) (w 0xc6e2df83a884a3 0xef460a8a171909 0xece4538b968753 0x211a1dac37719b1)) (q (w 0x944430839f09fa 0xee6334855284a3 0x322215c3fd0191 0x115c12444fd8c6a) (w 0x149622580c88493 0x14ee27f894302dd 0x1e0a2a0c4591559 0x10144b4408f811e))) (q (q (w 0x37e22780de8adf 0x66a292c52505cd 0x11c0ba4571957a 0x2bdc5c683231952) (w 0x5d612886b7091e 0x1ef22d1c14f0ae1 0x1bfc36d83b1148a 0x10ea2e1ca290e8a)) (q (w 0x1414397443b83a2 0x204a2e2c2510a0e 0x2ca40c245c78372 0xd4a205c4550816) (w 0x2fa444443538396 0x174e480887111fe 0x114a2ebc44d0945 0x188c45541d383a6)))) (q (q (q (w 0x153451483e30956 0x1abc48789d70e76 0x2402229c2510a12 0x1854454430b8616) (w 0x202420e87e68bb7 0x231c47988d31056 0x1f7c4c9441d84a2 0x178e480880d101e)) (q (w 0xbd4210c4210ea9 0x20cc2f185e982fa 0x1abc4eb86a70fbe 0x1fac4808ac5045a) (w 0x67448786f70fda 0x1fb42f1826d101a 0x20340ce890f0dee 0x9c43438ccc84db))) (q (q (w 0x2ec00d84150096 0x2e64277817d0cce 0x267435389d70336 0x144437b86f9121e) (w 0x2ec3ca427184a2 0x2ee2888b9909de 0x267435587810bd1 0x2ee28880bb0e6a)) (q (w 0x13bc058841714d5 0x1aac4ce817d02f6 0x2ec333878b0f02 0x108433340b18a22) (w 0x1a9c4eb817d05ea 0x1dc058819b0d5e 0xe6c00182a300f2 0x9c456287ed045a))))))) (q (q (q (q (q (q (w 0x24043ef851104da 0x1fac406859b1066 0x9e43d54077917e 0x33140da81b11196) (w 0x9ca058c7eb101a 0x1bc55c40bb93de 0x16cc121843106c2 0x12fc31b84050162)) (q (w 0x594406815d027a 0x21c40b58889059a 0x1582058c56319fa 0x32e06587b3182e) (w 0x2bdc2b885a10d5d 0x15041bd88ad01f6 0x31d41f889010f56 0x2034062813d0a42))) (q (q (w 0x21c43f5816b1112 0x23b42ec890d19fa 0x12fc066894b0a06 0x5940ae80b103b6) (w 0x236c419803482f7 0x22b20dac2511196 0x357457b806f0196 0x252c281817b036a)) (q (w 0x21c405881db097e 0x2034066813d19fa 0x1fac0b5888902ca 0x193411740b182ba) (w 0x29b425f416b84a2 0x6d622d80b102f7 0x191a151c7530b19 0xf5408e437b97c2)))) (q (q (q (w 0x180c2be88ec823b 0x2e3430386af0ec6 0x22b421f81b5145e 0x105e1d1880d08ae) (w 0x224210cc17097d 0x1bc2104417882e 0x222220bc921082e 0x21c416684218736)) (q (w 0x6d60da8417073e 0xb5660b82d51551 0x2c40bd81b51219 0x3c40dc861e8163) (w 0x268c1da417b8666 0x75c07641b595de 0x75e26d83fe81db 0xd4a1dac5590ab6))) (q (q (w 0xff425f43538666 0x263c60144178862 0x132c25145418a12 0x1636456810108b2) (w 0x168628b89111719 0x156224ec49d0ab1 0x160400c41d783ae 0x23fc456806509e2)) (q (w 0x6dc0bb823707f6 0x1ac437189c30ab2 0x1f343dc81b7033e 0x2243d5855b03ae) (w 0x2034486849d00de 0x3cc6b6401998f2 0x23fc45683790682 0x14dc11b83fb1202))))) (q (q (q (q (w 0x35e444481b90ab2 0x203400c88710732 0x1f342ad80b118f2 0x246438d4019876a) (w 0x31e44068379036f 0x240429b827e83af 0x28ac4448d7903ae 0x2c41a183450732)) (q (w 0x1eac0d68c79101a 0x9ca0ebc01903c2 0x19d46bc827f86e2 0x1f3429b862716fa) (w 0x35e45fd434383be 0x24041cd83459112 0x1ee464880030686 0x203405881d710e2))) (q (q (w 0x1eac0ef87cd18f2 0x75e196801903c2 0xc53880751249 0xe646bc8343873e) (w 0x2c419681d706a2 0x77c0d68c79101a 0x75e00c81e10f56 0x1f3447f83410685)) (q (w 0x31e44068d790f56 0xde418543438162 0xd0c0db830b86e2 0x203405888891af2) (w 0x1eac0ef81ad18f2 0xe640eb801903c2 0x1f34199812a8687 0x21c43dc81e10f56)))) (q (q (q (w 0x203400c81df0686 0x2c74323435198f2 0x23fc1dac6750c2e 0xdc41858537124e) (w 0x138c13989010d62 0xd444448d79068a 0x75c1a188710666 0x640d681df0f9a)) (q (w 0x31e440680b1117e 0x22fc69c888883af 0x2d9c492430b901a 0xd0e406800314e2) (w 0x1dc41608b0d06f5 0x23fc22185b11392 0x12a426584dd115a 0x31e440680b1117e))) (q (q (w 0x77c0eb8cfd10e2 0x2dea160c1df0ab6 0x1eaa1a8c8891af2 0xccc1a881e10256) (w 0x1ee400c81ad0f9a 0x75c67e88710582 0x660588c79101a 0xe6c444895914c1)) (q (w 0x31e440680191042 0x66c35786eb0162 0x203405880191042 0x64407890d18f2) (w 0x132c2a9412b98f2 0x3ec45687b9035e 0x75e63c880d0256 0x202c272880711fd)))))) (q (q (q (q (q (w 0x24042108511059a 0x3ec45680eb117e 0x643f5890d03ae 0x31e4406812b0162) (w 0x2404407830a8257 0x21c41cc80b118f2 0x5f20ebc0190256 0x2d9c38d409b8136)) (q (w 0x3bc07987cd04f2 0x110c407880d07da 0x5f64f781b681df 0x20840958871101e) (w 0x9e43d580b10032 0x31e440680f30f9a 0x4ac438839903ae 0x270c58e83ba836f))) (q (q (w 0x140c0db819b0d62 0x203441088bf01de 0x4ac438880f0162 0x3be0eb8c790032) (w 0x75c0c28309097d 0xf120dbc0ef115a 0x22b400581110a66 0x75c095887101de)) (q (w 0x5f2077c1b70aa6 0x203400c88210732 0x1a12088c0b118f2 0xbb41bf86f70aba) (w 0x13d45788d6d121e 0x21c45f080fb145a 0x4440d888db1066 0x22b425087ab0362)))) (q (q (q (w 0x2bc2a984cb09ba 0x6441087eb117e 0x3bc0588c79101a 0x136c16f8c408223) (w 0xe7c5f0412b8916 0x23d406186f9158a 0x5f63ef89010fd6 0x1dc13682710ba5)) (q (w 0x1f7c0be859b073e 0x1fac45f88331202 0x6bc0ed880d1042 0x4440588503121a) (w 0x35b203bc01918f2 0x195c438832d01f6 0x2f4c218417d98ee 0x14fc3c584230d6e))) (q (q (w 0x5f430b86290cca 0x1fac45f89010fbe 0x6c609585031042 0x5f41a1839b13dd) (w 0x9e43908627065a 0x4ac41080770362 0x3bc088858d03b6 0x2c463c880d0032)) (q (w 0x21c41cd80ba80ef 0x1f34410890d073e 0x64058880d00ee 0x10fc42c401998f2) (w 0x22241ae85b1058a 0xf4c5be83710952 0x142448086270086 0x1bac45f850312a6))))) (q (q (q (q (w 0x1de35889c30d5e 0x89c21f8d310d09 0xeb41d8885905da 0x32a433f825f058a) (w 0x1c843b0832d1456 0x3ec46d8833047e 0x243c37b86b10dc6 0x7ec22940bb95ee)) (q (w 0x167c3ab876b0b72 0x2b6c2088b0f0e16 0x12b425580bb1202 0x152c4ca84a90f9e) (w 0x278c4eb873b00ee 0x236c57b86af121e 0x22b407d88cb117e 0x70403bc2510c7e))) (q (q (w 0x6446580b1015e 0x31e44068cfd10e2 0x28a417885c48177 0x249c39d86470a96) (w 0x19fc358890f07c2 0x3ec57b8aff15aa 0x236c5f081c101df 0x2b64088c8ff10e2)) (q (w 0x2c445f88ad0176 0x644658c79101a 0xf942e240bb99fa 0x19242a58a2905e2) (w 0x243c493873b0c8e 0x66c56a8af10d62 0xbe41ae88888257 0x18442e282c51266)))) (q (q (q (w 0x19242a7861707ca 0x1bac493873b0c8e 0x1c35786b1121e 0x2ec22c88db0016) (w 0x64465850911fe 0x105a0bec0b1117e 0x40c0be819d00de 0x1f3422c80eb0946)) (q (w 0x232c47f812b01e2 0x236c05888bf0032 0x33f44388c79101a 0x103c1fc417d8176) (w 0x1a2408189610e32 0x3e402584a30f9a 0x67427780eb01e2 0x1cec35b899d0336))) (q (q (w 0x20cc057854b0e8a 0x232c63c880d117e 0x6c612880b10032 0x21c40d88be102f9) (w 0x70467e80bb08b2 0x644658c79101a 0x6c608084a282fb 0x640be84a91236)) (q (w 0x13ba0bec0bb08b2 0x1abc22489e30822 0x14240cd83ed132a 0x24040dd84b70976) (w 0x31c08088590f9a 0x2bc25484a301d6 0x31e440688bf11b6 0x116424580191196)))))))) (q (q (q (q (q (q (q (w 0x31e0be80b10176 0x140c480827f0085 0x243c39d854b1452 0x6de0dd80f10336) (w 0x6dc3e684d10361 0x2ec22c817d018e 0x2c445f8cfd10e2 0x644658c79101a)) (q (w 0x31e12886868177 0x1c120bec2510d11 0x9441df41b184a2 0x75e128870a836f) (w 0x19ea0f0c25113b9 0x94442641fb84a2 0x9b6128883c847f 0x2e2213cc2510b0d))) (q (q (w 0x944667427f84a2 0xa0e12882828583 0x8aa0bfc25102fd 0x944455422b84a2) (w 0x2f612880bc85bf 0x11a20a8c25102a1 0x94405942ed84a2 0xbe6128870c8167)) (q (w 0x1a02117c251045d 0x94401a430984a2 0xc2e128864c806b 0x248a1a1c2510a25) (w 0x9440f6437b84a2 0x94612884f683db 0x1cec09281790a95 0x30a4358890f0d42)))) (q (q (q (w 0x70419980f104e6 0xdfe046872a82f3 0x1c1a0f8c39b03e1 0x6641ef439b82ee) (w 0xf162038adc877f 0x1afc681813f1149 0xf7e00181db188e 0xc343d182070f5d)) (q (w 0xfe600282a1054e 0x324c479812d0b5d 0xe641fc8d030bb2 0x14b4154800300c2) (w 0x23441c83df0a46 0x14676843100de 0x25a41d083990016 0x13fc281850108a2))) (q (q (w 0x2344864061880e 0x1861e2806119d6 0xa7a096c7a512cd 0x1860308d010ac6) (w 0x352c3c8847f1a6d 0x23467543c5835a 0x3ec4e28af687bf 0xbac507881087f3)) (q (w 0x2c00282a8881f 0x31a2154cceb0116 0x1e441548421835a 0xaa6675808b00fe) (w 0x10ba211c40709fd 0x181c30944498932 0xf3c21f80211292 0x1bc04582a91672))))) (q (q (q (q (w 0x1841ef800319d6 0xdbc074813688a7 0x182c0f283a5143e 0x289c2fa829f077a) (w 0x156c59c83ef08a6 0xf7c203845f0892 0xfc4291805900fe 0x108c290851f0a3a)) (q (w 0x184002800b023e 0x324a03fcceb0116 0xf7c001807f14da 0x101c21183f1150a) (w 0x158c14f8c9280ff 0xf7c001840712d2 0xf3c303883481d3 0x1bc1ef8003085e))) (q (q (w 0x18401082a919d6 0x101c280843f01d2 0x33ac04583df188e 0x274c4ea88c0823f) (w 0xf3c5f2865310ea 0x311c010842f05aa 0xa7c30284290982 0x140c08f80590b5e)) (q (w 0x2ddc280843f09fe 0xaa403f80e90016 0x1841ef8ceb0116 0x219a002c005080e) (w 0x47c623800505aa 0x3a40108501087e 0x33ac04582a900fe 0x2b741ef8061080e)))) (q (q (q (w 0x2946494005880e 0x337462f400b8006 0x250c00281f7000a 0xb3c0fd81e080b3) (w 0x832030c31f0c36 0xffc2aa407f9736 0x171c3e984cb1aaa 0x272c1e08813035a)) (q (w 0x2b4468408b9026 0x40c4098d550382 0x22e04585c70fa6 0x204c04581bd0f61) (w 0x16f448b82588117 0xcd41588646815b 0x8b41308bbe81d3 0x1f4c47787c2823f))) (q (q (w 0x6f64bb8c06826f 0x6e4465834f0f99 0x20344078a2f0382 0x28ac2ca80c8845b) (w 0x1caa12cc7610c62 0x4d409c80db006e 0x18c1d7413583ba 0xccc078835080c7)) (q (w 0xa7e02486ca83bb 0x1d940f182590cad 0x9662b18c110486 0xc3c07584d10269) (w 0x1bbc3488af70336 0x240412a825906c2 0x2224166837913de 0x7743e685631af2)))))) (q (q (q (q (q (w 0xaa61888be1065a 0x324020844f0e55 0xafc18488e90946 0x3ac07b84d1154e) (w 0x2bdc0cd801b061e 0x29843778691033a 0x35e444488330552 0x25c14281dd0f9a)) (q (w 0x23b4504831117c2 0x1bdc1d682ab0f56 0x67414580030dd2 0x18c53086ef0d22) (w 0x5fa00dcd791112 0x6c34186b900e2 0xeb41458331065e 0x1a4437b819d0336))) (q (q (w 0x298403186ef0dd2 0x35e4444883311b6 0x1c409a87aa8037 0x3ac0bf84d10082) (w 0x67457b819b061e 0x96448640419066 0x1abc37583610f9a 0xcc45f086830082)) (q (w 0xc4441988db065a 0x7743e68d79059a 0x24044f7837506e6 0x106444801b06f2) (w 0xf9c00a850705d9 0x49c092854b0a9e 0x11c37286a31316 0x6ec086831f15e2)))) (q (q (q (w 0x534128410d81e2 0x25c42a5854f002a 0x1a444c581270336 0x5607881bb0d46) (w 0x53428385fb15c5 0x1b640fd81b705a6 0x11dc06c869b0d3a 0x4941f58017016a)) (q (w 0x5e17881bb024e 0x141c1f280610179 0x152c2a7814d003a 0x243c3a2819b12e2) (w 0xbc400b869f0d4a 0x1b9451986490642 0x3c408680150ef2 0x1a0a00ac4bd0376))) (q (q (w 0x101402c401783f6 0xa05acce900c3 0x7442a189ab13ea 0x3f607e81d281b3) (w 0x27a2086cc8511ed 0x17fa092c35f1342 0x3c457841358aea 0x6ee1668339036f)) (q (w 0x94653089750a2d 0xc1212cc31b0005 0xbfa154c10b006e 0x130c19342b188ae) (w 0xb4e05187c4859f 0xe6267810b0071 0xb8209dc4590275 0x156a176c325128e))))) (q (q (q (q (w 0x21405342398472 0x352c0d6810300d6 0x2892042c967006e 0x1a4064800907b2) (w 0x3494053400980d6 0x259a034c1ad006e 0x23c0d680690ab6 0xbc62ad871280d3)) (q (w 0x1a604781ad00d2 0xbc604781ad05e1 0x15541ff818b0071 0x4cc07180088073) (w 0x259c01b82a90272 0x1a4178810b0072 0x352a004c08f035a 0x23c0d680090ab6))) (q (q (w 0x2426580848013 0x176428c4009811e 0x1a6246878e8073 0x23c0048d370e26) (w 0x1c4c2468d368013 0x1a60348d36810b 0x23e22b815d09f5 0x9ea085c5cf0459)) (q (w 0x352c004808f1896 0x4ce002827a811f 0x40c19d41398012 0x4e408080db03b2) (w 0x352c389808f0a56 0x7bc045408f92ce 0x4cc6a5845702ba 0x33ec064408b8012)))) (q (q (q (w 0x19c02d84030a4e 0x259c6a58713035a 0x76401e84de80b7 0xbf413e40678a56) (w 0x115c06880670326 0x6b402d827b01b6 0x259c6a587130012 0x57413d405b8cba)) (q (w 0x23c045805b02c2 0x108402dc0091a96 0x34dc269879080cf 0x92202dc05b00ce) (w 0x31c2033c10f02ca 0x6b468787090472 0x3b2045c1ad18d2 0x73c00886cf16be))) (q (q (w 0x19c004882903a2 0x23e002805b0116 0x59c0ac8aa51475 0x16c033808b011e) (w 0x21c4c8405b8012 0x3246228c9280cf 0xc0338aad140e 0x3340df81070746)) (q (w 0x2644076805b02e6 0x10c202dc1bf020e 0x16c03e81ab00be 0x6b40df81071322) (w 0x41c0e786ce80b7 0x74c0c64067820a 0x2404380670b0a 0x8ec01f405b80b6))))))) (q (q (q (q (q (q (w 0x61a01fc0a70152 0x1c2202dc05b0746 0x6b42ad84cb1842 0x16c0d6845d00b6) (w 0x614213803e80cf 0x156c00481ad098e 0x8240d680871206 0x1842004c06700b6)) (q (w 0x127a01fc44d0c52 0x29dc1ea805b8056 0x1e3c687896680cf 0x7c4001407d835a) (w 0x17442ec822d0117 0x277c047c51900fa 0x197c28c40a78012 0x33600480a70996))) (q (q (w 0x2a469982bd0215 0x6b4066808911d2 0x133c26280c900d6 0x29c2658d4b00fa) (w 0x1754699406b8012 0x1f40358084814f 0xe7c01d40098012 0xaf4001403b8006)) (q (w 0x1f61ea80c880d7 0x1a6047812100d1 0x23c03482090145 0x25fa004c009073a) (w 0x2e4425340698b82 0x96c6994085894a 0x35ea051c543011f 0x2a62a28433079e)))) (q (q (q (w 0x153c1f0801f017d 0x11c07d8d7b0b62 0x262c08a867f1586 0x7e166872d0dca) (w 0xbe424a83e10a9d 0x1842023c5150582 0x1d1430b848f15da 0x1d1a066c54b163e)) (q (w 0x128c252845707b6 0x330c09340d1800a 0x1961e7806481db 0x1bdc3b88ad105ed) (w 0x18fc1888c8f0da6 0x42e05185e511ea 0x43e1fc857d04c5 0x1bfc35b86a50165))) (q (q (w 0x352456a87450296 0x4864de83ba8167 0x212a099c32b1451 0x53c358812b124e) (w 0x4443354139923a 0x83c240887c8223 0x270c074849282b3 0x2db2074c9270dc6)) (q (w 0x1b5c447415d88a2 0x1b1a0b0c87f10fa 0x22d20b2c21d018e 0xe9c4894167925a) (w 0x61e07d8d6082e7 0x12bc30c83790a8d 0x12bc4a78ad88317 0x64e2bd86ae831b))))) (q (q (q (q (w 0x35a20d5c0fb13e1 0x6fe62c8c9701f6 0x231443b8955111d 0x94407087da83a3) (w 0xfb20e9c37916d2 0x13d20f7c3bf1836 0x21943f088c3066a 0x334360873a8413)) (q (w 0x3ec19a812a819b 0xf8401280be841f 0x12542d883210a9e 0x14540a586d31316) (w 0x35b437b86fd05ca 0xcd41bc8be91092 0x18bc1c880d4817f 0x48e09188c08473))) (q (q (w 0x2e3205fc4af017d 0x140c59a423b8b16 0x98e2c783fe8493 0x21d4483837914c1) (w 0xaa61bc825084fb 0x2e2c3e980f10255 0x270c500412b91ce 0x258c5f986b107ee)) (q (w 0xa5400b42f18886 0x1b8c37b83610496 0x1abc358890f0dd6 0x3e407b8963124a) (w 0xcd447e424b95e2 0xa564e984af059a 0xbc403784910865 0x110c0a78199052a)))) (q (q (q (w 0xbc625781aa852b 0x21dc16683350cfd 0x110c0a7829503a6 0x12245a541d3861e) (w 0x7345a14295889a 0x21fc43d8a28839b 0xbfe29787bc85ef 0x1cb44dd82310d09)) (q (w 0x123c49383810762 0x21240a486210dfe 0x3bc58f87450e7e 0x21fc43d82f70a12) (w 0x223440e8881061e 0xefc4fb8d6c81df 0x23441078876860b 0x14e48388e700a6))) (q (q (w 0x1f4a107c0fb043d 0x3ec2978305084a 0x74443b890f066a 0x24a43214309920e) (w 0x17b41508583180e 0x190a18dc6190be6 0x1bfc4938c07159e 0x16d4331878b0f0e)) (q (w 0xc6e30c83790636 0xdfa192c68b05f1 0x5fc18543278122 0x1bbc34186910657) (w 0xabc1558173065e 0x31e06386cc8673 0x2d20bec17d0581 0x140c05a433b8232)))))) (q (q (q (q (q (w 0xb5621f82d4869f 0x5f2074c0fb01d1 0xc920bec8d7105e 0x1534333841b0b6e) (w 0x42a192c78b0e8a 0x232443784af01f6 0x230405482d68217 0x3a4561873f00de)) (q (w 0x215443b82cd01f6 0x33446040a9895e 0x293a066c0fb095e 0x3a62b1827504ee) (w 0x3a46804277910e 0x1d1a16bc0e9123e 0x10c40468091140e 0x1f2c542824d0192))) (q (q (w 0x120a1bfc14f0376 0x85414f4391885a 0x1b4c374896b06c2 0x17c07181968747) (w 0xadc20680c900aa 0x347c5ed4055849a 0xdfc1c8805580aa 0x9441b881bb0f96)) (q (w 0x154581405f829e 0x234c415824b00de 0xc02f85d50f92 0xb3419a81bb1926) (w 0x331c1ba837306e2 0x33240a7825106ee 0x180466482f1061e 0x3c13b82d701d2)))) (q (q (q (w 0x2441c5405581d2 0xf1c5ad843308ae 0x4f409f83cb198e 0x17e2b1800b000a) (w 0x1f2c075810301a1 0xc3c02f81bb15e2 0x247c19a82cd0216 0x1d8c03d83608217)) (q (w 0x12e42b3407b8dd6 0x1dcc1d886470c8a 0x19d430b807b0df2 0xdcc1ba89f90a5a) (w 0xcd4166825106e2 0x2a1a03dc5d51056 0x14b421f80fb095e 0x17c5058b5b061e))) (q (q (w 0x42c2ea807b027a 0x2c1cf891f066a 0x27ec2ee85630332 0x3a413b80550c02) (w 0x257402ac0e9001e 0x139c22780c880f7 0x243415f8a690946 0x9543e6810301d3)) (q (w 0x6ec2b18ae9121a 0x53c19a8af101d6 0x3a2085c2cd0212 0x3ac08585e50952) (w 0xcd41788af1061e 0x9541cf8613059a 0x2ba4084814f121a 0x1ec4a8892f0ac6))))) (q (q (q (q (w 0xacc21d407b80aa 0x2c41938c1681d3 0x115c08e81188217 0xc3c25984e700b2) (w 0x17442f28269122a 0xe7c30983350216 0x158c2008951121a 0x1ec4978405000a)) (q (w 0x2bdc187407b80aa 0x15403d84be8233 0x275c44588ee80ab 0x1bdc37c86e9133a) (w 0x104438b407b86f2 0x1534354804b07c6 0x262c3c08b2d1452 0x9f437786e90dbe))) (q (q (w 0x157c0a7889b073e 0x223448383791186 0xd7c61786668097 0x1bdc37c86e913ae) (w 0x12cc09e8118823b 0x199c281805909fe 0x1bbc37486910f02 0x301c1cf887502e6)) (q (w 0x16d4121811d1806 0x12c20285ab0b66 0x241c2ec83790006 0x158c47188f1111a) (w 0x2cc4322404b8b36 0x16d42a6873f124e 0x12d42ee866105be 0x46628489350972)))) (q (q (q (w 0x162413c84370d71 0x262c493854d0c8a 0xa8408c87890f0e 0x24d425a85d90bba) (w 0xb7c2a641198a12 0x1be437e89d71316 0x12d425c81190762 0x288c49a837d0702)) (q (w 0x1774284839f166e 0xc30c881d1102 0x207a08cc8850bb2 0x65e00282b10966) (w 0x60c17281c30925 0x217c187887b01f6 0x2e9c3ee4183966e 0x60c259819709d2))) (q (q (w 0x21f4202839f10be 0x18642ec80030232 0x12c2cd888f110a 0x281c064411980aa) (w 0x7ca0c1c701150a 0x9542d9818308ce 0x2414113829e8307 0x123c349896312d6)) (q (w 0xdd41b982cd0d6e 0xfdc0c141c384a2 0x166c0e18735165a 0xe8c37b41838006) (w 0x89e19a89250762 0x7f415781f10f61 0x9e432484b903ae 0x60c3bd85070a0a))))))))) (q (q (q (q (q (q (q (q (w 0xdd43e982270386 0xcd412881bb06e6 0xe7c0e98877059a 0x239c41f85d90006) (w 0x158c46288f31556 0x46402a804b0b36 0xc3c0c58d088307 0x1b2a08bc207022e)) (q (w 0x1241308845067e 0x26b403d8a2310d2 0x142444d876f0552 0x1261bc8619029e) (w 0x65437b857904c9 0x22ec432833517d2 0x12203dc3790c32 0x45c03d8049851e))) (q (q (w 0x154025859b0306 0x4f4128407b8232 0x115c1588a6d13ee 0x2a418784b303e6) (w 0xc3a054c005066a 0x140c1c38123150a 0xd7c09e84ff0e06 0xde4331878b0d26)) (q (w 0x90c05488770de6 0x16ac2d985b5073e 0x1ec5e4800b080a 0x1542b1804b0232) (w 0xaa41cf88668097 0x15446888cf02ce 0x231c2ec800310fe 0xe7c4ed407b8096)))) (q (q (q (w 0x16d4121811d1806 0x1ec20285ab0b66 0x23442ec83790006 0x158c025887f118e) (w 0x124084404b80aa 0x139a024c95119fa 0x1ee31b8ce9000a 0x158c4ae8c610092)) (q (w 0x24bc025859b00aa 0x15447d80498096 0x15602486008097 0xfa407c804f02f9) (w 0x288c37c814b028e 0xaa40ca88550c3e 0x247c166833517d2 0xde402a86191a02))) (q (q (w 0x3c02488870096 0x7140a040498092 0x124300804b96c2 0x1f22027c951120e) (w 0x12202ac7e7084a 0x1ee4647404b8096 0x44e1fe81128153 0x2a408bc39f10ed)) (q (w 0x2a6212888f0da6 0xc3c25480670401 0xd04054852f00ae 0x15e2ee84250fa6) (w 0x1fc409f8251022d 0x1764001805713ee 0x13c025888f11e6 0x29e402a404b8092))))) (q (q (q (q (w 0x332421f87d680af 0x272409e814f0926 0x2b4c5c98ab501e6 0x2a60d785530952) (w 0xe5c0d1830f156e 0x221c0d7855304ce 0x23ec025804f0092 0x77c2ab404b8096)) (q (w 0x3022079c7e708e6 0x77443841178982 0x2564212839f0f9a 0x2ba408b890d12ba) (w 0x184a08cc4bf0ac6 0x53c0dd811d99fa 0x3cc3e4417d92ba 0x25741bb81190ba2))) (q (q (w 0x94408e40f3897e 0x4240a7817d01e6 0x25742b18ae9022e 0x1240258c61097e) (w 0x148c030404b809e 0x1f440bd8638809f 0x305c46140618006 0x243c6ae8b7300de)) (q (w 0x275c37b899d0dd2 0x18402540f38df2 0x18647885d9111a 0x1adc355809b1ab9) (w 0x154c28186670f16 0x17cc2da85bd0346 0x4fc0798b510542 0x109423087ef0f5e)))) (q (q (q (w 0x12c446837900c2 0xf3418740618092 0x249c3308a970a06 0x26e37c86fb13ae) (w 0x2d41878ca102b1 0x275c3308503079a 0x19143bd87730d6e 0xec415085f50b06)) (q (w 0x1ef449585b50136 0x26e30c865d170e 0x2882079c39f166d 0x27dc079892b0b6a) (w 0x1764001809b084a 0x12432e8199110a 0x26e02580610c32 0x3ce1a087590dc1))) (q (q (w 0x18640798cf510a9 0x2c7418d40f386f2 0x199408ec5030233 0x186460386f913ae) (w 0x9042cc415986f2 0x14fc61c80eb090e 0x10141db417d8132 0x1adc0be8c170016)) (q (w 0x16d42de86630f16 0x17cc08c85f50952 0x186432e85630636 0x564150832d06f2) (w 0x124025809b01e6 0x474511415980c2 0xde4079842502b2 0x12403086190136)))))) (q (q (q (q (q (w 0x26e30080618096 0x247a079c4cb061d 0x140c5118335073e 0xde464980030232) (w 0x18404d8619110e 0x1d52030c04b0092 0xe7c309409b9066 0x24344a883350233)) (q (w 0x53c09f851a823b 0x9fc0d8826f0e6e 0x249c32285df07d2 0x1bec2b4841f0dd2) (w 0x288c510846f0dee 0x258408e88551806 0x254430c895d06f2 0x1242a1804b00c2))) (q (q (w 0x12e1f1827e8093 0xf341ff83fb00cd 0x47610a896a80c3 0x21209fc055118d) (w 0x1ef423680ad00fa 0x3ac078806f061e 0x243c0cd819d15ee 0x56642f85390dee)) (q (w 0x1ef45ab81790029 0x5e6446881d1102 0xe4a0bec9e70191 0x15844cd848307aa) (w 0x218c68f80c88307 0x7145068577052a 0x237a0c5c183015a 0x175c064419587de)))) (q (q (q (w 0x21405683d5038a 0x6544bd41b18306 0xafc00141958b76 0x16ec5e888de8377) (w 0x74e1a788c08387 0x136208bc839022d 0x23bc46782c50492 0x90c37582e319b6)) (q (w 0xde448e85710d5e 0x2e408f41d7829e 0x23bc1af8c03180e 0x1abc48786eb0dee) (w 0x233a05cc14f06f2 0x374173411f90b6 0x47c1e68431015a 0x1bc3c1808507aa))) (q (q (w 0x75c07580b9033a 0x2234461814f11c6 0x1a440ce40b98622 0x4040678bd681bb) (w 0x109417f40cf88b2 0x2cfc3ad84308203 0xcdc659831e823f 0x2f408e868283bb)) (q (w 0x5240ee80f902fe 0x21741d740bd829a 0x15ac2b48662823b 0x102c281866483bf) (w 0x1ecc30885610c2e 0x1bac4eb835d058a 0xaec34c422788aa 0x2cba120c239165e))))) (q (q (q (q (w 0x9041df84051996 0x16ec533839f02b2 0x221c4ae888d0092 0x56644285d90006) (w 0x1b5420480cf103d 0x28a403784a90862 0x906348898b033e 0xeb442283810179)) (q (w 0x1ef205ec6fd0dca 0x207444080150482 0x1764001839f10be 0x2e0200ac887110a) (w 0x5fc25181e1087e 0x12a425c84b501d6 0x142451480150a9a 0x2074440806110fe))) (q (q (w 0x1764001839f10be 0x22344ae8887110a 0x10ca00ac98b0dbe 0x1bc3de806580ca) (w 0xc3c17b8b8d084a 0x1a4408a898b002a 0xefc1cd814d017a 0x217c40e888110fa)) (q (w 0x22142ec8003073e 0x207a00ac13d111a 0x29b460b845b0122 0x221c09e8015000a) (w 0x5644285d90006 0xe0406086e303b9 0x35b457883ed0d62 0x9c460f40bd8336)))) (q (q (q (w 0x27dc3ee83ad0dee 0x28a2060c88f103a 0x278c39d84ed172a 0x45628486af121e) (w 0x21421883d50855 0x11b408a819d00de 0x5e428480bd01d6 0x2f6446881d1102)) (q (w 0x2f605e806110fd 0x3bc57b890f0201 0x175406080bd061e 0x2cdc00a885f0ba2) (w 0x22142ec8003073e 0x223c446895d110e 0x4ea05ec04902b2 0x13a4077ca230c2e))) (q (q (w 0x15bc25989f702de 0x1014002888f0aca 0x2bdc49e81d28203 0x4060cc8101061e) (w 0x27dc08ac5a1061d 0x10c4027852900de 0x1014080887f19d2 0x2cdc00a80bd10fa)) (q (w 0x564447839f10be 0x257444385d90006 0x1240cc888d110a 0x3ac03781b0802b) (w 0xd456b8d5d017b 0x53c41d88e3167a 0x1d0a080c8cf1186 0x14d409dc239047a))))))) (q (q (q (q (q (q (w 0xd44ab41598202 0x233c0ac8b3d061e 0x53c43a883b11c6 0x13d418741599186) (w 0x40643a810102b2 0x10140accd150675 0x4ec3f781410202 0xe7c68380ad038a)) (q (w 0x18042ec85bb0006 0x406478890712a2 0x1cec1b88c0b1181 0x237a09dc90f1046) (w 0x4ec0ce806f05b6 0x231c187814f040e 0x17640c585bb1176 0x33f41cf80031926))) (q (q (w 0x324c2dd88de8277 0x33f42a9800307ae 0x4ee09d81af073e 0x2c445a8809f0a99) (w 0x11401a86f90e7a 0x273a0bcc3770a16 0x14d40c5c239047a 0x2194434881902f2)) (q (w 0xcd44ed879f0fca 0x166c0f88a67050a 0x12400a813b0306 0x2cbc15d8b408363) (w 0x7760a783bf0472 0x20643cc81790fb5 0x2f40ce417990d2 0x1bdc29840bd8336)))) (q (q (q (w 0x6c40ee80bd121e 0x299c02480150306 0x21940c58178817b 0x166c142833513b6) (w 0x14e20bcc5bb16e2 0x5e44668867195a 0x5409d85bb03ba 0x2f41878a670092)) (q (w 0x12bc19a813882f3 0x3c664891f037e 0x66405e830f02f2 0xe9402480150276) (w 0x12400a813b0332 0x25ec1f98392817b 0x4e62dd89870282 0xe5c51e840d1881))) (q (q (w 0x4e42a983d704ce 0x2f602480bd035e 0x2145a5876500f9 0xd7c03782c50486) (w 0x243c374819d06ba 0xeb46b686f701d6 0xab42f38d5082f3 0x60e469882b11da)) (q (w 0x10cc1fe83d51a59 0x2ec193818b8862 0x1bdc1d881830ba2 0x2434358890f124e) (w 0x319a0c1c335097e 0x2141ea80c9056e 0x66c0ce80eb00de 0x164c25f82b50306))))) (q (q (q (q (w 0x12fc0bc837106e6 0x60e3098335029e 0xc3c0c682690221 0x4040cc892f0306) (w 0x540a786130092 0x19d40c283b88223 0x5e41b8867718ce 0xed20bcc1af097e)) (q (w 0x35b43588371124e 0x5e418780fb15ee 0x53c19a8111035e 0x4ec05e81090c26) (w 0x2f602480150202 0x1a2c3b68acd08e1 0x1bdc1d8855d0542 0xcd4358890f124e))) (q (q (w 0x214236807c8223 0x18f40cd806f01d6 0x44209dcaab0332 0x1bdc1d6837306ea) (w 0x7c43d8813b121e 0xcd441f88e7015a 0x1764001839f10ee 0x23ec47985d11202)) (q (w 0x444029830e8223 0x231455588d10256 0xc1cf8877066a 0x14e08088f30bb2) (w 0x18408887b90609 0xcd40298309061e 0x2404001839f10ee 0x23cc47d85d10bb2)))) (q (q (q (w 0x12400a8101017a 0x10142dd815880a7 0xb8421f84f2817b 0x1ab453f8a870c8e) (w 0x84c2818cc70ef6 0x6fc25780cd09ea 0x247c1068335061e 0x3362b081991a02)) (q (w 0x2a427a81a300ad 0x302419a830f1072 0xe7c007891f041a 0x2c533825d019a) (w 0x40400280bd0ac2 0x15e0248053002a 0x24bc08582690231 0x12fc0c4830f022e))) (q (q (w 0x540808057121a 0x67202bc04900a6 0x32c468806f006a 0x4f40b7850307e2) (w 0x15bc27c8a850fe2 0x20fc47381990aca 0x2bda054c405000a 0x21dc19a851706b2)) (q (w 0x1bfc35b848f073e 0x21da066c1d30e8a 0xe7c03789f70b42 0x23446748431009e) (w 0xc054830f019a 0x23cc47d85d9080a 0x124080805300ae 0x3114064404f802a)))))) (q (q (q (q (q (w 0x1b24029c3d508da 0x3ac37c806f010a 0x75c17189a510ea 0x5402783790172) (w 0x199a02bc8c30092 0x14413084110eaa 0x2b244eb8331065e 0x1abc10f85a3132a)) (q (w 0xe7c43a895501f6 0x53c0018057061e 0x230c467820b0bb2 0xde432e883b11e2) (w 0x166c2ee8015009e 0x26b413086b880af 0x28a42a68641013e 0xb8c37c873d180e))) (q (q (w 0x21a440c8509134a 0xcd419e87e510ca 0x1532054c379067e 0x12e425a82c102d6) (w 0x1cc2bc826d14c6 0x1b4c487819f0642 0x77c37e898b0dee 0xde460186f913ae)) (q (w 0x40c53a80c88173 0x2dbc080c46d019b 0x7c43d080b901d6 0x209445d8003015a) (w 0x300c37c82e310ca 0x66430485dd0152 0x336c03e40b986f2 0x1bc121846d010a)))) (q (q (q (w 0x6741af80eb16de 0x1ba417180b91ada 0x300c37b86f9121e 0x66430483790152) (w 0x14c042407d8bba 0x9cc03780eb05a6 0x219c4ed8ce1043e 0xe7c03e88b502ce)) (q (w 0x1824001837900ae 0x1240cc8015009e 0x2fa417186f880a7 0x3c680891f00fb) (w 0x12402986011992 0x14e00a804f06f2 0x48c57084151171 0x219440c85090db6))) (q (q (w 0xde419f8335067a 0x228405f4085895e 0x4cc41288b710ca 0x83a042c4af010a) (w 0x21445a886713b6 0xc2cd8057073e 0x66400a804f0c12 0x15e029830f0bba)) (q (w 0x14246808849123d 0x15c3008cc9001e 0x13c1bc8053061e 0x335c2184053802a) (w 0x1ce402283f70d5e 0x11843f78c890f5e 0x53c13987d1084a 0x18241bc88c310ea))))) (q (q (q (q (w 0x284443140578332 0x79446f8a070b4e 0xc1c29f81f10652 0xf340c2845d00ce) (w 0x1ce2030c0ad00c2 0x154c3ed8c391642 0x1b840d18335084a 0xe543cc40858cba)) (q (w 0x275c21284610fb6 0xae407d86e9133a 0x300c10f86f70df2 0x2160cc8609010a) (w 0x1bc3e189c900c9 0x2fa42d084250dee 0xc3c04288650412 0xe7c056805700c2))) (q (q (w 0xde432e80490b36 0x5402786090006 0x301a029c0530332 0x23bc1af81df05a2) (w 0x2bc37589d70dee 0x243c19f8335067a 0x258c670838b0d5e 0x53c037808d0122)) (q (w 0x14c3008cc9023e 0xc1bc865d0092 0x66400a804f0c12 0xe7c03e861280a7) (w 0x18240018379125e 0x4240cc8015009e 0x15e024805312a2 0x19c23684170191)))) (q (q (q (w 0x3ec3dc830f0996 0x338410f806f01d6 0x15c1cf8613066a 0xc029810912a2) (w 0x5402481990c12 0x2d940654053809e 0xcd428180ee80af 0x12cc0b484f910c6)) (q (w 0x19620280050ade 0x140c2fa812f0bd9 0x10bc05a852917ca 0x13c00a840519d2) (w 0x1f60cc804900a6 0x2d2403f8115123d 0x1403780910716 0x1584300811f0016))) (q (q (w 0xde432e804900fa 0x1f60298015009e 0x12cc09e80570b99 0x262c0e9830f0ade) (w 0x2fa437b86fd121e 0x54497839f0c26 0x2434024804f0cba 0x1f40028951097e)) (q (w 0x4f4113405780a6 0xa042d0407f8ade 0x2fa437c807f061e 0x254402b839f0c26) (w 0x14c03e890d097e 0x12400a804f06f2 0x14245ea8ac8802b 0x13e08984308093)))))))) (q (q (q (q (q (q (w 0x2ac0418d0d115d 0x24bc00182bd0112 0x146438989670bb2 0x70400481ad0332) (w 0x6cc02a4053802a 0x21cc3e640558372 0x4b202bc1ad0f1e 0xc02b819908c2)) (q (w 0x14c02a85d10bb2 0x5600a81b90332 0x14e2778b830ccd 0xf4a02acc750005) (w 0x32202bc0690352 0x1334177406985de 0x50c09785f480fb 0x1fe28181d90b1e))) (q (q (w 0x592041c6170d69 0x51c191822903d2 0x2a8a042c2cd191e 0x18a4361408d89a2) (w 0x1dc2228d308123 0x19c40518a1480ef 0x17fc23584468147 0xa040ce40a98c06)) (q (w 0x90c1b086ef0d22 0x10142b182cd0b66 0x2e60ca84a48157 0xf54081805b0199) (w 0x3ec079405b8192 0x158c38a40bf8f72 0x305c626808908b6 0x226002840514da)))) (q (q (q (w 0x32e41af824300a5 0x32e45d888507ea 0x1832066ca830005 0x1912077c9e10536) (w 0xb3430c8b8f026a 0x1014002853a81e7 0x42e17982328207 0x11e42a9858f0b95)) (q (w 0xa141d241119866 0x45614e80028227 0xa049c0930005 0x31240014119987a) (w 0x48e54e8002823f 0x9d2095cccb0005 0xa14052412f850a 0x4d612a8002814b))) (q (q (w 0xa09dc2850585 0x12cc001402d805a 0x51e1e280028287 0x28a005c2850015) (w 0xc9c00140a3850a 0x596457800282b3 0xa030c0610005 0x65c001416996e2)) (q (w 0xe032800282d7 0x322032c0090ed1 0x54335416f8b1e 0xdd40a881fc82f3) (w 0xd84174821b042a 0x1ba408c8b8f06b6 0x14e437b8b2f0da6 0x2f40b4880112ce))))) (q (q (q (q (w 0xb342dd88050fe6 0x158c09785ad0486 0xbac40488110ff6 0x5e42dd8311002a) (w 0x8e462785f2825f 0x16ec40185fd12ce 0x8e408c8b2e82a3 0x142c1bb80448233)) (q (w 0x1e4c08c87d519ce 0x14e437c85d902d2 0x166c05e880102a2 0x4bc2dd88030ff6) (w 0x54404881102f2 0x90c2da8726808b 0x2f620285b30b56 0x20dc511816d00c9))) (q (q (w 0x2f440983791002 0xde41668563146a 0xbac02287fb1026 0x46600a88110622) (w 0x262c00181d30041 0x204460186fd0bb2 0x543fd837905d6 0x2246748ab08007)) (q (w 0x1400185fd12ce 0xe00a88091006 0x9bc431813d019d 0x106c13f87d5005a) (w 0x199c5ac86d50b6a 0x185c3ff86e913ae 0x1be425484b50972 0x1824511840f0dee)))) (q (q (q (w 0x166c60185410266 0x1ed4400880d05d6 0x200c1bc8811102a 0x22620d827e805b) (w 0xb44b385d90115 0x204c4048003106e 0x46400a880d0ff6 0xc4440480450ba2)) (q (w 0xb663c8003802a 0x48a022cd470005 0xac0e140cf832a 0x2e605681c50172) (w 0x2e401088cd196d 0xcd402285bb0622 0x2e602285c9005a 0x60404381950865))) (q (q (w 0xb405c80450006 0x46608d80028173 0x3cc05e86a91175 0x2f62b182cd0c32) (w 0x1f9c09e85031a09 0x10142b2856f09f2 0x245408381008237 0x2b408d88bb1452)) (q (w 0x4cc45d41078042 0x2f408384af03a6 0x275c493898b0bb2 0x1bf436986e91436) (w 0xde437b86f90df6 0x11435d8d0317d2 0xb405c80030622 0x15e45314045866a)))))) (q (q (w 0x11408240bd89e2 0x169c46f40458006 0xdc06482ed1406 0x14240b68c7b0066) (w 0x10c407e88bb05b2 0x7240438c45182e 0x340c1bc80d90bb2 0x1940d680b90d76)) (w 0x1146a381cf0d9e 0x4141888003005a 0x38006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9150643529630155218999),(2,1794187),(4,1761313),(5,124259512303663),(6,139104932995288),(7,15705309280),(8,657604719695413264),(9,9335174015815440072885),(10,16644522015),(11,247603725516224686323537100806),(12,131956496031856),(13,4868318102952823195200553453092895),(15,10505658187620803681588654651823965248114730991647),(16,14362787926),(17,14564114486),(19,16711606407),(20,65289890366482862352572564),(21,1728663),(23,9335174030110500823154),(24,9187564034427402395801),(26,5821299173575732080023232848306202),(28,123155905896481),(29,3624255521),(31,1121514519010885746),(32,39881606779602410751957290976339558431),(33,1139547609687883890),(35,67797768039999964398932169738355474454),(36,351612753667989165536545333270),(37,277331515939620290400600293420),(39,1058469621919826062),(40,170159794802573447013452860155303324549146),(41,7708172374925484602595248007774234),(42,129207314292782),(43,9335174026811630346354),(44,1058466873409618054),(45,118211728736409),(46,129207784136843),(47,5132029051858879736812706357043227),(48,343045836812817917871779425325794708045870),(49,34758831188952051725107226),(51,123709555400905),(52,76171514199756617044033651),(53,132503030603822),(59,12505458020246114463215067592531239185505784155382102754541590),(61,1135039063265132763),(62,9298280541962410467443),(63,616566985499198413525607735328),(64,1121520014421336178),(65,1121514517064523893),(66,421969244703354975981790823339307602886662),(68,33853944816845431000072236),(69,16174424110),(70,9187464955233519714418),(71,128657893703713),(72,1121513417552896114),(73,10671480878),(74,1085496717980836020),(76,86446239720617418101612566),(77,594245072801799372982586802216),(81,128657893220385),(82,1058470171944370223),(83,1053965468711051297),(84,916177787546131378791088799762),(85,581898011395769509719832780826),(86,132506923409594),(88,131956093378672),(89,1115169304108169202558442007937498676564533270),(90,15772385499),(91,139104932864160),(93,1080944732324888602),(94,51510039263269779597967395267453124633),(95,8302012216546710249495),(96,343035533571541199243478917571377608515610),(97,126035128862779262621941786),(99,1346594981489491974),(100,14228750536),(101,63145348291003744547636864651277156444),(102,13557293102),(103,9335169526511544033326),(104,8634062633576149729386),(105,9335174030106943537182),(106,1139544862318485692),(107,8892344074953620176926),(108,9664471073),(110,1932061834408574990),(111,64987621918987124745617555),(112,123707273224246),(115,129207314342035),(116,508960090381287441),(118,106690950460167170545598472),(119,76473745587089785239273586),(121,62481221061005004897964556338986418231),(126,5866771764703640297614),(128,968386080339574898),(129,8670960626970517553308),(132,16107913306),(133,9187564045425270505632),(134,1058456975187476648),(135,10505725098022843752266862011004689251791003705370),(136,9298280541963685732571),(137,102266796490799),(138,11476787246),(139,1139539913442287830),(140,9150643529630155071543),(142,1000352269497775491762478137376),(143,1085496717980573742),(144,284753715345052498620337020950),(146,284754017687187867269845041178),(148,114859759342610678389628960),(149,1062978718233141294),(150,86871082541087),(152,9187564034978299166872),(153,37782510941183409924800544),(154,129207784005678),(155,777502515041319529994330038296),(156,9335169526511544574066),(157,9335137998014610800687),(159,56081535696920),(160,16980386008),(161,1058466323384819758),(162,968386083359498375),(163,86871887953953),(169,139104395567159),(170,1121515066619011186),(171,139104932937830),(172,1080944184515231790),(174,1121520566727778418),(176,41875225666774144392830268248814780438),(178,13288742958),(179,8265123232001669980187),(181,71032472544639933800202286),(183,1121528814004502732),(184,247724370334834713),(185,6368961373795883984928796530057262),(186,71946777681972486200700469567958466566),(189,4612203964823819771929),(190,118211728736398),(191,14351814606019314769930),(195,93695994163116321102151711),(196,1139539913039601778),(197,8855495619504745070704),(200,9187577558972931694792),(201,3200501320853966764643850474150350518963355670),(208,136904298930380),(209,123709622419609),(212,136903762043084),(213,284753715345052498620269723679),(215,16980386013),(218,3578934090167539179542),(219,16926990841650492131721241),(221,14429511726),(222,37781145737985875882885152),(223,1053942378966736919),(225,9335169526511544492242),(227,132503030833198),(228,123155772129313),(230,128657693294790),(232,5801393134317497750423480742182943),(237,10604478497),(239,208915598712892),(241,136903761952921),(246,255045873415242229076319330314),(247,37222805907832086584262199461485469718),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,1751918947952836614),(255,92918531571846),(256,123709555277981),(257,99515601338502),(258,132506990256174),(262,8338914727845095194738),(264,194620672491619),(268,5608057922228349820951),(270,10847144907794660253702),(271,37782289436121743336136726),(272,9297861653859475382294),(273,136905372541104),(277,14351832620417824284678),(278,131951999451169),(279,14315123814493300858897),(281,136904298823840),(282,1020159315624173911803374821408),(283,1121520017105748125),(284,9335137998011993661554),(285,26296202859673312393682958),(286,139104396075177),(287,14942272545964605792262),(295,10994736881380184383498),(299,1139547611030290645),(300,1085496716369961006),(301,1917087),(305,9187564044325758935197),(309,136904298463389),(312,3579439764158967585178246059538173872339894287),(313,270246216292581401),(317,8264852994036614610977),(319,33853944816845430664527916),(320,15772377103),(321,14942074387581001416719),(331,8670987648567677878433),(332,11879440430),(337,15053047625036465766440),(342,15089945614031377539106),(344,1058466323385000083),(348,963870386419859479),(357,1121528812594921645),(359,1121514519010951282),(362,71032472526571102619828255),(366,100617327632498),(369,1032479775902164654429017956383),(373,1116992773749678110),(375,9298280541962477576307),(377,1121528814138736845),(378,14020966716625668972576),(380,15052993577442018517068),(384,37783101264017565484982304),(386,623987673119892043589476409366),(389,963203790936997240536834424849),(390,1121528812595151024),(391,14362820694),(402,39461938150166757315176349699717342854711643226144),(405,7890565455356656166736593024065546),(412,10505725093934137828693320891634392985916177260554),(417,7869884441453394024625493323808785),(418,594277112176903336191318024217),(422,9187523502580377649304),(424,39881261899389527615064919489227513878),(425,1441182120482643985),(427,247724369865023502),(433,9335174026812032729202),(435,129207784546474),(436,98967590625448),(437,1008906378531954727),(445,309515236545922659105659748386),(450,2515266397298923014271456770277404),(451,986399382491603098),(453,128652659474566),(454,1139535512979595432),(468,616566986015743308827255562354),(469,15101296673),(473,63145470000320874737957369572219117600),(478,132506923385005),(479,981886983817388059),(484,136355616891085),(489,1139547609688113266),(491,1139543211507392713),(502,27808651527870649867649046),(508,26297162157928485549760538),(521,8043744285425212391538),(523,16107806862),(526,76170591488721169762705458),(530,15100780697),(542,9335174009766783688818),(544,8892109854235006476430),(550,118211795902578),(557,120410684416114),(560,15100747921),(561,1139547611097555148),(570,1139547611097391308),(572,1121528813467689160),(588,119311173214342),(589,76473745564587181741637746),(590,15100805262),(607,1966314),(608,129207314882764),(618,9187446934790850691186),(619,75263491412736369298186390),(624,9335169526511544369340),(634,3209999211993493659677),(636,990912328974811250),(638,1121531011081502901),(651,1441218405239021600),(652,123155906347041),(658,8154447287109207785622),(660,72846451587902579642974322),(668,96723400707168341942788128),(670,1531950),(672,37782510941179011878289440),(676,124259378307186),(680,1013431425616298014),(686,1441182120080048145),(688,1917155),(689,1859699),(694,76170370127762595548356640),(695,1058466323384975474),(697,9298140900133565751328),(715,76171514195253017416630387),(721,27505276271257128777539606),(724,247725469376651278),(737,3772978842397303845547785587130400),(740,16643981359),(749,1008923974476546137),(764,1139531116610953331),(770,134705409843314),(772,8043492053601925586976),(774,1139547610090717298),(775,134155586650226),(777,16107618358),(783,37783174879837282938126358),(785,13724918087124272185396),(787,139104933027954),(788,136905641074802),(789,981868287690743863),(808,132506252083360),(821,16107421726),(831,26296202859679909463449626),(833,14315123789751604543522),(837,15089887040847405711394),(838,9664602161),(839,3481903),(840,3514655),(842,37782916774058281973399612),(844,837768498281513018),(848,3449113),(858,1121530462063755417),(859,3547423),(861,16912449583),(866,3186983),(869,262473513392659557448776220682),(871,123155503128600),(872,3383599),(873,3383607),(874,14497276039),(878,136905372278929),(880,136351656902713),(881,3449143),(884,3383611),(885,3416379),(888,1711498158918041660),(890,711649014735487006),(895,3547457),(896,132506923581645),(897,76170591763467142023053466),(903,80273610948710),(904,1085496717980688557),(905,123155906756641),(909,1499182),(910,3187027),(918,11437373169657520209951),(924,72842392727668087144579101),(928,1139547608681250930),(932,37782510941179011878223904),(935,1121530462130839705),(943,11179118752074287013902),(945,3416435),(951,37783211944481457986469920),(966,4612172457768638611488),(967,86871620321313),(971,34760011924705551143452694),(982,76168082668447059975331862),(987,121510330515570),(988,1013393482733314071),(992,9298140884736309698590),(1010,8043618185727237677083),(1018,1058457525076836406),(1037,819735405792378934),(1039,837749804301860922),(1043,981864992377716826),(1044,1008886590141939808),(1048,12214255663),(1051,9298167939323516395550),(1052,14698594509),(1056,5821678020403071053908916688052250),(1063,132506990256273),(1067,5829819701717679595542),(1068,1139547609016713330),(1073,74962293205176722878677106),(1089,136905372278830),(1091,15704997946),(1101,2535585955985303143781221217329166),(1112,16926990828139693249576974),(1126,72846488039973085749116960),(1132,1053941280395296874),(1134,9150296712869919252510),(1135,136355617013960),(1143,11585118278274758623263),(1149,16913350780),(1157,9597493264),(1159,3383583),(1164,2213820975621899239441),(1166,10551947470165694996502),(1167,15704965174),(1170,2066251526631850197006),(1171,3449209),(1173,8892393559568301883424),(1175,16107962464),(1177,842271545871089778),(1180,10604126238),(1181,981886980193509403),(1183,131951999377438),(1186,34758831188952601950732314),(1188,10603585566),(1192,16644964472),(1194,86441553801713007995387935),(1198,16107651130),(1202,10551974509357457203214),(1203,123155906691105),(1205,1396182408629731366),(1207,837771247731761298),(1208,10551974489564368805902),(1209,1121515068766748853),(1212,37782510797050629058805791),(1213,139104396075240),(1216,2213825479221526577166),(1218,15771771019),(1221,3514721),(1226,29319845686869884500394006),(1228,37783396492986987569217565),(1230,3383643),(1233,2580767),(1234,37783138157505163081015310),(1235,55616380669045303061651592),(1236,1134987379708313724),(1240,3579082729847909646368),(1243,819754099772031030),(1244,2029358041783033077782),(1247,1292563883072208918),(1248,76473745654662473360932978),(1249,3449175),(1251,26599578080260235488083990),(1252,3383639),(1254,2547999),(1255,9150404814659709632569),(1257,9150593984536427307062),(1259,3416445),(1260,9597673518),(1264,1139547610090455154),(1265,3416411),(1268,12765664863547799822362),(1273,981847947531182163),(1275,138550948626493),(1279,2066251526631850164238),(1282,1139544861915750605),(1283,118211795427475),(1293,3383667),(1297,4612208486565724749856),(1300,12987070831177367224352),(1307,16175169585),(1308,13651153631026661179442),(1313,986399381619105906),(1319,1139543212648317098),(1320,1666466560019808306),(1325,9298212975316300472413),(1326,139102986346675),(1328,11585073225236054728730),(1334,129207314825370),(1342,9335169523761758806131),(1361,986407080079573106),(1363,1121516168412733555),(1365,9298140900131283918875),(1373,37781108803954884980383758),(1375,1121520016703504534),(1377,26296202859679909463449614),(1389,12765709902292852490266),(1396,139103993348301),(1400,16926990841650492131721238),(1402,37782916796576828322414617),(1403,10551929453568162258970),(1412,14362951880),(1416,10551947455322220896270),(1417,1139547610761625714),(1419,136904298954967),(1420,15101239456),(1421,29319845736435871566487583),(1424,14362935371),(1426,15772336333),(1429,14429593735),(1430,12765561280205473407007),(1433,1008927827197239452),(1440,981883686357368922),(1443,15089999657227509891106),(1446,981902926334189683),(1447,138548934918205),(1450,1966127),(1454,8892393559566422835232),(1461,129207784661162),(1468,120960977551387),(1478,10551929453568162258958),(1483,940931153109909574209830871072),(1487,3579082729847909646365),(1488,8080642293663725174896),(1490,128107534688406),(1495,1441205211099496473),(1499,9298122867041077305433),(1508,1085496717980950733),(1524,11806479223651947700256),(1528,136901546647641),(1532,9298280541963685626060),(1533,4611951761044053114905),(1537,1441220604195176480),(1539,1441220604195110944),(1547,15772377230),(1553,15771885707),(1561,1121528813467689177),(1564,1135028616763613340),(1569,129207314858184),(1570,15772262542),(1577,16912449649),(1578,15772262598),(1579,1139547610761617589),(1580,15704768542),(1581,75263159357832243644145800),(1584,16913399932),(1592,123709823377553),(1596,1966239),(1599,7896044216647773003834),(1601,6715326496793754263686),(1607,11437499272096421175318),(1608,252227419736555537),(1609,1916975),(1612,11585046203638290464813),(1618,98967590600806),(1620,11437373169657520111647),(1623,1441184869798633497),(1627,15033172015),(1628,981870487519322139),(1630,86871619977249),(1631,65289927304997659861041304),(1636,15705260122),(1645,132506923409578),(1651,981871590654828571),(1652,15772377223),(1657,123709554942105),(1659,86868264493089),(1665,12482723887),(1673,64684873982270451391561862),(1675,1085497268340744393),(1682,118761685377159),(1685,129207314423967),(1688,27808651527885493341773846),(1696,75264524651112766155096154),(1699,1302574),(1701,123155906789409),(1702,16926990787607296603275286),(1718,2213861508018545573910),(1724,8855419042361449373723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe001811911e1 0x4e40d78a7d0aa5 0xb6404893f0b76 0x345a019c52900c1) (w 0x15443338c390b6a 0x10940d185530a06 0x237405e40459026 0xcc01080450f6a)) (q (w 0x275c49380f3015a 0x1bec40686d31436 0x2fa42e886f70df2 0xc016881306f2) (w 0x5417588090ff6 0x1ac3c7402d8622 0x20340a38651084a 0xc01681ad1272))) (q (q (w 0x5440485d9002a 0x4ea019cd47005b 0xcc0d78b5518e2 0x1272022c02d0006) (w 0x1bc45ae40618126 0x156c2ac84a90a06 0x130429f406583aa 0x156c2ac8b190792)) (q (w 0x22ec28880ca80d7 0x1943f3806b1a56 0x1be4374899d13ae 0xcd41bc8be90dee) (w 0xcc2ec888511e6 0xb4001804518f2 0x2e65aa803280cb 0x1e9a019c5d90065)))) (q (q (q (w 0x5dc043813f0396 0x150c019806b093a 0x11403281ad005a 0x2544016c0030172) (w 0xb440880cf0067 0x1ce43f74045802a 0x305c0ea83f71186 0x1960498061019a)) (q (w 0x241c03281ad00c1 0x20444468003008a 0x1764019802d002a 0x16ca001c02d11e2) (w 0x2a9c2028c17022a 0x2ba40d482570192 0xa0449d402d8ac6 0x2de2019c67f1586))) (q (q (w 0x11620280ab0a5a 0x22ec4f981930335 0x3ec3f380451276 0xc44001802d0042) (w 0x114020835080cb 0x6d403285d10fd6 0x844ae82cd01f6 0x1161888003005a)) (q (w 0x242c032cc4502f9 0xccc35a87c880d7 0x174403580e9065a 0x2ec0ac818a80d7) (w 0x424281814f00d6 0x25740c48057059e 0xc49780450c4e 0x1644ec843080af))))) (q (q (q (q (w 0x10a02cc4050a5a 0x34c46b6850306e2 0x10fc02c81091276 0xcc3f382c510b2) (w 0x3ec4ae800309ea 0xccc21e87c880b3 0x1660018059065a 0xdc42608d791ad9)) (q (w 0x1da021c04307a6 0x140c29681091af2 0x257427a87eb0086 0x2c94188802101f6) (w 0x10f43e640438006 0x1744021832d0666 0x15c0108b2500b2 0xc44497866b008a))) (q (q (w 0x174411640438006 0x351c02180458a32 0x53c420404396aa 0x45c335810912aa) (w 0x844ae8043035e 0xc0168d470622 0xb40d680b6805b 0xf4a016c0430006)) (q (w 0x189c50281a1035e 0x2d540218003005a 0x4f42028386805b 0x23bc53083d50212) (w 0x3ac26886e9094a 0x187c01087c90dee 0xcc1bc817b1806 0xc188841d11e6)))) (q (q (q (w 0xce33582cd005a 0x25e400d824316d5 0xcc2e8890106f2 0x25741668563005a) (w 0x18a00dc66b125e 0x42449d85090602 0x10462983790ba2 0x24bc335801b00f6)) (q (w 0x6e4ae8563005a 0xc043c685e10e91 0x174447983790a12 0x2d546a3801a8067) (w 0x23ca00dcc79008a 0x10437585d111de 0xb40cd8af10d5e 0x106084814f059a))) (q (q (w 0x2afc0c8847d0b2d 0x3ec05f8021154e 0x1ec335804101d6 0x6c2b1802d0622) (w 0x1066a3895d0006 0x6b4021c2370755 0x6c0218146808b 0x351c02081ad0006)) (q (w 0x1060ea826a8037 0x1f2200dcb550035 0x3ec0788021011a 0x1f9a021c31101d6) (w 0x140c0cd82b1006a 0x50c27c813d03ee 0x20ac00284050ade 0xb54536403591a6)))))) (q (q (q (q (q (w 0xc04156804680af 0x1bdc39d832f180e 0x1ac44878d6d1386 0x8402b813d0336) (w 0x20ac4698043006a 0xd61bc83110ba2 0x2c4021c159182d 0x19ac001807b006a)) (q (w 0xd60168c610036 0x3ac01084170201 0x1abc3e6804915ee 0x2694171834500de) (w 0xd40848033029e 0x24bc3358c6106f2 0x6c188802d12ba 0x2a8c010403396aa))) (q (q (w 0xc4407580fb017e 0xde41408980806b 0x1a3400c804280af 0xcc02a803500ae) (w 0x318400d866b12ba 0x18141b34019805a 0x2afc0808191022a 0x1ee40108067009e)) (q (w 0xc4407580fb017e 0x26a01ac0030036 0x1db431186630252 0x143c28682610d16) (w 0x1bdc02981df180e 0x7ac12189e313ae 0x1abc4878331065e 0xd448e821f0b46)))) (q (q (q (w 0xde400c8109029e 0x166c4ae866b18c2 0x6c01680030c7e 0x4ca00ccb550066) (w 0x351c00c401b8666 0x31e4335401996aa 0xb600c892f0382 0x351c019c04503b5)) (q (w 0xc00c802d16aa 0xb657484628033 0x1b432b8303031d 0x18d40728a0703ce) (w 0x32434c881f0116 0xd6380811f026a 0x6a426a805b0261 0x3142924043859e))) (q (q (w 0x50c0818703103e 0x2f24002840502d6 0x13e1ed8144808b 0x5a029ca07103e) (w 0x25c417a838100e6 0x1adc4eb8caf0aba 0x1cf40a681490dfe 0x14242a689950e8a)) (q (w 0x320c01a401781e2 0x113c2518333060a 0x3c444186d5103e 0x6a406480530f7a) (w 0x1fec1888701026a 0xb444285d9008a 0x17ca01ac0190006 0x1162de83fd0256))))) (q (q (q (q (w 0x158c016807d0069 0x10d201ac0030032 0x13ac03783cf07ee 0x27244ce819f092e) (w 0x14e3a2873b0d6e 0x5940fd822f0f35 0xfdc3cb802907a2 0x207406480e31612)) (q (w 0x310a014c8851102 0x158c01684c105de 0x15e2df820480ab 0x220c1a480598d32) (w 0x5340a4854d0052 0x7bc1f6805305de 0x110c2548c7f0956 0x15443e81610a12))) (q (q (w 0x11401a802101f6 0x221444787fb0bb2 0x158c016831110fe 0x128a014c0030032) (w 0x112c2d981f301ce 0xd600284050286 0x14e503804f1351 0x2aac3e98333036d)) (q (w 0x2c6a029c81300a6 0x53c44d8063013e 0xfdc37a850906f2 0x4441388290b66) (w 0x46503804f03e6 0x1ba428486f70469 0x5ec3e281370f86 0x1ba464c4067859a)))) (q (q (q (w 0x1bdc21c843704fe 0xccc5d7854115ea 0x20043c987b506f2 0x4403388030f82) (w 0xb342ee859b0116 0x1f4064803508ca 0xd402981a9005a 0xb403e81a90192)) (q (w 0x640228029059a 0x462b181350006 0x23145558443021d 0x14e166881311e6) (w 0x19e4aa89a311dd 0x16b41fb85b50d29 0x18d46a0406b8b66 0x1f0c0f186570cb2))) (q (q (w 0x19c3e181e300d2 0x3ec0bd861f065a 0x1e041d94069859a 0x1bbc374898b0dee) (w 0x1ae121806a80db 0x2004221806d06b6 0x47c0348803106e 0x8402a805306f2)) (q (w 0x166c18880450022 0xc00c8563005a 0x15b2008c029059a 0xa400885d90016) (w 0xc00c8563005a 0x187402540119a8e 0x1dbc4d8878d0836 0xd6c14382450e92))))))) (q (q (q (q (q (q (w 0xb341bc850900da 0x221446388f31176 0xb400885d90016 0x642ee859b0ac6) (w 0xf0c186400b8006 0x2b460b8c430532 0x220c0aa84128023 0xfdc2548bb704b2)) (q (w 0xa64628b2d0a96 0x78c048816f0cb1 0x1a2c17c89c68097 0x353416383750b02) (w 0x14e07d867f1ada 0xcb4199804b0fa5 0x1574014850700a6 0x243c4f186f70e76))) (q (q (w 0x7443d88aab0d5e 0x20fc46888f3118a 0x6444788e71026 0xa618880210006) (w 0x554025834b00b1 0x14e001801903c6 0x28a42e180a101d9 0x1ef463f8333002e)) (q (w 0x21f43cd80fb00a6 0x2074440887f0ff6 0x32a200bc3110042 0x97c369872d03da) (w 0x35b45a086f70296 0x12c196834b1806 0xde445b81e302aa 0x274093405381f6)))) (q (q (q (w 0x1bec48786a1171a 0x12c465780b30dee 0x3ec02987c30c56 0x22d445d87a106f2) (w 0x14e4008825116e 0xd2c02cc0570825 0x1a60f181550096 0x1ce4d2806f0091)) (q (w 0x1ed419984b10265 0x8403482b900e6 0x2b402180111a8e 0x1de00180190622) (w 0x2fec196804b0f89 0x200c0b380fb043e 0xa400b805300ee 0x118c6a3808b0022))) (q (q (w 0x2c05680430042 0x5e18880030032 0x305c03f81a70e05 0xa62318405016a) (w 0x97c4eb80890ccd 0x104c37c84ab07c6 0xd2c60185410266 0x78c0aa804b065a)) (q (w 0x14e28483790bba 0x14c3e485db0035 0x221446380291176 0x5c35d81130bb2) (w 0x2b402184630042 0x642cd83110016 0x351c4b3400b8006 0xdc62d40178116))))) (q (q (q (q (w 0x110407e8ca50e1e 0x21c0e486cf164a 0x3642ec81cf0dba 0x5c01c8c23035a) (w 0x2c00480190006 0x640058017196e 0x11e414b82228017 0x5e02282331106)) (q (w 0x1bbc07d86910131 0x339c61c8a6101ae 0xefc060887c8037 0x840758abe8053) (w 0xa4166801b15e2 0x121423d8657065a 0x80406489f7077e 0x166c18882ef01ae))) (q (q (w 0x6842a984630bba 0x5c0228233035a 0xc00c800b0ac6 0x98c1a6401b9a8e) (w 0x20402c402983ca 0x10c04580110052 0x8cc2a9801b1a8e 0xc4402288830342)) (q (w 0x6e00c800b0006 0xc00c802d0ae5 0xa600d8563014a 0xde0d680090215) (w 0x2512029c4dd19e5 0x1f2403183330512 0x340c02985d91972 0x294014804113ee)))) (q (q (q (w 0xdc00d8563005a 0xa600180190016 0x1edc003896f0cad 0x10cc29f83dd0c52) (w 0x34ac0d280411872 0x8cc23181130aa6 0xa405680430342 0x64188800b0036)) (q (w 0x78c3a740038006 0xc22b838a800f 0x6600184be8017 0x2bdc0a5801d0109) (w 0x6e0c380fb171a 0xa619980f50241 0x351c001801518b1 0xdc0018c92806f))) (q (q (w 0x1d04009849a806f 0x3bc17d82fd14ba 0x13443e5401393c2 0x323c39680f10042) (w 0x3322020c2cd0622 0x6744b2802100be 0xec420c809f003e 0x262c37b854b0a9e)) (q (w 0x10437286d30d22 0x1ea441788d7110e 0x342548c930116 0x15840ab85d50026) (w 0xc4400c80370006 0x1066a380d2803f 0xc6498153003e 0x10200fc019006e)))))) (q (q (q (q (q (w 0x842fc88bd0356 0xccc3e584d103c6 0x342548013003e 0x55c00788870baa) (w 0xc18885611926 0x4e01b801902a6 0x332401080290f95 0x12a461984c909ba)) (q (w 0x55c44385d50282 0xdc00c80030622 0x2974077401f8026 0x158400f802f13c2) (w 0xdc00c80030622 0x17540ab40138026 0x4c01b8003011e 0x7c0d78558803f))) (q (q (w 0x3162009c013035a 0x2c5d0401f9a8e 0x33240dd813d000a 0x1ba4477802114c2) (w 0x1bdc0758c59037e 0xc44601861f1a8e 0xde464980190bba 0x221c166801311f6)) (q (w 0x12a4068400b8006 0xc8c1a1802101d6 0x1b4c1958cc9030e 0x1bdc0a5814f121e) (w 0xde41888c0700c6 0xa641788d7059a 0x1bbc0a5807101b9 0xd0a017c1730672)))) (q (q (q (w 0x286c19585ff17e2 0x1bdc0a5857f121e 0xbc60380630052 0x235c41788eb0f52) (w 0xcb416683791926 0x198c04180208053 0x1a4437187810036 0xd6c37786ed0dd2)) (q (w 0xb34188859d0b4a 0xc9424a401b8baa 0x1cec44d80a9008e 0x7401287631386) (w 0x1ac448786b70002 0x1c74185821d0d5e 0x6341868b0d8a 0xde412382ab0379))) (q (q (w 0xb3418b8000803b 0x8ac0388aba8003 0xc2a012c0f902fe 0x40128323139a) (w 0x1e9c00d801d0d06 0x175441588d30f92 0xb341bc8c930052 0xcc4199832f065a)) (q (w 0x64045800b003e 0x4c47d8887006e 0xc00780031926 0x17546a38cf68003) (w 0x404780a3001e 0x140c5cb40018006 0x1bdc3c084c9162e 0x23bc03386e90042))))) (q (q (q (q (w 0x332400f800b8622 0x4c47d80370222 0xc44382cd1926 0x316200dc0190002) (w 0x6c0d68061025a 0xc0008c930116 0x20e45fc40018032 0x64188820d02ba)) (q (w 0xc00085610026 0x1c44d2401b806e 0x14413082af0d96 0x23bc0a782c706be) (w 0x6c6648a5b00da 0xde42ee88d70f52 0x4443801311f6 0xc64980370116))) (q (q (w 0xc5448e401d8032 0x1be435788ef1806 0x24ec28480c300da 0x742ea801b1992) (w 0x221c00988fb06f2 0xb2a00dc0370006 0x762a981c70f6e 0x1f2c04084dd11b2)) (q (w 0x74652401f9106 0x17543e4808109ba 0x2c13982c5003e 0x4444418cc9029e) (w 0xde4649801b001e 0xc443801311f6 0x600080370032 0x462c800304b5)))) (q (q (q (w 0x18401940018006 0x40d680d9001e 0xc64980370116 0x2d1c15140018032) (w 0x1c6c00086128007 0x3e02280548017 0x2d34251844f1035 0xd4432804901d6)) (q (w 0x1ac09240138046 0x21943f284430a12 0xde4009830f001e 0x158c09a885f10ee) (w 0x118c01182ef0192 0x2c00a80450002 0x226c3fa85b2801f 0x158c007806f022a))) (q (q (w 0x114231887706f2 0x217c00587f9002a 0x1ca007c00110ce 0x4443280690572) (w 0x217c433800f0086 0x54022846310ee 0x3e000800b0ff2 0x18d439c86b51641)) (q (w 0x219461c853f0692 0x217c08f8017136e 0x154c441846310ee 0x6842ad81e50fb6) (w 0x1fe400a808b008a 0x400780e10016 0x20402b89b68023 0x156c0f280110ac6)))))))) (q (q (q (q (q (q (q (w 0x3c07081a11106 0x1fe400a80450116 0x2e6a380010016 0x2e0058001123d) (w 0x1f40d489730191 0xec38d800a801f 0x465aa800b8002 0x4e00a89490015)) (q (w 0x600580011061 0x2a009c0130742 0x44c00540159a06 0x344c62a80c8802f) (w 0x269c06d84d7007a 0x9c4c2827b01fe 0x259c6a58009035a 0x2162004c713068e))) (q (q (w 0x183a00cc2dd08b6 0x1400c81f703ea 0x2a00cc627004e 0x158c008802d0d76) (w 0x29400a86090026 0x2c64985630016 0x440568462802b 0x7344e0401b8026)) (q (w 0x158430685490932 0x3400c83d70036 0x440098017004e 0x29420283a8801b) (w 0x5c009800b0982 0x2c05685730022 0x3600a800d0022 0x2e0068c930015)))) (q (q (q (w 0x5c28c8009014d 0x2c019800b0026 0x600083a10026 0xe24000400986aa) (w 0x3612980008017 0x2008c9330001 0x57c000401382c6 0x5e0ad8000802b)) (q (w 0x200cc36f0001 0x24127401b871e 0x7e1cc8000803b 0x2011c53d0001) (w 0xdb40004025873a 0xa61b28000804f 0x2016ca430001 0x241c2402f98ae))) (q (q (w 0xd61c680008067 0x5d2000c7110001 0x5c10140098012 0xcd411d4015802a) (w 0xde5aa8022802f 0xee164832f0639 0x4527823d06d1 0x8c64980370ac6)) (q (w 0xc61a58030807b 0x3ec3e480418042 0x3c44df819e8087 0xe1f48002808b) (w 0x29b43a5823f1175 0x28e42ff843f0422 0x249437b83191436 0x85c14483b113fe))))) (q (q (q (q (w 0x18642ec882b0b36 0x34940f94047866a 0x305c00284c108ae 0x191a024ca6d16d6) (w 0x1dc428b86450006 0x288a001c3350dee 0x5fc28486830702 0xec0a680f1027e)) (q (w 0x22ec0ce819f1622 0x11c00b80210092 0x243c19a85630e02 0x23cc30c80030da6) (w 0x8c2ec882b11a6 0x37c38740178bba 0x1f244c28b2b02fa 0x1e9c162802101d6))) (q (q (w 0x25ac654832102e2 0xa44145803b80ea 0xc369801700de 0x329430c8335044a) (w 0x20ac46988f111e6 0x177401185d90e02 0xdc2b18001007a 0x8c41880231292)) (q (w 0x8a024c0231926 0x1b743d340518bb2 0x10410c405380ea 0x294432d404181f6) (w 0x1f243a681e30422 0xcb442b85a9168e 0x894469882b063e 0x1b8c35787630b22)))) (q (q (q (w 0x8c029819f0d62 0x15418989fe80ab 0x14c36e82890082 0x3c402140418046) (w 0xa4c12180188087 0xb1442b82a706e2 0x1acc371868f0646 0x104021819f0d62)) (q (w 0x329402986dd0f4e 0xf4011805111e6 0x12404a80010b36 0x8c4a48563006e) (w 0x8c41880231926 0x6cc0dc813e8033 0x6401ec05119ee 0x13f200cc0231292))) (q (q (w 0xd240f1865705de 0xa441ab87c90083 0x158c01187011012 0x3e00780208093) (w 0x1e5a02ac75f0525 0x231c1e783f70a12 0x22ec23084330862 0x1bc03a8c170f4e)) (q (w 0xd2400780fb00aa 0x23cc01181710f92 0x6402485630e02 0x112007c0371012) (w 0x18d400387c90666 0xa241458701061a 0x3c01182a10ac6 0x1e40480370032)))))) (q (q (q (q (q (w 0x1f24143828d02e1 0x1c12183670082 0xdc00c85630046 0x16ec01740079012) (w 0x1e01b8019000e 0x1bdc36880470525 0xea007c3350762 0x8c404806f0522)) (q (w 0xcd41d886f70da6 0x134063801c805f 0x3c0fc80f701f2 0xbc00b819f124a) (w 0xec437b8701121e 0x166c01b85630046 0x23c419a88091056 0x5a007c8f3000e))) (q (q (w 0x8c00782a50516 0x1c4788809006e 0x35430b892a801f 0xcd4007800b0b76) (w 0xdc00c800711e2 0x8c41880230bb2 0x2522003c0231926 0x1e0038023007a)) (q (w 0x28a4256837b13d1 0xe0c009813f1176 0xd4c2ae89190f5a 0x20ac09e8023012e) (w 0x1abc4f188f311a6 0x2e487873b0dee 0xccc1ab82890641 0x8c41d8400f81e2)))) (q (q (q (w 0x186419a86450006 0x3c3e4804111e2 0x243c49386e30dee 0x20ac2ee819d0d62) (w 0x8c38088f311a6 0x4e2b18007027a 0x47200bc9f307f1 0x1f9c5a7828304e2)) (q (w 0x2cac3878015015e 0x22ec1e780170042 0x1d43d38c170866 0x166c174801300de) (w 0x20ac2b1805d0bba 0x4f401188f311a6 0x18640014013800e 0x8400587a68007))) (q (q (w 0x23c402180310dba 0x1b8c00787c90006 0x17740ce86b1121e 0x8c47988d31056) (w 0x4fa005c225027a 0xa2c56d80f11332 0x267445d83f70336 0xc60b8431121e)) (q (w 0x2c037805311e2 0x23cc0098ca5044a 0x42ee882b11a6 0x1c09e80230ac6) (w 0x8c4a480230bb2 0x8c5aa80231062 0x158c0138a4e8003 0x4003802316aa))))) (q (q (q (q (w 0xf400f80231926 0xe4a480228003 0x32f2000c0250002 0xa466d40078bb2) (w 0x42dd84751626 0x70c0158ba48017 0x2c2dd88df12f6 0x200c46688108017)) (q (w 0x7fc086400f8b76 0xef40168ce90406 0x160008005080a 0x113401f84c3197d) (w 0xccc03788b08027 0x21b43e4806501e2 0x4c2ec89491926 0x4e000801f0046))) (q (q (w 0x22c414582911371 0x17643e48333002b 0xae401189490046 0x8c0098831003e) (w 0x3c400a4013803e 0x8c2ec886d0f92 0xc00f80130dc2 0x4c00380228027)) (q (w 0x1401b4007804a 0x2c4c11e8034800b 0x4e2dd800106c6 0x1b4c65488cd06d5) (w 0x16ec19a85390dee 0x273c12f8032802b 0x8f44d8833f067a 0x6c33b850316ba)))) (q (q (q (w 0x197400087db0472 0x21a440c80130b76 0x13845998676802f 0x5dc2858b9f06e2) (w 0x219443385bb002e 0x28dc009800b13a6 0x2c01085c9002a 0x4c00285bb0046)) (q (w 0x2c0104015806e 0x4c00a82eb001e 0x4401f400b806e 0x16bc027805b0812) (w 0x329400685bf19b6 0x134401881550bb2 0xdc00080070046 0x213c02887a6801b))) (q (q (w 0xd2464884130b7e 0x3ec025832d0696 0x8c006802105e6 0x140008037000e) (w 0x2524006c0231062 0x281c431400f8046 0x1bc4c28b2b00ca 0x1c64888b10f4e)) (q (w 0x176447883350002 0x16f446f40118046 0x4407581010782 0x8c4188001000e) (w 0x22008c00f006e 0x22c43a280790522 0x23cc19a84af1452 0x14447888c71176))))))) (q (q (w 0x20c4000802301f6 0x1401180110042 0x7c001800f0016 0x8c09c8b548007) (w 0x118411040018002 0x4401080fb084a 0x3400380230002 0x252401188310006)) (q (w 0x8a000c01f0046 0x76c21280010072 0x8a000c0070002 0x1280011926) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h95 h96 h97 h103 h104 h115
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3971,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),Z1886,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z331,Z4057,Z331,Z331⟩,(R u82 Z1121 82),(R u98 Z2154 98),Z3321⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z702,(R u32 Z1515 32),(R u55 Z2613 55),Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z966 u115 115),(R u34 Z1924 34),Z2978⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,Z1182,(R Z2218 u111 111),Z3434⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),Z2358,Z3716⟩,⟨Z755,(R u127 (R u95 Z1598 95) 127),(R u55 Z2704 55),Z3908⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,(R u82 Z1012 82),Z2070,Z3087⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,Z2250,Z3495⟩,⟨Z622,(R u32 Z1413 32),Z2381,Z3762⟩,⟨(R u32 Z787 32),(R u98 Z1735 98),Z2787,Z3929⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),(R Z2115 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,Z1282,Z2270,Z3574⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R (R Z2537 u97 97) u115 115),Z3833⟩,⟨Z818,(R u34 Z1800 34),(R u55 Z2862 55),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),(R u103 Z1894 103),Z2948⟩,⟨⟨(R u103 Z336 103),Z4061,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u55 Z1136 55),(R u98 Z2163 98),Z3327⟩,⟨Z546,(R u82 Z1331 82),Z2332,Z3637⟩,⟨Z713,Z1533,Z2656,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),(R u98 Z1948 98),Z2994⟩,⟨⟨(R Z403 u104 104),(R Z4118 u115 115),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u32 Z1191 32),Z2223,Z3456⟩,⟨Z593,(R u95 Z1379 95),Z2363,Z3724⟩,⟨(R u95 Z767 95),(R u32 (R Z1627 u31 31) 32),Z2736,Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1239,Z2255,Z3510⟩,⟨Z631,Z1436,(R (R Z2456 u47 47) u64 64),Z3767⟩,⟨(R u32 Z793 32),(R u98 Z1740 98),Z2795,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u18 Z1087 18),(R u34 Z2122 34),Z3220⟩,⟨⟨(R Z510 u66 66),Z4152,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2276,Z3589⟩,⟨Z660,Z1479,(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R u55 Z2869 55),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3979,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u103 Z345 103),Z4081,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1148 55),(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨Z554,Z1341,Z2339,Z3644⟩,⟨Z719,Z1545,Z2691,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3003⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1200 32),Z2230,Z3463⟩,⟨Z612,(R u32 Z1399 32),Z2368,Z3737⟩,⟨Z779,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2751 u125 125),Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z2096,Z3117⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,Z1259,Z2259,Z3536⟩,⟨Z637,(R Z1443 u96 96),Z2474,Z3794⟩,⟨(R u32 Z797 32),Z1766,(R u63 (R u55 Z2811 55) 63),Z3938⟩⟩,⟨⟨⟨Z302,Z4046,Z302,Z302⟩,(R u18 Z1095 18),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z518,(R Z4156 u115 115),Z518,Z518⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z666,Z1500,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z2908 u104 104) u119 119),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,Z935,(R u34 Z1916 34),Z2966⟩,⟨⟨Z354,Z4095,Z354,Z354⟩,(R u95 Z1163 95),Z2198,Z3385⟩,⟨Z559,Z1355,Z2345,Z3670⟩,⟨Z724,(R u127 (R u95 Z1592 95) 127),(R Z2697 u115 115),Z3901⟩⟩,⟨⟨⟨Z176,Z4012,Z176,Z176⟩,(R u82 Z1007 82),Z2029,Z3015⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,Z2240,Z3488⟩,⟨Z616,Z1404,Z2374,Z3756⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1669 1) 34),Z2776,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,Z2106,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4144,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1271,Z2266,Z3553⟩,⟨Z648,Z1453,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3817⟩,⟨Z810,Z1781,(R u63 (R u55 Z2824 55) 63),Z3943⟩⟩,⟨⟨⟨Z317,Z4051,Z317,Z317⟩,(R u82 Z1113 82),(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z690,(R u32 Z1504 32),(R u55 Z2601 55),Z3863⟩,⟨(R u18 Z890 18),(R Z1875 u39 39),Z2921,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3972,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),Z1887,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,Z4058,Z332,Z332⟩,Z1126,(R u98 Z2157 98),Z3323⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,(R u82 Z1325 82),Z2329,Z3632⟩,⟨Z704,(R u32 Z1516 32),Z2647,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z967 u115 115),(R u98 Z1936 98),Z2989⟩,⟨⟨Z387,Z4115,Z387,Z387⟩,(R u32 Z1184 32),(R (R Z2219 u111 111) u123 123),Z3437⟩,⟨Z571,(R (R Z1367 u31 31) u59 59),Z2359,Z3718⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1599 95) 127),Z2710,Z3909⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4017,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1229 u96 96),Z2252,Z3496⟩,⟨Z625,Z1424,Z2435,Z3763⟩,⟨Z788,(R u98 Z1736 98),Z2788,Z3930⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,(R u18 Z1081 18),(R Z2116 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,Z1283,Z2271,Z3575⟩,⟨Z654,(R u95 Z1474 95),(R (R Z2538 u97 97) u115 115),Z3835⟩,⟨Z821,(R u34 Z1810 34),(R u55 Z2863 55),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1898,Z2958⟩,⟨⟨(R u103 Z341 103),Z4062,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u55 Z1139 55),Z2170,Z3328⟩,⟨Z547,(R u82 Z1332 82),Z2333,Z3639⟩,⟨Z715,Z1534,Z2668,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4005 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),(R u98 Z1950 98),Z2995⟩,⟨⟨(R Z404 u104 104),Z4119,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u32 Z1196 32),Z2224,Z3458⟩,⟨Z594,(R Z1391 u123 123),Z2364,Z3730⟩,⟨(R Z772 u111 111),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,Z2091,Z3111⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1247,Z2256,Z3521⟩,⟨Z632,Z1440,(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R u32 Z794 32),(R u98 Z1742 98),Z2804,Z3935⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u18 Z1088 18),(R u34 Z2125 34),Z3221⟩,⟨⟨Z512,(R Z4153 u115 115),Z512,Z512⟩,(R u18 Z1290 18),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z663,(R u95 Z1484 95),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2898,Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z3980,Z88,Z88⟩,Z917,(R u34 Z1910 34),(R Z2963 u125 125)⟩,⟨⟨(R u103 Z346 103),Z4083,(R u103 Z346 103),(R u103 Z346 103)⟩,(R Z1150 u31 31),(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨Z556,Z1343,Z2341,Z3649⟩,⟨Z720,Z1546,Z2692,Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,Z995,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3004⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1202 32),Z2233,Z3464⟩,⟨Z613,(R u32 Z1400 32),Z2369,Z3739⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4028 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1058,Z2100,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z460,(R Z4141 u115 115),Z460,Z460⟩,Z1260,Z2261,Z3540⟩,⟨Z638,(R Z1445 u96 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3800⟩,⟨Z805,(R Z1769 u39 39),(R u63 (R u55 Z2815 55) 63),Z3939⟩⟩,⟨⟨⟨Z305,Z4047,Z305,Z305⟩,(R u82 Z1103 82),(R u34 Z2132 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z519,(R Z4157 u115 115),Z519,Z519⟩,(R u18 Z1302 18),Z2307,Z3602⟩,⟨Z669,(R u32 Z1501 32),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,Z937,(R u34 Z1917 34),Z2968⟩,⟨⟨Z356,Z4097,Z356,Z356⟩,(R u95 Z1166 95),Z2200,Z3412⟩,⟨Z560,(R Z1362 u31 31),Z2351,Z3690⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),Z2700,Z3902⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u82 Z1008 82),Z2031,Z3016⟩,⟨⟨(R u1 Z421 1),(R Z4127 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2241,Z3489⟩,⟨Z617,(R u32 Z1406 32),Z2375,Z3758⟩,⟨Z784,(R u34 Z1719 34),Z2781,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,Z2109,(R Z3123 u128 128)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1274,Z2267,Z3559⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3820⟩,⟨Z812,(R u103 Z1790 103),(R u55 (R Z2829 u39 39) 55),Z3944⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4054,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3317⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,(R u82 Z1316 82),(R Z2324 u111 111),Z3616⟩,⟨Z694,Z1510,Z2604,Z3864⟩,⟨(R u18 Z894 18),(R u103 Z1880 103),Z2922,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u103 Z1892 103),Z2946⟩,⟨⟨(R u103 Z333 103),(R Z4059 u115 115),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1129,(R u98 Z2160 98),Z3324⟩,⟨⟨Z544,Z4166,Z544,Z544⟩,(R u82 Z1328 82),Z2330,Z3633⟩,⟨Z705,Z1525,Z2652,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u98 Z1937 98),Z2990⟩,⟨⟨Z393,Z4116,Z393,Z393⟩,(R u32 Z1187 32),(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z588,(R u95 Z1368 95),Z2361,Z3719⟩,⟨(R u95 Z758 95),(R (R u95 Z1600 95) u96 96),(R u55 Z2713 55),Z3911⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1025,Z2077,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,Z2253,Z3498⟩,⟨Z628,Z1429,Z2446,Z3764⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),Z2793,Z3931⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,(R u18 Z1082 18),Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,Z1286,Z2273,Z3578⟩,⟨Z657,(R u95 Z1475 95),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R Z824 u96 96),(R u34 Z1811 34),(R u55 Z2865 55),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3977,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u103 Z342 103),Z4063,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u55 Z1142 55),Z2174,Z3333⟩,⟨Z548,(R u82 Z1334 82),Z2335,Z3641⟩,⟨Z716,Z1535,Z2670,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),(R u103 Z1997 103),Z2997⟩,⟨⟨(R Z405 u104 104),Z4120,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u32 Z1197 32),Z2228,Z3460⟩,⟨Z599,Z1394,Z2365,Z3733⟩,⟨Z777,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z2093,Z3112⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1248,Z2257,Z3524⟩,⟨Z633,(R Z1441 u96 96),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2805,Z3936⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4044 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R u34 Z2126 34),Z3222⟩,⟨⟨Z513,(R Z4154 u115 115),Z513,Z513⟩,(R u18 Z1293 18),(R (R Z2299 u47 47) u61 61),Z3593⟩,⟨Z664,(R u95 Z1487 95),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,Z926,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z347,(R Z4091 u115 115),Z347,Z347⟩,(R u95 Z1157 95),(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨Z557,Z1344,Z2343,Z3651⟩,⟨Z721,(R Z1547 u96 96),Z2693,Z3899⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,(R u82 Z997 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3007⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1205,Z2235,Z3465⟩,⟨Z614,(R u32 Z1401 32),Z2370,Z3741⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),Z2753,Z3919⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z472,(R Z4142 u115 115),Z472,Z472⟩,Z1265,Z2262,Z3546⟩,⟨Z645,Z1447,(R (R Z2483 u104 104) u111 111),Z3813⟩,⟨Z807,(R u103 Z1777 103),(R u63 (R u55 Z2817 55) 63),Z3940⟩⟩,⟨⟨⟨Z308,Z4048,Z308,Z308⟩,(R u82 Z1107 82),(R u34 Z2135 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R u18 Z1303 18),Z2311,Z3613⟩,⟨Z670,(R u32 Z1502 32),Z2598,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1850 u104 104),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,Z940,(R u34 Z1918 34),Z2971⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,(R u95 Z1169 95),Z2211,Z3417⟩,⟨Z562,(R (R Z1363 u31 31) u59 59),Z2356,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),(R u55 Z2701 55),Z3904⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u82 Z1009 82),(R Z2034 u39 39),Z3017⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,Z2242,Z3491⟩,⟨Z618,(R u32 Z1407 32),Z2377,Z3759⟩,⟨(R u32 Z785 32),(R u34 Z1720 34),Z2782,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,(R Z2112 u97 97),Z3177⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,Z1277,Z2268,Z3560⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),Z2488,Z3823⟩,⟨Z814,(R (R Z1796 u97 97) u115 115),Z2859,Z3945⟩⟩,⟨⟨⟨Z328,Z4055,Z328,Z328⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3318⟩,⟨⟨Z539,Z4162,Z539,Z539⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z695,(R u32 Z1513 32),(R u55 Z2606 55),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1881 103),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u103 Z1893 103),Z2947⟩,⟨⟨(R u103 Z335 103),Z4060,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u55 Z1133 55),(R u98 Z2161 98),Z3325⟩,⟨⟨Z545,Z4167,Z545,Z545⟩,(R u82 Z1329 82),Z2331,Z3635⟩,⟨Z706,Z1532,Z2655,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),(R u98 Z1938 98),Z2992⟩,⟨⟨(R Z401 u104 104),Z4117,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u32 Z1190 32),(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z590,Z1370,Z2362,Z3722⟩,⟨(R u95 Z764 95),(R u32 Z1617 32),Z2732,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1032,Z2086,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4135 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1236,Z2254,Z3505⟩,⟨Z630,Z1430,Z2453,Z3765⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),Z2794,Z3933⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,(R u18 Z1083 18),(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4151,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1287,Z2275,Z3579⟩,⟨Z659,Z1478,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R Z828 u96 96),(R u34 Z1812 34),(R u55 Z2866 55),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u103 Z344 103),Z4064,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1145 55),Z2185,Z3335⟩,⟨Z551,Z1337,Z2337,Z3642⟩,⟨Z718,Z1536,Z2690,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z2998⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R u32 Z1199 32),Z2229,Z3462⟩,⟨Z600,(R u32 Z1395 32),Z2367,Z3735⟩,⟨Z778,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,Z2094,Z3113⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1251,Z2258,Z3525⟩,⟨Z634,(R Z1442 u96 96),(R (R Z2460 u47 47) u64 64),Z3793⟩,⟨(R u32 Z796 32),Z1746,(R u63 (R u55 Z2808 55) 63),Z3937⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,(R u18 Z1094 18),(R u34 Z2128 34),Z3223⟩,⟨⟨Z517,(R Z4155 u115 115),Z517,Z517⟩,(R u18 Z1296 18),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z665,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,(R u34 Z1912 34),Z2965⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,Z1158,(R (R Z2196 u47 47) u59 59),Z3384⟩,⟨Z558,Z1349,Z2344,Z3661⟩,⟨Z722,(R Z1548 u96 96),(R Z2696 u115 115),Z3900⟩⟩,⟨⟨⟨Z172,Z4011,Z172,Z172⟩,(R u82 Z1000 82),Z2026,Z3013⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,Z2236,Z3467⟩,⟨Z615,Z1403,Z2371,Z3745⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),Z2762,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z2103,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4143,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1268,Z2265,Z3547⟩,⟨Z646,Z1452,(R (R Z2484 u111 111) u128 128),Z3816⟩,⟨Z808,(R u103 Z1779 103),(R u63 (R u55 Z2821 55) 63),Z3942⟩⟩,⟨⟨⟨Z314,Z4049,Z314,Z314⟩,(R u82 Z1109 82),(R u34 Z2137 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,(R u18 Z1305 18),Z2320,Z3614⟩,⟨Z671,(R u32 Z1503 32),(R u55 Z2600 55),Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2912,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,(R u34 Z1922 34),Z2972⟩,⟨⟨Z363,Z4101,Z363,Z363⟩,(R Z1178 u119 119),(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨Z564,(R (R Z1364 u31 31) u59 59),Z2357,Z3706⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1597 95) 127),(R u55 Z2703 55),Z3907⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4015,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),Z2064,Z3071⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,Z2247,Z3493⟩,⟨Z621,(R u32 Z1412 32),Z2380,Z3760⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z2783,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,(R Z2114 u97 97),Z3196⟩,⟨⟨Z489,Z4147,Z489,Z489⟩,Z1280,Z2269,Z3572⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),Z2511,Z3830⟩,⟨Z816,Z1799,(R u55 Z2860 55),Z3950⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4056,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1120 82),(R u98 Z2152 98),Z3319⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z701,(R u32 Z1514 32),(R u55 Z2607 55),Z3868⟩,⟨(R u82 Z901 82),(R u103 Z1882 103),(R (R Z2934 u59 59) u61 61),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
