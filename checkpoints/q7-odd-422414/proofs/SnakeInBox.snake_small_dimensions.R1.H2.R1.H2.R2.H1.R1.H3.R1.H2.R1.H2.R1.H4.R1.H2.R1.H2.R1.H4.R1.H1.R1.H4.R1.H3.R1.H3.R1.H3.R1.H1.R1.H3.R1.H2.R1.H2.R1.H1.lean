import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2519689 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1490979) (lf 90119) (lf 90119)) (lf 88521357598865) (lf 1630343) (lf 1958095)) (node (node (lf 25840603766799) (lf 15369502784) (lf 25840603766799) (lf 25840603766799)) (lf 1044931881915957384) (lf 53331750412361) (lf 2048238)) (node (lf 117108257235091) (lf 97318524526737) (lf 138003542139091) (lf 3522881)) (node (lf 8043492070650799079562) (lf 1126003273486450842) (lf 16040648871) (lf 95667175669776))) (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 7084274890716363292816) (lf 58829174317131) (lf 958515)) (node (node (lf 113811198697611) (lf 128656685744206) (lf 113811198697611) (lf 113811198697611)) (lf 8633913991695816810658) (lf 132505178595473) (lf 3457297)) (node (lf 12282175639) (lf 8855234388183685070992) (lf 68725718605853) (lf 3539279)) (node (lf 121506572181645) (lf 106115557187757) (lf 136904835670185) (lf 10939990040))) (node (node (node (lf 110511187435657) (lf 128654538260526) (lf 110511187435657) (lf 110511187435657)) (lf 1384611) (lf 1053962173263995018) (lf 1117027413064843444)) (node (node (lf 114908697059465) (lf 138553498501216) (lf 114908697059465) (lf 114908697059465)) (lf 15906250925) (lf 6107586579) (lf 3490079)) (node (lf 87971199107220) (lf 3825639445) (lf 123709890863261) (lf 3309929)) (node (lf 88521357582479) (lf 9298010295745849426076) (lf 9224444023324234301610) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 105565599039546) (lf 13624270987) (lf 13624270987)) (lf 12282355879) (lf 8707854109071898132620) (lf 1711436585663037500)) (node (lf 5570256915) (lf 8781442908838841073806) (lf 1720518) (lf 3457327)) (node (lf 87421711769739) (lf 1531963) (lf 15101198496) (lf 3539315)) (node (lf 53328528793617) (lf 630851) (lf 139104396091597) (lf 95668115193886)))) (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 5973352521) (lf 1657386792527921232)) (node (node (lf 25840603750407) (lf 138551351017536) (lf 25840603750407) (lf 25840603750407)) (lf 58827831894059) (lf 62127843434513) (lf 3227907)) (node (lf 954862087250813074) (lf 132503030849705) (lf 1126020867820241098) (lf 3227973)) (node (lf 51129237069837) (lf 35738222026805) (lf 130857454583974) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 2031779) (lf 13355786375) (lf 13355786375)) (lf 8265006124671490523280) (lf 99739700883462732043010058) (lf 811059)) (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 4094009387) (lf 132506252353737) (lf 3293461)) (node (lf 100615985488007) (lf 1466419) (lf 123709890978005) (lf 3473755)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 59930564976683) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 12483739706) (lf 1138699) (lf 1138699)) (lf 1482921) (lf 7315628109) (lf 2040052)) (node (node (lf 114910844559501) (lf 2031717) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488486540) (lf 119860996235410) (lf 3227941)) (node (lf 1269787) (lf 16443154611) (lf 9298167940976811344076) (lf 3457387)) (node (lf 87971601793166) (lf 1441187618913386528) (lf 68727060930667) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 123157785346106) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1384489) (lf 1504246261309030414) (lf 139105067180221)) (node (lf 12013707411) (lf 1450033) (lf 14094483606) (lf 3359035)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 893029) (lf 3187075)) (node (lf 53328528777241) (lf 1745097) (lf 9298240007368016167116) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 15638012103) (lf 132507057856721)) (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 102816082665643) (lf 123709085573325) (lf 3416479)) (node (lf 17044108140551) (lf 106114751766673) (lf 9224362949183415074970) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 68723570860085) (lf 16712081641) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 129207314784459) (lf 2007157)) (node (node (lf 7600842271574581174410) (lf 131956025983066) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7315267629) (lf 8855446076609906966728) (lf 3293467)) (node (lf 6715326495144419672198) (lf 100617462112403) (lf 139103053766869) (lf 3375457)) (node (lf 17044242358287) (lf 106115557138589) (lf 1630362445917274154) (lf 123155503644696))) (node (node (node (lf 2885804043) (lf 14631223386) (lf 2885804043) (lf 2885804043)) (lf 1876149) (lf 15906480331) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899384334) (lf 7852433429) (lf 3162407)) (node (lf 32437673615379) (lf 100617327796375) (lf 53332555800657) (lf 3375473)) (node (lf 18144022470681) (lf 12953551008) (lf 110016382146554406048989228) (lf 123155772080156))) (node (node (node (lf 112710479093899) (lf 131953878499386) (lf 112710479093899) (lf 112710479093899)) (lf 7046832169) (lf 1071971074416656582) (lf 139104664395965)) (node (lf 12013756563) (lf 62125695688745) (lf 1794139) (lf 3522875)) (node (lf 102815008776339) (lf 138001394393267) (lf 1941733) (lf 3416479)) (node (lf 35736342700049) (lf 125358554317000) (lf 9298240007367613317292) (lf 10604027934)))) (node (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 106113677861009) (lf 15638012041) (lf 1085498367919390896)) (node (node (lf 96217938927759) (lf 119860592590926) (lf 96217938927759) (lf 96217938927759)) (lf 102816082649227) (lf 132505178595529) (lf 3383707)) (node (lf 87421443301511) (lf 132504104607913) (lf 53332555817037) (lf 3359055)) (node (lf 103914386186389) (lf 68723839311917) (lf 16712016041) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 119858445107246) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 129206509461643) (lf 139104933028053)) (node (node (lf 82209907429036952849072140) (lf 15369764960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992683) (lf 8855446076609906933904) (lf 3359007)) (node (lf 48932092846089) (lf 837768498751226002) (lf 139103053766813) (lf 3514795)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 138004481728683) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 15704965226) (lf 10403029131) (lf 10403029131)) (lf 100617059377319) (lf 14027432077) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524477583) (lf 16443482325) (lf 3162411)) (node (lf 50031738740763) (lf 100617260679318) (lf 1585320401054597152) (lf 3506545)) (node (lf 18144022437905) (lf 614467) (lf 132507057873069) (lf 16644276252))) (node (node (node (lf 918828891648401546) (lf 113262583201856) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749927) (lf 1071970524325265550) (lf 1139548160517701820)) (node (lf 1220629) (lf 62126769446957) (lf 1558296054712647706) (lf 3375425)) (node (lf 120409073901723) (lf 138001260109979) (lf 16040927431) (lf 83572547584016)) (node (lf 88521357631641) (lf 1646791) (lf 16175194287) (lf 16644292638))))) (node (node (node (node (node (lf 286727) (lf 1491107) (lf 286727) (lf 286727)) (lf 106113677910169) (lf 1646665) (lf 1958063)) (node (node (lf 43432789811215) (lf 128655746220096) (lf 43432789811215) (lf 43432789811215)) (lf 1400875) (lf 62127843434569) (lf 3162371)) (node (lf 99516339626131) (lf 132503030849709) (lf 121510733439131) (lf 3547567)) (node (lf 8043618171440365453450) (lf 1126003273486385306) (lf 130857454813382) (lf 12214992912))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 8264866511433774596240) (lf 58829979639883) (lf 7852548147)) (node (node (lf 96217938911367) (lf 131955220676686) (lf 96217938911367) (lf 96217938911367)) (lf 8633859947400709554314) (lf 132506252353741) (lf 3490065)) (node (lf 100615985488019) (lf 8855301943827497320592) (lf 68725987057749) (lf 3211609)) (node (lf 121508719730837) (lf 106115557187741) (lf 9150666052578913616040) (lf 95667712540696))) (node (node (node (lf 110512261243017) (lf 131953073193006) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 1679437) (lf 1135041811574325428)) (node (node (lf 97317584773263) (lf 15705350250) (lf 97317584773263) (lf 97317584773263)) (lf 12684992653) (lf 14698586323) (lf 3522847)) (node (lf 84122707067016) (lf 7852204085) (lf 139103322218653) (lf 3342697)) (node (lf 87421577519247) (lf 9298023808193998979228) (lf 9224435015574619766954) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 12482797626) (lf 11476885643) (lf 11476885643)) (lf 11745419399) (lf 1695823) (lf 1711436585662906428)) (node (lf 82814444134824463330082835) (lf 1071953480082866318) (lf 1720470) (lf 3506479)) (node (lf 102815008792731) (lf 32439015923739) (lf 123709823778976) (lf 3228021)) (node (lf 53330676293663) (lf 696387) (lf 139104396091565) (lf 12215107614)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 7047094345) (lf 1657386792527921200)) (node (node (lf 43432789794823) (lf 13825065027) (lf 43432789794823) (lf 43432789794823)) (lf 58827026554891) (lf 62128917192781) (lf 3293443)) (node (lf 954862087519248530) (lf 106114751783057) (lf 990912328639266970) (lf 3293509)) (node (lf 51131384569869) (lf 35738222026797) (lf 130857051930790) (lf 113259361976336))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 99740291179273090748661770) (lf 679987)) (node (node (lf 6420178585566483398790) (lf 14630559834) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234859) (lf 123709085524113) (lf 3211543)) (node (lf 10671546503) (lf 3959857203) (lf 123709890977997) (lf 3490139)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 58830516477995) (lf 10201096216))) (node (node (node (lf 1006739467) (lf 12886392896) (lf 1006739467) (lf 1006739467)) (lf 1876137) (lf 7315496973) (lf 2040040)) (node (node (lf 114910844559497) (lf 2031845) (lf 114910844559497) (lf 114910844559497)) (lf 1433647) (lf 1744981) (lf 3260709)) (node (lf 32437673631771) (lf 12685058197) (lf 8265136760400524181660) (lf 3539307)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 62129722712141) (lf 10469531676))) (node (node (node (lf 9887797121270329483274) (lf 12483076154) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825541159) (lf 1504245711217672206) (lf 139105067049149)) (node (lf 10403111059) (lf 35737416622125) (lf 53332287332377) (lf 3391803)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 958565) (lf 3219847)) (node (lf 35736342732817) (lf 1876169) (lf 9298240007368016167084) (lf 113260301500446)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 13490512009) (lf 132506789224625)) (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 96218878664843) (lf 132505178595533) (lf 3482023)) (node (lf 1252013892092182534) (lf 132504104607917) (lf 1126020317460381850) (lf 3342663)) (node (lf 103914654638235) (lf 68723570860061) (lf 16175145161) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 120410282221707) (lf 8389566549)) (node (node (lf 7600842271574581174406) (lf 16644784218) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7315365933) (lf 8265082710607389065360) (lf 3391773)) (node (lf 1253401) (lf 102816485367955) (lf 121510733455517) (lf 3408225)) (node (lf 10551681742394114621454) (lf 139101174472885) (lf 1630361895557480490) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 15033876576) (lf 2885902347) (lf 2885902347)) (lf 1026919682631073954) (lf 13758980237) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 16644915306) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360112928808026126) (lf 14832804051) (lf 3211559)) (node (lf 50029859659795) (lf 12282380454) (lf 1585320401323098192) (lf 3408241)) (node (lf 18144022470673) (lf 106115489988768) (lf 110016824868412175078228012) (lf 15369207836))) (node (node (node (lf 112711552835723) (lf 16644522042) (lf 112711552835723) (lf 112711552835723)) (lf 3825541129) (lf 936862535504150670) (lf 1139548161054703836)) (node (lf 14161240211) (lf 35737416622097) (lf 51133398212635) (lf 3277117)) (node (lf 120407194820755) (lf 138001394393259) (lf 2007269) (lf 3473789)) (node (lf 53328528744465) (lf 1630279) (lf 16175194347) (lf 15369224222)))) (node (node (node (node (lf 1543626759) (lf 15033720928) (lf 1543626759) (lf 1543626759)) (lf 123705863905425) (lf 1044949476249747592) (lf 1085498367650955440)) (node (node (lf 113810124972175) (lf 123159127523406) (lf 113810124972175) (lf 113810124972175)) (lf 129205167055019) (lf 114912858284177) (lf 3244301)) (node (lf 100615985504407) (lf 132503030800529) (lf 68725987057755) (lf 3408207)) (node (lf 121506572230805) (lf 68723839311901) (lf 15638012073) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 123156980039726) (lf 40133852274697) (lf 40133852274697)) (lf 434211) (lf 129207314768011) (lf 139104933028021)) (node (node (lf 82209907429036952849072136) (lf 128657893703776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218155) (lf 8855446076609772716176) (lf 3408159)) (node (lf 84122774184073) (lf 1482805) (lf 139103322218709) (lf 3539297)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 9224444023324234498250) (lf 16644243480))) (node (node (node (lf 13624254603) (lf 16107618416) (lf 13624254603) (lf 13624254603)) (lf 11745435815) (lf 15906611405) (lf 1135045110511911098)) (node (node (lf 1204243) (lf 16913465468) (lf 1204243) (lf 1204243)) (lf 96218744414351) (lf 14832803989) (lf 3244331)) (node (lf 85231410240267290920763402) (lf 35737953542169) (lf 15101296848) (lf 3539313)) (node (lf 35736342749209) (lf 680003) (lf 139104127639757) (lf 138548935098396))) (node (node (node (lf 918828892453707914) (lf 119859653066816) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653513) (lf 1712209) (lf 9335178535360133824700)) (node (lf 29138736029715) (lf 62126769446953) (lf 1558296054712582170) (lf 3408193)) (node (lf 120409073868947) (lf 138001260044443) (lf 16040927399) (lf 85771570872336)) (node (lf 88521357631633) (lf 13490512007) (lf 1958123) (lf 138549069316126))))) (node (node (node (node (node (lf 548871) (lf 12482723875) (lf 548871) (lf 548871)) (lf 123705863954585) (lf 5973286983) (lf 16040714415)) (node (node (lf 43433863553039) (lf 131954281152576) (lf 43433863553039) (lf 43433863553039)) (lf 58827026571307) (lf 62128917192783) (lf 3187075)) (node (lf 99516339658901) (lf 106114751783081) (lf 121510733373595) (lf 3178821)) (node (lf 1286173) (lf 1126002723126591642) (lf 130857454813350) (lf 102264245534736))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624773784) (lf 50033081278475) (lf 7852417075)) (node (node (lf 113810124955783) (lf 16644685902) (lf 113810124955783) (lf 113810124955783)) (lf 8633913990596238000266) (lf 123709085556881) (lf 3522833)) (node (lf 10671546515) (lf 8855301943827497287824) (lf 68725987057741) (lf 3359067)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 1925227) (lf 12215058456))) (node (node (node (lf 900812294115631238) (lf 16644423726) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482915) (lf 6241755211) (lf 16712106216)) (node (node (lf 114909770817679) (lf 16107044965) (lf 114909770817679) (lf 114909770817679)) (lf 15906349229) (lf 14295916691) (lf 3178789)) (node (lf 87971199107208) (lf 12685058227) (lf 139103053717661) (lf 3359083)) (node (lf 720663361889681550) (lf 1581121) (lf 9224444022773874507946) (lf 12215091228))) (node (node (node (lf 13624369291) (lf 113262180548666) (lf 13624369291) (lf 13624369291)) (lf 12282290311) (lf 1504246261309063238) (lf 1711436585126035516)) (node (lf 10134659219) (lf 1071953480082833550) (lf 14094483606) (lf 3522863)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 128658163130530) (lf 3252619)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 132507057627309) (lf 102265185058846)))) (node (node (node (node (lf 1335431) (lf 548899) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 7047159881) (lf 1657386792527724592)) (node (node (lf 43433863667727) (lf 14630469699) (lf 43433863667727) (lf 43433863667727)) (lf 90067113590792198824411146) (lf 62128917192777) (lf 3326211)) (node (lf 1237015) (lf 132504104607919) (lf 1126020867820241050) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 1908841) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 120410416455883) (lf 6644457523)) (node (node (lf 7600770206283894702214) (lf 15369715802) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4094042157) (lf 132505178546321) (lf 3293463)) (node (lf 12282224791) (lf 3959840787) (lf 139103322218715) (lf 3539291)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 1630362445917470794) (lf 113259898847256))) (node (node (node (lf 2885787659) (lf 1491011) (lf 2885787659) (lf 2885787659)) (lf 1482925) (lf 14027432139) (lf 16712106216)) (node (node (lf 114910844690577) (lf 16912449637) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899417126) (lf 6241853525) (lf 3309861)) (node (lf 50029859676187) (lf 16443220149) (lf 9298154428528259072156) (lf 3244397)) (node (lf 87421510402190) (lf 106115489988768) (lf 62129722712109) (lf 113260167282716))) (node (node (node (lf 86321394720907) (lf 15369453626) (lf 86321394720907) (lf 86321394720907)) (lf 7046766631) (lf 131405666967751) (lf 139104664527069)) (node (lf 12013723795) (lf 62125695688749) (lf 53332287234073) (lf 3473723)) (node (lf 120407060603019) (lf 103916399648939) (lf 1876195) (lf 3375485)) (node (lf 53328528777233) (lf 1745101) (lf 8855504637150434525356) (lf 119857371365406)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 15638077641) (lf 1085498367919587536)) (node (node (lf 87420906365063) (lf 2031683) (lf 87420906365063) (lf 87420906365063)) (lf 102815948431499) (lf 114912858316945) (lf 3514795)) (node (lf 87421443301523) (lf 132503030833297) (lf 1810525) (lf 3162443)) (node (lf 121506840682651) (lf 68723839311925) (lf 16175145129) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 129207314800843) (lf 8389566517)) (node (node (lf 7600842271574514024582) (lf 138553095848026) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315234829) (lf 8855378520966094717072) (lf 3490077)) (node (lf 48929945346057) (lf 102816619585683) (lf 139103053766861) (lf 3473761)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 130307900334251) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 1491045) (lf 5033385995) (lf 5033385995)) (lf 1368103) (lf 14832771277) (lf 16846250203)) (node (node (lf 7674638256168252850316) (lf 138554169589866) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510375) (lf 16443416787) (lf 3309863)) (node (lf 32437673615371) (lf 12282380438) (lf 1585320401323098144) (lf 3457393)) (node (lf 35736342749213) (lf 12953452704) (lf 110016824881924623227781164) (lf 128653330300956))) (node (node (node (lf 95118293082253) (lf 138550948364346) (lf 95118293082253) (lf 95118293082253)) (lf 7046897705) (lf 1071971074416656526) (lf 1139548161054703804)) (node (lf 14161436819) (lf 62126769446959) (lf 50033349713947) (lf 3326269)) (node (lf 102815008776331) (lf 102816351084699) (lf 15638225095) (lf 3539325)) (node (lf 53330676293657) (lf 1468213065706651654) (lf 1974511) (lf 128653464518686)))) (node (node (node (node (lf 2617368583) (lf 1335397) (lf 2617368583) (lf 2617368583)) (lf 123708011454617) (lf 1663051) (lf 958563)) (node (node (lf 96217938911371) (lf 13825253454) (lf 96217938911371) (lf 96217938911371)) (lf 129204361715851) (lf 132506252353743) (lf 3293453)) (node (lf 10671562903) (lf 132504104607889) (lf 53332555816989) (lf 3457359)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 136905372803273) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 368681) (lf 981897982156300426) (lf 136905641074869)) (node (node (lf 114908697059469) (lf 131956428636256) (lf 114908697059469) (lf 114908697059469)) (lf 12685025453) (lf 1728595) (lf 3440927)) (node (lf 720660063086346376) (lf 3825639475) (lf 123709890928797) (lf 3178857)) (node (lf 88521357615255) (lf 139100905906333) (lf 9224444023324234498218) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 2031798) (lf 10403045515) (lf 10403045515)) (lf 12282306727) (lf 14832738445) (lf 2072701)) (node (lf 1543675923) (lf 131403384971407) (lf 16443416725) (lf 3359023)) (node (lf 85232590957988797898440714) (lf 35737953443865) (lf 15101296800) (lf 3359091)) (node (lf 53328528793625) (lf 811075) (lf 139104127639725) (lf 10603487262))) (node (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (lf 15637815465) (lf 53331750412365) (lf 1139544861982818492)) (node (lf 10182981059645284720658) (lf 62126769446929) (lf 1558295504352788506) (lf 3473729)) (node (lf 120409073868939) (lf 846779546229620890) (lf 15637995687) (lf 86871082516496)) (node (lf 106113677910173) (lf 1695943) (lf 16040943823) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910161) (lf 7047028807) (lf 1974385)) (node (node (lf 43432789794827) (lf 16644571200) (lf 43432789794827) (lf 43432789794827)) (lf 32438747488267) (lf 53331750412305) (lf 3195139)) (node (lf 117108525703317) (lf 97318524493969) (lf 138003407855819) (lf 3195205)) (node (lf 33537051025421) (lf 1548349) (lf 127558517047462) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 2031651) (lf 10134560903) (lf 10134560903)) (lf 8265006124671624741008) (lf 58829174300683) (lf 811091)) (node (node (lf 113811198697607) (lf 138552290541646) (lf 113811198697607) (lf 113811198697607)) (lf 1417261) (lf 132505178579089) (lf 3424531)) (node (lf 12282159251) (lf 8855301943827363070096) (lf 68725987057693) (lf 3391835)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 59930565173323) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 138550143057966) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417385) (lf 5436448781) (lf 16712106216)) (node (node (lf 114910844559503) (lf 16108003440) (lf 114910844559503) (lf 114910844559503)) (lf 15906218125) (lf 14698569875) (lf 3195173)) (node (lf 87971199090824) (lf 12148170901) (lf 139103053652125) (lf 3391851)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 119859250413626) (lf 13624500363) (lf 13624500363)) (lf 6715398561535624495238) (lf 1504246261309063182) (lf 139105067180253)) (node (lf 10403094675) (lf 1071952929991475342) (lf 1622166) (lf 3211577)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 860261) (lf 3449251)) (node (lf 35736342732825) (lf 1679561) (lf 139104127393965) (lf 105563719991326)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 14027399367) (lf 1657386792259289136)) (node (node (lf 87420906365067) (lf 15033172035) (lf 87420906365067) (lf 87420906365067)) (lf 90068884532266470469812234) (lf 62128917192721) (lf 3350935)) (node (lf 17044108140563) (lf 132503030849681) (lf 1126020867820175514) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 1621353596925313064) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 12215238702) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 129206509478091) (lf 1666395640378834994)) (node (node (lf 7600842263877932630150) (lf 128657491050586) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288702989) (lf 132506252353681) (lf 3244315)) (node (lf 12282159239) (lf 102816619602099) (lf 123709890977949) (lf 3318163)) (node (lf 1302559) (lf 139100906021021) (lf 1630362445917470762) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 13825917006) (lf 1812062219) (lf 1812062219)) (lf 1876141) (lf 14832738507) (lf 16980599019)) (node (node (lf 6493974569610265067656) (lf 16913309820) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417102) (lf 5973385237) (lf 3326245)) (node (lf 50031738724379) (lf 1098981675319574676) (lf 1843297) (lf 3285391)) (node (lf 1318945) (lf 12953551024) (lf 68727060930637) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 128655343566906) (lf 95118293049483) (lf 95118293049483)) (lf 3825606697) (lf 113813078204559) (lf 139104664527037)) (node (lf 14161207443) (lf 35737416622121) (lf 1549287205720621080) (lf 3506491)) (node (lf 120409073885339) (lf 103916399648923) (lf 1908965) (lf 3391869)) (node (lf 53330676293661) (lf 1876181) (lf 9298226494919463764140) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 14631067738) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 14027399305) (lf 1085498367919587504)) (node (node (lf 96216999387271) (lf 16912449603) (lf 96216999387271) (lf 96216999387271)) (lf 129205167038635) (lf 123709085573321) (lf 3547567)) (node (lf 10268893331) (lf 106114751733905) (lf 53332555817045) (lf 3342667)) (node (lf 86322065875085) (lf 35738221912093) (lf 16712016073) (lf 16644177936))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (lf 1859747) (lf 120410416439435) (lf 13724936101521842143284)) (node (node (lf 1187857) (lf 15033213024) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 8855446076609906966672) (lf 3522845)) (node (lf 48932092846103) (lf 819754100241744018) (lf 121510733389981) (lf 3490145)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 138004481728715) (lf 128653061865496))) (node (node (node (lf 9597722763) (lf 1876150) (lf 9597722763) (lf 9597722763)) (lf 1324080283297005574) (lf 15906513101) (lf 16846250171)) (node (node (lf 7674638256168252850312) (lf 16644964464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524510351) (lf 14295916693) (lf 3326247)) (node (lf 50029859659787) (lf 12282282134) (lf 1585320401323032608) (lf 3482023)) (node (lf 53328528793629) (lf 581699) (lf 139104396091627) (lf 131951865233436))) (node (node (node (lf 112710479126669) (lf 12885450816) (lf 112710479126669) (lf 112710479126669)) (lf 11879653543) (lf 1071971074416623758) (lf 1139548161054572732)) (node (lf 7748434236364146507923) (lf 62125695688721) (lf 1558296054712647754) (lf 3350935)) (node (lf 120407194820747) (lf 138001260109995) (lf 15638225063) (lf 3383707)) (node (lf 53330676293649) (lf 13893181639) (lf 16175194319) (lf 131951999451166)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 123708011454609) (lf 50033081294923) (lf 958547)) (node (node (lf 113810124955787) (lf 15369617486) (lf 113810124955787) (lf 113810124955787)) (lf 129205167022219) (lf 123709085573265) (lf 3375377)) (node (lf 10268893319) (lf 7084346957107568115856) (lf 51133398229021) (lf 3490127)) (node (lf 103914386137229) (lf 106115557187765) (lf 136905372803241) (lf 10200834072))) (node (node (node (lf 92919001391241) (lf 15369355310) (lf 92919001391241) (lf 92919001391241)) (lf 10773348927599370633250) (lf 1053955576194228362) (lf 1135043461982748852)) (node (node (lf 97316511015049) (lf 16644833376) (lf 97316511015049) (lf 97316511015049)) (lf 11879686285) (lf 6107603027) (lf 3473695)) (node (lf 720660063086346376) (lf 4094107701) (lf 139103322218701) (lf 3211625)) (node (lf 88521357615247) (lf 7084401006900703232156) (lf 8781713157805590528170) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 16912924796) (lf 11476787339) (lf 11476787339)) (lf 100617059360903) (lf 15906480269) (lf 1711436585663037532)) (node (lf 1812127763) (lf 1071953480082866342) (lf 14161600663) (lf 3408175)) (node (lf 87421711769747) (lf 1405154423310975000) (lf 123709823778976) (lf 3391859)) (node (lf 35736342749201) (lf 598083) (lf 130307900154029) (lf 10940039198))) (node (node (node (lf 43431850270727) (lf 12885729344) (lf 43431850270727) (lf 43431850270727)) (lf 15637749897) (lf 62127843434573) (lf 2056431)) (node (lf 86321931657363) (lf 106114751783085) (lf 121510733439179) (lf 3506497)) (node (lf 6862900449933387776138) (lf 1126003273486450858) (lf 15235342503) (lf 10939924496)) (node (lf 123705863954589) (lf 13893165191) (lf 16040943791) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23763c782f71075 0x20ca46fc5690ba5 0x1e1a470c2f705fa 0x2386470878105ea) (w 0xb3a471c48508c9 0x1ddc35c48e58102 0x1be2474c6f911cf 0x23a41e448eb8eee)) (q (w 0x23be0ac81b491db 0x22cc3fc887303c6 0x23ce34b870091e3 0x1b041e586950dfd) (w 0x23de0ac886891eb 0x156247cc7770db9 0x239c39848fb83c6 0x1ba247fc1b911fb))) (q (q (w 0x123c3be46e98eee 0x23ac36e49018fee 0x23ae21a85088dbb 0x11da481c2790b45) (w 0x1ddc3a849058056 0x125424d83f0920f 0x242634b86c28937 0x174c38487650e99)) (q (w 0x1ce435145d387ca 0x1c2614d82e68d47 0x1d42485c25f06ad 0xbd41e5490d91f2) (w 0x22c428e87d6921f 0x1b843ab86be9223 0x24561c687d69227 0x139a48bc1190395)))) (q (q (q (w 0x5640db4919823e 0x247614482ce9237 0x1e3a48fc7e10fca 0x72a490c1e303be) (w 0x4b40e649238412 0x249e20784e6924b 0x1a04494c58109cd 0x24b648981b69257)) (q (w 0x24be15c82bb0ce9 0x72a498c6e90df1 0x14b444449338416 0xb4249ac87b10fa) (w 0x1afc49bc6930dc2 0x161249dc1b91273 0x17d42c8893d84c2 0x221c44288331096))) (q (q (w 0xf2447481b8927f 0x250e47f85569283 0x25163b787710e65 0x71a4a3c49d0ac1) (w 0x4740e54949823a 0x25364a487e09297 0x253e41780a9109d 0x4fa4a8c6990ed9)) (q (w 0x1ce439b4953823a 0x155c4abc6ff12ab 0x1c724adc3c912b3 0x1934465471d8eae) (w 0xf52326c56f0ae6 0x12a42b0495d8632 0x258639c871e92bf 0x254435c49638dc6))))) (q (q (q (q (w 0x259647e855692a3 0x1dc437d49678366 0x5b400a49698ede 0x1ddc392496b82d2) (w 0x1bba4b7c73112db 0x1dc437549718d2a 0x1caa4bac6bb12e7 0x25ac433497192e2)) (q (w 0x205c00a496b900e 0x5bc0b3816b102f 0x25b43b6496b92d6 0x25e6416801492ef) (w 0x52405c80b0029 0x201c00a481b9036 0xf5415e83c0900f 0x125c1f8497b87a2))) (q (q (w 0x158429f853b12fb 0xff4238497f8aba 0x25f6295897c9303 0x260e29f853b07e1) (w 0xf4a4c2c2890fe9 0x261e1db86790582 0x194429a842d0a1d 0x262e23487ea9313)) (q (w 0x1bf24c6c6930dc1 0x12441f84937926e 0x1ae648386b8931f 0x264630786970eb5) (w 0x200c00a47018e02 0x264e34b86e49007 0xf4a4cac29305c5 0xd624cbc3b705fe)))) (q (q (q (w 0x14d41f8499984c2 0x1dbe3b8876e9337 0x1b1a360c6950d81 0x267611f86e70ed6) (w 0x267e0ba809f0391 0xb8a4d0c2ff04a5 0x1c141f249a38152 0x15c42b98674934b)) (q (w 0x233c4168252934f 0x8fc34786ce905b 0xf941a0870d0d1f 0x1b3e32986808683) (w 0x71a467c09d0391 0xc144d049a9822a 0x26ae1d283809343 0x26b61d286530705))) (q (q (w 0x26be16888f90e61 0x202a4d8c4c709c5 0x8d41ac49b3813e 0x2740e649b58462) (w 0x26cc43c49b782ea 0x1a6438c84689367 0x195c14d85c09373 0x26e64dc87309377)) (q (w 0xf3a4dec0a90399 0x194434049bf861a 0x270e49b83c89383 0x48c4e2c173038d) (w 0x27263bb8718938f 0x1dc439349cb8e62 0xfc4251855a939b 0x192c31c859d1306)))))) (q (q (q (q (q (w 0x164446c459d8c92 0x27461fe8476939f 0x11a44e9c71d0d7d 0x275e18983d293ab) (w 0x8d41a949d9876e 0x68c08549db8462 0x262a1a5c34b09b6 0x1a5435f871f0372)) (q (w 0x1a5637086e30d26 0x11dc23880610155 0x1c7e1a283528dc3 0x26821a5c0e50695) (w 0x262e4ed82610e3e 0x16224d0c4370a11 0xb9a4edc2610c06 0xe343ed49dd84c2))) (q (q (w 0xe6c42349df871e 0x23d40dc49e18f86 0x23244ce835e93c7 0x27963ff8014933b) (w 0x524dac9b50029 0xd1c08548139026 0x1f440a688a893cf 0x27ae14c82e293d3)) (q (w 0xce24f6c4c509c5 0xcbc1bf49ef8692 0x15cc32349f1873e 0x1a4c3aa49f38ade) (w 0x230429088a893eb 0xb142e049f78fa2 0x115c2f849f98572 0xfb425d49fb8ae2)))) (q (q (q (w 0x1ddc3a249fd87d2 0xe4c14483688e8b 0x280617983ca93ff 0x1102501c9370795) (w 0x1ddc3ae4a05889a 0x281e0fc81c68ebb 0x113c21f4a09823a 0x2a4505c50d0a26)) (q (w 0x283e4b483c6941b 0x284609581250029 0x1a0a509c5710bdd 0x1c3628a158ed2) (w 0xa141458a17847e 0x1d7e3b8875e9433 0x4f250dc28905a5 0x1b741e44a1d817e))) (q (q (w 0x1a0c0034a1f859e 0x1dbc3a946838d0a 0x288601984768d0b 0xa92511c1731035) (w 0x24c41b442a5856e 0x21cc14488449263 0x126624c83f0944b 0x1db234bc6970de1)) (q (w 0x149c32f46f18dd2 0x18c03285c4944f 0x28ae21a84789453 0x1bf238cc9070e31) (w 0x19ca349c7550d26 0x14c44cd47558bae 0x266e0bd850c920f 0x19023a4c7570e91))))) (q (q (q (q (w 0xa242d84a2d8692 0x1d1e3b88746945f 0x1a441c386eb06d1 0x1bae2c986148d23) (w 0x19e2486c90d059d 0x1da438a4a3189b2 0xf9421487050e2b 0x28ce10581c68853)) (q (w 0x156a4bec52912f9 0x2a44f24a35893a 0xbcc3ca4a37814a 0xb2c17a8a399086) (w 0x28e64708a389477 0x139a51ec5c90cc9 0x17243064a3f87ee 0x18041fe84789483))) (q (q (w 0x260630089809487 0x1f22522c52b07e1 0x2944d94a478726 0x5cc0e649b390f2) (w 0x292e12683269493 0xd62526c0f30305 0xa244304a4f8652 0x294e26983f094a3)) (q (w 0xc8a522c5291489 0x1912191c325048e 0x29562c683258c62 0x132252bc58d0c95) (w 0x9f43254a5989a6 0x125e24b898e94b7 0x263e376898d059d 0x29762fb849d08e1)))) (q (q (q (w 0x1b9252fc6570b75 0x3c41aa46e59322 0x48c530c1c71323 0x1e863d0801494c7) (w 0x1a6634c876d0cc9 0xf940038a150e09 0x138c269855c8e0b 0x9061208014942b)) (q (w 0x722532c4a907e1 0x11542ae4a67811e 0xe841c14a698ac2 0xf42536c67f14d7) (w 0x722537c3d5057a 0x1562538c08f0412 0x1ce43ac4a73891e 0x17f421a84708eb3))) (q (q (w 0x16862d0864494eb 0x117622a845d01a5 0x6d453bc8fd0aa9 0x144c227850c94f3) (w 0x29f63b886ba94f7 0x109620f84250e09 0x29fe20a840f0b11 0x14342848065087d)) (q (w 0x2a0e1cd83c69503 0x156c2ae82150969 0x17ba542c3ed07d2 0x1a6439245ef88b6) (w 0x2a1e18c86168d33 0x11a544c5c90b59 0x186a209c0290826 0x83c1e84a8b8b22))))))) (q (q (q (q (q (q (w 0x29f653e8726951b 0x2a3e0ac84fb11de 0x13ea532c4a314c9 0x17ba548c423029a) (w 0x17be30d86150582 0x1562549c6550991 0x2a5e0db8a9591fa 0x10f254cc14b0369)) (q (w 0x1e6a54dc3f10986 0x13a254ec77903a6 0xb43704a9f87fa 0x1bdc38b4aa188ee) (w 0x1c5e003842b0d1a 0x1cda2edc5db0b75 0x5940e447378eb2 0x15644e584648eb3))) (q (q (w 0x2a961c383829547 0x182254aca950369 0x16542c24aa7890a 0xc5c1ea4aa984ba) (w 0x2ab61dc83d09557 0x1f0a557c1dd0f45 0x146c28e8847075e 0x2ace1d18a8c9563)) (q (w 0x1992386c70d07c9 0x1f40dc4ab592d2 0x2ae63088644956f 0x138a55dc1cf0391) (w 0x11c255ec4e10066 0xe4c1b34abf88f6 0x182439b85529583 0x2b1610e83d09587)))) (q (q (q (w 0x121447187190c11 0x2b2618c83ce958f 0x2b2e3c0809b0fc1 0x183247ec8fd036d) (w 0x25bc2ab4acd890a 0x2b4622b855a959f 0x2b561f88ad388b6 0x192a56bc0ef06a9)) (q (w 0x1a1432f4ad98b32 0x240c2c54adb8c12 0x164432249038b06 0x2abe55787e095bb) (w 0x1ffc00a8a11022e 0x28460ac836a8fff 0x2b7e10589e11065 0x2b862ad85610a82))) (q (q (w 0x11542ae81ff15bd 0x1c2c1f24adf95c2 0x2b861058a688e17 0x2b2e0f181f71595) (w 0x1c0c08686c30371 0x119c4e585568d87 0x1562572c08315c7 0x1ce439549b99372)) (q (w 0x2b9e20e85ba8e57 0x198a574c3fd09c1 0x87c3c04aeb8de2 0x27840418aed9066) (w 0x1db435d8663036e 0x1c9439387770ee2 0x211c3e1814d09f2 0x20c0db4725839e))))) (q (q (q (q (w 0x1dde1f984688e4f 0x275604189d5036d 0xce24f3c0e913cd 0x8c41334339846a) (w 0x19062b9864084cf 0x1592321c5730c85 0x8d419b4565846e 0xa8611982a0866f)) (q (w 0x18fa151c2330545 0x15c42f6463f8ae6 0x168e2b785a28bdb 0x17a22f8c5710be1) (w 0x15c42f545e98ae2 0x27be11a89ee8bd7 0x28da51cc3c51471 0x8cc1524a37813e))) (q (q (w 0x28b62b98a2c854b 0x10aa1fac3d707e9 0x8b4147442b87b2 0x163e2b3858e851f) (w 0x17522b5c56b0c6d 0x15a42e845d58ad2 0xa36116828c8ba3 0x27b212bc22b04ad)) (q (w 0x8740a34637822e 0x2676413899c95df 0x1c5a542c53d1509 0x8b450c471787b2) (w 0x10961ec84249433 0x1a2cec9f30b39 0x1a34003468b8d16 0x1a1e34380068d1b)))) (q (q (q (w 0x38a003c689000d 0x1b1411f40e38d4e 0x1a9e363823e8d13 0x8fa362c6c9047d) (w 0x1b3411f46c78d96 0xf9638383e4847f 0x38a359c7710d65 0x1d5c35040e38ece)) (q (w 0x1ad639c86b48d43 0x1ada352c7030d49 0x1da438746b78e06 0x1b2e3b486d08d93) (w 0x1a1a366c7690db1 0x1dac35346878ed6 0xf963b583e48d4f 0x1a368c7650ec5))) (q (q (w 0x1d9436240078eca 0x1b1e3a786c68d8b 0x1aa234ec72f0d39 0x1cbc35646a98e5e) (w 0x1ac639786b08d5b 0x1c2a345c72f0d15 0x1bdc36b46d98e5e 0x1bd637b86f48daf)) (q (w 0x52346c6f70d19 0x91400a42318462 0x8de11b8014848b 0x52119c2330029) (w 0x90c00a4235846a 0x1bde40780148487 0x52381c81d0029 0x209400a47078fbe)))))) (q (q (q (q (q (w 0x1c3e3e080148e17 0x52397c8290029 0x1dfc00a47399042 0x360068252802b) (w 0x94a008c01104a5 0x15b42b240138026 0x159626a8a2c84a7 0x1c6a3a7c65511d5)) (q (w 0x25cc1b34757939a 0x1d960a78ac08ec7 0x1d9e008800d0469 0xa8a3b4c0630545) (w 0x1dae1c283810572 0x18323b8c00f01e6 0x1d8c35d477f8d26 0x1f064e981b68ec7))) (q (q (w 0x20c0a687df88d6 0x87c10b87810f86 0x1804340480f839e 0x20862fa8680903b) (w 0x11dc23880610881 0x186c1608a12904b 0xb142f648298c2a 0xe02516c67711d7)) (q (w 0x23843064ac182c6 0x1a3a578c47b093e 0x15c0d34af38732 0xf2257ac1610392) (w 0x2bc457bc38f0d26 0x2bc624f883311c2 0x183257cc5211521 0x23843b9848913ea)))) (q (q (q (w 0x2b7c10486650f02 0x2b7e534865d15c2 0x1994041839b15d9 0x25b4484876d036e) (w 0x1f840a68a910e5a 0x29a40e785c915be 0x2b7e2a087c30a2a 0x278429086991521)) (q (w 0xf2234cc65d0f86 0x1dfc1e44ab5956a 0x23841cd84890eff 0x82c10488330f02) (w 0x1a143304aed839e 0x1f8434c883295f7 0x4c00689e48d33 0x1f042334afd8022))) (q (q (w 0x2bfe00581828f83 0x2c0604184890f81 0xd522f7c5910bdd 0xba455a4b038652) (w 0x164430a861b0b8e 0x2c161d28678956b 0x2bb4583c601106d 0x2bb60ff87c30d02)) (q (w 0x1092584c40109d1 0x25dc27c44258982 0x2c362fd86809617 0x198a587c5790d01) (w 0x2c2e1c9814f1616 0x11aa588c12d0fc1 0x189427c4b138e3a 0xf1a58ac6630eca))))) (q (q (q (q (w 0x119258bc1b511d2 0x1a6258cc6090e32 0x211234cc209043e 0x20fc1f884d90c92) (w 0x2c7615d85f09637 0x8c258fc10d09cd 0x1b643a04b21805a 0x2c9603089e49647)) (q (w 0x2792593c0950395 0x2ca62718abd01d6 0x1434075806513c9 0x130c2718abd0a12) (w 0x2cb6102894a9657 0x1f0c3f0814b0e4d 0x87c10b820b0f02 0x14845854b2f839e))) (q (q (w 0xf4415e83209617 0x5cc4f24b3187aa 0xe841e94b3382ee 0x17243044b358626) (w 0x2ce658d855c966f 0x18ac30f8aeb0ec9 0x1a5c3b2461f8a42 0x1c9427c86210e5a)) (q (w 0x172434c47258c3e 0x20dc42184b5150a 0x20fc1f88b1b0ab6 0x2ce659c88210d33) (w 0x19cc33b8ab911d5 0x156c59c88470c72 0x20fc1f888451636 0x180441c8b0d1082)))) (q (q (q (w 0x28b433948eb8d02 0x143a55cc639145b 0x23aa59cc41d0292 0x20fc1f88b1b1656) (w 0x2cee25e84e291d7 0xe6c32b87251061 0x1f844198521029a 0x82410f87c31082)) (q (w 0x20dc25a8a850d32 0x20fc1f8855d0ab6 0x1a6632e88eb1636 0x1a64392c5910c95) (w 0x18c43244699908a 0x2cfe31c8648967b 0x20fc1f88699108e 0x2cf45854699908a))) (q (q (w 0x85c3e183930c3e 0x14840a78b149683 0x2d0e26a8ae8962b 0x1c041e54b458c92) (w 0xfc45a286988e03 0x198234cc845107e 0x1dbc1b38b458c42 0x4340da86bb12e6)) (q (w 0x52c1cd84c309c6 0x87c3e187e11066 0x12d454285c90412 0x20c40e7855b1086) (w 0x20fc1f8855d0cb2 0x210432888471636 0x23ac34c88390caa 0x18225a3c8450e4a)))))))) (q (q (q (q (q (q (q (w 0xe4c2c6863115f6 0x85c3e1864b0c92 0x28d442185c915e2 0x21044188847168e) (w 0x20e432a86590ca2 0x156c0e7847b0d32 0x211458d88eb0aba 0x53429084f88d33)) (q (w 0x28d607a8ad691d7 0x190256bc34d0cf1 0x2bc63398679069a 0x2bf258dcaad1065) (w 0x2ac433c4afd907e 0x7c1fa4ab18a2a 0x121423388e3168f 0x7c34687129693))) (q (q (w 0x119c5a484c1009e 0x121427b84fb11c6 0x2d2e08e84e29693 0x151e2a2854707e1) (w 0x23cc3904b4d8cf2 0x2d462e4865e969f 0x13845a9c0ef0991 0x1d342e84b5589ce)) (q (w 0x17d42c985828ba3 0x12f427c4b5787f2 0x1a025adc14916b3 0x4841334b5d8cae) (w 0xfe42c14b5f8062 0x186420a861696c3 0x119c5a3846496c7 0x2d9618e861a968f)))) (q (q (q (w 0x2bf25b3c12109cd 0xf441ea83b3062e 0x7b44198781130e 0x27925b4c1cf03de) (w 0x142428784c702da 0x2db61d8801096d7 0x84c5b7c31d07a9 0x4ac08f8aae96e3)) (q (w 0x4bc58447ff8ffe 0x2c2626389e4955f 0xa025b9c68f0e85 0x10ec2884281807e) (w 0x1074233451182fa 0x162c208858496eb 0xe141d682a296ef 0x2dee20084e696f3))) (q (q (w 0x2df61c18345066d 0x25940da4b7f870a 0xa7c0b583829703 0x16341f985829707) (w 0x1dc607a8770970b 0xf440a2834b028d 0xe8414b83828697 0x2e262e78608970f)) (q (w 0x156c25484a30d31 0x12a62078b548947 0xfe45aa4b8b87d2 0x164c4144b8d87d2) (w 0x2cea414c3e70bea 0x19543404b8f821a 0x2e4e20e850e9723 0x5140a380e50215))))) (q (q (q (q (w 0x2e564e984668217 0xfc25c7cb8f09f1 0x2c3229bc5370a66 0x116c58e4b978caa) (w 0x198a58ec5bb0b8a 0x1ccc3b78325864a 0x2ad655a847b0aae 0x2dea5ccc5f30d01)) (q (w 0x164455a4b9b8256 0x140c5578b32956b 0x23c0f98780973b 0x25340e487ff0f46) (w 0x1ffe0e787e1038e 0x20e24a6c3fb09cd 0x2c8c2c74b9f972e 0x119c38c860c9647))) (q (q (w 0x7ec03e88e11743 0x71c0e6841d03fa 0x20ca5d1c1650a1e 0xba41c389e1079e) (w 0x27d43b7860d0cca 0x149c2ab87350e66 0x20bc0968ba30f86 0x208442184850b92)) (q (w 0x1f8441c88471082 0x2e8e392884493c3 0x20cc470838f0efd 0x19925d2c1fd03f6) (w 0x149c1c98557128a 0x5945d281c6928b 0x20bc09689450f86 0x2e8c42184850b92)))) (q (q (q (w 0x20c442388411076 0x20ec41c89e10cb2 0xd5a4f0cb9f0fc2 0x71c0e58b33005a) (w 0x73c3f0882f025a 0x1f0c0b287fe9747 0x20e45d189e0974b 0x160c01a826693c3)) (q (w 0x9941ab4ba38b0a 0x27925d4c129174f 0x734263806116f6 0x2cca5d5c50d0a1e) (w 0x20bc0968bab1752 0x1f844f088390ca2 0x210c2fa85ee93c3 0x17be41f847b090a))) (q (q (w 0x100c4a285370f85 0x1b6c213858f051a 0x1b1454485af0e86 0xab431a861d0d1e) (w 0x183432f866504e2 0x20f441f85c90c12 0x27d439887450ffa 0x155c399876f0e6a)) (q (w 0x1404271428d8a2a 0x2e743ff42ad9042 0x4b41568843051a 0x1f8442285ef105e) (w 0x139a156c8471082 0x20bc096840387f2 0x2e7c4f082ad120e 0x20e43f0883b107e)))))) (q (q (q (q (q (w 0x139c03e8776855b 0x165c5b04427839a 0x1b6e0978b7a8a03 0x192a4f0c6551731) (w 0x1f0c29b8b618b2e 0x198a5cec83f03ae 0x27e433c4bab8c42 0x2c242704bad8bba)) (q (w 0x2b1c1f883f30866 0x192c20e858d0b2e 0x2c2641f8b2b16d6 0x20c05d81350371) (w 0x84c3d182e90f02 0x20cc1e88a8d079e 0x18c43308387071e 0x1a9448488450c92))) (q (q (w 0x4d63a9876f0eb6 0x2c8a5d7c38f078d 0x1824306840d04e2 0x2c2432c8831026a) (w 0x149c29185250f86 0x20d441e85570ab2 0x211c242882f0db6 0x15f41ab4135908a)) (q (w 0x2c26325827189ce 0x7743d18b238242 0x27d452b86089763 0x20bc5d881350e6a) (w 0x21143928843090a 0x131c0b4850c826b 0x2ece5b5843313ca 0x1c9442185c90269)))) (q (q (q (w 0xf2209ac845108e 0x4d44204bb5871e 0x2e7c156883b1072 0x14342198b28826b) (w 0xcb450b4b298a12 0xd9c19e808b176f 0x242434b83c7036e 0xcac5db4bb991e6)) (q (w 0x11a42d3808b0c5e 0x169e2e6848511c6 0x4841128047019d 0x1d842d383f309ce) (w 0xbec0a58bb90e42 0xeb441988e11062 0xe1c57e83b70586 0x19cc33c86310c76))) (q (q (w 0x183c2e385cd05d2 0x1ff441a883d0c12 0x20ec2428845035e 0x2c3c27342c38f86) (w 0x20c44848a99021a 0x174161817d0eb6 0x279402484330a1e 0x1f0c59484bd098e)) (q (w 0x165c2cc83f11766 0x1944595883f0b1a 0x211441d8bb10db6 0x20bc41088430c96) (w 0x21145cf8841055a 0x4d641c81350ca2 0x210a161c63b0c8d 0x17bc3928b9d051a))))) (q (q (q (q (w 0xa364238841108a 0x4d41468b61120d 0x20e4422883f173e 0x176a09ac2ad1076) (w 0xeb433c428d8862 0x3c419b42ad8bba 0x192a2d3c37f0706 0x2bb43f045cd882a)) (q (w 0x18243ad89090e4e 0x1e04287858d0292 0x1a64252844d0c96 0x11ec2ae81cf0b9a) (w 0x21042e488450ab6 0x128c4218847173e 0x2ed22edc1351072 0x2424597883311c2))) (q (q (w 0x1634304875b11e6 0x20c434c84a50c96 0x17242ed86590b9a 0x210c23d8b9f1082) (w 0x1574251855b039e 0x211c41c8135108a 0x14ac5b086988947 0x211409a88390946)) (q (w 0x2ccc0de8b7a8947 0x17be2e686988bb7 0xedc325859915f9 0x20bc27381210442) (w 0x176c3f089d507e6 0x143c31d81490326 0x11343c086730cf2 0x73c32884a508ae)))) (q (q (q (w 0x21142ad847b0aba 0x4d441c84a30a5a 0x128c296855b0bde 0x4d641c8135108a) (w 0x4b42718b5b084d 0x128e5c781b48327 0x13d427083f311c5 0xcd41ac44f5897a)) (q (w 0x13922f7c1270bb7 0xd5c26a87618afa 0x2bb6090864b0c92 0x27d432f8a550c11) (w 0x2956399876f0e6a 0x190a587c63d0c91 0x25b40c94b29869a 0x1744f241939392))) (q (q (w 0x73c3ff81cb01e6 0x138c0c987310aae 0x1f8441786db025a 0x128a0c9c1350a36) (w 0x1cec398890912da 0x5644178bb10aae 0x1c9442184850326 0x4d4423851b108a)) (q (w 0x2c3432b88311076 0x17741de86788327 0x193c58644a38c9e 0x5120c9c1930fff) (w 0xfb434c4b2f807e 0x5644ea4b3387d2 0x1e0452f87e11062 0x129422b844d03fe))))))) (q (q (q (q (q (q (w 0x14842ad87c308f6 0x2d6e53481cf0a2a 0x2e3e226844f0ab5 0x187c1b4897109f1) (w 0x8243e187e1029a 0x12242ad87810a82 0x183a5cec13508f6 0x17c05a4af795ee)) (q (w 0x86c2ad841308ba 0xba447084a50412 0x20cc1c78b9d15ee 0x16fc41882831682) (w 0x10042ba8b5b14be 0x163442385fb0b32 0x210c53481cf07e6 0x2b4c5c784630b22))) (q (q (w 0x13c45aa84110d32 0x2114599864b026a 0x2a220c9c7ff0326 0x2b6c3a8861d0e8a) (w 0x210c24285c90c12 0x108c422858d0b22 0x117609a851b1082 0x1174418c64b1089)) (q (w 0x11760c9883b108e 0x2bf252fc6531561 0x17b2558c3bb077a 0xfb44f281ad00de) (w 0x2d5436d84d7098a 0x189c27e814909c2 0x1d444b687450b5a 0x171c563860907e6)))) (q (q (q (w 0x20bc420842309e2 0x27ba313c843090a 0x15f41ab8353024e 0x297c33e863916aa) (w 0x14743e18ab10c4e 0x20bc2c684f10a2a 0x2d22313c5990b22 0x1d4420289c912da)) (q (w 0x108c56386091586 0x2c442714a5f890a 0x13dc2ab84bd1762 0x1c6c38e89cd0e6a) (w 0x13ec27a84f69563 0xf942658b5489eb 0x154c2028b470e22 0xfcc27a89cd0e66))) (q (q (w 0x297c2e58ab111c6 0x164442184850c4e 0x20d441e858d105e 0x210421184f10ffa) (w 0x117441d81350326 0x2c6222ec831108a 0x2d542ad83f308f6 0x164442185c915be)) (q (w 0x2d8432586990b1a 0x64c420842309e2 0x11745998845026a 0x203c3f044cb908e) (w 0x1d4430788e10416 0x12941f984651392 0x156c2ae8b5508f6 0x165c42186991306))))) (q (q (q (q (w 0x13c441f858d0b22 0x4d40c988410846 0x2114265845d1666 0x109209ac8450c96) (w 0x15dc1ab4193897e 0x11761978354884b 0x198a25fc64f0d01 0xb1433b44cb941e)) (q (w 0x154e2e3867489eb 0x2cda313c45507e1 0x27e41c147fd890a 0x20c62f18674901f) (w 0x13e241ec3a1079d 0xe4c58a41b18362 0x26c0fd81c893f3 0x7a45d287e0941f))) (q (q (w 0xff42c14a5f83ba 0x26c0e44ab18c02 0x1f843e1878102ca 0x73c0ee81e903e6) (w 0x2b0e26a86488137 0x2b1e57483fd16aa 0x24161ff890509cd 0x162a56fc09308f1)) (q (w 0x2ac42cc84e716be 0x1c542154afd87fa 0x18e41f8442b934a 0x20dc2788ac68e2b) (w 0x1f44a14b11826a 0x11c423c8a5f08f6 0x4b421b87a30fc2 0x139c4f2810d0242)))) (q (q (q (w 0x2ba41fe86db098e 0x4d441b882f0c02 0x297e55c83f09287 0x20ec58889431071) (w 0x241459284769287 0x143a55cc3fd1302 0x3bc2734b118a6e 0x2ae657483fd1572)) (q (w 0x2c561f483f716a9 0x3da58cc6011571 0xbec34740f78202 0x250c422410185f2) (w 0x1634174860a9287 0xf42592c647079e 0x1f423a4b418426 0x124e24984989693))) (q (q (w 0xf4224cc3fd1049 0x16545434825869a 0x294e2278a52950f 0x18245adc7370ab1) (w 0x163458c847b16bf 0x242455b4b8f9562 0x141c086875b08f2 0x154427084e70c12)) (q (w 0xff45588b8f0b1a 0x4d441b89431076 0x210442185c90cfe 0x250c28d88390caa) (w 0x164455845519076 0x142a421c8451083 0x20da237c4e908de 0x94c2a881351086)))))) (q (q (q (q (q (w 0x250c28d88390caa 0x2dea2a8c8471076 0xffc23c88438056 0x2ade2fe843516d6) (w 0x10540188bb307e1 0x2cac55c84e70b16 0x94c30083fd1562 0x1f0c28a883f156e)) (q (w 0x211c28d88390a4e 0x4d441b883b1286 0x131c23745518aa2 0x20ba237ca37024a) (w 0x59423781cd025a 0x1f8409a88370a2a 0x1f0c28d88390aa2 0x20ec4a188470a4e))) (q (q (w 0x1546563884488df 0xff427380ef15d1 0x3cc0758a9e905f 0x4d42a88836946f) (w 0xfb42f08af08aa3 0x17442189e48bc3 0x10d4263850f08f2 0x19444a185150e9e)) (q (w 0x20dc1fe860108de 0x17423c474f826a 0xc4216898913ca 0x2cac41784e707e2) (w 0x2ac42c58b19082a 0x20fc1fe874f04a6 0x154432889430a2a 0x4d441b860108de)))) (q (q (q (w 0x1d3e13b826688df 0x183a4c4c3ed0bd9 0x123c5398ab78e6e 0x94c57e884494e7) (w 0x11bc04d87a30caa 0x250c423851b1072 0x1a0409a88371076 0x26e09a88370c02)) (q (w 0x20e604d89c10aa1 0x5844f28acb122d 0x1e8c3f08a0f02be 0x2ab441981f503c6) (w 0x1f865b487c3039e 0x1f843c081f71635 0x20e433f8b690f86 0x145423781cf0136))) (q (q (w 0x4d441b883b1286 0x11be24b855a8137 0x4d441b809b1666 0x48c0e347c3907e) (w 0x20e624b85608fc3 0x1a6409a8b15106d 0x26c3e185410a5e 0x153422789808f87)) (q (w 0x2ccc24b855b0f86 0x26c09a8837107e 0x1f0e4b88368889f 0xfdc23884ff09c1) (w 0x4d441b8b33092e 0x26c2958699107e 0x20fc59984970ab6 0x26c2278135106e))))) (q (q (q (q (w 0xfdc09a8b0687ef 0x1544296855a87ef 0x20fc599849707ee 0x26e09a88370136) (w 0x19d209ac63b0c91 0xba41e743f78582 0x1e62298078889f 0x183a2a8c14f09f1)) (q (w 0x3bc11848378b1a 0xffc273483b8062 0x111c267834087ff 0x63c0c6826f055e) (w 0xd060af8802855f 0x139a267c29b0709 0x2ed23bbc9c90eee 0xd0241fc51b12b2))) (q (q (w 0xa7c1c2434182c2 0x245e0928802908f 0x21424a1c6931481 0x1b7416749598846) (w 0x5440aa868c8dbb 0xf1c1a1866293cb 0xbbc3444343872a 0x55c3454a0f85d6)) (q (w 0x14f41f84ab982a6 0x2bf62ad8acb8a82 0x2c1e1c4835b078d 0x8fe17582ef047d) (w 0x2c661c183450709 0x215c00980111005 0xb416c874e9637 0x2c6e0068b1a8e9f)))) (q (q (q (w 0x2cae32b829b0705 0xb9a599c0a108f1 0x266a152c2e5054a 0xc3c172499b8cb2) (w 0x2dae327875496d3 0x13da5c7c25b0b09 0x5c44014b9d92de 0x272c2334b9f82ea)) (q (w 0x2c6e42b8b1a9397 0x2c6a5d2c3b107a1 0xf525d8c3b50762 0x96c16f4bb3840e) (w 0xe0c078837e976f 0x2eee0a681b69773 0x1efa5dec2530b15 0x1bc451e4bbf83da))) (q (q (w 0x14325e0c39313fe 0xb425e1c651120e 0xd2419b4bc584aa 0x2f262e3860c978f) (w 0x2f2e270883b09cd 0x2432372c6e505a1 0x2922486ca410512 0x24c41e44a49824a)) (q (w 0x2f361a283c29263 0x189a5e7c0ed0469 0x189e289850f09a6 0x2712502ca0508ed) (w 0xaa450b49c5824a 0x285e14c8b7e8553 0x250e17e89431769 0xd5a21fc43f0a15))))))))) (q (q (q (q (q (q (q (q (w 0x8c41734bd184c2 0x18144e84bd38466 0x162c13c826697ab 0x7d43d74bd78b06) (w 0xe340f583c897b3 0x22f4250878e97b7 0x288a5eec2f505e6 0xe7c19b4a2382ee)) (q (w 0x2f7e32c8383070a 0x1e825f0c125038d 0xff42c54be3824a 0x2f9e0bb81c897cb) (w 0x1e125ebc3fd17ad 0x17f45ae4be985ee 0x18c457d860a97d7 0x2bee32586490b1a))) (q (q (w 0x2ac2366c6cd0d11 0x94a5f6c56d0ade 0xff42734bef8872 0x2fce189883c97e3) (w 0x1a6e003869b00d5 0x162a338c6711651 0xe0a594c02d005e 0x14e42874bf58cb2)) (q (w 0xe025fbc65102ca 0x188c3304b7996f2 0x2fe616085ec8c47 0xd5c1a98129179d) (w 0x2ff62fb868097f7 0x125a5ffc5910b09 0x179c33c4c018a7a 0x30161a283389807)))) (q (q (q (w 0x301e2de84510b89 0x3026042808d0ef9 0x30243f580810f15 0x3036244860e9817) (w 0x15625afc48516bd 0x1e1a4e5c4851396 0x303e43e87e703c2 0x1f32608c163038d)) (q (w 0x304e43287eb0296 0x21c43fb814b0fad 0x17cc2ec85bc982b 0x30662428466982f) (w 0x121460dc2f510f1 0x1f9a60ec6090c16 0x2c1260fc879011a 0xbfc0064b058ca6))) (q (q (w 0xbfc3b34c21860a 0x344034c23860a 0xe12612c86d0022 0xb8a613c1790cb2) (w 0x8c416f4c298c06 0x30ae008800d0466 0xb8c16f805d1641 0x1dde3bb87309643)) (q (w 0xdf2612c0131849 0xa641194c2d866e 0x30c65dc8b20985f 0xe0a615c0131855) (w 0x140c52c4c319862 0x3400887068a07 0x29663f980130fe6 0x3400880131015))))) (q (q (q (q (w 0x28c4054c339102 0x30de2fc82de986b 0x185c30d84571425 0x30d604e8c349873) (w 0x30ee0b881751015 0x162a100c201164d 0x28c43204c3d87e6 0x116c2fc85ec9463)) (q (w 0x24bc33b86750546 0x17e4151492f8cfe 0x136433c82bb0bda 0x24be497867f07da) (w 0x94a61fc0f106b1 0x31062c485870bf6 0x1454621c6590a1d 0x18fe518863e988b))) (q (q (w 0x28c6243848f1145 0x311e28d851d0fb5 0xce2624c2050395 0x94c2c24c4b81ea) (w 0x313e4e48466989b 0x1192628c5d70c2d 0x108c2334c538846 0x315e0af8be098ab)) (q (w 0x139a5f0c17117c1 0x28c0e64c59806a 0x28345244c5b8256 0x196462d8233098e) (w 0x283614d829902f2 0x13dc1f98b130e51 0x2c4e09689b49493 0xfc262dc25f06b1)))) (q (q (q (w 0x15f43224c5d898a 0x23c04a89b498bf 0xbc2734c61825a 0x2fd2631c175136a) (w 0x17ec2c44bf582f2 0xbe01781cc98cb 0x2f3c633c0af0399 0xbe095802e98d3)) (q (w 0xfb4635c4c909c5 0x31be1f78c6a98db 0x311c3e785271169 0x1574534854c98e3) (w 0xdf40768c2c8a9b 0x31d6042878298e7 0xb9a63bc39f07a1 0x17b263cc68106f6))) (q (q (w 0x17fc3844c7b88b6 0x27de63889f68e13 0x19da638c5c90fe9 0x31f633a8c7b98f6) (w 0x2af62718abd0261 0x31fe594826305c9 0xfc2626c6571899 0xb92640c4a50956)) (q (w 0x152a641c02b0062 0x151c22a8983120e 0x5b42874c8589b2 0xf9c25c4c878876) (w 0x12142ab44b7896e 0x3226020813e8973 0x20a2645c3a5079d 0x1d52414c3e914ca)))))) (q (q (q (q (q (w 0x1baa3aac5d715ae 0x321433c46eb8bea 0x17d430b4ad78cea 0x1940bf4c858b22) (w 0x3236532855a82ff 0x19d234ac69505a1 0x108c27d4c8f8bae 0x324e25683f09923)) (q (w 0x143264ac4d5092d 0xda264bc16f0cb2 0x23e437482cf009e 0xa242d74c998512) (w 0x326e28d87ec8b5f 0x186a64ec5990b09 0xef433e461b8bee 0xd45e54c9f8a8e))) (q (q (w 0x10542d140358012 0x328e18283d49943 0x30fe0918c3f0fc1 0x12d2625c3491895) (w 0x156c652c3e907da 0x5cc0bb8230994f 0x32ae21188d49953 0x2772656c34906a5)) (q (w 0x4411849dd8c06 0xbfc1db83ce995f 0x32ce02f82de9963 0xce265ac4d50991) (w 0x32de1ab835301da 0x296265cc5ff097d 0x2f5265dc3b50762 0x32cc1724bd58142)))) (q (q (q (w 0x12742578c0a9967 0x32dc1b88352997b 0x9f413c82e4997f 0x5d40b889b49983) (w 0x30e2661c12d124a 0x10443254cc58b3e 0x2744f54cc789c2 0xe0c14c8bce93d7)) (q (w 0x1412b4cc98702 0x1cf439f86cb07ca 0x162b3826d0b1e 0x1fba665c3a307a1) (w 0x2486490877d03ee 0x333618c83131635 0x333e42d8485109d 0x334618883171635))) (q (q (w 0x213a669c52f0ab9 0x18c41a74cd5811a 0xd9c33180f90652 0x1acc4b9876f031a) (w 0x7bc4ad40f98726 0x464401495b871a 0x13643384115822a 0x140e07985028ce3)) (q (w 0x2e1a03cc05b00f1 0x17fc4dd4b878cae 0x24864908c0e9377 0x452543c5f5150d) (w 0x195c28841158236 0x2e0e32b8b828a23 0xab2146c6550519 0x17cc25f42ad8c9e))))) (q (q (q (q (w 0x1d9e0098766897f 0x8025dbc603176d 0x17cc62842018232 0x1d563278754981f) (w 0x2f92626c67f1899 0x4bc62d4be58c02 0x2eb63278bac98a3 0x2f5a215c3d90855)) (q (w 0x93c64f4bd78c02 0x327e1238cc498b7 0x2ad2662c6571619 0x240594ab58bea) (w 0x180424c40b18162 0x12660078a168167 0x17b230fc3930c3d 0x21b46124a178576))) (q (q (w 0x30961cd84ca90db 0x2bfa66bc6550b81 0xecc1e74aff8012 0x336e328850e99b3) (w 0xd5221ec44d0879 0x15c430b4cdd868a 0x57c3f04cdf8ade 0xd4c0768c0499c3)) (q (w 0x7a43e44c0586ae 0x33962dc825299c7 0x168e2c28b770b45 0x339e3f7821f0ef9) (w 0x156a674cca91249 0xfa41f684d3096a 0x33b612e8cb699d7 0x2ab2677c07f0175)))) (q (q (q (w 0x2dcc2c74cf183fa 0x33ce13b8cb696e7 0x191a67ac1fd1749 0x122444d4cf7869a) (w 0x2644914cf98f1e 0x29c05087069247 0x191c1a4835499f7 0x16f460385f099fb)) (q (w 0x440098bd2980f 0x308617f83051842 0x3400880130e5d 0x48c4c84cff9196) (w 0x340621185b29323 0x2b2681c4d509c5 0x34161728cb30056 0x6ce0d984231729))) (q (q (w 0x88a20cc419008d 0x2b25cac4a1093a 0xe7c6154d0780ba 0x1da41c04c2b8742) (w 0x27c61cf824d13e2 0x20c2684c12106a9 0x8da418c5e30c7e 0x15b400680110026)) (q (w 0x343619787669a17 0x44687c0130461 0x344e17f883c9a23 0x22ca68ac4d50c85) (w 0x1a0268bc7d90a42 0x1b1c3794d198cb2 0x1bce18283ce8d8f 0x2ee41c180650301))))))) (q (q (q (q (q (q (w 0xa6c2ff8c308303 0x180c3404d1b8cae 0x347e088868c9a3b 0x348632c816f0a1d) (w 0x1a1651e86851481 0xe141c183ab1a19 0xe9c197837c9a47 0x349e2fd85c09a4b)) (q (w 0x34a618883171a19 0x1c32695ca550971 0x194c33a4d2d8202 0x34be02e87068ceb) (w 0x2902698c63f0ce9 0x31ec33a4d338912 0x26243204c7b8ca6 0x262663d86531a62))) (q (q (w 0xd5a282c5050301 0x190a63dc02d0056 0x97c1734d35865e 0x34be0158d2e84bf) (w 0x34c269bc4890d09 0x16f2698c9890582 0x1df269ccc070582 0x49c1aa4d3b85ee)) (q (w 0x34fe13083529a7b 0xd541ab825d1a19 0x350e3a88a409a83 0x2eda6a2c47b08d1) (w 0x9ec1a54d47860a 0x352610e83d50aba 0xf526a3c29b1a8d 0x4b45e84d4b843a)))) (q (q (q (w 0x194c1d483809a9b 0x2f8e0958be29a9f 0x1ed400880130f41 0x19da6a8c7b5001a) (w 0x3439c4d538ca2 0x230e46180130022 0x3556009800d0465 0x4c008800d1025)) (q (w 0x52c3e7489f913e 0x35660db891b1aaf 0xdfa6adc3531999 0x8c46ad4d5d8ca6) (w 0x1d9c0098011001a 0x2b2456e85730c76 0x2c6a564c3cf0626 0x4c006823106a6))) (q (q (w 0xedc32680110ece 0x2a1a6adcac90766 0x2b242cf86470cde 0x108c454459f9ab6) (w 0x5646ab466f9136 0x2b262fa8ba2950f 0x2b226adc3a51ab9 0xa0c16f4ac98b22)) (q (w 0x212414488589abf 0x4c006881a9ac3 0x7a43bc4d638022 0x5643df4d6583da) (w 0x108c4274d67829e 0x5343e34d6989fa 0x216462a884e9ad7 0x35be33486169adb))))) (q (q (q (q (w 0x35c60ec81dd0f1d 0x35ce16789131235 0x526bac0810f2d 0x22e46b14d778022) (w 0x19fc6b783ce9173 0x35be1d983d09ac7 0x359c65e898f06d1 0x258c233498f8512)) (q (w 0x167c42e4963859e 0x20449c8bba9af3 0x82c10b87e50f8e 0x21b41d983d1039e) (w 0x246c4c24d7b8f0a 0x1b8c4b986c106d6 0x302a4c2c2d10dbe 0x85c6b3898507fa))) (q (q (w 0x9546bd8583039e 0x19fc32782530b0a 0xc74189830d0136 0x194c6b182e90632) (w 0x230c4c78614930b 0xe1c1dc83b30cd2 0x35ec4c283d10cd3 0x193c129858504aa)) (q (w 0xc4c186809b0cfe 0x358c1748319063a 0x19ac2ae49858ca6 0x19a2335c20b07a2) (w 0xc4c174864f0cfe 0x358c18c830d0136 0x127465e86948cd3 0x199c2ad498f88f6)))) (q (q (q (w 0xf440e7898f0c2a 0xca41aa810d0cd2 0xfcc6bd866b130a 0x19fc2c2858304aa) (w 0xc74174864f04a6 0xc64186809b0626 0xda230ac6531ac6 0x199e1c383b91aae)) (q (w 0xf440e782171ab1 0x1b8c4b986c10cce 0x1fb4040891d0dbe 0x219c3c682890cd6) (w 0x194c04d8615115e 0xc74174864f0ca2 0x35ca30acd63061a 0x185445f46678102))) (q (q (w 0xd5a30ac59f1af2 0x19ae12a8669825a 0xa24376898d059a 0x261609683548ddb) (w 0xa24376836b0652 0x1bb40a787d88ddb 0x193c2cf88d310ba 0x358c186809b05d2)) (q (w 0x194c2cf887319e2 0x1bb6328859f1166 0x1fe414481e10ccd 0xc7417488d30f2e) (w 0x26c37688b310e6 0x19446b1830d0c2a 0x18562cf864f0ca6 0x186a376c5f50b09)))))) (q (q (q (q (q (w 0x23447f461b8942 0x81c1e9498f8972 0x358e17a83c89aaf 0x226a6bdc26d0b1d) (w 0x23449d4d7d811a 0x105c06080449aff 0x28ec47088848183 0x36062e485ae9477)) (q (w 0xf4a6c1c30b07a5 0x8142b04d858622 0x1f0e3e184fa9b0f 0xb1e16382c101a9) (w 0x6da6c4c5150355 0x7226c5c1590102 0xa243334d8d8416 0x363e29186d88ccf))) (q (q (w 0x2e22579c39515e5 0x148c3864b898916 0x10ec2e24d918a4a 0x363e2928d8e9b27) (w 0xb34167801d04ad 0x18242068558803b 0x12142144609891a 0x182428d85250a46)) (q (w 0x27d44aa8a3d1482 0x1bec37e86ff0ede 0x692214c5c90792 0x57c4d4460980da) (w 0x1a24365801c9b2b 0x366608681b49b2f 0x174a6cdc0990391 0x52447e45d38892)))) (q (q (q (w 0x146c2ab48fd8aae 0x367e05082e29b3b 0x1c4e346871307e9 0x20ea533c16114cd) (w 0x2ce42d94da1886e 0x2ce6374874506d2 0x32726d1c1550d05 0x1b142e84c9d84b6)) (q (w 0x369624f85608ba3 0x15842ae853d1901 0x36a617e8c0c9b4f 0x2a326d5c5f90d01) (w 0x83c1ea4dad8762 0x36c639884b89b5f 0x6ea6d9c34d0781 0x36de1b48db592ea))) (q (q (w 0x1c126cec48f1b39 0x134406e801b0812 0x155c33184470096 0x6340db81b50aaa) (w 0x1b044aa876d031e 0xd9c37786e90d6a 0x12e1c9814b0a4e 0x3760ac851b1701)) (q (w 0x34b20c6c595181d 0x29f454844478916 0x1ad628e855089a3 0xf52382c5d71909) (w 0xc7430d4c0f8406 0x34b60a88da28c37 0xb426d1c51b0cc5 0x17cc30c4db985d2))))) (q (q (q (q (w 0x260c2ae4dbb8bae 0x36fe48982ce9b7b 0x13ba6e0c11113c9 0x1702277c3e50e46) (w 0x16c2391c2b70582 0xa242e48c990852 0xbd41e486f90e8a 0x129c6494429871e)) (q (w 0x16c65e28356894f 0x3521b2c28906c9 0x320c5e74bc580ea 0x9845e883531966) (w 0x12b625686ea9927 0x2d32375c255196d 0x96465b44ad895a 0x3266046891a969b))) (q (q (w 0x32da6e1c10d06ad 0x108c5174dc5849a 0x371e31d8cb6945f 0x370a375c6eb05a1) (w 0x260a6e1c1b904aa 0x86c2ae4dc98956 0x14f453285609b97 0x6860d081469b9b)) (q (w 0x112c02682b50d35 0xda4332810f0222 0x1a5c3b78a99031e 0x1cec39989090d6e) (w 0xb3a026c14b0726 0x146c45942b5810a 0x23fc2ac469b91b6 0x373e0b58d228d6f)))) (q (q (q (w 0x374600386af02b9 0x374e0dc891305a5 0xe726eac8e9036d 0xe6c3e646c78d8e) (w 0x37664e688ea9baf 0x1e526edc59110b5 0x28c6518878b090a 0x162253cc14d14f1)) (q (w 0x136469a45898b32 0xa4418082e29bbb 0x335666a87e29bbf 0x35526f0c08d0371) (w 0x15c433a4d558022 0x1a1c35545738ae6 0x147453c46758226 0xbcc0428a1e94f3))) (q (q (w 0x2b3617a8acc9bc7 0x446f2c23106a5 0x1cdc25c4de7801a 0x1cdc5534de9959a) (w 0xbd460f4deb8972 0x121455b84b89bdb 0x326e64d87fa9bdf 0x37c63eb839b11b1)) (q (w 0x37ce3eb814d1161 0x1474268c4d11775 0x37de52b860e9beb 0x2eea6fcc5150aad) (w 0xfcc6a24dfb9212 0xd7e373835e9a8b 0x1b9e44c814f0f99 0x25b46fec76f13f1)))))))) (q (q (q (q (q (q (q (w 0x380612a83569bff 0x9ce34182730d11 0x6aa5e2c3151789 0x243c6f84e0380ea) (w 0x34346a74e05878e 0x4c6bb4e078022 0x5644244d77801a 0x380e1de8e029c13)) (q (w 0x14ce2998107034d 0x6a26f3c7671bcd 0x3792705c1050776 0x28944694de5846a) (w 0x31962008c64944b 0x216a355c6ab0225 0xf643ef4e0d8e4a 0x17641644e0f87ae))) (q (q (w 0x56a708c075052e 0x1e07080070d5e 0x38627d819309f1 0x56e0f781f70ef5) (w 0x64e45085c91145 0x51a357c751106d 0x4c3874e13820e 0x1c2a70ac011001a)) (q (w 0x385e008800d0026 0x30e630b82c51871 0x284270cc1d70f91 0x14745484a118512) (w 0x386e16286169523 0x355270ec9770cbd 0xedc4184e1f856e 0x388e0a581b69c43)))) (q (q (q (w 0x75c6fdcdfb0e59 0x167c4694a919522 0x2c02712c8d511a2 0x1e2a713c423029a) (w 0x3562714c7eb1b16 0x1fb43e7808d03ae 0x234a715c8671132 0x2eea716c8730512)) (q (w 0x1dea717c51d12ca 0x33fa718c1d703c2 0x31f2719c3b70766 0x1fda71ac24d0766) (w 0xb440db8d3b9a76 0x27fa71bc9931212 0x236c3ec87f90296 0x2eec7154e3990e6))) (q (q (w 0x219448e88a09c77 0x21c414488d09c7b 0x37ee6fd8af89c7f 0xc826f3c0131bcd) (w 0x2dba720c249049a 0x2efc3be4e438432 0x2343f24bbf9c62 0x24343fb4e4590ca)) (q (w 0xd5a723c7e50ff6 0x2fa44384e4984ee 0x392e293898e97d3 0x393645182f70f15) (w 0x2a62727ce2f1165 0x38ec3e34e5183ae 0x12e2729cd591c77 0x74c3e84e558a4e))))) (q (q (q (q (w 0xb4448981ba9caf 0x1e5a0ddc08d0296 0xc646454e598cce 0x25cc4e68dfc9cb7) (w 0x74c6fecbbb0d76 0x7743d44e5d8102 0x7d43ce4e5f83c6 0x32643ce4e6183c6)) (q (w 0x398e3d687af0f4e 0x4c008800d102d 0x7740eb879a9ccb 0x1e740f487be9ccf) (w 0xc741114e699cce 0x385a735c3d1079e 0x12147274e17918e 0x1f6446b88a5011a))) (q (q (w 0x39b61098d849c9f 0x39be3c28c990f19 0x39c64388c991161 0xb42732c8ad1cc9) (w 0x370e4c989091b86 0x155c45284870f2d 0x39d61888d569ce7 0x1dea3c8c7911aed)) (q (w 0x35966b2879b03e6 0x38ea6bbc3b71ce9 0x1f6271dc7e51c8a 0x149c4534e758a4e) (w 0x149c3eb4e778f9a 0x20440264e7991b2 0x242464c87cd114e 0x3e452c404d8e76)))) (q (q (q (w 0xf6c02687fb0f7e 0x398c71d8d6709f2 0x242439984f1188e 0x3e6398896d0e76) (w 0x311e739851b11b5 0x1ee2731ce7511b5 0x186272ac79b1caa 0x19346f34b95972a)) (q (w 0x39ee1da8cfe9ceb 0xc5c73ec21307a9 0x3a0648d88729cff 0x3a0e452848511ad) (w 0x7cc3ce4e858aae 0x7743bc4e8783c2 0x379a744ce870efa 0x2143c64e8b876a))) (q (q (w 0x64c4534e8d9132 0x3a460b183829d1f 0x3a4e45381930cc9 0x3a560db8a7d1921) (w 0x6940d584db0211 0x146c53b88ee9d2f 0x3a66326876694ef 0x3a6e1da83b11cc9)) (q (w 0x29de4328a771131 0x3a766058a310d6d 0x38825a0c3b91681 0x6547354e21849a) (w 0x35544f8875507a2 0x38846868d5d0702 0xe942b986530b3e 0x35762c084e88eab)))))) (q (q (q (q (q (w 0x2346094e2186ae 0x243274fc1b9036a 0x3a86040848f05ee 0x242471d88ef1c55) (w 0x146c4c74ea38e76 0xf3c15f81ac9d4b 0x3aa61118ea7876a 0x153c4fb8ea31d09)) (q (w 0x39bc17b8e709d47 0x394c0d88e2a9cdf 0x1cec398890912da 0x153c4fb8ea31d0a) (w 0x236c06e88b28363 0x1347154e7190e6 0xf6c39d89091c76 0x1364fb81b11d0a))) (q (q (w 0x192c0d8c57909c1 0x311e62388b29c77 0x39b247fcc0b11fe 0xed42274e6d876a) (w 0x2cc460582231276 0x386c1e7444f8596 0x3932755c67f0626 0x264c48482d11cde)) (q (w 0x39be6058c470e76 0x235c4698ea10f2d 0x21b2756c87311b6 0x114430c4eaf81ba) (w 0x128418e80b31302 0x11461d88cae8167 0x32be736821307a2 0x20b64168eaf1cc9)))) (q (q (q (w 0x2043c681590f09 0x8da757c1b9036a 0x1c2a758c127025e 0x25e440b88131d4a) (w 0x88c1d883ce902f 0x3a961268b310642 0x122c24684eb0855 0x228c5478a7701ba)) (q (w 0x219444c889d114e 0x18846d1442b83ba 0x1aec1c9804b0ede 0x224c41188c50fae) (w 0x394c46c88b110e2 0x27dc215808d131e 0x20b2215c1dd0a9e 0x32bc518844f1d4a))) (q (q (w 0x1c9440b80490856 0x774099854f0596 0x3a9a215c25513e6 0x88c008810908aa) (w 0x2cc475284bb13fa 0x2604521809300ba 0x2c5439282310872 0x2c3432a8d3d0856)) (q (w 0x27cc099854f0b4a 0x192a215c2cb06a6 0x20b6340848b8af6 0x2346e94a7786a6) (w 0x201c40987390512 0x3a942278010962b 0x2f043e64ea78596 0x229c4518e771826))))) (q (q (q (q (w 0x392c3ea4eb390ca 0x392e46a88a111a2 0x21d275ac34d0c91 0xb4c71f82890ffa) (w 0x6e435f89f5131a 0x192c2c68eb3011a 0x2c547538caf1c96 0x27cc2a78d3d0e4a)) (q (w 0x4341a9803104aa 0x27f432186489c97 0x3a9e01886e11d4a 0x3ace293814b1781) (w 0x25e438587390e1e 0x24c5214eb7900e 0x3a9c6578eb7086e 0x392c69e872507fa))) (q (q (w 0x10ac53b867f0cb6 0x153c16583530062 0x27cc08681dd0266 0x3e44848e2a8857) (w 0xd2432440f98e76 0x10ac076833914ef 0x38ae4fc87d88857 0x392e43988db1166)) (q (w 0x1aec4b989cd0ede 0x22945b8808d0372 0x39c275bc1dd11fe 0x10e4738c98108f6) (w 0xba473e4eb98462 0x229475b8d7f1d46 0x1a0432a8eb911fe 0x49c1a982550bf6)))) (q (q (q (w 0x774086842b025e 0x2f942db8e7091ff 0xed45b645b78caa 0xf3c1ea822316db) (w 0x302c49d82e919be 0x38e671c88d29ce3 0x3ae674f86bb12e6 0x49c58a8e7116e2)) (q (w 0x4340ee81330a9e 0x2e541da8450962b 0x184c30883cf07aa 0xff45588bed0dc2) (w 0x94c09982cb024e 0x11c2228c5f50062 0x15f41628a13085a 0xc7430d8619079e))) (q (q (w 0x196c58a84510942 0x95421588210bea 0x113c67f442d8062 0x4cc2a782cb1d4a) (w 0x32bc75c444f83ba 0x774093844f0c9a 0xc412a842b021a 0x32842838980889f)) (q (w 0x196c1fe8ab109c2 0xd4c216844f103a 0x10b647f82530856 0x6e2227c25317c9) (w 0x16dc75b46119aea 0x4340ee8b990caa 0x7745cb8ea28b6f 0x11d421c82348c37))))))) (q (q (q (q (q (q (w 0x30c109861b0bfa 0x4bc2db8ea5019a 0x434099854f0596 0x1c7c1e883cf0856) (w 0x10b4076833906a2 0x11ac20e850a88eb 0x8d41f984df02da 0x145407685f50b16)) (q (w 0x1c743988e3d1ce6 0x6e435f88e7131a 0x77475b8c0b025e 0x16de1298351021a) (w 0x184230dc16d0a15 0x16da308c73b1212 0x153c735831d089e 0x1c7c1e782e90266))) (q (q (w 0x16de076833906a2 0x84c5f281dd1d71 0x11d412985b71d4a 0xd4419c871f07a2) (w 0x434215842d01da 0x10ae099854f0596 0x10b62be80f509d1 0x3a9423ac64b0672)) (q (w 0xd522dbc35706aa 0xd541ab847514ee 0x1c7e2be84e688eb 0x38a444c48ff8c96) (w 0x3a0474d4a1390ca 0x394c16882e9079e 0x311c39d89931212 0x2fc458ac1dd1816)))) (q (q (q (w 0x10ac1ab82551612 0x3aaa5cacb990caa 0xd143b38339085a 0x2e5418e83cf19be) (w 0xd541ab8b990be6 0x1c41f8442d8856 0x9441328b57048a 0x6b403c850b0986)) (q (w 0x6dc73981490a2a 0xb4437186c112aa 0xd1c1e78e6b05d2 0x153c12683450662) (w 0x94c1ab825506aa 0x26c419c40799816 0x7745848b1500f2 0xd5c12a83550266))) (q (q (w 0x2ac203cc42d0856 0x26d421b89810c26 0xd1419883cf04ca 0x131c54f434784a6) (w 0x196c1a3c3470672 0x2c561aa835717fa 0x13a4710857d0c2d 0xce41e080f5058a)) (q (w 0xc745b883cf068a 0xd5c2168b1500f2 0x284a03cc42b06aa 0x39b4026431d88d2) (w 0x236c02587d8809b 0x21cc44a88271192 0x185e2158356885b 0x84c4fb80f91d09))))) (q (q (q (q (w 0x153c1268cdd07a2 0x3d427140f9816e 0x2c561aa8a138672 0x2dc07c804d19fd) (w 0x1e412a854f1cde 0x4cc0ee842b1612 0x17ec340865517e2 0x272a026c6170856)) (q (w 0x13475640f9811a 0x1362158b0900f2 0x9441988caf0859 0xd5c1948265162a) (w 0x7742158b0906aa 0x2f04469404d809a 0x235c3ec814b1cc6 0x2b7a03cc87311b6))) (q (q (w 0x36844c042518872 0x240c6508ae9171a 0x168c1fe8bed1562 0x185e1248cec8857) (w 0x1144227404d809a 0x1ada228c04d198a 0x27c235bc08d090a 0x34a441e4903865e)) (q (w 0x36e41e749cb9a1a 0x3314129842a93e3 0xd4a56fcbf10c02 0x208258ac9f31396) (w 0xf3c124825d197e 0x18446234b958632 0x2fcc6a08b71021a 0x313a308c8210cb2)))) (q (q (q (w 0x1f625b8c731090e 0x22940468df50c22 0x196445988cb03ba 0x184666288d31042) (w 0xff4059845109cd 0x331432c87250c22 0x2ce02688210bea 0x240c32184d51c75)) (q (w 0x331432482cb0d02 0x18462be8b5488a3 0x343400883530c7a 0x2ff6324864b13e6) (w 0x1374111816b0359 0xf4418882bf09b2 0x9341d0883d0c86 0x1b6c093881717fa))) (q (q (w 0x153c08684510cb2 0x137475444518c92 0xde46ee8d351662 0xd546a0882d1396) (w 0x27cc324845106ae 0x143a1bcc54f0596 0x25ac38e865916ea 0x146c73186bf1166)) (q (w 0xd844c781b90a2a 0x1146242808d11b6 0x22cc02484c71369 0x3a14293851b1ba2) (w 0x27244848731036e 0x139c1f984690e42 0x434087811109c6 0x1b6c046848508a2)))))) (q (q (q (q (q (w 0x225441388d7114a 0x774099837911b6 0x1366059804d06c2 0xff457484d516a9) (w 0x20b640e8659102f 0x136456f89cb8c92 0x2e54059c0b3009a 0x26044fd8d2689b3)) (q (w 0x94c32b8439053e 0x2f3c22888a517ca 0xd4c46b810d025e 0x91c12e8ad91a82) (w 0x13405984d90496 0x34687404d83ba 0x396c3aa400d8022 0x2d041748e588167))) (q (q (w 0x22cc2cf8e6b079e 0x20845ca86511c66 0x12fc2cf88d30a9e 0xb2c059859f10e6) (w 0x1340ee81330a9e 0x226453c87cc88a3 0x31f226cc911090a 0x15ec6e343f787ee)) (q (w 0x27043aac64b0c92 0x15542ac84d91d06 0x2d0474f88e70e62 0x1340ee810d1d3a) (w 0x2cfc26444d988a2 0x18044e0812715d2 0x94c30086170856 0x13426c881d0c9e)))) (q (q (q (w 0x134c33e44d988a2 0x132412683b30bda 0x3d4625833918da 0x29e61fb83ce9223) (w 0x244419c86511c69 0xd5427180f51896 0x114402687ff09b2 0x24463088cb689b3)) (q (w 0x1d5431d86391382 0x6da3aac64b0c92 0x1b0438681b91b82 0x24744b186e30842) (w 0x23424283cf05d2 0x209c4648a2511a6 0x21cc4528e33112a 0x77430b875511ae))) (q (q (w 0x13b427582cb0ffe 0x179c26a8a808843 0x194433b86790c82 0x18044e08ac695bf) (w 0x94c30b8bf10856 0x136421086010ffe 0x1902210c451009a 0x34c464544d99a06)) (q (w 0x348c0ca8b04958f 0x343411182b70582 0x192c2bd8353162a 0x194c1e783d115b2) (w 0x2b1c58ac3a50ae6 0xb2c66286cf1206 0x2b1e1d286530a9e 0xd541ab82771a19))))) (q (q (q (q (w 0x15ce1d285731916 0x10842288133158d 0x39f43df404d809a 0x29044a282e91a76) (w 0x37da210c7f70b92 0x1efc65d83cf05d2 0x185c32a87ed13f2 0x1f9421087f5161a)) (q (w 0x1fac3fb84850ff6 0x39fc65d4421809a 0x3a1c3be845187a2 0x1fd25bac1cf1cd2) (w 0x37bc7238c9b172e 0x1fdc2428d3b1816 0x1dbc2104bfd8fd6 0x1ccc34b896d13ea))) (q (q (w 0x12e439d87310e6a 0x1fe432585910fee 0x1142210c04d0fd6 0x149c3df8bfd0426) (w 0x16442c687fb0842 0x2dd402687f90c96 0x3a9a210c04d0266 0xd4c1f88981092a)) (q (w 0x27bc27384c30a0e 0x165c1fe881715d2 0x2074300882f15b2 0x108439286490c96) (w 0xb2c2a781330fe6 0x2a845f24421809a 0x13421087f888a3 0x125631c89108843)))) (q (q (q (w 0x1343fc87550841 0x240c26186428843 0x326c3df8659192e 0x1fec32f8a270a2a) (w 0x20b43f548178c62 0x205c3b989f50ffa 0x16342c887f70b92 0x1fd43fc864b0c92)) (q (w 0x10843fd82cb198a 0x2c54698404d809a 0x194c3ff86cf1206 0x13405983a51916) (w 0xb2c2a781330842 0x10866d68e8a809b 0xf440f08e310ef2 0xb041904773839e))) (q (q (w 0x20b634b8dfe902f 0x1f1c488c14d10cd 0x289e39287ba93df 0x2a866d68e7b1519) (w 0x39b41098ba51aa1 0x3a8475987790f36 0x1e9c3de87b90f6e 0x27cc2108a8c962b)) (q (w 0x2dd60b4872e8843 0x2ff668483290859 0x1d442348b850c1d 0xb4437188f912c2) (w 0x2fc4452808d090a 0xf3a4b0c8d70242 0x362c17486bb0d22 0x56414481e10cce)))))))))) (q (q (q (q (q (w 0x1f6472e88b28d23 0x2e1646d88730f2e 0x2a845fecbbf17f9 0x1c9402687bb1c86) (w 0x1343dd4c4f8c2e 0x2042478966992f 0x16dc3bc8773021a 0x1ee43da854f0596)) (q (w 0x84c4128d508b6f 0x146c0ac85b71cda 0x2c3432486550f5e 0x1eec30b87bd0f4e) (w 0x2eaa2dbc04d189e 0x4340da86bb0ede 0xe4c025832906aa 0x399c3cd85270296))) (q (q (w 0x1eac3d387bd0b6e 0x12e02687b30f3e 0x16de30b84211541 0x1dce720834d079d) (w 0x137402281210285 0x1dcc65b864304ca 0x2d8432486170596 0x36ca0a1cc4f0096)) (q (w 0x8641ea83d1057a 0x16dc3248143104b 0x16dc5fe41438096 0x279a0a1c1430096) (w 0x3424271814109ae 0x50c10c89678242 0x190a025c04b0b6e 0x1924165877315da)))) (q (q (q (w 0x12c6278ad9162a 0x2c542108825009a 0x313c0268ad90c92 0x185c55041438096) (w 0x12c0a187bb00f2 0x1fe2025c04d189e 0x1e6026879d1646 0x167c64b404b8096)) (q (w 0x1abc32541438096 0x16de16888f90843 0x20465b86af84aa 0x1de472087bb091e) (w 0xb2c1e78b4105d2 0x2a340a187b90f3a 0x50e026804b0772 0x88c18881351aa1))) (q (q (w 0x12c2a783d1079e 0x209602686170286 0x20941db83b31aa1 0x1eec026804b0c2e) (w 0xc5c70a4825809a 0x194441049e78766 0x1e5c34888b31543 0x390c25f8e2510e6)) (q (w 0x181e32e86070b3e 0x4845918bf11c9d 0x29e2348c6071382 0x2c8c7108e331896) (w 0x1a4433f81211a12 0x181e30387ff0c2e 0x1a4654c88ef0f9d 0x12c0a186071049))))) (q (w 0x1f4c1db89e68c0f 0x75c71883d107aa 0x50c0258607039e 0x1fe459188248097) (w 0x2d0c1bc404b8096 0x390452d86490c86 0xe8c1e883cf0426 0x50e02582cb0e4a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,472924145463132199),(3,1683603422718953213516427619811334),(6,1026919682631073959),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,11143157505202449629224),(23,109412078534791),(26,1368199),(37,7121280982598495772719),(38,7121267458051624263705),(60,7121267458051624263710),(77,1425454),(88,927837191354318991),(89,5132046384529775354456588934168728),(96,941344690694856838),(110,309514329630138465305336471574),(112,7017961338679986557122570189225990),(113,127242468005662085500534803),(123,64383048328715367900954771),(124,279803768576604378913216659487),(128,123616834470152191827386402),(133,7822230223157177032840),(138,87421443301514),(154,16980582581),(161,343046001992632963995139413305876189282335),(173,702640713217089569),(191,7490215850328657715346),(192,619035913590084008211354206364),(198,1139543212647907497),(201,8855491110951476633678),(208,8154181542841932685448),(216,16040927442),(217,2170443156859309796560849382588430),(221,195612359634028520365793452054),(256,87421443252359),(280,91819019944070),(281,94018043199622),(282,98416089710726),(283,124804368777350),(287,122105197422654854925770786),(288,92918531571846),(289,95117554827398),(290,99515601338502),(296,8781708638810920853643),(297,1917155),(299,161630893957126),(303,8781474434036232470663),(307,819750800968704134),(312,15637864598),(313,16616688727486171559200521059907477510),(320,8560081976655523029137),(326,9335124487216131956941),(327,10994736881380184383498),(336,1053944579064430763),(337,1053937981860438154),(338,71939720181062681064751242),(340,16616688737389691836617105506075492358),(342,1139539913106481325),(343,212523165492200682788326650029407069528578917757329434),(346,11142189231282564972561),(353,139104932921525),(355,8744693534779314937998),(398,3724613767408013140317429329878113640213905422),(401,1080969475564880016),(402,14020647019878212665404),(411,100067639189650),(412,102266662445202),(416,819742553893200006),(417,114859759342597481028821024),(419,40047739999148151401548991413259395222),(421,995401631259631752),(431,1765442393500614680),(434,11585037196439035723823),(498,14499591248083033849922),(506,179225227747334),(507,76473782561672416254722225),(511,13892763783),(513,1646742),(521,109412682498185),(524,1049431082355728518),(528,1855619943258259504),(530,128108339847318),(531,12323141198251194712143),(532,20771479611373918284407259527203119136),(533,74962256325243359437586583),(534,623996740063539175849483042847),(542,981899631557959818),(543,579422437386256546727319519370),(547,153824247165813226898073070772647151149090),(551,15705170086),(552,589327770683427126049722581136),(558,102816619602070),(567,1026944424864284879),(570,136901681406102),(581,16712065191),(585,1085492868750647503),(586,626472924550627484455191109812),(587,1026944424327389391),(588,9224214310052397531275),(589,1026937277300465809),(593,1139539913106366621),(595,1085492868750647441),(596,119860996219081),(598,626473226634521951819382628497),(603,1080987069898670224),(604,12987016787981905813536),(607,16980517099),(613,37783211921949166198521888),(615,9224430485583491883162),(616,264946977058585738679398146062),(620,136355884990614),(631,30226429389155004641198104),(634,9335178535360200933549),(640,136905171419337),(641,14832787611),(642,5071149631770203907549063053279387),(648,8670960626972128403595),(665,66196547657538609962229900),(667,1026942225773822109),(675,1139536064882999453),(678,9298172442926768193692),(680,12765561280206010277917),(681,1139548161054310509),(690,136355885244595),(693,1675407238955171892),(697,9334921798841735151766),(708,1121527162387898534),(711,197919140020264),(718,139104932995297),(719,139104932995265),(720,136905573867689),(721,9150666055327558205606),(723,9224218816401273946282),(727,13355929156955920621615),(728,11142657661718971670542),(731,75259801595485686107258894),(742,16711819465),(744,2271899778577775211286597128749090),(745,2515288693821595332952751874785324),(746,13429788193594314162220),(749,842273746773524627),(752,9335178537559492624589),(756,1135039063399416012),(757,1135039063399415980),(758,1080994218401956012),(759,102816619479187),(760,1135039063399170220),(772,56825417187140972093513867),(776,128107736105127),(778,1139548710609158337),(779,12483748009),(781,8117553796212875042955),(783,562999986770894877),(785,14020088505352952709171),(787,75566276427615165891543194),(795,14295441555),(799,9224489064268377325748),(800,136355885252788),(801,138554908508340),(806,229),(819,264946673646399610962649014289),(820,12282282143),(821,12282224679),(823,8265123242997524987979),(824,16443482301),(826,19948530510337430280814598),(833,14351864145614343323654),(834,37783101309053563100954672),(835,14499438098204019736582),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,86446239585456102966550550),(841,3023169),(842,34230825710270524949803236613811257358),(843,3547451),(844,1013422079767593006),(845,1135043460169736285),(846,3318029),(848,3481873),(849,3514641),(850,3547409),(851,14499591230488700059682),(852,3318037),(853,1765424249612419078),(854,3318039),(855,75261793992482026695286798),(856,3318043),(857,3416349),(858,12765583798204147130397),(859,279803768576604364068803043350),(860,3023135),(864,3514655),(865,1950141653927059470),(866,14647165183078376472610),(867,2515266397298923014271456770277404),(868,3187015),(869,3186983),(870,11031603344631304355874),(871,16980492475),(872,3252597),(875,3350823),(876,14942313105852063088706),(877,1499271),(878,1445681871819456526),(880,589322330480304826479157575814),(882,34155991687194967395319822),(883,8043708243427744768027),(884,3383611),(885,91280762393957613720428558),(886,132506722255014),(888,3121467),(889,106115489980585),(890,3350845),(891,80273610948675),(896,34155991687204313848217632),(897,80273610948709),(898,1139547611097555120),(899,711649014735487006),(900,1058448728514674830),(901,1080944184179867760),(902,15052993570294320398402),(903,702641815480746012),(905,21763284487978060213207046),(906,9335174032309725266120),(907,262466865186225991416331452422),(908,3023183),(910,3481935),(911,15637733526),(913,9224444022772263690413),(914,2040049),(915,10551893412126692425745),(917,3514715),(919,136349240868998),(923,3023201),(924,1053922586415644778),(930,3383659),(931,3416427),(932,3481963),(935,100067437764751),(938,139104932544695),(939,2842959),(940,986376289995956366),(942,3383667),(943,3416435),(944,128107198865558),(945,1292566082363998234),(946,11585118278274758623261),(947,1026919683100868776),(948,1053937981860438171),(949,75566497644411818020651146),(951,3416445),(952,9224425995178608017555),(953,9039985566143269421200),(955,1589853137203224590),(959,34156139261156903793066016),(968,810742502202146832),(976,684627416971264024),(992,24181431311140196295327758),(993,27808651491857247890653210),(1007,23879015370781403396653070),(1008,824246703410593939),(1022,111225787599529900205940815),(1023,2072811),(1025,100065357152390),(1027,837749804301860922),(1029,864771402066083904),(1031,619041959399836752469623652506),(1033,927821796849270862),(1035,8855504605810728960144),(1037,1008886590141939808),(1038,2048207),(1040,2048241),(1044,9298244509317973418185),(1046,130881606417896453616132125),(1047,1695891),(1048,76473782579687361432944813),(1051,1657452763560935472),(1052,1026944424327372960),(1053,116009685147786),(1054,106115422879917),(1055,309514329630138468605683433504),(1056,136905372745935),(1057,1171591),(1059,9224430485583491711115),(1078,837768498281513018),(1103,927840490828922958),(1116,1008905284121591904),(1121,1053941280395296874),(1127,788217906391629963),(1134,8264925050529462878257),(1135,13429788191944845393964),(1136,864786795631353905),(1137,12322934001327489499206),(1138,11142049619144025038865),(1139,3383583),(1140,2629919),(1141,12765709898993713274909),(1142,1292568831210160160),(1143,10551947470165694996502),(1144,708176663915671796787114942486),(1145,3547457),(1146,1292568830941724704),(1147,8264979067335235330075),(1148,3383599),(1149,12986944725439260139551),(1150,46849454592792328503812110),(1151,16711475350),(1152,8855148803293056737310),(1153,75566497671438364191400110),(1154,130855844044935),(1155,1139536064883155144),(1156,3547423),(1157,100617059221639),(1158,309519165923712734181814820878),(1159,11806425149669892284448),(1160,8043618117555973234715),(1161,2482463),(1162,8855139778499468304443),(1163,819742553490407558),(1164,13288808583),(1165,10551947470165694996494),(1166,11142315338119512449038),(1167,747772005199160331514836926478),(1168,1008911880251637793),(1169,1013406134097330321),(1170,100615985512590),(1171,14027399318),(1172,16040386710),(1173,16778584214),(1174,1364608281359892494),(1175,76473376688251951876759690),(1176,19647258443765338347929626),(1177,1013416029701980302),(1178,8154325639884241059904),(1179,1445681871819423758),(1180,1292559484488826894),(1181,14508844000472858901004302),(1182,1071984269831102639),(1183,1017919076418715694),(1184,19647258394216945615552526),(1185,309519165923712737481087778833),(1186,37782916796570231252451357),(1187,132506252337312),(1188,87971601793177),(1189,87971601784974),(1190,13490110599),(1191,819742552953045038),(1192,3121439),(1193,720663361822556296),(1194,3514721),(1195,2892097),(1196,981884781506191435),(1197,29319845686888028321480733),(1198,132504104542368),(1199,132506252288160),(1200,337599989653217593112710665499217840357407),(1201,24181431311148993462222862),(1202,1292586425543950368),(1203,100616052637849),(1204,3121473),(1205,707150362641645626),(1206,3383643),(1207,2892123),(1208,2842939),(1209,3416379),(1210,2580767),(1211,3121499),(1212,1134987379708313724),(1213,9298028310144358809756),(1214,8412728729038447321295),(1215,1139536065151492256),(1216,13960339658),(1217,1139536065151606984),(1218,12282380447),(1219,9335178522163108225184),(1220,626472622134709627167821955244),(1221,8412584596255769239727),(1222,3481903),(1223,279803768724178316658479456278),(1224,100615985520787),(1225,3547439),(1226,8781442908839042203787),(1227,1139516820342284448),(1228,100617260753046),(1229,990912328639144083),(1230,9149841794328953159704),(1231,932347937941610635),(1232,9224362949183415115915),(1233,8781582520977380950175),(1234,14315123807345938333762),(1235,139105000005820),(1236,720663361889706131),(1237,9335178507319298637978),(1238,1139516821147566234),(1239,1589797059895279630),(1240,14698070163),(1241,7084265876919165763648),(1242,824241204979908742),(1243,842269348257251467),(1244,29319698112943135964528654),(1245,1062978718233223343),(1246,932341340804694166),(1247,132504104698031),(1248,16980492507),(1249,19647258394225192422604814),(1250,120407261962387),(1251,986388934446801043),(1252,3383631),(1253,16711803067),(1254,3416411),(1255,1135044010932404336),(1256,130855844044942),(1257,2744607),(1258,24181431293125797785845777),(1259,1085473625686253728),(1260,1139543209829310624),(1261,127556637876399),(1262,100617059385486),(1263,1134992872366907451),(1264,16175161563),(1265,19647110820264355939139598),(1266,123615100291544634567647238),(1268,8265123215508995563547),(1269,8781492448984833450123),(1270,14295416979),(1271,8043618171433854951451),(1272,11142702718605899120654),(1273,2040037),(1274,3481969),(1275,1135030266030686301),(1276,114860719424487787185266717),(1277,1135039063399211180),(1278,1080987070167130256),(1279,94905289007684416478355482),(1280,11806208971939372072977),(1281,19647110820272602746191886),(1282,589330188904001239532652576906),(1283,716158662750707862),(1284,87421711761561),(1285,75566497788544600430035082),(1286,986391134476787871),(1287,117269494144196338226946082),(1288,94904624852840169098043423),(1289,102266662445206),(1290,123709353623702),(1291,1080994218401956011),(1292,2170465435547780508135207559380998),(1293,11142315338119445266446),(1294,53500871165184144330334351),(1295,19647258394225192691040270),(1296,8781587041617827709063),(1297,8265127720761850642528),(1298,1117021362932006955),(1299,16174481432),(1300,9224444022773874122891),(1301,8781708645408595034254),(1302,76473782561672416254984396),(1303,109411771653779054783848495),(1304,1080977169931051089),(1305,1013416029702013078),(1306,14161469587),(1307,13892804755),(1308,1080959577744744497),(1309,8855301942176215605295),(1310,14020088508102268911676),(1311,13893181590),(1312,13577366650333239574576),(1313,13893189774),(1314,1026944424931451080),(1315,7084252354570109820987),(1316,60147454136610015368790030),(1317,8855301946026721869968),(1318,8043730777923791315082),(1319,100616455241779),(1320,7084387452663326171179),(1321,1026942225236975816),(1322,106696890622551815101317200),(1323,2039913),(1324,810742502202261534),(1325,16711557289),(1326,1085491219147604166),(1327,5132068675008003069529822743593160),(1328,824246703410561171),(1329,100616052662419),(1330,1085492869623087313),(1331,720663362090967179),(1332,15101173920),(1333,9224241334398806737050),(1334,8818412964777196601498),(1335,12953428128),(1336,1013397337668722827),(1337,34155991763778151360233489),(1338,1058466322915647686),(1339,16711590067),(1341,1126020317460406426),(1342,2842911),(1343,130855911104678),(1344,75566497793053148128592076),(1345,11806479192865420607517),(1346,1080987619922919581),(1347,981870484633411611),(1348,13356005721448725102666),(1349,1121528814340014256),(1350,106115489833113),(1351,27808651491856696322809878),(1352,32342344752912628957028366),(1353,1130532713315066002),(1354,29319698112917294823981078),(1355,29319698112917294823981070),(1356,10551803340134145040406),(1357,68916557171886655438127242),(1358,5756068777307792465944),(1359,14094557334),(1360,16980517083),(1361,29319698112943136233275424),(1362,1126002722589589565),(1363,13577312604388730871887),(1364,1085498367248097449),(1365,106114214789265),(1366,139101174235293),(1367,14094360711),(1368,15571108047),(1369,106115422724249),(1370,616566981956874076480680198176),(1371,1589832797848731696),(1372,122407096840658888262115334),(1373,87421510336545),(1374,945855987910377618),(1375,1071970524325265489),(1376,9224218816401005338781),(1377,16711852243),(1378,123708011675801),(1379,5132043899280300302725634635604015),(1380,9187564040474582171816),(1381,1026944424931295389),(1382,111225344855148633803726895),(1383,1562802403186180128),(1384,130307229188301),(1385,15906644173),(1386,1067478471113605320),(1387,76473782525637020488368316),(1388,2039977),(1389,37783212016548400826384464),(1390,16712106225),(1391,5132063718713636167124824173740205),(1392,123708817023135),(1393,29319845686895725909377038),(1394,240188175867049786649616834577),(1395,9224444023324234498123),(1396,1720527),(1397,1418702609883824188),(1399,1013416029299310728),(1400,9335178537559157080276),(1401,123617277192009961460531234),(1402,8117288055794293702795),(1403,309519165813032273038830600224),(1404,104576695564619044209549341),(1405,9187041560790433234992),(1406,1026944424058880157),(1407,981886983818403975),(1408,34155069322960886986653713),(1409,12282150963),(1410,1139540462862344379),(1411,11806208973589042167833),(1412,16711606422),(1413,4612208486017445355549),(1414,2048235),(1415,16711852213),(1416,75566276427611317466275994),(1417,824246152782233734),(1419,19647258430245742634549270),(1420,1126002723327918234),(1421,100067639132328),(1422,623997346519066714172261376202),(1423,1622039),(1424,8781442908838840983698),(1425,16711606425),(1426,111230362982079015997546604),(1427,720663361621205127),(1428,130857051480199),(1429,1058449279075868826),(1430,123705729687694),(1431,761196308224721041),(1432,8855306445777454497936),(1433,8781582535272575656075),(1434,1085473625619144864),(1435,13577366650333239771216),(1436,8377254202826782809875593961103402),(1437,1228883),(1438,2039925),(1439,16980582613),(1441,16443416783),(1442,1711436585125773363),(1443,12323893258702270578760),(1444,1071971074416656399),(1445,14094164121),(1446,837770148085883049),(1447,2744641),(1448,14020088509751939129436),(1449,119860996235415),(1450,14631469254),(1451,16175087817),(1452,1558361475721682970),(1453,1661881594719895584),(1454,15973834939),(1455,34156139369260888915304480),(1456,2040009),(1457,1085498367919333552),(1458,8892402627796627103889),(1459,13289054361),(1460,8892402596457726746766),(1461,1139544862318485724),(1462,8412584596254762442891),(1463,132504104468625),(1464,13023838208638473871374),(1465,31737992437986521172475938),(1466,9150571435200397525126),(1467,130857051955366),(1468,626473226376046830916977508490),(1469,1228935),(1470,75564763627951440673325202),(1471,9224214310052061986962),(1472,29319845686869884500394006),(1473,1058449279075721355),(1474,623996741244265936997616836639),(1475,1058452027854921882),(1476,13577366650333038387277),(1477,14631444681),(1478,1786057),(1479,1071984269831037097),(1480,15973834971),(1481,1126020867819782219),(1482,132504104657065),(1483,1925339),(1484,16779190507),(1485,1302663),(1486,1589821252104241226),(1487,842273196547989638),(1488,34156139261164601313984526),(1489,8781695138456325701800),(1490,106115020095645),(1491,12282151047),(1492,12282224775),(1494,9335124487215729164461),(1495,11806479192865622130720),(1496,869298644146520221),(1497,106114684543121),(1498,11806479192865622065184),(1499,96768768688297),(1500,1126003273486385299),(1501,10551947455322220896270),(1502,130857588801702),(1503,711654512695975969),(1504,309519165923766777377276010522),(1505,9335079442422691332250),(1506,72845455256526777952116878),(1507,134702389682322),(1508,1657454962584191024),(1509,13288923274),(1510,9298023808193931870364),(1511,98416425255046),(1512,12282355862),(1513,8781438389294415822982),(1514,114363102257291),(1515,1017927327454445702),(1516,8043465016613079097377),(1517,11806208973588706598929),(1518,67707557569739948162424879),(1519,66195809909386596488265874),(1520,102815075917971),(1521,716155913770188824),(1522,15168299174),(1523,986376289995833483),(1524,8855274904080005603375),(1525,15772278971),(1526,1876175),(1527,124808462950539),(1528,1695894),(1529,132504104689837),(1530,986391685037899935),(1531,1139531115805270173),(1532,1080994218401956017),(1533,100616455315594),(1535,1121528814340161702),(1536,8412728729037776216221),(1537,9335178522163913654445),(1538,103916332572838),(1539,623997346519066714172260974762),(1540,711647911263723535),(1541,927828394320977935),(1542,13577312602188029493265),(1543,106114684543129),(1544,842261101920100502),(1545,7600896314770914394139),(1546,8855274911783164182555),(1547,9224457533572756381866),(1548,12322934001327489499150),(1549,7600923311624432263215),(1550,911186135677808726171221499951),(1551,7600923336362504347663),(1552,71939498851661743459262606),(1553,68915892971992665942253714),(1554,37783211921949165929889821),(1555,986391134678106271),(1556,96768768688270),(1557,589328374592853540312551121064),(1558,56826413423925238221193362),(1559,842269349062525062),(1560,75566645222872955261149354),(1561,864790096045736000),(1562,7084337941660231131200),(1563,1085464278964977830),(1564,76171219038350535755800752),(1565,7084391984856363483200),(1566,130857051668551),(1567,824250002012627091),(1568,15570878630),(1569,990912328102273178),(1570,986399381619163229),(1571,871585959134110393705056444448),(1572,1013397337601654926),(1573,134704335896755),(1574,138004280074406),(1576,100617260753031),(1577,12322906976431257542726),(1578,12322906976431257542670),(1579,87971601817747),(1580,11208409223),(1581,9335151509361906786461),(1582,1026936727209050259),(1583,136905573851303),(1584,824246152782291087),(1585,56524034291472454583992463),(1586,129208186880135),(1587,510083890325488161882828259462),(1588,510085402036187522577743298694),(1589,119860995735698),(1590,119860525973650),(1591,125908712341650),(1592,8633787863964255625246),(1593,56826413423925238221193367),(1594,819734302320615439),(1595,106115422920864),(1596,8781492448434473623694),(1597,12282093703),(1598,76473782561672416254722220),(1599,1071980967940710535),(1600,1026944424327389329),(1601,1071953480082710663),(1602,136905372827824),(1603,9224430503728185057419),(1604,7416311777694326096017),(1605,139101174456496),(1606,1085492869623152852),(1607,9335178535360469491900),(1608,12765628834750780792858),(1609,130854166069423),(1610,9039931540541940572367),(1612,86441553765684210439553055),(1613,9298140884736309698590),(1614,1121527164266995881),(1615,76171514199768713148104873),(1616,1117024664621293736),(1617,106114617516192),(1618,1080981022584717456),(1619,8855450586257318068368),(1620,986380138286637190),(1621,9298212923638247186507),(1622,134702456807590),(1623,564558994783788007437322297478),(1624,139101174358189),(1625,1071953480082833547),(1626,134704805863570),(1627,102266863780006),(1628,16980467887),(1630,8892344068353730928655),(1632,1071984816164249742),(1633,842273746303697030),(1634,1925307),(1635,16711827657),(1636,75564800543955386132258950),(1637,106115422748829),(1638,1085473625283657905),(1639,1080977172481187921),(1640,869294795721678993),(1641,123709756276893),(1642,927841589400035343),(1643,8781713157805120766122),(1644,139101174407344),(1645,1139531666702287002),(1646,103916131229846),(1647,132507124932784),(1648,824246703410618515),(1649,7084252339176946802713),(1650,16846184619),(1651,7121168378859754864656),(1652,8080498154836484800646),(1653,8855450582408893153424),(1655,673463562802440916150167601159),(1656,139101174227101),(1657,837770148085899433),(1658,106115020087453),(1659,136904768463029),(1660,8265069165717538734161),(1661,7637740263321761865758),(1662,1121523862846480534),(1663,136351522848936),(1664,13355924648408021327914),(1666,589321724873593299405102047376),(1667,7600770212331275804806),(1668,12282380441),(1669,124806650757288),(1670,8412557571359201657000),(1672,8412526040113757872262),(1673,106115422871725),(1674,138554908500148),(1675,1117012564825317469),(1676,15973703867),(1677,1058449279075877039),(1678,2048175),(1679,1012654900665982928595003260938),(1680,990912328102273181),(1681,619038935314314707081465405594),(1682,6899906541816393212058),(1683,1126029664986939562),(1684,68915893003520062491336849),(1685,5050629510475226618364532559044640),(1686,117570471193471488694116358),(1687,5829869268257387700254),(1688,5132068674705771614604173002571953),(1689,111225787599529898527817745),(1690,9298262511619103187123),(1691,309519165923766788373264859153),(1692,623997346519066714172261015722),(1693,8855148803289835233310),(1694,12282380435),(1695,12282380463),(1696,1026923531660001430),(1697,15200680128819680116784),(1698,1504317187862159374),(1699,1058452027854938281),(1700,123708011520153),(1701,123708011577497),(1702,12282355871),(1703,1139513522210095258),(1704,810742502202212376),(1705,1139544860909068476),(1706,1026919682631098536),(1707,869298093987979409),(1708,86446239585456102966550542),(1709,1139516821147631786),(1710,131405733748886),(1711,1071953480082833451),(1712,1053944579600277547),(1713,11806425149670160719904),(1714,702645114417979425),(1715,711654509138894875),(1716,104579684274937754108444698),(1717,6862891406993494630427),(1718,100953939941889617062133774),(1719,139101174407328),(1720,1008885483583037465),(1721,225322920576877649162462814222),(1723,1139516820207952017),(1724,139104395731126),(1725,197919140020263),(1726,8265069139324829949967),(1727,23878056036510077672480790),(1728,109412398870107956040917039),(1729,869298093920878737),(1730,869298093786661009),(1731,123709018071193),(1732,6936696433977169379421),(1733,86441553675605619815735313),(1734,1013416029702013070),(1735,122408351372412926619615298),(1736,123315045737123898500644930),(1737,75566645434563581109944459),(1738,720663362091032723),(1739,6125535304028468298201679662481442),(1740,1288112508703596570),(1741,788217906391629969),(1742,106390084321065885076029457),(1743,8781582520977380950155),(1745,14020088509750865256508),(1746,123708950970513),(1747,1026944420837302417),(1748,13577312602188029632529),(1749,16779190447),(1750,106115020071065),(1751,106114684526745),(1752,15200626076827052007456),(1754,1418650926796947470),(1755,18136064199188363872485390),(1756,1360184397399375886),(1757,1139543212648169648),(1758,1139536065151434912),(1759,1292559484488859662),(1761,130872971697813208642609166),(1762,102266863722662),(1763,9335174032306906521766),(1764,9335079445721964486801),(1765,123709823328401),(1766,8892357587952934846621),(1767,619038935314314707081465405579),(1769,14206428078128464511811598),(1770,1445673074652561422),(1771,7600761188634916823101),(1772,15385147557460469604381),(1773,136904835514480),(1774,9298262516566905512115),(1775,8781492448434943303822),(1776,10551893420373096783894),(1777,23878683284360327426474001),(1778,100615112966278),(1779,1026921332435419304),(1780,279807093454708262015361998880),(1781,34156139369260889183739936),(1782,62266763971508573785415695),(1783,34155991763780352463994912),(1784,9298239962829606625341),(1785,8855419025868774957083),(1787,1657461559653957680),(1788,1585388571379499040),(1789,309517351944682983435171766286),(1790,37782289436108549129478158),(1792,12282150951),(1793,76472675437228434505547921),(1794,792357796324418850233786949664),(1795,626466575550026989830371754123),(1796,837769592356200475),(1797,76472675473257231524511897),(1798,16711598192),(1799,2914887322415409610766),(1800,596758130264273693579135918225),(1801,959354692097482888),(1802,8412526040113757782044),(1803,1080962878159519856),(1804,7084252339176946802719),(1805,8892402627795351896237),(1806,1562817797959811164),(1807,1026919682966642856),(1809,10551803340134145040398),(1811,279806791001833856837592784913),(1813,940939013525957931114429112379),(1814,1117021362930966571),(1815,29319808793381737081315342),(1818,76473782561672416254763189),(1819,8782877617357913024862267493269518),(1820,777502516148493539412584661039),(1823,8855491099955487432747),(1824,1080963428250927248),(1826,7600896314764337471503),(1828,100617193595030),(1829,940939013525975996096715374748),(1830,8855364976073895190575),(1832,10551974491763392094230),(1834,7140002438857960309933614586658840),(1835,8264843959342521901073),(1839,864774697848676383),(1840,711652310518341665),(1841,1135043456008986717),(1842,981883686357368922),(1843,702645111263338527),(1846,106114483200145),(1849,106394622638968621897580576),(1850,100617394946216),(1851,9298086840441269624910),(1852,9298239962829606887517),(1855,106114214764689),(1858,106394622792125094088638496),(1860,711652313672720417),(1862,8043708236831480209423),(1863,9298240005716868702286),(1864,9224218816400468467869),(1865,940910601039015841510602686524),(1866,264946977058585738679398121486),(1867,465519862336850895076083253388),(1868,98968060395688),(1871,5801279234161443803717103689916438),(1879,708167595791243854139286085654),(1880,124806851911818),(1882,16711655605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519689,get4 s2519689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb472a848514a9 0x1edc39287b90b92 0x1e6c293804b198a 0x272c02687bd0286) (w 0x50e02687bb0096 0x2fcc5ca8d0d1a11 0x24a44b043798c9a 0xd5c41e825505d2)) (q (w 0x94c32681211a82 0xde4591804b198a 0x399a0a1c04b0286 0x38521bcc1cf1996) (w 0xf541cf83a114b6 0x181e55989f307a2 0xde43038ab30fb1 0x12c0a181cf03ae))) (q (q (w 0x97413e85848287 0x181e49682ce86f3 0x26b2412c7d31c29 0x205c15b8b05032a) (w 0x88c64580b30642 0x50a059c3a507a2 0x2cc18c804b158e 0x50c645854f0596)) (q (w 0x145447e40b38096 0x302c15b8b05135a 0x207419088171462 0x322c32982cb1042) (w 0x50c1d283d1039e 0x4842b942238096 0x12c11180b3048e 0x331448140b38286)))) (q (q (q (w 0x86418883171aa2 0xb2c64583d10166 0x12c1d28653009a 0x2612025c0790286) (w 0x7f46708cf50672 0x1e643b2877a809b 0x1e60428e8d0f0a 0xce4007899118d1)) (q (w 0xb4417483cf19ba 0x1cec4c9869700f2 0x2ea41658e73114a 0x153c4fb8d650096) (w 0xd5c12a83550652 0x13403cc12d17e2 0x12c41087250caa 0x59409681c6809b))) (q (q (w 0xd144f840b383fa 0x3c39d83391326 0x1f416580af1ce6 0x7341a38e630287) (w 0xd541ab82551952 0x2cc6b28ba9025a 0x134392804b0cb6 0x33cc598404d9042)) (q (w 0xb2c0fe8cf507aa 0x11d2059c04d0096 0x12a10cc04b025a 0x195410c80b300f2) (w 0x138203cc5fb0d02 0x32dc321857d09aa 0xb2c32586490ee6 0x50c674404d809a))))) (q (q (q (q (w 0x95449583fd0cb6 0x4b41aa835709ce 0x13446d87d90a4e 0x1e46b2804b1752) (w 0x31ec6f2404d8166 0x2ce0478be680f3 0x50e6f2826517f5 0x17ac2f48457058d)) (q (w 0x88e0948b268433 0x33841118a671bc9 0x12c0268207058f 0xf040968cdc8633) (w 0x81c1e883d50622 0x136025804d0632 0x318418cc12d0395 0x1745318078868b))) (q (q (w 0x46c03cc1c70396 0x136025804d0406 0x46e1898e1b07a5 0x1740578a371369) (w 0x35420b80468627 0xed44eb4347819e 0x17a60b081c68783 0x4b40e383130395)) (q (w 0x1e5c04288a48627 0x1dce04f81cc8c87 0xd546a0833518dd 0x4b4410865917e6) (w 0x2d7240bc04d0096 0x9fc20c48fd8be6 0x30601280c084ff 0x28ea20cc0a919f5)))) (q (q (q (w 0x70c69749298596 0x258608e8be2925b 0x20a24c2c5f51551 0x180c49e43eb87d6) (w 0x24f60fd8a669053 0x38424c8c6031925 0x194c5bc4315862a 0x275e2b38b729397)) (q (w 0x1742418c24d1061 0x15a42e945d18ad2 0x279e1068da68ba7 0xe0a4f8c1d31c4d) (w 0x194c69845058a0a 0x252e101894a946f 0x24b23acc1fd0eb1 0x17f4515492d81d6))) (q (q (w 0xc561d583149457 0x72a51dc1d71c5d 0x29565f081c718c6 0x298e41e82b714d9) (w 0x160c1f984691d1d 0x299e307860d0b1a 0xd5c535825d19fd 0x11a453388a294d7)) (q (w 0x139c1e783f305d2 0x27d4535867f06e2 0xcbc39887351392 0x28c402f807d04a6) (w 0xcd463d8231013e 0x2494096835706aa 0x31146234a67840e 0x27c0308a671d0a)))))) (q (q (q (q (q (w 0x73c4928c7b0462 0xd5419a8357040e 0x31646614a67825a 0x31b20dfc12d037e) (w 0x349c2f8845b0a1e 0x1845338657170e 0x249463d823100be 0xd5c1aa8335037e)) (q (w 0x4b41ab88ff025a 0x295440b804d0096 0x136025812d009a 0x205e3c6851d0ef5) (w 0x2fe252ac2bb1aa9 0xfdc320863f07da 0x19fc30c43f79c82 0xf3a533c5e31062))) (q (q (w 0x29b61d98a6b9c82 0x194c1d283f7079d 0x2a7c63443f7840e 0xce400780f101ea) (w 0x1ad44b78e8481e3 0x24ac32888b30a3a 0x2ea41fe80f106b2 0x21cc27384e3097a)) (q (w 0x7f40e7812d0fb2 0x1341fb820714da 0x1343ff82cb0096 0x1854096827087ef) (w 0x12c02683f71042 0x15cc0df8a6287ef 0x15ce09683570d9e 0x15cc19c800b01e1)))) (q (q (q (w 0x167c536812d06aa 0x13416583f7040e 0x4b403c404d8096 0x12e025804d00f3) (w 0x392a026c5c91175 0x196440e40f18caa 0x38fc17b87928673 0x185c59843f78512)) (q (w 0x24ae1cf8cfe8ae7 0x14a45324a6387a2 0x29e60ec877a94cb 0x24aa54eca9d0f39) (w 0xec467f492b8742 0x2ace3ec8aa99cda 0x29e654e81d114f1 0x27cc1cf8a5b1bcd))) (q (q (w 0x12244864ac7857a 0x2c561628c0695db 0x168a5a0c3350469 0x26a5b9c2610c06) (w 0x262c1e84b799322 0x15b61828b730ada 0x2efc3c78e570fdd 0x2e1e2ff86809317)) (q (w 0x6ca5d5cceb0991 0xfcc58f41b3829a 0x2efe2ff8b5c963f 0x22fa5f1c28306d1) (w 0x4b4499442d885a 0x24ce03e80810ff2 0x1e525f3c4b50ac1 0x87c3fb8c150e4e))))) (q (q (q (q (w 0x2d325f9c1cf0416 0x17fc5c84b4d8492 0x367442288b317f3 0x84c45f87970096) (w 0x10aa5fec1cf042e 0x2ac45f28bf104f2 0xbdc57642798c02 0x2bb60a583668857)) (q (w 0x29a45f34c458726 0x97413e858707f2 0x1a02534c3d51662 0x3cc32d84e90b02) (w 0xc4c1a28c3f02e6 0x2f9e5d4812d038e 0x264250aca151901 0x61c3424305860a))) (q (q (w 0x1a9439380b90312 0x1224520875b1212 0x1fe4605879705ee 0x85c105821f0fb2) (w 0x29a40c3c8a5039e 0x211446b8cc511a6 0xf44555892a94d3 0x234c13c818714d2)) (q (w 0x211446b8cc504a6 0x1dbc0788680830f 0x1aec2fd8973139a 0x24cc30381b7144a) (w 0x1fe43cb814b05ee 0x85c105821f0fb2 0x61c43988d7039e 0x236c422804b117e)))) (q (q (q (w 0x43450a855e9257 0x52c5e08db70a2a 0x1e5c1e883871566 0x1fe4452808d0856) (w 0x2f9c4698a2504f2 0x211446b88cb04a6 0x236c0c388730c2e 0x157e5d483128857)) (q (w 0x24ac46d81870ae5 0x29a6422804b117e 0x6dc35d861f1bb1 0x7444b387ba9567) (w 0x3694452808d1bfa 0x22cc43988db0fb2 0x12c45f80790ff2 0x195453483d11552))) (q (q (w 0x24ac21585fb0d02 0x22fc46d81870c2e 0x392a0c3c8450096 0x27343b7873117fa) (w 0x246c35d88e712e6 0x15b40e78d4d0ff2 0xb7c43988b300fa 0x3394662865513ba)) (q (w 0x347446b88db04a6 0x180c18282610b46 0x2cd45314187830e 0x2744605430592ba) (w 0x10ae2fa807d197a 0x15b620e83fd14b9 0x11461fe849d08a1 0x2be427d856d1149))))))) (q (q (q (q (q (q (w 0x5345dd86bb139a 0x196446988b31a2e 0x38e227dc7d911fa 0x25cc4e6876f01e2) (w 0x21cc0a581b70d76 0x1f643fc842b09f6 0x22fc10b820b043e 0x73c46d88450096)) (q (w 0xfc2078c1871042 0x1954294852b07d6 0xc145b78b8487d7 0x22fc465855d07d6) (w 0xc160c388210096 0xc141e08ba519fd 0x3c403c809b0ff2 0x2642078c187172a))) (q (q (w 0x3c60c380f1061a 0x240c4c48a371079 0x2b7a0c3c3a50ca6 0x247c3fa43058a5a) (w 0x52c49986068783 0x26c51287d90f2e 0x1ce039846087d7 0x235c3cb82f707d5)) (q (w 0x7943be43eb8136 0x13ee53c8a9d0f7e 0x147425c896f1921 0x2a1c3f6452b829e) (w 0x85c5f9456d9ace 0x3c43ff81868b47 0x26c02588be830f 0xe9451b83d2908b)))) (q (q (q (w 0xc1443349039ade 0x21b443289f1076e 0x21bc3f287c70f0a 0xfac3fc430590e2) (w 0x185c13c830507d7 0x85c0e787ff04a6 0x82c078821f14da 0x33fa0c3c187108a)) (q (w 0x3c46b7855f1aee 0x150c182455f8c2e 0xedc1e9855d0622 0x13ec1f5430590da) (w 0x21b62a1855c87d7 0xfac48fc3b71b09 0xc14436896719fe 0x94c30b82790abe))) (q (q (w 0x61c4818d6f108a 0x2dca0c3c0f10ffe 0x1b3c1298305969a 0x3c43ff81870c06) (w 0xfae2fa8450830f 0x33fc2c58d4514cd 0xb4c66c838704aa 0x263438e82e906d2)) (q (w 0x1aec35f860712e6 0x1fe46ac8a87114a 0x234c43985f50512 0x85c10f842b07d6) (w 0x27040e788450416 0x26c3ff8253172a 0x3c40c385f50d9e 0x27646de88b887d7))))) (q (q (q (q (w 0x26c02583eb1ade 0x18542c9856f172a 0xfae0c380f11042 0xc341308cd9196d) (w 0x61c2fa86cf07d6 0xcd469e40f181e2 0xcd41978c22830f 0xfae13083531322)) (q (w 0x26c2215c233180d 0x39843f34451824e 0x7cc3c3455f9cbe 0xb346f682d28adf) (w 0x18560fd87e08b27 0x381a3f0c48518a5 0x21163298383075a 0x381a304c20d0c11))) (q (q (w 0x19ea422c845052a 0xcd4119467b8b8e 0x183a436c3830702 0x15bc3d4490396b6) (w 0x3fc106813c8adf 0x6a41dd80129257 0xfc02085471c06 0x38643f341a981fe)) (q (w 0x5ce0b98b129267 0x11e24e8c29d1b25 0x78c3df49d98c0a 0x1faa499c93303de) (w 0x21b251bc87903c6 0x1c1a436c653075e 0x2492531c80b03c6 0x13740d64a67813a)))) (q (q (q (w 0x29a620e8abe89bb 0x17e4184825905bd 0xc2611a89ca84b3 0x11c24e8c65513a1) (w 0x149c3e444938926 0x5dc0b94a799112 0x7dc0fa877882e7 0x1c3e0f7870e953b)) (q (w 0x56c3e481ed0f0d 0x2fd402f892482b7 0x2afe58183669553 0x189c53a46ef8dde) (w 0x19442f04adf886a 0x18140548bd28bc3 0x2cd61748cb29607 0x265661089950021))) (q (q (w 0x5ec5adc3351395 0x28fc62e84e296df 0x2e162198508947f 0x143a5cac5cd0969) (w 0x24da5ddc43302fa 0x2f9249bc90f05ea 0xff44178bcb046e 0x266e263899a905f)) (q (w 0x182a5c2cb851501 0x31144324bc185ea 0xf3a5f3c7eb0f9a 0x18c2854bf3980a) (w 0xd141894bf5854a 0x3c075843e8627 0x2ff61418d26887f 0x1de2603c2e91abd)))))) (q (q (q (q (q (w 0x4ac5934c2183d6 0x79c0f8877a964f 0x3086610879a987f 0x311e3ca81f10f71) (w 0x1a12215c2430855 0x8dc215468585fa 0x35c15f807a8857 0x13fc2ad407b81a2)) (q (w 0x31761f98b54989f 0x213c3c18da910b5 0x1bb413b8c9e98c7 0x1572376cac90b22) (w 0x82c2ae4205840a 0x31b6565855c98d3 0xfc2342c39b0d09 0x4646244c6f918e))) (q (q (w 0x216c57b88489893 0x30fc6104c9390be 0x77c0ea877a9843 0x325e0ac84f8987f) (w 0x1fba654c8ef14fa 0x32ee74487b11ae2 0x220a51bca371135 0x21ea65ec8bb03c6)) (q (w 0x1fd265fc7ed03c6 0x7443f34cbd997a 0x1e6a665c7c90f52 0x2f6443d4ce583b6) (w 0x27fc4ba8d5897b3 0x1522674ca87011a 0x155a675c3e707d2 0x7c43c74b7196e2)))) (q (q (q (w 0x22a254eca9d0f62 0x239c64c4cbf997e 0x38746484ced8df2 0x25dc6484cfb8b92) (w 0x31c43fb4977947a 0x340e52d83d498e3 0x22f2672c1d519c9 0x1214458404d809a)) (q (w 0x108c5444d0f9132 0x22a464c87ee9a2f 0x34c625585609a5f 0x86e255821b0ac1) (w 0x1fba1fdc3fb1231 0x24cc43e87d103aa 0x3fc08b813e9233 0x175c2f98b629267))) (q (q (w 0x1fac24287f696c7 0x2536097894c9a8b 0x15be54e856f10f9 0x34c26afc96d1b61) (w 0x84c6c14d31843e 0x245648a88849acb 0x33943ce81e70f7d 0x375c4534ccb9996)) (q (w 0x1a16244868499cb 0x1e124b4c9691ac5 0x1f1c43887e513e2 0x197a6b8c86510de) (w 0x121c572465f8326 0x13c03f800695cb 0x25b423384f71922 0x121c2ab87311392))))) (q (q (q (q (w 0x12f452440078846 0x345a03fc4e309ce 0x1e82394c7290e92 0x12144684749927a) (w 0x180c12d85889493 0x1004131858a84b7 0x180c64e45898c06 0x11a42118a48993b)) (q (w 0x1344604a4988d6 0x5ac0b388129a2f 0x25a64b48a3c9aeb 0xb3a572c1e115c9) (w 0x295c6f74d779816 0x361614e8eb09b07 0x263c25c810d0eed 0x8242b04777890a))) (q (q (w 0x7ac3be44ab8956 0x78c3fc4d938f7e 0x78c3f14da1917e 0x30fc6c94da590a6) (w 0x364e5c68aca987f 0xd6462881270465 0x10b621687f89b63 0x1f2212fc02b04bd)) (q (w 0x7643c34db383fe 0x15464b885509b83 0x25c60da88ef1ad5 0x20ba6b5c0830371) (w 0x20ba6e8ca430126 0x2c7c2344dd79086 0x379e03681a69bb3 0x364a6f6c6531a39)))) (q (q (q (w 0x13b43864d938a5e 0xa244b14df589d6 0x1641a34dfd8846 0xba45bc434785d2) (w 0xba417b8b789bff 0xf246b18dfe9c0f 0x38460868d6a9bff 0xd5a70accad0c91)) (q (w 0x1d6c12a89091c22 0x38460468c0d0dca 0x37560a58dd517b5 0x89270cc12713d9) (w 0xffa70dc0d300ea 0x23423443ff825e 0x1ce2f280729c3b 0x179623e85190aad))) (q (q (w 0xd5427183491a29 0x29ce2c68a729c43 0x256a712c44d0961 0x43c3464e278a3a) (w 0x5be0b78d229c53 0x2b72691cdbf0371 0x9ac1664cad995a 0x6600c82729b7f)) (q (w 0x14c010826b0551 0x6dc16882cf01be 0xcfc48489930372 0xaa62fa8a8a84e7) (w 0x37c01080530d19 0x37840db82d1059e 0x14e04688e711f2 0xa02545ce1b01ad)))))))) (q (q (q (q (q (q (q (w 0x2082140c25d0b2a 0x2ed446f45958ca6 0x9d44eb48218512 0x365e6df8d9691bf) (w 0x23cc1e582730791 0x16c64c985b084e7 0x211a6dfc64b01e1 0x2b2a423c1750cae)) (q (w 0x26e270dc55d0956 0xe1c33d49b9890a 0x23cc4fa83c9159a 0xbd42ac873b0e6a) (w 0xe6c6b1467b890a 0x80e10181c69c5f 0x349a472c2f711c9 0x7fc60845058a0a))) (q (q (w 0x5e60bc8c429823 0x377a621c51b09ed 0x28144ec4e318122 0x38ee38c84689c67) (w 0x202a394c72915f1 0x14846d94af9825e 0x195c2674db390fa 0x36ce28d8db2899f)) (q (w 0x38f6520871908cd 0x162a5b8c48716e1 0x31e40e64e4384c2 0x391e06684ba98f3) (w 0x6fe09581bf06ad 0x13f2727c3f31c39 0xb4404d4a7d94fa 0x39563288a809ca7)))) (q (q (q (w 0x395e2a182150ab9 0x396610484ab1b79 0x150c72dc1ff0ab9 0x36f64af8dbc9cbb) (w 0x11aa322c6390c89 0x29f448d4e6793a6 0x11ec2334a7d82b2 0x1afc28a871d0ab6)) (q (w 0x39a621181b71d2a 0x354a735c1751089 0x25d41b44d53920e 0x1a444b888669cdb) (w 0x25c62eb8ad68d23 0x1c0256bc12117a1 0xfcc620470185ea 0x38f62118e3c9cdf))) (q (q (w 0x19e24afc95f18d9 0x108c5724e718ca6 0x39ce07f81a695cb 0xa441d082ff1861) (w 0x243c04686dc9863 0x146c25c46dd85ea 0x39f607a83369cf7 0x260a740c48f0aad)) (q (w 0x1562741cdcb0436 0x1bcc6aa4e85890a 0x1bce1488c7d0692 0x31f6126863b18f9) (w 0x11da4afc21112bd 0x1da41bf474f8e9e 0x318c42547698702 0x3a1e21184fc98c7))))) (q (q (q (q (w 0xb4416983f717d1 0x120c23f870c87ef 0x3a2e1a081c69d13 0x5fe284817f0a19) (w 0x3a361d483ad1c2d 0x3a6e3018b2913b9 0x32cc1738091064d 0x1c2a750c2991d3b)) (q (w 0x2f44751c127025e 0x108c7338d6a9d4b 0x2b5c4518795188e 0x28404883f31162) (w 0x162c68c888500fa 0x94c30183eb13ba 0x4344638bbf11a2 0x1fdc752829917a2))) (q (q (w 0x1f621f5c2611a9a 0x21c2463c88703aa 0x21f2623c8b102b2 0x19c6144e5f9cbe) (w 0x2f545588a430c26 0xa7c5be4bd5813a 0xbd41664847908e 0xf4456383d496fb)) (q (w 0x399e4ba8c449853 0x36d6622814b1b69 0xf641ee85ad1121 0x3a963498acc8b5b) (w 0x5645478a691701 0x2a3e30189c094d3 0x3c0bd87711415 0x3a967528d629d4f)))) (q (q (q (w 0x1c22644c20d1911 0xa6c2ff82e304ee 0x3a461d78e9085c7 0x2eda20dc59b0835) (w 0x6322cdc29b060e 0x59c0d2418d85d2 0x2b061d78ac09d53 0x24ea755c08d08d5)) (q (w 0x23b43934ead8102 0x34545744eb385fa 0x2ac058805d135a 0x20f468982b71a52) (w 0xcbc3248ad90ece 0x1df2689c9f30056 0x1efc3fa87eb0d0a 0x33e2342c7e70ff6))) (q (q (w 0x1afc4fa860f1462 0x16344fb86850372 0x89c62686591d2e 0xfac56b8cc91376) (w 0x3a8417482bd0582 0x43430189910e4a 0x174030802b00fa 0x27449080a100ae)) (q (w 0xcbc19a8ad90122 0xfae04e8d1306a2 0x96461b83030ecd 0x329c69a4259865e) (w 0x27cc12c86491bba 0x2841f583510532 0x65411243eb8122 0xafc1c18e7101a2)))))) (q (q (q (q (q (w 0xeb45458e1f0582 0x6546948c8a832b 0x24a46bb4195865e 0x1a1669483d4857f) (w 0x1ec43f781db1cbd 0x32ec342855f8abe 0xbd45204685839e 0x14846388ada9377)) (q (w 0x1fb43fb87fb0f7e 0x194c1d68c02986f 0x4bc5a0453f8a7e 0x96614c82589683) (w 0x305a5ffc5f517fd 0x137469a4c038cae 0xe6c4b444dd9bba 0x305e14c89dc92d3))) (q (q (w 0x32744224ca79682 0x94c653805d07d6 0x26c5df89f31682 0x1b45ca856287d7) (w 0x5ac56581ab00e2 0x1c40908cca80e3 0x27cc5a0864b0b2e 0x73c1e88725025a)) (q (w 0x1c4090868480e3 0x2112038c9f3025a 0x27cc0b581ab95b2 0x179c56c87668d0b) (w 0xfc25dfc9f3065e 0x192431c8bbf0b2e 0x2efe73889f30c96 0x22c2282c29f0a09)))) (q (q (q (w 0x329e3fb88d11d2a 0x1fbc45d8e951151 0x1fba689cca71bde 0x344c04687f71bde) (w 0x194c13f81949a27 0xc8c090832f0ece 0xba4689889b0096 0x115456c87670592)) (q (w 0x1740be80590a96 0x1c400483830292 0x1454325858d0c72 0x27cc324866d0a0a) (w 0xfac1658685177e 0x4b4329832f0e4a 0xdd40d541959682 0x6564f98b41032a))) (q (q (w 0x19220d5c2950591 0x1ddc4f442c989ba 0x351461b44dd9be6 0xf3c44145058fde) (w 0xba417a898f0cde 0x13746898ca70fbe 0x25440da44dd811a 0x1f34453814d0cbe)) (q (w 0x27dc28284dd1132 0x15e43248d190c62 0x13762c6810d07e6 0x12c35f89f51839) (w 0x229c44d81b50326 0x24a2282c7eb1146 0xf3c0d582250432 0x27dc2828d1305d2))))) (q (q (q (q (w 0x52402e817d00b2 0x13742c5867f0706 0xa542c6810d0242 0xb2202cc2530c96) (w 0x1d9c02c816b00de 0x2d041a8832f15b2 0xfac4f9812d0e4a 0x166662819500e2)) (q (w 0x1be4428df10791 0x239c4fa86f90c16 0x339457d41958d7e 0x378445188a710f2) (w 0x144444c4195832a 0x1f34453814d0326 0x156a0c9c1b51bc2 0x1be4037860f08f6))) (q (q (w 0x64c35f88e713ea 0x393a0c9c10d032a 0x1c742ad84e108f6 0x6560868de10d7e) (w 0x65410ccc1b1145 0x3454325858d0326 0x2e542ad41938c92 0x27cc39283cf1a52)) (q (w 0x192469a83ed1bba 0x604693419580b2 0x31c432b829f0a22 0xe6c17a8afb0b8e) (w 0x1fdc3f387bf0ff6 0x1c439283eb0326 0x1643248ddd1a2a 0x6541978b41025a)))) (q (q (q (w 0x1c943248d35150a 0x2b4450b407180b2 0x1c47388725053e 0x2b520c0cb4100b2) (w 0xe0c0be8cb5198e 0x19dc73886390302 0x1644f98b41066a 0x260a0c0c0710ca6)) (q (w 0x164038818116c2 0x19c4324405993e6 0x19244228d1480e3 0x6064f9850d15b2) (w 0x6c40c9ccb50c91 0x1c40c086810c96 0x2d0402c836f06e2 0x157202cc335065e))) (q (q (w 0x326c3f74071839e 0x37844e98eaa8303 0x28c467c88bc832b 0xb2620a8e248363) (w 0xcbe5f28bef1485 0x2fac129835117c9 0xdbe1ab805980b2 0x22ec1b8c4230f81)) (q (w 0x1afc4c686ea87d7 0x1416605893a89bb 0x11a2288c2090689 0x102c46f454b8912) (w 0x197e70a8c228817 0x3c41a980ed13e6 0x19b65e8826117e6 0x984342ce15196d))))))) (q (q (q (q (q (q (w 0x11e422684768dd7 0x1dde32480f0889b 0x15f42268b4307e1 0x27cc3bb8dbf0b2e) (w 0x82c46e477781e2 0x1fba4c7c3d51766 0x27a645e88dd1276 0x19244c08c9515d1)) (q (w 0x704055806113d2 0x27cc12e8b31039e 0x1f40188255021a 0xf4250bc09b0096) (w 0x206a568c3cf0186 0x2b56025821f024e 0x24c01881270489 0x3c43008777142e))) (q (q (w 0xf5415e8d1095f7 0x2b4457d8ad51556 0x18043bb8a170126 0x26c07889f30062) (w 0x285e60283d08eef 0x1a140784ad1840e 0x2bee7338a9895ab 0x2b525a0ce41196d)) (q (w 0x11d407847778eee 0xf5413b8b3088eb 0x1dde3bb847484ef 0x1fac60584dd1c45) (w 0x73c10b820b0f9a 0x3934025889b10ca 0x15cc336809b0eee 0x1d8c71144dd8cda)))) (q (q (q (w 0x1f343f58c131816 0x73c10b820b070e 0x15ce43283d5079e 0xca42b98e4109b9) (w 0x26c3bb804b1136 0x14143f544dd8cda 0x95413b81cf0416 0x13741aa8353021a)) (q (w 0x12c3bb889b1c9a 0x227a13bc66d0136 0xf5455582bd1d6a 0x226c13b821f07a2) (w 0x19b404d804b0eee 0xc441e7427781e2 0x43457d4311876e 0x13761a983570652))) (q (q (w 0x9de13b872501e1 0x264c4848d590781 0x325c3128da28783 0x27343b783670a0b) (w 0x246c0ac86bb12e6 0x84c53545738a36 0xd4a1d8c3b1174a 0x388427080590afa)) (q (w 0x61c0c9864b0c92 0x9dc0788d190d9e 0xdbe1b783528c4b 0x3c41b7848b0c49) (w 0x3c5b7427784ee 0x19b605281cc8c4b 0x1d8e1f484c31785 0x124a3bbc94d07e1))))) (q (q (q (q (w 0x15c452a44938bee 0x1f9c0e987868ae3 0x274252acc3f0f92 0x18144d149d18bfe) (w 0x29ae3298e909347 0x2b02555c64f191d 0xa5c6014ac18ca6 0x2cce3028b3295ab)) (q (w 0x18522f0c5350bc1 0x19645dd461582be 0x2dbe32a8c869687 0x3652140c31b0501) (w 0x180c5c741f983f2 0x26864d08b848637 0x2d6a0b7c65902dd 0x30a450b4b5b801e))) (q (q (w 0xfbe1f78762942f 0x2b7a3b1c1af1d3d 0x3bc21f4adf8caa 0x2e163028e32887f) (w 0x3a9a5c7c1d51ba9 0x5d45544bbb8cb2 0x6160c28ce89553 0x211a5dfc1fb1c35)) (q (w 0xba44c74847801e 0x20861558820931f 0x1e2379c29b0de5 0x17d43764079837e) (w 0x1bb63278970837f 0x1bca423c657108d 0x2b9400346f38ca6 0xbcc47681b6800f)))) (q (q (q (w 0x23404d48ed8102 0x281e0b28a0692e3 0x2f941fe80091795 0x85c2ae4ae597ae) (w 0x300e0a787d097df 0x18b627e862d1a01 0x3622602c0571d2d 0x306e27e84f70292)) (q (w 0x33ca488ca871221 0x1d540784c1d8492 0x3024105878e8eab 0x32c4188809b010a) (w 0x2143ca4c0984ee 0x30de2458d189847 0x168c0db836f1be6 0x1e5404181cf01e2))) (q (q (w 0x82c3fb8277043e 0x3c41b78cb6987f 0x323e09a80f0990f 0xf5415e8eb51ce9) (w 0xf5452d80f107a2 0x187c5854a5b81e2 0x2e5c32488b10c62 0x25cc04d83691c7e)) (q (w 0xe4c26e86bb04c2 0x168c46c87f7182a 0x3c413b87d710e2 0x296c10b820b039e) (w 0x14845cb87ec8b47 0xe4c330866318e2 0x1dbc6b587bf0ff6 0x30343ad87531212)))))) (q (q (q (q (q (w 0x381c08686310b1a 0x9dc23a86490c96 0x85c10581cf01e2 0x384223ac5a314b6) (w 0x12240e7809b14ae 0x1f9407885a31c0e 0x168e13b8a5b0416 0x2f444c880ed0cbd)) (q (w 0x11d42d182611a7e 0xa9223ac0f10c9a 0x97e12f858b0b72 0x1e34290861f192d) (w 0x1afc4c683f7172e 0x302c71b8e230e5a 0x137412a82610136 0x1e143cc8ce70296))) (q (q (w 0x9dc23184750ef6 0x87c10581cf0a9e 0x33141fbca5b042e 0x37ec61b878c88eb) (w 0x3c41b782770f26 0x1e0460584750f32 0x9dc231877b19ce 0x87c10581cf0a9e)) (q (w 0xdbc1308a5b042e 0x30fa23ac0f107ee 0x23e43608751181a 0x95410b82d10dc6) (w 0x302c6df858d08ea 0xfdc1b782610136 0x296c105821f01e2 0x39d210bc27708c6)))) (q (q (q (w 0x11d641e83cf073e 0x97423a82e9042d 0x85e07883f706de 0x3c41b7848b0d9d) (w 0x85a26ec21707ef 0x39d210bc4dd0eaa 0x336464583b70c2e 0x323c73a44dd879e)) (q (w 0x168e26e8c1d1962 0x22ec592864f0aa5 0x35cc35f828913ea 0x339c4548d2f011a) (w 0x73c05b82071aa6 0x35bc1d98a6d0b2e 0x3c4326863b0586 0x22f413b84dd05d2))) (q (q (w 0x168c04d804b10d2 0x30242db4553842e 0xc4412a83d119f2 0x154c73a8c87076e) (w 0x168c04d804b117a 0x3c413b8463183a 0xfdc26e82e9042e 0x1f441d88cb68623)) (q (w 0x4343f7808d1b6a 0xd5c5fd832910d2 0x3c413b835306de 0x85c04d804b1182) (w 0x1d8432543b18622 0x34f40788a3506a2 0x12c1d882651036 0x97a1a8c2170136))))) (q (q (q (q (w 0x1a045e78c7b0066 0x180c69f8bd106de 0x97e1a880f104c2 0x12141a8c5c91289) (w 0x143c4b587c68763 0xfde27885150a4e 0x84c6738afb0fa1 0x285c5688329021a)) (q (w 0x2dc078835306ae 0xdbc50b81cf10d2 0xdbc5a0421381e2 0x12c460821301e2) (w 0x2fcc10b83110136 0x2642109c0f106de 0x19341a982130cbe 0x84e12f800f01e2))) (q (q (w 0x1e3c67c80850b6d 0x954078846311ba 0x26c02588bd04ee 0xd4e10b821304c2) (w 0x1fbc04689391c45 0x1fba26ec1cf040e 0x337408681bb068a 0x32bc3e884dd07a2)) (q (w 0x97c007800904ba 0x12c43483530c9a 0x84c12a82610136 0x13744bd8277042e) (w 0x1f44434825504ee 0x2412e8353195e 0x12c326825f001e 0xc4410982610136)))) (q (q (q (w 0x27e445441bb842e 0x25cc4e6876f172e 0x73c0468e230d76 0xba44c783d50fde) (w 0x230445e82770376 0xd4c65787d110d2 0x97c007800904ba 0x98404d804b0c9a)) (q (w 0x6ee10b83110426 0x1dbc1b286231b01 0x13761c989730e8e 0xb4c4c7808d0fdd) (w 0xa2426e86df059a 0x1f440dd804d1176 0x19344348353195e 0x95412f800f0012))) (q (q (w 0x230445e827704ba 0x84c130809b0096 0x22a20ddc311042e 0x9dc0468dfb186e) (w 0x22ec61481cf1182 0x98404d804b198a 0x3c410982170622 0x2145d042cd8376)) (q (w 0x2aa43c78cf90cde 0x22f413b8463040e 0x22ec460804d1852 0x98404d804b198a) (w 0x2b1c17482170622 0x3c4109825d08ea 0x2902026c1bb04be 0x23e4657875119f2))))))))) (q (q (q (q (q (q (q (q (w 0x23416682d10fa2 0x22ec174804d0fde 0x23040dd8cc508ea 0x98404d804b117a) (w 0x3c109825504ba 0x85c188825f0012 0x1c94326827708c6 0x184313404b81e2)) (q (w 0x49c121404d80ba 0x18146cf40f1825e 0xc6c13e8bb68377 0x85e6ef809a8427) (w 0x1e3212fcd5f09f1 0x1e143c38799107e 0x22640ac886484ef 0x56474342cd8fd6))) (q (q (w 0xc6e27a86728623 0xd4e6ac89ef036d 0x2b223ac8f91239 0xb9a26ec00b001e) (w 0x1f4605809b0522 0x154e65588b489eb 0x1f427a808d042d 0x168e6d0888689eb)) (q (w 0x16de64c86b91599 0x1fbc45483eb1135 0x226c36e88bc87d7 0x24a430345b98fde) (w 0x28c413b46239816 0x45c49542778f1e 0x197e6be87ee8c77 0x228a337c51b114d)))) (q (q (q (w 0x21d2339c7f7011a 0x1d564ef87c70736 0x3a3a337c66f1131 0x1d86307860b090a) (w 0x15c62dd85710b89 0x354069820d0825 0x104e4a6824281ab 0x1e3a021c0430215)) (q (w 0x56c3e8887d03d6 0x221424288788217 0x1dee242887082b7 0x36423c0c29d1d39) (w 0x1e662aa85590902 0x3aa2157c409055d 0x1bc41b4440981fe 0x48413846f18cca))) (q (q (w 0x1f9466287f484e3 0x25b43b789f9147a 0x37fc37c86fb0dd2 0x1fdc32582711996) (w 0x29143f685150e4a 0x1efc02587e70736 0x1fcc4c187fb1596 0x125c4c042718ff2)) (q (w 0x1f8a3f9c4d314a6 0x32042b0427184e2 0x2b1241ec64d0a76 0x74c41248dd8766) (w 0x237452c87911257 0x13ec52a89971946 0x296241ec543107a 0xecc1e648dd9256))))) (q (q (q (q (w 0x295419088dd1257 0x92c021898291bb 0x10e29d85430492 0xc8446e892b0f21) (w 0x2e2c2b0424b94aa 0x92c12789830a5a 0x20f42a184fb0086 0x1fac33388a08087)) (q (w 0xf0439084690f16 0x2752125cd711816 0x22643e7878d1222 0xbfc04d824b0fda) (w 0x11ec1748bef15c2 0x156c2ae80cd039e 0x1e0c4f888588497 0x213c17fc85b0f8a))) (q (q (w 0x88456b88510fc6 0x32da1e0c0cd0646 0xc8c12684fb84c2 0x137465a8abc8a77) (w 0x14ec325861105ce 0x190415b83c10422 0xc8c248824d07da 0x1a4c5ed42b7819a)) (q (w 0x1f143c1884918c6 0x3534325858d1096 0xba419182b71cba 0x334328867f1ce2) (w 0x19f41f686410aba 0x193c2ad8491049a 0xade15e82c10cf2 0x124415b8c5d0495)))) (q (q (q (w 0x193c3288e7107da 0xaf416086790ab6 0x105438a8ca08497 0x217215bc24f048e) (w 0x156c12582b70c8a 0xf0615e82c10cfa 0x9341e0864b0c81 0x19f42ad824b056e)) (q (w 0xc8a1e0c2bd0582 0xadc1e0804b1052 0x193c129867d0496 0x19e42ad855d019a) (w 0x1a52125c2bd0582 0x1364086812d1816 0x16145d183f304aa 0x1274322809b0b06))) (q (q (w 0x92c64686130606 0x93c123824d05d2 0x193c129867f0cfa 0x157406681cf08f6) (w 0xaf416086790ab6 0x92e025885c819b 0x93c4c1852d1719 0x1f1a066c0cd056f)) (q (w 0x2a1c433814d1ace 0xf061db83d08607 0x12763e6838d10f1 0x310229dc2891141) (w 0x77c759458384aa 0x212c0ef87828c8b 0x1a4e70488508ccf 0x9ca34ac25d06dd)))))) (q (q (q (q (q (w 0x224c494879503be 0x1c564428823118a 0xf9c1f486411459 0x1fdc0ea87d687cf) (w 0xc6c65a84e28c83 0xaec1bf80591772 0x1e4632983ad0cf2 0x1e440be841314bd)) (q (w 0x178c156853f049e 0x19e415d83831772 0x2a02209c3ad0ca6 0x1594156853f0672) (w 0xeb433c82bb06fe 0xce6329831b0826 0x6ca3c8c2f50c19 0x22cc46987d9011a))) (q (q (w 0x180c34c88a50ff2 0x6f4078846d1b9e 0x136434084e1021a 0x157423d81cf0672) (w 0x104c2b283e70ab6 0x14fc1278247049a 0xdfc2f182ad0636 0x194c33c82bb0706)) (q (w 0x2e344c141b3875a 0x6ce15b81b2837b 0x260423b8061105d 0x24a4699424f920a) (w 0x1552156c8850f0e 0xf241e38557055e 0x239c35986f90e62 0x2e2157c38d0d76)))) (q (q (q (w 0x1a8c4aa8e810312 0x77c4764189891e 0xce64ab8dfe856f 0x1e6c3d881ef0f51) (w 0x104e0f387d087cf 0x8ca236caeb06d1 0x212c421805f030e 0x36cc03f44d9839a)) (q (w 0x14fe441887b0846 0x1c9444289291a6d 0x2aa428a8387110e 0x2114444853f02f2) (w 0x1f40e38881048e 0x202c0308883025a 0x30d404d89b3005a 0x24940c38c610f0e))) (q (q (w 0x241c2d088868aab 0x6743388bcd1a1a 0x19640bc8aa9070a 0x18409681c71102) (w 0x21144444179924a 0x15540bc853f04ba 0xb40c3880b1366 0x1f409681c71102)) (q (w 0x5e60968357124a 0x18469382c51a81 0xe141c183351016 0x195c096888109b2) (w 0xb64928669005a 0x4b401684d902f1 0x5e610d8a44805b 0x116c2f885b5101d))))) (q (q (q (q (w 0x35020cec657163a 0x349c14f82971d62 0x17ec32b8b1d033a 0x13c2608712833b) (w 0x119464884f7003e 0x108c4e4896d18aa 0x1e540ef87f6803f 0x199c3f1404f910a)) (q (w 0xa7e21c8b3284bb 0x71226cc4230f85 0x19b208cc0950232 0x20413944f78252) (w 0x2043fb453f85e6 0xac51045558f2a 0x168617a89028acb 0xc6e33b831b077d))) (q (q (w 0x12c66581cf12cd 0x27cc50a8560877f 0x22040ea87d28b6b 0x15842ae8a1504e2) (w 0x332c52a81cf0436 0x16d4463421b9232 0x73c665812114aa 0x15822f1c04b1232)) (q (w 0x1b245a34667839e 0x19c61248a4a8cd3 0x1a661c383830ea9 0x20a23e1c3fd1881) (w 0x2c542de47d384a6 0x58404781c48b7b 0x234c51284d8901f 0x156c0d844d990e6)))) (q (q (q (w 0x342c5ff483d88f6 0x184c3a748c7801a 0x17d41fe8ab117ca 0x113622683f08c27) (w 0x1bdc39c84291015 0x1c0e4bc870b0e06 0x11361fe8bed0899 0x7223a7c6031c85)) (q (w 0x8246cd48dd83fe 0xb6473784689207 0x7f457f42d980fa 0x244609581cb039a) (w 0x33ba38cc7191819 0x340440f4037806e 0x155a117c22d045e 0x8546d3481f956e))) (q (q (w 0x157453285609257 0x16f469c8d1a9273 0x16f632b829b0bfe 0x3a024a2c6531355) (w 0x160a4abc2f7135e 0x594504458387e6 0x107428a8ae292cf 0x1422289c5130a1a)) (q (w 0x239c20e87311bf2 0x144c0a481b70f82 0x37c0ab80188a13 0x6dc05d83430732) (w 0x1dbc50083c90372 0x1ccc47989090d4a 0xbcc28d85570e76 0x17e45b440198102))))))) (q (q (q (q (q (q (w 0xc401587088103 0x25ee32b85a68a27 0x31144c7c9751c45 0x1bb65b186ec9357) (w 0x26be4ec80671709 0x36aa4d9ce291be9 0x9842ed49d98ca6 0x1bb63768dba8bb7)) (q (w 0xb210ec21d0ac1 0x221a016c04b1876 0x277e025826106de 0xb66606858d05b1) (w 0x2f3c3c08cad110d 0x22043b3835718f6 0x12c69f860304c2 0x2d3413089dd1b8a))) (q (q (w 0x2be41ab476793be 0x1d9c14e8e1f0662 0x9840258881169a 0x20cc4c88d3f13be) (w 0xb5c4c843318096 0x38523b3c04b1066 0x221c025883304c2 0x185c3b382e51c3e)) (q (w 0x20cc30182611102 0xde464147678096 0xdd468683571992 0x1d9c148837706da) (w 0x94c30182611102 0xdb602588330662 0x34fa1bac04b110d 0xdb6025883306da)))) (q (q (q (w 0x21e43c387190a95 0x49c40580a10122 0xfcc414858d127e 0xcc41298e9b0e9e) (w 0xb7c17489dd00fa 0x20cc301826106da 0x12c4198bd10096 0xdde296850e86db)) (q (w 0x93a38ccc050391 0xca469f424f87fa 0x176c36d87a08653 0x176e3d2812d136e) (w 0x5c43b3cb9b0f41 0x210c0c389b49067 0x258441981cd0f4a 0x71c09687a49067))) (q (q (w 0x109a440c83302ea 0x1e9449fc5b10e42 0x70404f87ad0912 0x5d43d482f500fa) (w 0x26dc66187a4936f 0x5d453887791102 0x176c3d188330012 0x2afa2edca270f72)) (q (w 0x2f6c1c686f90dd2 0x5843bc879b05fa 0x4b449285110292 0x176c3d387a90f4a) (w 0x20ce51387b9001e 0x1e94440c12d127d 0x1eb43d18a390912 0x27c04e805d0ef2))))) (q (q (q (q (w 0x1ee4419807d011e 0x2ba419c7a9144e 0x210c0e38dd70412 0x24fe165883312c2) (w 0x2f6c37c89c9084d 0x1eb40ff84890f36 0x240c4de81c70ef2 0x289c3dc893f0136)) (q (w 0x25842ed87a70f52 0xbf40e685db9066 0x25843d48a270f72 0xbd42ed493f9066) (w 0x248c10487a3038a 0x289c3dc893f0ef2 0x176e41989610f52 0x258427180f30ecd))) (q (q (w 0x15722edc5db1066 0x1ed40e78ccb1b26 0xcb433a47678bb6 0x19d61b4801b00a2) (w 0x52c54c8e23188a 0x11ec52b8af68f47 0x364c3bc855b05fa 0x1ba43d1879b1256)) (q (w 0xe3c6ff86f911ce 0x1ed43d5879f0f7a 0x1e743d48a270f72 0x1d9c3dd87a50bb6) (w 0x1ee417e8df68f47 0x2de2419c7a9144e 0x11ec419875b0a7e 0x24ac2a187790ab6)))) (q (q (q (w 0x1ed43d987ab0f3e 0x1d9c2ed879d0f52 0x2b6409a8d51019a 0x388c33a8366819b) (w 0x1be447386e91532 0x1e6c1c6814b1bfe 0x1eec3b387a3019a 0x1ee43d5879f0f4a)) (q (w 0x176c3ce87a9144e 0x1fcc57440cd8f4e 0x25dc66287b68ceb 0x1ed45c686750f5a) (w 0x14540668a270f72 0x26a33ac7bd0f5e 0x38bc3db81310a26 0x1dbc37c8a3d1bfe))) (q (q (w 0x3bc0da86bb11ce 0xfe427384e1021a 0x14bc522879b1996 0x289c3dc87b50cea) (w 0x3342ed879d0f52 0x1eda289c7bd0a2a 0x1bec3b78a3d033a 0x138427f87a51bfe)) (q (w 0x14543dc87b507f2 0x14bc5228ccb0f7a 0x176c3d48a270f6a 0x6762898149019a) (w 0x2d54208864b0f75 0x5343cd8acb0a7a 0x1e743da819d0f5e 0x1e6a0cec5130bb6)))))) (q (q (q (q (q (w 0x1ef40ce839b1b26 0x6f20cec7a90f6a 0x6760ce852d0f6a 0x2e0c4a681870f41) (w 0x19e456985ed096a 0x11bc6408221075e 0x194c2ed8a270f6a 0x6cc0ce855d0ab6)) (q (w 0x297c3dd41bd819a 0x6743298a270f6a 0x6f41f683e9019a 0x6f63d280cd198a) (w 0x14fc04d826106dd 0x104617e8a410eb6 0x1dfc17a8c170135 0x1e6c70c839b0f42))) (q (q (w 0x1de44958c81018a 0x33143db85c90822 0x73c3d287bb0db6 0x1e7c2ad855d08f6) (w 0x1ea43da87b30f56 0x1ee406685db0f3a 0x6740de87bd144e 0x20c6ec8d6a819b)) (q (w 0x6f622a8b94833b 0x1e92127c601049d 0x2692208c0cd0096 0x1d2227fc5170a32) (w 0xf9c3d2822319c2 0x2a743d88e61078a 0x19545de43e7839e 0x20c42745138cfe)))) (q (q (q (w 0x20c452453d8f06 0x1c8423445db8f2e 0x19d662584e28bdb 0x1d2632983a50ed1) (w 0x87c2b08dc90ab9 0x1e6e5ca85608ecf 0x12c4278cd118e9 0x1e864ee885c8f3f)) (q (w 0x17bc39747a38142 0x21744ee80a704c2 0x1743d047a38f46 0x17bc63d872e8f43) (w 0x21743d089dd04c2 0x343415e8b2a8f43 0x4bc62882531c92 0xb7c2f7872f0b12))) (q (q (w 0x232c301885d04c2 0x1c7416c47a18f42 0x4340dc86bf13ea 0x96446b848917a2) (w 0xba403e82611196 0x1fe4048879703be 0x34fc165836d013a 0x22944ee826105be)) (q (w 0x217430187a10f46 0x266216cc29b04b3 0x28c39783350246 0x3d461347a1813a) (w 0x217207ac6591416 0x24439747a18f42 0xb5c63f4097812e 0x96414c82dd0466))))) (q (q (q (q (w 0x2dc26e82d904a6 0x17bc42e40b78f42 0x25c12c82d785b6 0x1e8a04bc0b70f2e) (w 0x284053872f05ae 0x178c4254097812e 0xf9c3d440a78fce 0x96663887fa816f)) (q (w 0xb5e3be81db0ef1 0xb5c0f881df0f39 0xb5e29e8d6c83bf 0xd9a14bc29712f5) (w 0x15ca16cc159071e 0x308c45142dd871e 0x81c75a83d087cf 0x21404687830fc6))) (q (q (w 0x12c42e884f0f3e 0x1de64708e528bc7 0x21c20bcc1791b95 0xa245be479f922a) (w 0x1e8e43388b1115e 0x192468481210ce9 0x4ac62c8c788ceb 0x18b2051c6030146)) (q (w 0x356c2de462d8846 0x2c8411a8237061a 0xa6c2ff817102ea 0x30c46a38d0a8f67) (w 0x195c3d98b190bfe 0x23f42de47b58536 0xa6c3d989ad0f6a 0x1e8466047b38146)))) (q (q (q (w 0x337c6158c39193e 0x26fc3d985f9061a 0x1bcc4a2430d93b2 0x194c4d683a5134e) (w 0x126407a45f9861a 0x12c506865917be 0x2f8440140f58f66 0x2b843cd46f3919e)) (q (w 0x1bca3cdc20b1206 0x314a379c04b0146 0x37ac4e4801f080e 0x217c2ab85c90e62) (w 0x213c428885b10b2 0x27dc426880110a6 0x73c3d9804b01ea 0x1bcc10381b103fa))) (q (q (w 0xc342fc824b0f36 0x11345878994803f 0x140456c8bd317da 0x26f4302812504a6) (w 0x28c125801f0152 0x12c5cf401f8f66 0xf0a00fc01f0146 0x9140b1801f1bda)) (q (w 0x5c40ba80a30486 0x70c4da8b1a81eb 0x904122867f17a6 0x5c40ba80a30486) (w 0x58c07a837e82c7 0x28c0b88c2f046a 0x2c4c40140f582ea 0x214c0ff87c482c7)))))))) (q (q (q (q (q (q (q (w 0x108c03f851b0a42 0x196442f885910a2 0x1f468e8ded198a 0x3d40e682cb129e) (w 0x58c0c38be1024a 0x299c24c40a38146 0x216a0e1c0a301ea 0x21743b78ab5147a)) (q (w 0x214c1e4851b0df6 0x212c42c885110be 0x194c32b88cf039e 0x196407a8a67003e) (w 0x70c33f89eb05d2 0x28f470642358146 0x148437d885d0ede 0x214442f87c50792))) (q (q (w 0x8d446e884b10b2 0x194c32b88cf039e 0x27ac1748659003e 0x70c33f80f514ce) (w 0x217211ac0a3013a 0x7c481867115ba 0x70c5e3867f13d6 0xdf40078a67185a)) (q (w 0x28c14c8235070e 0x1c427430d81ea 0x24f4338878317aa 0x214c1cd851b0f8a) (w 0x212c42c885110be 0x7c1b0884d1002 0x194c32c88cf039e 0x195c129867f13d6)))) (q (q (q (w 0x8d41c38c2d0386 0xa6400780f514ce 0x1d92003c30d0146 0x19c4d1401f8aa2) (w 0x28e0548a431606 0xc42054c1030359 0x240430640f5897a 0x26a081c7f70fde)) (q (w 0x12c130887b0f46 0x194445941c384aa 0x1834205860a846b 0x1f3c6d3878c861b) (w 0x2f640f381f11152 0x1ebc43d88ad039e 0x18e4308864a8623 0x1f3c2e385470cfa))) (q (q (w 0xe1c1c5838d061a 0xc444878d63160e 0xbd428086750f5e 0x23e404d86f90ea2) (w 0x94c33f81c304c2 0x193c4588815115a 0x21ec11a865310ce 0x1a1432888510096)) (q (w 0x1944329823510a2 0x8d624684468387 0x216442d87e1109d 0x24f459388028623) (w 0x45474543c398ae 0x111e28184e48817 0x212a226ce830f05 0x355a24cc1e307a2))))) (q (q (q (q (w 0x1f8c4258e7f1762 0xf52272c1dd03ea 0x12a42a34551839e 0x75c3e285390a8a) (w 0x12a63f1885710a6 0x12a46de8e830085 0x2522021c857039e 0x111e08e840f088e)) (q (w 0x111c1f884db0281 0x215c0e78043023a 0x7a4429404388aa 0x215c2a389830f8a) (w 0xf4c67a8cd0888f 0x212c3c187c50772 0x7d40f981e90fc6 0x1f8a254c1cf03ba))) (q (q (w 0x7940e887830956 0x12a442985430f8a 0x3342223c7a5088e 0xece5d983d10766) (w 0x7ac226c44d10a5 0x1132254c85703de 0x113642b81d703a6 0x10c0f6856110a5)) (q (w 0x11343f183b30f06 0x111c0e784a91096 0x1f8c678884a8087 0x150c42981e103ee) (w 0x200a2a2c0430f8a 0x47431d880f07f6 0x1b408a40418082 0x151a1fdc1c501a2)))) (q (q (q (w 0x212a020c8570082 0x1e0c0208da5155a 0x10c3e285430a8a 0x1262020c1cf088e) (w 0x1f8c6d2884b0772 0x215c7418853039e 0xd0473988028087 0x72405e808f012a)) (q (w 0x111e1008340817b 0x45409e40bd817a 0xfec03681970a8b 0x102a05ec0bd01a2) (w 0x2f605e808f012a 0xd047018e0b1635 0x10c05e803d007e 0x1f8a021c041039e))) (q (q (w 0x12a4226884b0766 0x10e0e780430f8a 0x7a43f18e5910a5 0x1e9442b87c503a2) (w 0x395c42940bd8086 0x33c442581f50767 0x102e05e80430f4a 0x102c3f181dd0765)) (q (w 0x10e02187a5017a 0x10c0e78aad04b9 0x214a0eeccf1017b 0x77442581f71cba) (w 0x2f60218783017a 0x214a0eecdfd10b1 0x1e943f18205840a 0x1f140f281d303da)))))) (q (q (q (q (q (w 0x1040218783017a 0x39c50e8bb28083 0x45440182030396 0x7a43d281cf0402) (w 0x75c3f181ed0f06 0x252a021c7c510a6 0x75c3f18043011e 0x7a43d281ed0f06)) (q (w 0x192442e404390a6 0x33441e8834d017b 0x1e92073c551039e 0x1e0c0f281ed040a) (w 0x1e0a0f4c7c501ce 0x74c3d288531b96 0x7a43f181d103ae 0x10c3e241d78f8a))) (q (q (w 0x32e06581468087 0x105c02280c11891 0x10c6a485610696 0x7943d281d7039e) (w 0x1163e280e70f06 0x320426d80cb1a95 0x75c0e788570ac2 0x7443d281d30f06)) (q (w 0x1143f187c50086 0x15342698b4a8087 0x79c3d281791b96 0x73c02081d50fc6) (w 0x7bc42981eb0f06 0x215c3e280431096 0x1160d085628087 0x212a060c1cf028d)))) (q (q (q (w 0x65c66883fb1b4a 0x35c02280c1020a 0x11602181cf01a2 0x200c42581191b49) (w 0x67c0cb80ff079a 0x51c021806d039e 0x3202064c0c9039e 0x73c42b80c91c26)) (q (w 0x111c55d40c98086 0x414668884b1b4a 0x32406789e70182 0x10c0e78857008a) (w 0x23c04a8802808b 0x36942a8884a812b 0x11406380ff012a 0x51c42b804313ce))) (q (q (w 0x369c6d240c7839e 0x1b406c8cd11096 0x73c42b802b1006 0x3fc04a8105018e) (w 0x51402280430182 0xd044d44045839e 0x15444258da5012a 0x2fc01e8043039e)) (q (w 0x73c42b8da7008a 0x73c6d340bf8086 0x722060c8570086 0x2ec44258da50682) (w 0xfc01e8043039e 0x31e06080bf008a 0x71409d86090229 0xf402181cf0682))))) (q (q (q (q (w 0xf606380bf008a 0x214c01e84990fc5 0xf606381cf0182 0x303c57a827b0a89) (w 0x7842ae8852808b 0xf445d880450fc6 0xf43c18043039e 0x2fe0fb8204808b)) (q (w 0x1e0c022884b04ba 0x105c4a94045807a 0x7dc4298acb1b0e 0x73c42b884b04ba) (w 0x11401e87830086 0x12d420b8aee8183 0x115401e80c1096e 0x105c0a340c7808a))) (q (q (w 0x73c063895f0966 0x115442b803d0086 0x333460740c7808a 0x214c0f087e31b5a) (w 0x32602181cf128e 0x4fc3ac809f0229 0x78420b8ceb0fc6 0x1040e788530976)) (q (w 0x1e0c06484550086 0x10c42b80c71802 0x1060608045007a 0x73c022c1611291) (w 0x87442981e10fc6 0x1e0c02180c10082 0x9409e40c7807a 0x31c08a88030396)))) (q (q (q (w 0x214c0f087e303f2 0x73c0608041043a 0x9601e87830086 0x71c012819907a1) (w 0x1060218115039e 0x66c02080bf1095 0x1e0c0e78115038e 0x1140218025007a)) (q (w 0xf42020c043039e 0x9740e7855d0346 0x1043f181e110a6 0x10c012803d0f06) (w 0x15842e68c6c804b 0x73c0218857007b 0x3344272404190ba 0x7d40f9884b0f06))) (q (q (w 0x1e94021804110a6 0x2efc4294041804a 0x7c40fa87e30f06 0x1e94021885703b6) (w 0x2e944254025804a 0x10402181cf004a 0x10642b892a804b 0x215c0ff803d10b9)) (q (w 0x2ba4561846e807b 0x27240ce404390ae 0x1644631404591ce 0x30632580bf8b1a) (w 0x10c42780450ea2 0x156c3c18bef08f6 0x215c42e80411b26 0xf601e87e3004a))))))) (q (q (q (q (w 0x22a2020c76f0cc1 0x53c45940439806 0x78400a40c78fb2 0x7d420940c99036) (w 0x32c671887c8197 0xcfc36340cb816e 0x358c2d082b304ea 0x23cc2428acd121e)) (q (w 0x3a1439a89f50e76 0x16343fe8dda819f 0x5a40b6880281a3 0x366387880a81af) (w 0x5440d81f71015 0x39e34d88be802b 0x4563aa8a471111 0x242a08cc2ab051d))) (q (q (w 0x145425c413d825e 0x65e531881a827f 0x29fc28a825512ad 0x2d545498adf0a1e) (w 0x1f439287f713fa 0x18040fb854f125a 0x26043be87f907fa 0x26c3f3870700c2)) (q (w 0x12c07784190056 0x1634372419b8c9a 0x210455882550fee 0x66c12941a197ca) (w 0x260423d87f90342 0xbcc015870700c2 0x26c3be804b0fce 0x66e03e80ef0832)))) (w 0x6863268497049d 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,472924145463132199),(3,12550791327),(6,1026919682631073959),(8,1026919682631073931),(9,1026919682631073939),(10,67706930105748257946779681),(12,1393932703973667667987760962823637930990624785),(14,11143157505202449629224),(15,37782326473739374294351901),(18,1490977),(22,842273746303631424),(23,109412078534791),(26,1368199),(27,673463562802440916150704545799),(30,15100985501),(32,1878069771875745852),(33,8265123215508995792923),(34,15237370936287136309265),(37,1581239),(38,75566276427615165756858507),(39,8855301933380123099169),(41,8377647825138995449960361045000223),(44,1121499123834839191),(55,792357796324581029851909455904),(56,15101296673),(57,72845898136035275971076235),(60,842273746303803527),(61,515044717463179285298995609736),(63,5534437603311664840718),(64,1085463728604979342),(74,819742553154920591),(75,136351992635535),(77,1425454),(81,7637744776268110512262),(83,864778000343236641),(84,66497856869814173953056908),(88,927837191354318991),(89,986376289995858059),(91,1008911879848075288),(94,1999030),(95,111230362932546567191052432),(96,13577925147820029296784),(99,1117012564824776731),(100,67705232996282978609143839),(101,1008911880117485601),(102,123707944271896),(103,1382800026556064457905028199057750219362140188),(104,911199133143313355199371550799),(106,515043206896254627164032450700),(107,986388384489627782),(108,58034195383254618657792033),(110,309514329630138465305336471574),(112,7017961338679986557122570189225990),(113,127242468005662085500534803),(115,1135043460573380701),(120,100616925012106),(122,104579868404599722252656671),(123,64383048328715367900954771),(124,279803768576604378913216659487),(128,123616834470152191827386402),(129,911196412728069753011326812190),(133,1008911880117420065),(138,9298023806543120015419),(140,10994750418568285085706),(141,8892402627795620307104),(154,16980582581),(158,12282355847),(159,12987503185538090393632),(161,100615985447050),(173,8855365002463449587776),(177,87420973432966),(183,68916852234211894783967389),(185,986388934379659398),(188,1026944424796692625),(191,619036518643388704525888225426),(192,9298167939323516395550),(194,4421874810947566023482420779802653),(195,12550856851),(196,8701433523733667265032464413892622),(198,1139543212647850033),(201,136903829119122),(202,23879015370789649801011222),(203,67706930159792552986853409),(205,4280100988860952705505973387403294),(206,100955857835763100998164497),(208,15101231311),(212,5132014178744612506526785484234889),(213,71333560175304735051579531),(216,1080987069696835665),(217,1139534413333717165),(221,932341891634380939),(222,9187559534127987933328),(223,76171514199766513588027566),(225,139105067204698),(238,4746534484934804988725136711868430),(239,711652313672458273),(265,124256559382697),(267,8781492447333552603182),(268,8855365002462174257199),(269,864778000343941153),(273,824246703410520199),(279,1630431714076123171),(280,91819019944070),(281,94018043199622),(282,18777373921608059924054163248659177506),(283,124804368777350),(287,122105197422654854925770786),(288,92918531571846),(289,95117554827398),(290,99515601338502),(293,2031809),(295,1704143),(296,8781708638810920853643),(297,1917155),(299,161630893957126),(300,9298240005713647476766),(301,136902486646953),(303,279803768724232379098615513114),(307,819750800968704134),(312,1013431425616298014),(313,71946493676246668789299004826024402958),(315,343044507239979073989135416893476788502544),(316,136355549823183),(319,128103306305670),(320,1085468126852882577),(326,9335124487216131956941),(331,8670816494189987397805),(335,1058459725174530187),(336,1053944579064430763),(337,1053937981860438154),(338,71939720181062681064751242),(340,136905372598448),(342,7464521003396424265348751385165871),(343,390660774542806199975480254115423709274138),(346,11142189231282564972561),(347,2398346971400487780369),(351,747788326878469900157426458666),(353,139104932921525),(355,824246703410618513),(356,8855486617253091852491),(358,8043708259925788049435),(363,827014676003959772110796750879),(364,94905288935630121780789279),(366,309514329630070911310925914126),(369,1058448728514699406),(383,594281947732747471301391278111),(385,8043618172539943247899),(386,9150666048727804207279),(388,626468388938715869480406302854),(390,911158025053197449290488053794),(392,827016490425814969464474263622),(393,6752292045284460085382),(394,8892389092256384262289),(396,100616052662414),(397,626473226745130338876258680988),(398,3724613767408013140317429329878113640213905422),(401,1080969475564880016),(402,14020647019878212665404),(404,12282355763),(407,113810594709643),(408,129204897710126),(411,100067639189650),(412,13024225536897521778720),(416,819742553893200006),(417,114859759342597481028821024),(418,824246703410528401),(419,3407841001077535926276414782881841),(424,309519165923789306921090285597),(425,86446239720617418101612558),(431,1765442393500614680),(434,11585037196439035723823),(438,12281446446),(439,136901748514982),(440,264946674421302465400494309390),(442,16644497472),(443,9335178524913632362650),(444,1071980968410489001),(472,309519165923789306371334471709),(479,100615918420001),(480,139101174341792),(481,819743103783248017),(498,14499591248083033849922),(499,8855364976076176875535),(501,38884462676264129894350790795062362126),(503,139102919499930),(506,179225227747334),(507,5071144679707741285432487968481338),(511,13893034119),(513,1646742),(516,56826413324833400894414988),(520,15100739608),(525,936859236700594312),(528,1855619943258259504),(530,128108339847318),(531,12323141198251194712143),(532,20771479611373918284407259527203119136),(533,623997346519066714166891987078),(534,623996741465626866982448414752),(542,981899631557959818),(543,70730278001249820706267283),(551,15705170086),(552,14698340499),(558,102816619602070),(566,37783211921946417352228890),(567,1026944424864284879),(570,15237492522483032907790),(581,16712065191),(585,8892357580805170086086),(586,626472924550627484455191109812),(587,1026944424327389391),(589,1026937277300465809),(590,7600923335263932358715),(593,1139539913106366621),(595,1085492868750647441),(597,123708548309137),(598,626473226634521951819382628497),(603,1080987069898670224),(604,12987016787981905813536),(607,16980517099),(613,37783211921949166198521888),(615,1058448728716075162),(616,264946977058585738679398146062),(620,5030616993865470316506677456109594),(622,927828394523099279),(631,30226429389155004641198104),(634,4827723573488948525690526531575823),(635,932345738851205255),(637,102266863780015),(639,117269494288334069109948482),(640,136905171419337),(641,14832787611),(642,63145347823020697107979014712485896223),(644,5071144682122309160996953009676302),(648,1013410532143808657),(649,138003407749286),(661,279806791223248854758038175773),(665,66196547657538609962229900),(667,1026942225773822109),(669,8634004010904221769771),(670,927841588460380175),(671,8782530966338704681682979587874833),(675,1139536064882999453),(677,12322933991431280402446),(681,9298212975317508284491),(682,8855148803294063091727),(687,1008911880251703329),(690,1071971074416238727),(693,1675407238955171892),(694,981871590654828571),(695,1008911879848984609),(696,75566645434563579969175720),(697,309514329630048393312789061646),(705,15569838119),(708,15168036999),(711,197919140020264),(713,747778050492341194612722188326),(714,16980517051),(717,1058448728514699409),(718,139104932995297),(719,139104932995265),(720,279805884528870633537433624608),(721,1117015865776390177),(723,9224218816401273946282),(726,199027308986435),(727,13355929156955920621615),(728,15975704609030874193934),(730,1121520013012025489),(731,18777536180887004683810397234389057567),(732,39881383643377746458808254021031510048),(734,9298240006267967332527),(742,16711819465),(744,277331515939561726010775109666),(745,307042076882487431396084695084),(746,13429788193594314162220),(749,1117005966949474319),(752,1139547061341610189),(753,927847637989056527),(754,12986944727088460570656),(756,720663362091008139),(757,1135039063399415980),(758,1945599024791339022),(759,102816619479187),(760,1135039063399170220),(771,14508844018487257410519054),(777,1085491768903254193),(778,824246153520504977),(779,12483748009),(781,8117553796212875042955),(783,562999986770894877),(785,39881018525342561399556333858569052186),(786,76473192153242926384005267),(787,75566276427615165891543194),(790,896373164474025087224644976666),(795,14295441555),(797,707149264002883720),(799,9224489064268377325748),(800,8855148809891133005857),(801,1117005966949605391),(802,34155069282443883503108113),(806,229),(815,8265069173412978876431),(819,15101198369),(820,14353071135607340220488),(821,12282224679),(822,932332544376094855),(823,9298140911124588765262),(824,1080969475833340048),(825,8855364983772758269967),(826,136901681406105),(829,344407298648310674709989966279444238032928),(833,14351864145614343323654),(834,136901681406118),(835,14499438098204019736582),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,86446239720617418101612566),(841,981886985562218523),(842,136901748514985),(843,3547451),(844,76171550773456201677545533),(846,3318029),(848,3481873),(849,3514641),(850,3547409),(851,14499591230488700059682),(852,3318037),(853,1765424249612419078),(854,3318039),(855,75261793992482026695286798),(856,3318043),(857,3416349),(858,12765583798204147130397),(859,279803768576604364068803043350),(860,3023135),(864,3514655),(865,1950141653927059470),(866,14647165183078376472610),(868,3187015),(869,3186983),(870,11031603344631304355874),(871,16980492475),(872,3252597),(875,3350823),(876,14942313105852063088706),(877,1499271),(878,279798327561762288056119066655),(880,589322330480304826479157575814),(883,8043708243427744768027),(884,3383611),(885,136901681406127),(886,9335137998015148032176),(887,15791237168294584082458),(888,37782916774041237999403034),(890,3350845),(891,80273610948675),(896,34155991687204313848209440),(897,343044507442738779007729504566237886537760),(898,1139547611097555120),(899,711649014735487006),(900,1058448728514674830),(901,1080944184179867760),(902,15052993570294320398402),(905,21763284487978060213207046),(906,1072128616654514500039738646542),(907,262466865186225991416331452422),(908,3813538712263556332951467646402699),(910,3481935),(911,15637733526),(913,9224444022772263690413),(914,2040049),(915,10551893412126692425745),(916,309519165923793816569373777949),(917,3514715),(919,136349240868998),(923,3023201),(924,1053922586415644778),(930,3383659),(931,3416427),(932,76473192036149335736828076),(935,124258102993071),(938,1135009371148263485),(939,2842959),(942,3383667),(943,3416435),(944,7464550728467797728579036809797680),(945,708163969013839053447290413078),(947,1139536065151377553),(948,75566497648920365718945964),(949,75566497644411818020651146),(951,3416445),(952,9224425995178608017555),(953,932332544376094859),(955,1026937276964724871),(956,91280983714334314741415950),(957,8855274878243026100282),(959,34156139261156903793066016),(960,4868367635366576983066464839057547),(968,13577312604387119996975),(972,8276094665860160089353458796740640),(975,8855301948774091194429),(992,24181431311140196295327758),(993,15570952358),(1001,128658431205551),(1007,23879015370781403396653070),(1022,111225787599529900205940815),(1023,2072811),(1025,100065357152390),(1027,837749804301860922),(1029,864771402066083904),(1033,927821796849270862),(1035,8043483056850581823504),(1037,1008886590141939808),(1038,2048207),(1039,34155991763780352531103776),(1040,60486364449180741304786930597185806368),(1042,810742502202245148),(1044,127558516924591),(1046,130881606417896453616132125),(1047,13892665478),(1048,9335178537559492362413),(1051,1657452763560935472),(1052,1026944424327372960),(1053,116009685147786),(1054,1080984870673580113),(1055,309514329630138468605683433504),(1057,1171591),(1058,76472970648196653763477643),(1059,8670811987840037240971),(1078,76471457997153916479946886),(1088,453134114861736368229436481550),(1103,927840490828922958),(1116,1008905284121591904),(1121,1053941280395296874),(1123,9187564041573959565480),(1127,788217906391629963),(1135,3874140545991747928098),(1137,12322934001327489499206),(1138,11142342353119804121105),(1139,3383583),(1140,2629919),(1141,12765709898993713274909),(1142,19647258389713345988214801),(1143,10551947470165694996502),(1144,708176663915671796787114942486),(1145,3547457),(1146,1292568830941724704),(1147,8264979067335235330075),(1148,3383599),(1149,12986944725439260139551),(1150,16175161531),(1151,16711475350),(1153,1013406134097363089),(1154,130855844044935),(1155,1139536064883155144),(1156,3547423),(1158,309519165923712734181814820878),(1159,11806425149669892284448),(1160,8043649713130699866247),(1161,2482463),(1163,819742553490407558),(1164,1008911880251736097),(1165,10551947470165694996494),(1166,11142315338119512449038),(1167,1139516820207960209),(1168,1008911880251637793),(1169,1013406134097330321),(1170,100615985512590),(1171,14027399318),(1172,1080969473349263407),(1173,125359426347153),(1175,76473376688251951876759690),(1176,19647258443765338347929626),(1177,720662262310920328),(1178,8154325639884241059904),(1179,34154552733070276633559054),(1180,1085492869623144608),(1181,14508844000472858901004302),(1182,87421711687819),(1184,19647258394216945615552526),(1185,309519165923712737481087778833),(1187,132506252337312),(1192,3121439),(1194,3514721),(1196,981884781506191435),(1197,29319845686888028321480733),(1198,132504104542368),(1199,1085492869622636697),(1200,87421308977176),(1201,24181431311148993462222862),(1202,1292586425543950368),(1203,120407194837145),(1204,309519165923766780675810918429),(1205,707150362641645626),(1206,3383643),(1207,2892123),(1208,95662813470735),(1209,3416379),(1210,2580767),(1212,1134987379708313724),(1213,8670816494189987397802),(1214,8412728729038447321295),(1215,1139536065151492256),(1217,1139536065151606984),(1218,132506319249577),(1219,9335178522163108225184),(1220,626472622134709627167821955244),(1221,1008893188419747873),(1222,3481903),(1223,11621714496409299034126),(1224,12282364079),(1225,3547439),(1227,1139516820342284448),(1229,120960977428627),(1230,9149841794328953159704),(1231,932347937941610635),(1232,9224426000128558121099),(1234,14315123807345938333762),(1237,37781108803955435071840270),(1238,1139516821147566234),(1239,70730204160225930347110542),(1240,14698070163),(1241,136129065463146919049809389030130734678022),(1242,824241204979908742),(1244,34155733468823776454246414),(1245,111225787599529898595065903),(1248,16980492507),(1249,19647258394225192422604814),(1250,120407261962387),(1251,986388934446801043),(1252,3383631),(1253,76473192009122789901680778),(1254,3416411),(1255,1135044010932404336),(1256,1058470171944280203),(1257,2744607),(1258,24181431293125797785845777),(1259,3874140543242431954978),(1261,127556637876399),(1262,100617059385486),(1264,16175161563),(1265,19647110820264355939139598),(1266,123615100291544634567647238),(1268,326708294157513406181957256344753058005006),(1270,14295416979),(1274,3481969),(1276,114860719424487787185266717),(1277,1135039063399211180),(1278,1080987070167130256),(1279,94905289007684416478355482),(1281,19647110820272602746191886),(1282,589330188904001239532652576906),(1283,986375740105891990),(1284,87421711761561),(1285,75566497788544600430035082),(1287,117269494144196338226946082),(1288,94904624852840169098043423),(1289,102266662445206),(1292,2170465435547780508135207559380998),(1293,11142315338119445266446),(1295,19647258394225192691040270),(1297,8265127720761850642528),(1298,1117021362932006955),(1300,9224444022773874122891),(1301,1058466322848465038),(1303,109411771653779054783848495),(1305,1013416029702013078),(1306,14161469587),(1307,8265069192108837552161),(1308,1080959577744744497),(1309,3579078221848289452046),(1311,1026934528185385107),(1312,13577366650333239574576),(1313,13893189774),(1314,1026944424931451080),(1316,827016490425324027076103684110),(1318,8043730777923791315082),(1319,100616455241779),(1320,7084387452663326171179),(1322,864778000343892001),(1323,2039913),(1324,810742502202261534),(1326,1085491219147604166),(1327,5132068675008003069529822743593160),(1328,824246703410561171),(1331,824254949747802251),(1332,39548731823642778517413030308285243414),(1333,1139513521471742109),(1335,12953428128),(1336,1013397337668722827),(1337,70424098393610353373347857),(1338,1058466322915647686),(1339,16711590067),(1340,9298023790046486437952),(1341,1126020317460406426),(1342,27506087995559712257204238),(1343,130855911104678),(1344,75566497793053148128592076),(1345,11806479192865420607517),(1346,1080987619922919581),(1348,13356005721448725102666),(1349,37222603098597378193688949778312970376),(1350,106115489833113),(1351,16980336815),(1352,32342344752912628957028366),(1354,29319698112917294823981078),(1355,29319698112917294823981070),(1356,10551803340134145040406),(1357,68916557171886655438127242),(1359,14094557334),(1360,16980517083),(1361,29319698112943136233275424),(1362,1126002722589589565),(1363,13577312604388730871887),(1365,1139544862318485692),(1367,14094360711),(1368,15571108047),(1369,309512515060601234468685168654),(1372,122407096840658888262115334),(1376,1139513522008613021),(1380,9187564040474582171816),(1381,1026944424931295389),(1382,111225344855148633803726895),(1383,1562802403186180128),(1385,15906644173),(1386,1085496717980688557),(1388,2039977),(1389,37783212016548400826384464),(1390,16712106225),(1394,124258706964654),(1395,9224444023324234498123),(1396,1720527),(1398,11584825526706189361181),(1400,9335178537559157080276),(1401,123617277192009961460531234),(1403,309519165813032273038830600224),(1406,1026944424058880157),(1408,34155069322960886986653713),(1410,1139540462862344379),(1411,11806208973589042167833),(1412,16711606422),(1413,4612208486017445355549),(1414,2048235),(1416,75566276427611317466275994),(1417,824246152782233734),(1419,19647258430245742634549270),(1420,1126002723327918234),(1421,100067639132328),(1422,623997346519066714172261376202),(1423,581655),(1424,8781442908838840983698),(1425,16711606425),(1428,130857051480199),(1430,123705729687694),(1431,761196308224721041),(1432,8855306445777454497936),(1433,932356186829086859),(1434,1071952929722818609),(1435,13577366650333239771216),(1436,8377254202826782809875593961103402),(1437,1228883),(1438,2039925),(1439,16980582613),(1441,990912328303599755),(1442,1711436585125773363),(1444,1071971074416656399),(1445,14094164121),(1446,102266863739049),(1447,2744641),(1448,14020088509751939129436),(1449,119860996235415),(1450,14631469254),(1451,16175087817),(1452,1558361475721682970),(1453,76473192009125538680750227),(1454,15973834939),(1455,34156139369260888915304480),(1456,2040009),(1458,8892402627796627103889),(1459,13289054361),(1460,8892402596457726746766),(1461,1139544862318485724),(1462,8412584596254762442891),(1463,1058466873409249419),(1464,29319845682389374684241934),(1465,9150666048727602815144),(1466,9150571435200397525126),(1467,130857051955366),(1468,12282363950),(1469,1228935),(1470,11142342363015744405542),(1471,9224214310052061986962),(1472,29319845686869884500394006),(1475,16779141295),(1476,13577366650333038387277),(1477,14631444681),(1478,1786057),(1479,19647221500728248306376718),(1480,15973834971),(1481,1126020867819782219),(1483,1925339),(1484,16779190507),(1485,1302663),(1486,1589821252104241226),(1487,842273196547989638),(1491,12282151047),(1492,12282224775),(1493,72543851193611650849718416),(1494,9335124487215729164461),(1495,11806479192865622130720),(1496,869298644146520221),(1498,11806479192865622065184),(1499,96768768688297),(1501,8634062628076712738963),(1504,13577312604388730609711),(1505,9335079442422691332250),(1506,72845455256526777952116878),(1508,1657454962584191024),(1509,13288923274),(1512,12282355862),(1513,8781438389294415822982),(1515,1017927327454445702),(1517,11806208973588706598929),(1518,67707557569739948162424879),(1520,102815075917971),(1521,1414224295265525786),(1522,15168299174),(1523,777488611213829415970521333810),(1524,8855274904080005603375),(1525,15772278971),(1527,123709823656093),(1528,1695894),(1530,323987697690282520023048404599917402964110),(1531,1139531115805270173),(1532,15772377263),(1534,1126029664986939435),(1535,136905372745894),(1539,1071952929722081323),(1541,927828394320977935),(1542,13577312602188029493265),(1544,1013412731167154326),(1545,7600896314770914394139),(1546,8855274911783164182555),(1548,12322934001327489499150),(1549,856711332602670283501880361034),(1551,7600923336362504347663),(1552,702645114417717281),(1554,37783211921949165929889821),(1558,56826413423925238221193362),(1559,842269349062525062),(1561,864790096045736000),(1566,130857051668551),(1569,12765709902292852555850),(1571,8855419042361449373723),(1574,138004280074406),(1575,1013430326843277515),(1577,12322906976431257542726),(1578,12322906976431257542670),(1579,87971601817747),(1580,11208409223),(1581,9335151509361906786461),(1582,14631469127),(1583,136905573851303),(1584,824246152782291087),(1586,129208186880135),(1587,510083890325488161882828259462),(1588,123709823656095),(1589,119860995735698),(1591,1080980472493310064),(1593,56826413423925238221193367),(1595,106115422920864),(1597,12282093703),(1598,76473782584190414391574709),(1600,1026944424327389329),(1602,136905372827824),(1604,7416298266895443984529),(1608,12765628834750780792858),(1609,5111761487560843624708091878440992),(1611,12765561280206010277919),(1612,86441553765684210439553055),(1614,136904365695145),(1617,106114617516192),(1618,1080981022584717456),(1620,27808651527885493341773846),(1625,1071953480082833547),(1626,134704805863570),(1627,102266863780006),(1628,16980467887),(1629,1008893188151312417),(1630,8634085138376321482785),(1631,8265123235304366096417),(1633,842273746303697030),(1634,1925307),(1637,864778000343957537),(1639,1080977172481187921),(1641,123709756276893),(1642,927841589400035343),(1643,8781713157805120766122),(1645,1139531666702287002),(1650,9298086840439994327101),(1654,97019654687312215718232095),(1658,106115020087453),(1659,136904768463029),(1661,309520072839559989372977274906),(1662,1121523862846480534),(1663,136351522848936),(1665,136902151053472),(1666,589321724873593299405102047376),(1667,7600770212331275804806),(1669,124806650757288),(1670,8412557571359201657000),(1671,8855419053355559501905),(1674,138554908500148),(1675,9298240005718076661856),(1676,15973703867),(1678,2048175),(1679,1012654900665982928595003260938),(1680,990912328102273181),(1681,14508844018487257410486286),(1682,6899906541816393212058),(1683,1126029664986939562),(1685,5050629510475226618364532559044640),(1686,117570471193471488694116358),(1687,5801323809674264364125649811922976),(1688,123708548587665),(1693,8855148803289835233310),(1696,1026923531660001430),(1697,15200680128819680116784),(1698,8855364983771751915550),(1702,12282355871),(1703,1139513522210095258),(1706,1026919682631098536),(1710,131405733748886),(1712,1053944579600277547),(1713,11806425149670160719904),(1714,869298093920854161),(1716,104579684274937754108444698),(1718,100953939941889617062133774),(1721,225322920576877649162462814222),(1722,7600900817820719300686),(1724,139104395731126),(1725,197919140020263),(1727,23878056036510077672480790),(1729,75259801672071071175933984),(1730,8670992132375961755799),(1733,86441553675605619815735313),(1734,1013416029702013070),(1735,122408351372412926619615298),(1736,123315045737123898500644930),(1737,125359426871453),(1739,6125535305539773151177804836323362),(1740,1288112508703596570),(1742,106390084321065885076029457),(1747,1026944420837302417),(1748,13577312602188029632529),(1751,106114684526745),(1752,6752310067930112245898),(1755,18136064199188363872485390),(1756,1360184397399375886),(1760,7084198277837396107289),(1761,130872971697813208642609166),(1763,9335174032306906521766),(1766,8892357587952934846621),(1768,113813010653318),(1769,14206428078128464511811598),(1772,1504246261308645390),(1773,136904835514480),(1776,10551893420373096783894),(1777,23878683284360327426474001),(1778,100615112966278),(1779,66496823744058005491163275),(1780,279807093454708262015361998880),(1781,34156139369260889183739936),(1782,16980074671),(1783,34155991763780352463994912),(1784,9298239962829606625341),(1785,8855419025868774957083),(1786,123314123386405014953541657),(1787,1657461559653957680),(1789,309517351944682983435171766286),(1790,264946674421302480245042307086),(1791,11806740428032691372064),(1792,12282150951),(1794,792357796324418850233786949664),(1799,2914887322415409610766),(1802,136901480063142),(1803,1080962878159519856),(1804,14295687315),(1806,12322785372643577421855),(1807,1026919682966642856),(1809,10551803340134145040398),(1811,29319808793399880902377501),(1813,940939013525957931114429112379),(1814,1117021362930966571),(1815,96718677764131256539545629),(1816,8781492448434943303819),(1818,76473782561672416254763189),(1820,777502516148493539412584661039),(1821,1661872248266997774),(1822,309519165923762285324668370958),(1823,8855491099955487432747),(1826,7600896314764337471503),(1827,72543814259587258091184289),(1829,940939013525975996096715374748),(1832,10551974491763392094230),(1834,76473192157764120009621708),(1836,1139536065151099025),(1837,123709823377565),(1841,1135043456008986717),(1842,981883686357368922),(1844,557105359801759038414996586510),(1845,76472970648196653763518603),(1846,1292566082363932698),(1847,15570616391),(1848,1139540462862303419),(1849,66496823744058005826723980),(1851,9298086840441269624910),(1852,9298239962829606887517),(1853,106390084321065885076414496),(1854,116010692018355),(1858,12987016787981637378080),(1860,123314603015258981840576578),(1862,9335133469124001595504),(1863,9298240005716868702286),(1865,940910601039015841510602686524),(1868,98968060395688),(1873,1080964526017429616),(1874,279807093454649707523289243680),(1877,12322780866295170981919),(1878,14508844000472858901004305),(1879,708167595791243854139286085654),(1880,124806851911818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74626a86490ff1 0x2e742ab41a18342 0x74421b84c883a7 0x75607783ff0e0e) (w 0x6843f7819b1485 0x126c239419b83aa 0x7440ea819b0126 0x3bc1ff84df0e0e)) (q (w 0xffc6e8419b8c9a 0x3c419382de8343 0x28441d82330482 0xffc02580ef0c0a) (w 0x74641b87c281e3 0x93c2898a7f0c4d 0x24ec12a864d0c02 0x73c41c892083ab))) (q (q (w 0x1745aa81d50c9a 0x3c404d80ab1252 0xffc025810d0926 0x193403e819b0342) (w 0x1d5432b86988157 0x23ac46d40f196d6 0x8843ec88b312fe 0x25041c381ad0c92)) (q (w 0x2734090804b097a 0x4340cd81b90d76 0x74444241d58c9a 0x27d40258a5d03aa) (w 0x24ec12a81b90d7e 0x2ccc02e80570136 0x130c26b84d509a6 0x43403e819b0342)))) (q (q (q (w 0x28ec3e441d18156 0x113a0eac87b10fa 0x69c0ea894101e2 0x11ec0e882270976) (w 0x24ec12a81210096 0x134c02e805f00ae 0xfb426184d709aa 0x4340d080ab07d2)) (q (w 0x1f40cd8b330136 0x69c52a40f1849e 0x205c2ab41d1839e 0x69c0ea8bdd05e6) (w 0x2974238822708f6 0x239c49487310bee 0x26c0e881b901e2 0x434599805d00ae))) (q (q (w 0x66c0d081210096 0x134c26b84c300fa 0xffc0778de50156 0x370420840ab9486) (w 0x221a078c92103be 0x20bc21b8cb50c92 0x2ac1ff80ef0096 0x7461798eac8343)) (q (w 0x9540e881930f2d 0x20bc21b81a1065e 0x484055804b01e2 0x434077819b07fe) (w 0x2f4c03389dc81e3 0x26c07783ff0c02 0x3792078c0ab01e2 0xffc07780f100c2))))) (q (q (q (q (w 0x192413c40f18156 0x128412984d50337 0x3c404984770936 0x180432680ab0872) (w 0x24e07783ff1bca 0xf22055c20d1bcd 0x137c04940f19472 0x4543aa88608127)) (q (w 0x6864788886822b 0x11e423d841d03a5 0x146c01580330aca 0x214442f885303a3) (w 0x32ec48289fd16d6 0x17f404984bd0262 0x2d5426980ef196a 0x83c0d341d389be))) (q (q (w 0x155c6548868834f 0x214c28d885e83af 0x239c23d873103ae 0x12f41658eaf0dc2) (w 0x146c53441d78bfa 0xa7c40d8979100e 0x17f45f581d70136 0x27f412741d790a2)) (q (w 0x75e0eb87e283b7 0x11e402e8057034d 0x1c1a0d3c5fd0872 0x24844c581a70192) (w 0x75c5b581da8193 0x4340e9811f0192 0x135c0778cb50126 0x32626f8b5509a6)))) (q (q (q (w 0x3bc049811f1005 0x17f40e8885e834f 0x4c425e885110a6 0x69e0778093034e) (w 0x24c0d38b3f10b9 0x24c01284df16aa 0x17f426f80c904a2 0x6e469d81028193)) (q (w 0x1cec39a890913ea 0x14e44c589e90aae 0x954133824713f6 0x170453f85150b8e) (w 0x17c026809b0a1e 0x10d42fe829f00ba 0x11ec515807d0caa 0x1712026c64d14ea))) (q (q (w 0x126c0268233046e 0x195453a802b0926 0x3242618a2b086a 0x24c077810d0bfa) (w 0x2f92026c64d09be 0x13412980c99076 0x40c5998ae48207 0x13412984df0126)) (q (w 0x40c21b80c88207 0x6ea064c04d04a6 0x2f5c30980a1135e 0xc40cd8bcb04a6) (w 0x94c0778cb50126 0x2f9406484df009a 0x11ca018c04d04a6 0x19342618497189e)))))) (q (q (q (q (q (w 0x24e049885c809b 0x93c24b84c30325 0x193407780310126 0x125c26a80bc8063) (w 0x13426440938c9a 0x15842ad81c109a6 0x24c01880ef09be 0x24e0968030809b)) (q (w 0x391c467404d809a 0x2ac45eb84150146 0x290439b8d9c8147 0x3bc21b8802817b) (w 0x326018812b0126 0x2b74051410396a6 0x94c032885d049e 0x40c1f684d50882))) (q (q (w 0x24c02680ef0192 0x200a026c0310256 0x3bc095804d0872 0x200a026c0930062) (w 0x4ac3008479013e 0xc4077804d09be 0x123c05e40318126 0x1960188ae8809b)) (q (w 0x214442480dd10bd 0x24e3f1802510a6 0xf5204fc64d15f9 0x4c410780a384f6) (w 0x2db205ec04b0012 0x3be54680c98c9a 0x12c0048131017a 0x24098820f028e)))) (q (q (q (w 0x83c53740bd8096 0x12c325885c8207 0x69e0258c728337 0x40c008827d0335) (w 0x2f4082820f079a 0x193402580090262 0x3241fc841a8207 0x66e107855d096e)) (q (w 0x2dbc21982a100d1 0x6c40cd83f10126 0x43402580b10aba 0xe8c1da83b9041e) (w 0x41c0cf8ca30c9a 0x83c06480650276 0x2f40d180090262 0x36ba032c1030096))) (q (q (w 0x40c0648065062e 0x19602580090262 0x3240cc80a3028d 0x19344954069841e) (w 0x1940348a8c8147 0x19602580090262 0x194077820f12b9 0x19602580090262)) (q (w 0x260a034c64d07e1 0x193448340b18c9a 0x3be3268a9a817b 0x42009c64d0025) (w 0x193452f40118c9a 0x4ee32685368207 0x2f0a0a3c64d0a8d 0x193464041998c9a))))) (q (q (q (q (w 0x67e326897c8337 0x35020d1c64d1a19 0x193425641bb8c9a 0x7463268d548383) (w 0x21120e9c64d1621 0x193451f41d78c9a 0x7863268a4483b7 0x129a0f3c64d1595)) (q (w 0x193472c41e98c9a 0x5be326816e83e3 0x257a0f9c64d1cd5 0x193470f41f78c9a) (w 0x36326800c83f3 0x369a100c64d0eed 0x193446342038c9a 0x83e326846e840b))) (q (q (w 0x1d9a10ec64d1271 0x19340bc42278c9a 0x93e3268d9282f3 0x3732128c64d0dd9) (w 0x19340d4425d8c9a 0x21dc5528d628353 0xa244318653135a 0x225c0a485b30506)) (q (w 0x1b0437c8a89036e 0x1b7c37188f90e8e 0x2132133c3dd07b2 0x9e612a810d06ae) (w 0x21dc13c8aa51281 0x222a13cc653135a 0x5f437b884d07fe 0xf6427e888d02f6)))) (q (q (q (w 0x1aec4e68e0f07b6 0x24744318149036e 0x218c168827904ce 0x99c1678283123a) (w 0x1d44002860a82f7 0x225c2e48a890e8a 0xf6413382d102f6 0xf8c1ef83e107ba)) (q (w 0x2ba40188bf082f7 0xf6c1ec8c428063 0x9e6298810284cf 0xbf405d81390795) (w 0x23cc426804b10ee 0xf5c23587210d4a 0x15ac317413987b2 0x1d3458383630da2))) (q (q (w 0xaac53585d510c6 0x13f42d685b30506 0xf841ee83d9111a 0x12c43b83e307b6) (w 0x2a84448865d109a 0x23cc09c8893097e 0x1d7c3a389cd0e42 0xf641eb846b0e36)) (q (w 0x20d417988808273 0x223426386f714ce 0x210c09c88970a36 0x121c5b88aa309c6) (w 0x1eac0e781fb0f12 0x249450481c700fa 0x12c43b83d907ae 0x1bda09cc84d025a))))))) (q (q (q (q (q (q (w 0x5840af835718b2 0x4e609c884d025a 0x4e413dc0311115 0x1f46614139911e) (w 0xbd439085b10db6 0x21dc1ec83d711c6 0x20d4426812d0096 0x1c94449427d800e)) (q (w 0x33f4509427d84fa 0xa3e426812d0b22 0x224c4718b4f1bfd 0x9f4431838d051e) (w 0x22541ec83d71116 0x21dc09c87cb03de 0x2fc4447884d0096 0x4b41aa884d025a))) (q (q (w 0xe345764139909a 0x10c4077850c83df 0x74c09d843b01df 0x224a13ec6550806) (w 0x1c842d882f513c2 0xf641eb8eab011a 0x12c43b81390fd2 0x225a147c27b109a)) (q (w 0xbd413388930e0a 0x22542d889cd05d2 0x3aac04687210e36 0x4e43f483d907ae) (w 0x2134447804b10ee 0x99e13d828f111a 0x78c1ec83d70329 0x12c43b81390fd2)))) (q (q (q (w 0x43413d888f109a 0xbd40bd426784ce 0x21dc09c87e903c6 0x5ee447884d0096) (w 0x171c12a8db91909 0x1d1c44985ad17fe 0x1c6c0bd88951326 0x222c755808d0e42)) (q (w 0x99c44882530062 0x4e43f483d907ae 0x16cc603860e82f7 0x1c6c4e487470ea2) (w 0x224c44588e3090a 0xf5c44a8bff07fa 0x98444783dd07b2 0x20a42c6874f0c06))) (q (q (w 0x20d442685a504a6 0x3ac4212426782f6 0x284235888a851f 0xf5c14e89dd00fa) (w 0x1f0a050c84d07b2 0xa3e1308be5051e 0x1f44498b690f11 0x11ac4718083053b)) (q (w 0x1c84050828f1116 0x1fa444783d907ae 0x180c42682610272 0x99c448817b106a) (w 0x238c243829c8143 0xf641eb846508d6 0x237c242860e851f 0xe2c1e5833b1126))))) (q (q (q (q (w 0xba40fc8b690792 0xb943c48863169a 0x1f404189dd0e12 0x1fa40f183df101a) (w 0x23cc133889110ee 0xa3c4e487510142 0x5ec41a82610c06 0x21340258139111e)) (q (w 0x7e60868bd08107 0x1fa40f180830372 0x223c02588770272 0x24240bd8835109a) (w 0x2f4441a40838142 0x3ac2133c84d02f6 0x6e403e8be5065e 0x20c4458267021a))) (q (q (w 0x20d413080a11212 0x4e43f481e302f6 0x223c426804b10ee 0x12bc15488948107) (w 0xbcc17a87891126 0x20c43b85b105d2 0x434050c84d0096 0xf5c2358721032a)) (q (w 0x4b4050413987b2 0x11ac39081390fd2 0x28642683d907ae 0x1fa43c482090631) (w 0x28403e808d010a 0x28613d884d0106 0x7ac09685b50f11 0x157412787cb077e)))) (q (q (q (w 0x73c426804b10ee 0x28444a81398106 0x5ee00380a1906a 0x7ae05086eb1099) (w 0x1d2c47981391bfd 0x94c5ff88931512 0x21dc1ee83d91122 0x213405082610096)) (q (w 0x7ae0f588948273 0xba4127883d1c79 0x224c3e584f51c62 0x16441cd80111966) (w 0x1bdc56c8e15111a 0x225c62688910272 0x17bc36d87e91a32 0x5ec6f68d1d16ba))) (q (q (w 0x12c43b82610c06 0x213444a80a10106 0x2f92041c88b03d6 0x94c050884d04c2) (w 0x20e04181eb17d6 0x2860438157036d 0x4e6041810f1a3d 0x30ca0abc65704a5)) (q (w 0x5ee2ee813515b2 0x5643e480a71565 0x34aa0f5c8610fce 0x2c8c2af851b02b6) (w 0x1a40f58a8510fa 0x22242e384f1171a 0x21e42ec888502f6 0xc41988c1f198a)))))) (q (q (q (q (q (w 0x2d8409d41eb8bbe 0x1dbc5a2426796de 0x52c4d581b70d76 0x99c3e480a7022a) (w 0x7ac43d84511016 0x22242e387e7183e 0xc436d886102f6 0x317a053c331198a)) (q (w 0x138c27383571a2a 0x2b6461980a7025a 0x114440540a782f6 0x146c53c887b16de) (w 0x2b4c43e815b15b6 0x17c42c6863108b6 0x1c943258649110a 0x22242e380310db6))) (q (q (w 0x29e053824d02f6 0x8c20380550e25 0x1adc4dc8a9701be 0x20c242808d01f2) (w 0x3e647a81b680ab 0x25c20bdc4c300d1 0x1f4409870717a6 0x1ee112807a83d7)) (q (w 0x156a133c4c30335 0x99c0bf427b8336 0x5fe007852d0ab6 0xb1a07bc4c501ed) (w 0x134c271428f83f6 0x39b40da429d8a92 0x1e1c0ec87e6853f 0x319a0ecc1df0f52)))) (q (q (q (w 0x57c007800b0c2a 0x8440a0415f8246 0xeac14b41df81fe 0xb8c2cd84dc852f) (w 0x6dc4a886648543 0x23643fb86411be2 0xd0c22585d0858f 0x37c441182c7031e)) (q (w 0x9bc35d876f0d66 0x1bc3eb88d91506 0x1fdc0db88e70df2 0x1bc16382b1078a) (w 0xf140db88e70df2 0x3a8c271406f8fee 0x63e007885b098e 0x7ba137cc1500dd))) (q (q (w 0x2a7a0f7ce5112ea 0xac6092885b146a 0xac442d8d4d02bd 0x22f459d86b482bf) (w 0x2492163c7d71162 0x138c0798bd1015e 0x48c158800f0016 0xc5e71f8de28563)) (q (w 0xb1c158820914c1 0x48c3cf86ef0e56 0x1f5c0a783610096 0x216c0c788b102be) (w 0x21c40c3885a82bf 0x23b404d415f82be 0x3a8c0518bd10f2a 0x22140af87f7001e))))) (q (q (q (q (w 0x21c4623838f0096 0x22140c7815f0fee 0x3a8c1aa42b18096 0xac600782b1066a) (w 0x3c005816710d9 0x28e42aa80f8858f 0xda18cc7f70136 0x1a841438683107a)) (q (w 0xe2c45186230d12 0xc419f835d0d7e 0x28e418c8d8b11da 0x208c06d8bd10136) (w 0x12c44288b1118a 0x57c3fb8c4710e2 0x3a8c3ca87b9031e 0xb1c2a18083001e))) (q (q (w 0xb1e05182b111b2 0x150c16382110ab9 0x80a108c2b111b2 0x12c108804f039e) (w 0x2072027c85b02be 0x2d2403742038cb6 0x80c2d285fd085e 0x1fdc6f981db0922)) (q (w 0x57c02588850c82 0x63c45888d90a42 0x61c0078ea30fae 0x26a0edc04f10b6) (w 0x1bc339820397a2 0x57c32087f71be6 0x2364290804b110a 0x3a8c3eb818f1162)))) (q (q (q (w 0x6141014211801e 0x21c40ed88a30422 0x1f5c0078ea3030e 0x57c320818f0fee) (w 0x12c442804f11b2 0x2e34058418590b6 0x9ec0c2c185031e 0x15720edc85b1c32)) (q (w 0x13c0af8221030a 0x8460ed885b0096 0x156c451847b13a9 0x18dc0c283f3041e) (w 0x76c3ca821109ce 0x12c44286411d46 0x13c6f9800f10b6 0x13e0c7815f0fee))) (q (q (w 0x1a2a0c2c0831431 0x20c34641db8106 0x84604186d8841f 0x1c3213dc0831349) (w 0x20c1f242b18106 0xc660418682858f 0x2ae2197c0830d0d 0x20c4f2434b8106)) (q (w 0xd8e0418d8e869b 0x10a21d1c0831b21 0x20c69643b38106 0xee604185d2876b) (w 0x37d2139c08304e5 0x20c02943c58106 0xf3604184ee80a7 0x8d21eac0831d11)))))))) (q (q (q (q (q (q (q (w 0x20c3cc42358106 0xabe04182ae87af 0x14fa00cc0830031 0x20c27f43d98106) (w 0x20e04189b287b7 0xc0a1eec04b1761 0x3c0324303835e 0x97612e855c80cb)) (q (w 0x62214bc24d052d 0x17fc3c0418983da 0xf7e007871883db 0x26a1f0c1af0c45) (w 0x2e3c3ca43e393ba 0xf9644288710fae 0x212442f89430f05 0xfc642d88591096))) (q (q (w 0x1f9c3fd8e2f0f7d 0x16fc33f85c287f7 0xad617982b487ff 0x8462c782110e81) (w 0x217c031809d13b9 0x102e1b2809a813b 0x220a209c10d1281 0xc64344441594a2)) (q (w 0x21840f187e4882f 0x1fec0f188888833 0x106e685857083c7 0x37aa212c4850a11) (w 0x259448d44298b92 0x47c5bd442f8a36 0x10d609289b08863 0x3a1419f840d11bd)))) (q (q (q (w 0x1be439883c90796 0x10e61298b56886f 0x80a220c6950c2d 0x8ec1ce4203821a) (w 0x14641e280830dea 0x9ea11dc1110a36 0x119c1fa841f0d92 0x155c39889c908d2)) (q (w 0xf2c1e382f90476 0x246c0dc8111026e 0x13ac47989090142 0x8ee2428a3b09da) (w 0xbe42c783b9154d 0xacc21b42f985f6 0xbe41e4860f0c1a 0xfd447380030df2))) (q (q (w 0x13cc364873f036e 0x155c13d82c70a36 0x11a42338c550bca 0x8ec390873b0eb6) (w 0xe24284ed09d6 0x1d6c62983b90c19 0x23bc1ce423b8e42 0xf241e5835b026e)) (q (w 0x8ee11d88f31212 0x54c30786b90369 0x8f409c820f0b1e 0x1cfc1fa823b0472) (w 0xf1416386c90dea 0x146c28e851907b6 0x21c24284ed09d6 0x3820a9c0030116))))) (q (q (q (q (w 0x1af2070c55712de 0x6d2071c0fb01c6 0x76a050c0a10272 0x13b41dc40fb821e) (w 0x3a142ab8acd09d6 0xbd4139873b0eb6 0x11a211cc485011a 0x218211dca491a1e)) (q (w 0x1aaa11ec87b02b2 0x128c42c427b865e 0x994200858a8567 0xe76025802485f3) (w 0x1e5a1dcc4110f61 0x1a2200c7d903ca 0x10cc0e9441f87f2 0x112e5d48024888f))) (q (q (w 0x30843c381e50f91 0x332c05181d883cb 0x106620c8868889b 0x9e014802709cd) (w 0xa6225839d0899 0x73c014811f0289 0x10c42af4027804e 0x9e1ce844b004e)) (q (w 0xa626381690a15 0x157c2d186750049 0x78c460411f873a 0x47c2978070828b) (w 0x332c0bc8a5480e3 0x1c608f8071073a 0x67c0cd81bd0801 0x15742b08529043a)))) (q (q (q (w 0x4746698411039e 0x9208fc1cf038e 0x47e013811f02e6 0x281a0b4c52f1cb5) (w 0x202c0fa80b712c2 0x2714013839d1036 0x2de038811f039e 0x259c0e780b30add)) (q (w 0x1c408f839d016e 0x23c06c881a816f 0x32c085811d038a 0x2714013839d016e) (w 0x2de038811f039e 0x5dc0b280d91445 0x1c44e2811f016e 0x1c6013839d039e))) (q (q (w 0x1c40c180f31695 0x73c0e3839d0196 0x2de1ce80cb023a 0x47405b808f0395) (w 0xe740e780cb0216 0x2dc1478024816f 0x540e78c568197 0x73c2f4839d004e)) (q (w 0x32c1ce856f023a 0x2e2c0f34015816e 0x134c03440b78aba 0x32e08e8b4b124e) (w 0x32c06cc1e50821 0x73c2ae839d016e 0x3661ce80d88197 0x2cb40e3805d1499)))))) (q (q (q (q (q (w 0x36606c811d1696 0x73c2ae85410195 0x1c40e780d90cce 0xd1401240cb802a) (w 0x72a085c1cf01b3 0x42e0e7810b024a 0x230a08fc12513d9 0xbd44fd890d07fe)) (q (w 0x90c12089790e16 0x8dc1198807048a 0x26404d811f1016 0x66c0f8810b00fa) (w 0x12bc23d8027073a 0x1c4333849f087a 0x36200ac0cb002a 0x32c00a81cf001e))) (q (q (w 0x2664e98e1c802b 0x28c065c3bf0049 0x45c0ef40d9802a 0x47e0908c6a8217) (w 0x42c0fb8ca5004a 0xe7406c81d914aa 0x132206cc01500e2 0xfb422a84591ce6)) (q (w 0x41c05581968217 0x42c034829d1c32 0x248448c8027039e 0x42e1ce855f0242) (w 0xfb425887250b45 0x197408580f30992 0x5406c840f00e2 0x2dac258410b873a)))) (q (q (q (w 0x5ce2648cb507da 0x67e49980f30351 0x306c1de83bb0021 0x314c211871b139a) (w 0x65c0368173197a 0x42c0a28147033e 0x11ec0e784bd165e 0x1c465f89211232)) (q (w 0x103c01383f3146e 0x5406c855f0242 0x157c09084e3073a 0x42e00a839d01b2) (w 0x920a2c1070155 0x2d9c012410b8216 0x5406c855f0216 0x50206cc031073a))) (q (q (w 0x86c07f8117039e 0x42e00a839d022e 0x5020b9c0d90ccd 0x48427184c9020e) (w 0x5cc48c8071039e 0x941ce80150216 0x1c42b0855e80e3 0xe740e7801501b2)) (q (w 0x4141d381a4802b 0x30b40b7811e80e3 0x5ac14a81a5020e 0x1d41d58409032e) (w 0x9c0e7824d048e 0x248448c855f002a 0x48459740d9873a 0x1c40088921004a))))) (q (q (q (q (w 0xe742af891902d6 0x41e06c81cf002a 0x1c4009803f0c75 0x73c083819702ce) (w 0x24642af8015004e 0x1c606c839d1242 0x1a4009833301ed 0x45c07f8c89007e)) (q (w 0x1dc0cb893302ce 0x248406c807100da 0xe740e7855f1232 0x2da01fc015004e) (w 0x73c2b080cb19a6 0x4b4012403f807e 0x73c00a8175038e 0x2f840b14071807e))) (q (q (w 0xfc00a8027039e 0x7ec1e1401580e2 0x197c1f54027851e 0x34c02e81ac807f) (w 0x2400780470212 0xd442182a480e3 0xf7a01ac67f0012 0x2de0fe80c902c2)) (q (w 0x26a064c04b10b1 0x5f40eb40cb8522 0x3de171809a81b3 0x168207fc38b0791) (w 0x76c36a41078b1a 0x42e47b88a88213 0xb4a08fc18f0e15 0x216a0a0c22d0456)))) (q (q (q (w 0x21243e288590762 0x32641014161909e 0x1f6428e82af0342 0x209c45988bf10e6) (w 0x2464443885d1192 0x176a0b9c303035e 0x1f7a040c07d0102 0x234c3a7842307e6)) (q (w 0xb7446d419784a6 0x2040cb84bf033f 0x6860ac846304c2 0x70431f8249063d) (w 0x193c41882511556 0x63467f41a58bae 0xe1c1dd83bd0792 0x18b4508418d834a))) (q (q (w 0x21cc0ac88d3144a 0x6340cf41a58136 0x27343a386f9034a 0x326435d88e712e6) (w 0x21cc0d0809b011a 0x217445988bf0b46 0x5ce0b981af110e 0x3d642c80f509c5)) (q (w 0x32e41308081032d 0x6920c6c85d08c6 0x25cc4e687470ffe 0x63404d8c990d76) (w 0x1cba0c6c87302b2 0x4bc0938941166a 0x9845e88081021a 0x28c71540818bea))))))) (q (q (q (q (q (q (w 0x1e5c4b989cd0ede 0x26c64c82b70d76 0x217446d838f0102 0x6340ac8463110e) (w 0x4be00a817310e6 0x22ca0b9c1f90d21 0xca416c412f825e 0x7e447786bb12e6)) (q (w 0xc409788a4831b 0x2f446c289dc825f 0xc1465c8252832f 0xb3c1558436833f) (w 0x16dc4fa898d0c1e 0x239c413848505ea 0x23464c88d70d7e 0x22fc452819f0136))) (q (q (w 0x6860c688da833f 0x235c46d8485085d 0x68404d41a5811a 0x22fc09788a5034a) (w 0x4bc43988b3033e 0x101c46f419f90ba 0xe2c1c489f51b52 0x275432286bf01f2)) (q (w 0x1e5c48d82fd0912 0x68641381590bb6 0x239c64c81730135 0x1f641c68dff0df2) (w 0x229446b81a10146 0x21740cf812f10e6 0x1c5a097c0311166 0x5409741738a3e)))) (q (q (q (w 0x10dc307412f910e 0x2f44512419f890a 0x15a430541a1821a 0x41405541a58ace) (w 0x11f429285568157 0x6a61e283d6820b 0x706082835b0d1e 0x1d45e2853303d1)) (q (w 0x8fc4e14075841a 0x7161ae835b04ae 0x2554082808307ad 0x1b4c0e28baf0dfe) (w 0x44409c832f03b6 0x7044ce41c5871e 0x195407781d28397 0x1d440cf40ef96de))) (q (q (w 0x73e263872e833f 0x7662fd8b91025d 0x3fe37c80ff033d 0x76e1298b570179) (w 0x18840408a2508d9 0x236c3ec842d0296 0x76c08a81df835e 0x14540ec812f10e6)) (q (w 0x388c3a7897083b7 0x1f641fc814b055e 0x22944648827117e 0x2f41a888da83c7) (w 0x22fc46987d9090a 0x21cc45288d703c6 0x14540ec825303b6 0x286a0edc85d025e))))) (q (q (q (q (w 0x78e45288d3011a 0x26a0f2c1d90871 0x236c1fc83b30e9e 0x235c46488bf11a6) (w 0x79442e887304a6 0x4bc0ed85390276 0x76e0d785a303b2 0x1a20f2c4c3025d)) (q (w 0x178472a81e516ae 0x7960ec8253025e 0x4540ef8e63117d 0x76c0ec887303ca) (w 0x39545ab817a83bf 0x3520f2c2530bc2 0x26143a7830f0122 0x111c0bd40d580da))) (q (q (w 0x9ea0fac16d0a1a 0x78c6f081c10042 0x23cc4c98909175e 0x1994378877502a2) (w 0xbbc17586190b8e 0x28940468a1f05d2 0x1cbc02480d50136 0x121c22886db0f2e)) (q (w 0x22942fa855708f6 0x236c1c788271192 0x102a06ac25303ca 0x198c17486211322) (w 0x23cc34b876f176a 0x234c06a873b0e66 0x3560f288db071e 0x14320f1c4df06ad)))) (q (q (q (w 0x7d40e78aaf16ea 0x1cc40e08bae839f 0x11ec23389c90df2 0x5143dd804701a6) (w 0x18402d841d00d2 0x23240b6861b0866 0x1144397405b904e 0x24240e281b8828b)) (q (w 0x23ec54b873b02a2 0x120405587bb078a 0xcec11f868f06c6 0x1a40f480730022) (w 0x5b402d84c30a0e 0xbe40e781450092 0x1e5c17482ef05d6 0x28940468de3143e))) (q (q (w 0x35429280810136 0x209c45f88db071e 0x7942fa88a51192 0x16e4398253130a) (w 0x1ce4ee80670549 0x7640ed805b03bd 0x7641298b57025e 0x17840bd8a8080b7)) (q (w 0x16c42e40ab8ca2 0x2a640d0836880b7 0x37fc37c88e70dd2 0x356439814b071a) (w 0xbd407f88f9059d 0x22fc46b8a25011a 0x26c41388a510e6 0x16c0ec8253060a)))))) (q (q (q (q (q (w 0x43454c405b90ba 0x52c2938bd1055e 0x6bc2d1805a828b 0x686301809a80b7) (w 0x16e018805b110d 0x26c04682f504e5 0x1f644c78e38839f 0x2346f18797042a)) (q (w 0xe3c040809b144a 0x784055855d11b6 0x229412981af16ae 0x1944578408190e6) (w 0xc3446d83ef0b8e 0xe2c1c783890292 0x9cc50f86070eb6 0x23417a86dd049e))) (q (q (w 0x35404d8a250fb2 0x21cc04088d7060a 0x94c45288c9104e 0x221c0ec805b025e) (w 0x16e42e8031002a 0xb62040c5190561 0x1ba44b6876f0a0a 0x2ae1c786f90df6)) (q (w 0x3560a48cdb0479 0x19e207dc11101f5 0x222443d89350ca2 0x21446b48858825f) (w 0x76e4e8823283b3 0x1aea0efc8e91ac5 0x2cec27c40418082 0x79628d86bb139a)))) (q (q (q (w 0x16a0f4c2af036d 0x27d405f41f78e4a 0x1d420fdc5570e6a 0x2fc3c1884f008a) (w 0x2d542be8cb70407 0x192409a863900b6 0x1a4c4ea420d80b6 0x192a10ac783109e)) (q (w 0x16c0fb81b1041a 0x264c0a08272841b 0x34143388cb68283 0x86e0d7826117a2) (w 0x236441188c50031 0x11433740199162 0x64307881f0ea2 0x6c404d8a3904ee))) (q (q (w 0x86c101421d83ee 0x7dc0d8805b043a 0x1912101c58d041a 0x1e3c46088bd071e) (w 0x8ae434889b0216 0x163410186030439 0x80e0fb820d0456 0x212210dc5fb0435)) (q (w 0x217c29e8851085e 0x280c09b893a846f 0x10342668005079a 0x1e4447d85570892) (w 0x50400c873b0eb6 0x87460582770ace 0x8ac0d7809b1472 0x1f4a00cc1f70362))))) (q (q (q (q (w 0x80c11b80190436 0x7dc0d8820d0456 0x80e09a84fa8033 0xe1c3cf81470cf1) (w 0x25cc3158a10841b 0x326421186bb14fa 0x228c43888d10ce6 0x125462d421b835e)) (q (w 0x1f424e8a8b0582 0x228414486071262 0xbd443282cd113e 0x165c23d81af090a) (w 0x1b6c13f87ff0136 0x4d459185990406 0x16c0fb8019199e 0x80c04d87ff0436))) (q (q (w 0x16c0fb8d0f199e 0x1b143a688208407 0xd741ad86f90c16 0x9cc07c88e70eb6) (w 0x197c69782f50c0e 0xee415384fb0136 0x6bc09a8b231172 0x206443485990b1a)) (q (w 0x22f4085889b116e 0x226c45e847f10a6 0x192c0fb805b0406 0x293c1b3420380b6) (w 0x1e9c00180ce8437 0x234435880510e2 0xfcc59f8b54819f 0x326435f871d08d2)))) (q (q (q (w 0x2c8c32e8a3b019e 0xa2469140cf811a 0x1c0417a8239026e 0x1ebc45882a70b42) (w 0x219c40a88ab1cca 0x2b6432e808d019e 0x202067cb23026a 0xd741ad881f0d1e)) (q (w 0xbd415384ed09d6 0x1eb444f85a10e02 0x226444e88a31022 0x2c8c09a8ad9019e) (w 0x2ff46b9408194ae 0xbd432785dd083a 0x22f445c803f0f82 0x21a444d88a90216))) (q (q (w 0x13ec04d80810cbe 0xfe0d78ad9026a 0x404260832d01c5 0xac404183190142) (w 0x3840a9851907b6 0xc27580870116 0x51c159400389da 0x28ec3e087c50846)) (q (w 0x101425183108103 0x147438e83cd0f8a 0x1afc28a85170a32 0xb82050c8ef1702) (w 0x36c2be88030526 0x284086827b09ce 0x20403e80870116 0x4d42188b1b0602))))))))) (q (q (q (q (q (q (q (q (w 0x180c40080030f4a 0x2b9c27e40818b32 0x3d425e85750c9e 0x171c4b684e309ce) (w 0x2a545af8731021a 0x1634301808111f6 0x2124349885110aa 0x216c3258b8d007e)) (q (w 0x16c00c8203007e 0x80c01f884f03ee 0x212200cc05b03ee 0x213c046885103ba) (w 0x6404d82f50ffe 0x80c01f885b10a6 0x15ca00cc05b03ee 0x21c41c7818d12e2))) (q (q (w 0x37fa01fc48511b2 0x229c337838f0156 0xfc040c8a310ca 0x33b404d403f9a1e) (w 0x22f41c7818d1bfe 0x21a444d88a91182 0x183c1748990810f 0x275c17d83ca8143)) (q (w 0x2014050840d11be 0x282055cdff0732 0x1f44dc40a18b1a 0x276c12983f3032e) (w 0x73c05580a11052 0x23cc4fa876f0686 0x155c39d87350e66 0x219c43a88710a36)))) (q (q (q (w 0x25c2055c86b100a 0x22c446c842f031a 0x36e0fc8a94819f 0x36c0018b230f79) (w 0x5640c688cd1056 0x239c41580fe8007 0x26c17a8c99107e 0x22c0dc40038006)) (q (w 0x22e0aa834d0272 0xf140458d9917a1 0x22ac40a8b230f5e 0x2bdc20383a28117) (w 0x26c17a80531c3a 0x23ec2ab81050116 0x1bfc47389c912aa 0x22d41c78dff0df2))) (q (q (w 0x33c00188151156 0x20444c40038156 0xe043803f0006 0x1cc4271896d16b1) (w 0x146c06e8557021a 0x212442f885102b2 0x640018853199e 0x2192001c1f700b6)) (q (w 0x37640dc40198ef6 0x1cc44e4873b1212 0x2061328c64807f 0xbd4139875b1bed) (w 0x32e4043c09b1c8a 0x21c4402886b035e 0x1c8c0f6408b8032 0x201c12d843b1966))))) (q (q (q (q (w 0x17ec130813d03c6 0xfda055c4c70caa 0x119c2ab841d0db6 0xbd413987210e76) (w 0x16c21280ab0136 0x1954438880510d6 0x277409381da8157 0x26c09e8bd1032e)) (q (w 0x21d4055807d1c8a 0x219402d81af0116 0x22e00181f70032 0x6bc3288d1d010d) (w 0x38ea043c80510d6 0x20a43a780a107e6 0x26ec139875a8143 0x21ac050809b05ea))) (q (q (w 0x145428540a1900a 0x16340f180630852 0x1d3c4ee8073054a 0x26c30182611052) (w 0x21d4050807d1c8a 0x22c4378253010e 0x21c4432805b035e 0x6600181f70032)) (q (w 0x1a12031c9c10005 0x18e02d80630af6 0x3054043c1e90fad 0x286325805a8117) (w 0x4ec137406380c6 0x39e403740ab8a2a 0x25cc10d406f982a 0x3a8c0a481b70d76)))) (q (q (q (w 0x2ac03781f501de 0x165c32a85a5035e 0x26a037c9cf071e 0x1bc03e808d032e) (w 0x2c74287406f8aee 0xbe4215843b1452 0x19542fd818f00de 0x12e408a833880df)) (q (w 0x1d6a055c5150276 0x2bdc30788cd0282 0x26a067c08d05ea 0x121406780db9a3a) (w 0x195402d858d00de 0x18c0fb80190142 0x1f4039406f8006 0x5b409d89410a16))) (q (q (w 0x32cc08687d705d2 0x1c2c1ab838f028a 0x63c41188c5139e 0x28613086030b2e) (w 0x11a439086c309c5 0x1cc5fa40dd890a 0x2ac06e807d13ba 0x1d3c1f981e30142)) (q (w 0x94c3018261027a 0x22a039c05b0b2e 0x208c0d785150276 0x39e4043408b918a) (w 0x231441181af182a 0x47c7518ba6810f 0xb1412680708143 0x130c63784610bd6)))))) (q (q (q (q (q (w 0x5b406980610a16 0x1b6004804700da 0x712038c1e30b15 0x1c412a8dd3021e) (w 0x1ee403682c90a16 0x7d40b6867f0cea 0x22c04380a10092 0xe3c50f82e91252)) (q (w 0x208c46289cf1c7e 0x16c2cb825315b2 0x1bc039809b011a 0xc00c81f700c6) (w 0x1b424280ce80db 0xc2c680730136 0x1bc03181f70032 0x2f9a031c05b0c96))) (q (q (w 0x4ec036c6630c42 0x3bc609406f8a2a 0x12342d040718292 0x20c331809b0746) (w 0xcb45e8820f04f6 0x144086801b0c42 0x6dc1b481b506ce 0x165c5c4806f00e2)) (q (w 0x204444e81af0b1a 0x1dbc37c86e911ce 0x37fc37e89f50df6 0x6e3ff88a7071e) (w 0x1ffc45385150649 0x2dbc73b806c80a3 0x20402884510856 0x1bec374876f0036)))) (q (q (q (w 0x229c1c78dff0df2 0x6bc2fd86550ffe 0x179c44f401b9146 0xd92028cc7d0cf2) (w 0x1be43748b390c52 0x40c02883871bfe 0x194456c88a3017a 0x26c5b088a10512)) (q (w 0x8d2028c6511a3a 0x2cdc3b085230c6a 0x27d42c68e930cc2 0x1bec37e88290ede) (w 0xecc2e48dff0136 0x228402888a7071e 0x228c44e801b04a6 0x16c0fb80631022))) (q (q (w 0x111a00cc0190006 0x44420b401b82da 0xd741c5815502a2 0x287c3038d2306b6) (w 0x2e5c45d82890b72 0x2c8c32f82f50f62 0x6bc3288d1d0136 0x14645e88b71032)) (q (w 0x2cdc305810107a9 0x19842c686330c6a 0x22ec1298d171052 0x226c45b8819172e) (w 0x1bf44fa86fb0ede 0x144460838f1bfe 0x22f4434805b0006 0x22ea031c01903ee))))) (q (q (q (q (w 0x4340a487d104fa 0x37840db8e23123a 0x18c04d865f05ea 0x37fc37c88e711f2) (w 0x22f402888c1071e 0xc02d81af03ee 0x6600c889b10d2 0x11407f40519092)) (q (w 0x2cfc034406385fa 0x1be5cb825280db 0x17ec146850100d9 0x6d458f88e280db) (w 0x24c447389c90b52 0xd7a038c0ff0efe 0xcac08086a7078a 0x52c0f78b17152a))) (q (q (w 0x15f4325407385f6 0x200c04882e10107 0x43427184e7098e 0x1f140a5807100e6) (w 0x19e41c383bd0572 0x2c6c15383010bce 0x2f40818443026a 0x180c64e85890a02)) (q (w 0x216c031878310aa 0x1bc03688591002 0x3fa038c05b0ca2 0x26c17a808d08ea) (w 0x1bc036885900e2 0x213c400885b199e 0x7dc00c805100b6 0x148c00240518006)))) (q (q (q (w 0x270c2e784b9081a 0xbd4752803f00aa 0x1b61c7808d019e 0x11c09d84b100f5) (w 0x3ac08b850d14f6 0x131c21284e300fa 0x6bc32a89d10856 0x1dbc59e8660808f)) (q (w 0x192c2c687fd0ea6 0x11c42c85c9071e 0x1bc2808c9d0b12 0x1e0c036809b0c06) (w 0x217c42d8ccf00c6 0xc42788491002 0x16c00c805103ee 0x157469881e08007))) (q (q (w 0x188400f4047843e 0x85200fcb0b0a42 0x89c2cf80b1107a 0x12f41f9801f10be) (w 0x1f1442884e309ce 0x1460258849007a 0x156c10a8ca518b9 0x89c2cf80b1107a)) (q (w 0x27343b789f910be 0x43434886bb12e6 0x21243e28b8d00a2 0x92c025803d10a2) (w 0x21642fd8cd680a3 0x11ec3e0841d0b52 0xa0c28a85c70ab6 0x188414f86630cc2))))))) (q (q (q (q (q (q (w 0x1f140a589ab0726 0x17745fe4063807a 0x2c6c4728d61083a 0x216c09a809b1602) (w 0x2b642cf8651151e 0x1e0c39386bf131a 0xf43e2814b008e 0x11a2036c04b1092)) (q (w 0x145439283f3107a 0x1884086866309ce 0x217c4d5839300c6 0x1afc3b7871d00da) (w 0x1e0c29e87270d76 0x21243e280470296 0x92c028803d109e 0x97c42d40518096))) (q (q (w 0x12f442f87250a36 0x7643ab831080c7 0x26464c406d90a2 0x333c0368cb90136) (w 0x12f41f980630b3e 0x213c42884e309ce 0x2d943c140638096 0x333c24385f50b22)) (q (w 0x1b6025884f08f6 0x12c65c8d6505ad 0x2343ff8d6c80e3 0x1f141ee80710136) (w 0x1b40498b810a3a 0x43447786bf0e3a 0x21241258ad900c6 0x214c428884f0d26)))) (q (q (q (w 0x18e02881af0096 0xfe475580bd1725 0x107a038c65107e6 0x1ce27184e70986) (w 0x1d4418580450f05 0x376c2be87fd1966 0x2164325885f0b1a 0x12c3018bf9151e)) (q (w 0x2164068885e80f7 0x143c07786510c96 0x6dc71181490f8a 0x155c48487510a2a) (w 0x387401f87211392 0x10cc03d809b19aa 0x138c1f984c71006 0x100c5bd807309ce))) (q (q (w 0x1b4025884f035e 0x2124031810d00f7 0x12c02888530496 0x52c2938b80810f) (w 0x10fc22981ac8117 0x19440180e50052 0x1f1406b83dd0276 0xd442f85010116)) (q (w 0x2fe468e8a8f04a6 0x1b442481af0c06 0x4c2014c04b15b2 0x1c4409983f5002e) (w 0x138416383cd098e 0x119c1f98405088a 0x156438e84cd1c3a 0x378401f86bf0aae))))) (q (q (q (q (w 0x1ec014809b19aa 0x21544278063035e 0x214c125806d1092 0x5e043804b00a2) (w 0x5a014c3dd1519 0x163473740178062 0xb44606854b04aa 0x21c45f48785006b)) (q (w 0x5e00a801680a3 0xf42031c8431221 0x164408d820519ee 0x1b62fa806592ba) (w 0xa462b80b71005 0x27e43e28cf50053 0x18c34b896d0ede 0x340c39d87310e66))) (q (q (w 0x214428d885d0972 0x21243ff885f172e 0x216c00b87e3109e 0x18e018804b10a6) (w 0x17cc025806510b9 0x4fc4c3406380c6 0x37f437181c312aa 0x26c17b85e3123a)) (q (w 0xedc4cb878307a6 0x4d456c8b1b123e 0x212442d8ccf10ba 0x12c064884f10a6) (w 0x12c01880631af2 0x33d45cd802880cb 0x214c0b0885d15b2 0xc403180170fc6)))) (q (q (q (w 0xa6025806510be 0x12c014806d10b9 0x18e0de855c8053 0x26a032c29b0135) (w 0xb2c057406d84c6 0x21e16f809a80f7 0xa8a045c2e50135 0xb9c04d40918596)) (q (w 0x26614c809a8127 0x26a050c2610135 0xb2c05a40ab85b6 0x2d6183809a815f) (w 0x26a05bc2cb0645 0xb2c19040c985aa 0x3461658770819f 0x272a069c2cb1661))) (q (q (w 0xb2c5eb40d78596 0x38e5db809a81c3 0x26a077cb210135 0x248c04d40f58e12) (w 0x42e6a6809a8203 0x26a087c2cb1591 0xb2c189411796e6 0x4ce16583088237)) (q (w 0x6fa09bccb90135 0x327404d413b8596 0x4fe165876a827b 0x26a0a2c5890135) (w 0x133c04d41519b62 0x5561658b5a82a7 0x2eea0acc2cb0ed1 0x2a3c04d416d8596)))))) (q (q (q (q (q (w 0x63e5fc809a831b 0x26a0cbc2cb0c49 0xb2c57241af8426 0x6f616584d8836b) (w 0x26a0dfc5bd0135 0x26bc04d41c59206 0x25e04b809a839f 0x1de20edc2cb0e91)) (q (w 0x30bc04d41dd8596 0x3c616580f083c7 0x26a003c0070135 0x2e1c04d41e98542) (w 0x26e04e809a83db 0x2760258b9710b1 0x1cec398882d0e65 0xc442784870aae))) (q (q (w 0x214428e87ff10be 0x214c4248859013a 0x81c3c181fd0f8a 0x5c3f180250052) (w 0x62c1b4409d8096 0x25540c480b90972 0x1b7c37189730d46 0x21442d82f7123a)) (q (w 0x1a040c685f51ac2 0x21240fe87c50ca2 0x213c243809d0b4a 0xa410387830062) (w 0x214c00b87e3004a 0x1c9442e40b98096 0x7f405c885f02c2 0xa4018809d0b4a)))) (q (q (q (w 0x214c00b87e3004a 0x2b3c64840b98096 0x2e4428814f0a3a 0x274018884f090e) (w 0x7f410387c50f06 0x943f188530052 0x9600b804b1092 0xa6244808518a9)) (q (w 0x217c00fc61f003d 0x2c6a04ec7ff10a2 0x2b6402581350782 0x53e00f88508173) (w 0x2e442f85cd03c2 0xf43e28c690ac2 0x1f8c125804b0416 0x12c00b80251092))) (q (q (w 0x960b281d2802f 0x218443480030fc9 0x5c20c80b9802e 0x6262e3830c82cb) (w 0xc320c5c3e904f1 0x43a0c6c5c90732 0x7fc12e410f95b2 0x5c02d87f883df)) (q (w 0x7e6085885c83ef 0xfb40c541fd83ee 0x1e0c24783f08317 0x1052101c85b002e) (w 0x4b45f84205802e 0x63619f818c841f 0x214a109c7031035 0x5c42587e30006))))) (q (q (q (q (w 0x85619880038062 0x255425c818f0301 0x1fec1c78dff0dfe 0x643f587f70fde) (w 0x4dc01880170172 0x128a10ac2150006 0x2e3420d821b828e 0x107456c81350bf6)) (q (w 0x2e5c11e81d50f82 0x16c01888790c9e 0x1bc2dd41d5802e 0x10ec2fd8655014e) (w 0x1b6c2fd86550856 0x21ec32a8509098e 0x16c0ea8889085e 0x21e443e815b183e))) (q (q (w 0x59400180170fce 0x11a2037c031042a 0x1c1a0eac2d10b06 0x4d452c421d96de) (w 0x165c2cc81470946 0x2e3410d8a58843f 0x86e10f82c315b2 0x1fb410d8e270f7d)) (q (w 0x12143fc82f5172e 0x5943fb87ef0fd6 0xc410a806f0032 0x1efa10dc003002e) (w 0x14542938451043a 0x16344aa80810972 0x20fc57b86ff0fda 0xbd410d87fb176a)))) (q (q (q (w 0x1fac3fb87ef090a 0x594001806f0032 0x1be0188215002e 0x181c1f0805d068d) (w 0x10cc11280d50a1e 0x131c102880b03ea 0x21f460f8885084a 0x1a405e803110f2)) (q (w 0x16c03786510316 0x2b6436d80170fce 0xc1b68b611646 0x17600b87e700b6) (w 0x21e411e837110f5 0x102040c0170062 0x1a3c0dc86350722 0xfc08240418272))) (q (q (w 0x1545af40d5878a 0x12402080d480ab 0x2c8c36d82130f52 0xbc4176805508a2) (w 0x17444485c9121a 0x16c1b68c1f0102 0x21e443e888302b6 0x202443f88850fce)) (q (w 0x1bc05c8003002e 0x28434240418062 0x10400c87f900ab 0x16e00180170062) (w 0x1b5c380835d0039 0x13ac27683c5000a 0x371c33d401d85ea 0x2f40818443003a)))))))) (q (q (q (q (q (w 0x17612a84850ca2 0x172c2c3801d020d 0x1fb46298a2f07e6 0x1e742c9825500ba) (w 0x2d8447c89c90e8a 0x1fe43fd80ff1646 0x16c14482f50766 0x1fdc3f787f5090a)) (q (w 0x643ee87f10fd6 0x94c00180b90082 0xe018806f002e 0x6600b836d1095) (w 0x1f1200ec1f90005 0xbf400f8783004e 0x63c42f8851107e 0x19a2020c849026e))) (q (q (w 0x7ec07f83db1392 0x1e9432582fd09da 0x9c1a08a090f06 0x5c29584230f8a) (w 0x213c42a88011092 0x58202dcb9b0062 0xc442f8203004e 0xbf4539405d8006)) (q (w 0x1f1401387830c96 0x1740e1852b00b6 0x213c424801d01b6 0xc4667804110b2) (w 0x66001801910b6 0x6600c810b0005 0xc00c810b10a5 0x1ffc52b8c928033)))) (q (q (q (w 0xc4667885d05ea 0x6400b884b10b6 0x14543148b38803b 0x256c42881c306ca) (w 0x9c3e2852b071a 0x216402e82b50f06 0x23e4374801d1ac2 0xc400884901fe)) (q (w 0x6466782f5109e 0x216c00b884b0062 0x20fc32a88b2803b 0x21cc3ff88db161a) (w 0x38b47008b7c8083 0xbd407f88f90082 0x221c2428873104e 0xc400c8017114a))) (q (q (w 0x10600e8003025a 0x143c263806102c5 0x16e32880bd0332 0x219202eca570ec1) (w 0x2c22037c0310a76 0x12744984081825a 0x5c43286e700de 0x16c42f6406f8062)) (q (w 0x7404080408173 0x24a42d840418006 0x356096807d18c2 0x2e2020c04111ad) (w 0x3fe45181b107ce 0x7402080810005 0x10670089c2803b 0x1f402d88c1071e))))) (q (q (q (q (w 0x21f44348a23124a 0x16e429812d002e 0x6c43c780850171 0x41e45e82f51136) (w 0x230414487ff1175 0x10c1c6801f1262 0x41a021c8a90fa2 0x10c14784e707e6)) (q (w 0x4b45d4840300b6 0xc429803110d2 0x22f400b887d05ea 0x732001c019003a) (w 0xfc200cc177011e 0x388c3e4401d907a 0x5c43087e7183e 0x88c6f240438062))) (q (q (w 0x16e10489c70166 0x392a059c017110d 0xd202dc05b051e 0x27d402d87970c86) (w 0x1ba44e4896d0ede 0x1be437d86fd11f2 0xbd442e88db176a 0xd64398031114a)) (q (w 0x10744598bf70fb1 0x378c4b18dfd071a 0x234c3cb86430912 0xd43ff81f11c5a) (w 0xbd401888a510e6 0x7dc0fe80030166 0x63c04e403591ae 0x784252855a80b7)))) (q (q (q (w 0xc6a04ec40300e6 0x2122083c19b0c72 0x16e01e87c500b6 0x4c42ad84a5087d) (w 0x4c60bc809d03c2 0x2c42ad8b3f0335 0x214400f885f026f 0x94c0a285010262)) (q (w 0x68401a803100b6 0xc01e87c51092 0xe340a586450f06 0xf442787e30f8a) (w 0xc400b884b1092 0x1a1401a405b8006 0x388a02dc05b0142 0x33543e2838d03be))) (q (q (w 0x212c424803d0fc6 0x349a098c031002e 0x5fc21d811517c6 0x52c32a84511016) (w 0x5c43087e70f92 0x2c4083855a82c3 0x7c44481350c9e 0x29c0b0887b171a)) (w 0x5c3e488610db6 0xa78146 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,131956429242400),(2,472924145463132199),(3,12550660142),(6,98967590600871),(8,98967590600843),(9,98967590600851),(10,33),(11,1581242),(12,986375739636064395),(13,9224358437886534852747),(14,41875550224952163303931794760125251616),(15,68725584125981),(18,9224358436237267427485),(19,10671595665),(20,100949475383917387656323089),(22,842273746303631424),(23,109412078534791),(24,207),(26,136355549495328),(27,673463562802440916150704545799),(30,15100985501),(31,13023761647441990115342),(32,453131391495031701158448332814),(33,86445059002895913271549984),(34,15237370936287136309265),(35,123709756547217),(37,1581239),(38,309519165923789312967666040849),(39,131956496031856),(40,61151262878702075951880644145275330574),(41,1022662088029581465168818470943),(42,136901681405998),(44,1121499123834839191),(45,8855274911780277960736),(46,7464550731188102309792754428551216),(49,75264487721590875659436176),(50,129205167022126),(52,14228750536),(54,11208286254),(55,4746623645332425652551275107442720),(56,827020418881294854206242807839),(57,14698512534),(58,596753294007457792766359249038),(60,842273746303803527),(61,7600707155339020124207),(63,5534437603311664840718),(64,16711606431),(65,16711737511),(67,1071953479747289134),(69,1071953479478657070),(72,1053936882281431087),(73,1071950180943773742),(74,819742553154920591),(75,136351992373294),(76,102815813951534),(77,9297875170711846223918),(78,123709756194961),(79,123709018407069),(80,12282290222),(81,15100780689),(83,6369293180718882407459116589129792),(84,66497856869814173953056908),(85,94019452526638),(87,7600770205733803311151),(88,139103322218696),(89,16644522048),(90,97318121644078),(91,1080969475564634159),(92,453131392048519603857350057998),(94,139103053766856),(95,111230362932546567191052432),(96,13577925147820029296784),(99,1117012564824776731),(100,97318256042030),(101,102815948431406),(102,123707944271896),(103,8855234387083904811055),(104,9224425995178607796271),(105,8855306442478382612527),(106,1072128616654690166270374043695),(107,76473192009122788559372335),(108,9335038892432046751883),(109,2048046),(110,519968972233288001887087616014),(112,1017927327454117935),(113,96768433135662),(115,1135043460573380701),(119,8781442906089055207470),(120,96722920654879799057440800),(122,1058448727910498350),(123,1058448728111824942),(124,19647110820264355939172366),(125,14942015839136175546378),(127,39881383643385304237785020572436398127),(128,1013397337400287278),(129,626473226929687874697927688392),(130,12987070831176561827872),(132,1328580582980009990),(133,12282224686),(135,1121528813534494767),(138,1135012671697158205),(139,9150666048727602757678),(140,10994750418568285085706),(141,6752228994339048570927),(143,1080984316354281584),(151,71333707753732331885248576),(152,68008940361860312214134816),(153,626468388938625793089275478063),(154,16980582581),(155,1139547610023526545),(156,15089589791725851959306),(157,76171514199766513588027439),(158,136904365645870),(159,75566497644411816678342703),(160,1072086299564922611997035716622),(161,100615985447050),(162,15167709230),(163,139103053611165),(167,981884782713987101),(168,6752310065730753216558),(169,1058448728715903022),(170,76473192009125537338515503),(171,16846184635),(172,75566497648920365718929455),(173,8855365002463449587776),(175,131952066846832),(177,87420973432966),(180,123709756268701),(182,8634062628076712517679),(183,8080516178031825715357),(185,17614157433571938891911315331521527814),(189,120410684883144),(192,9298167939323516395550),(194,264949393471234821048244518918),(195,12550856851),(196,911195501938072943531999461410),(197,76473782584190414391828693),(198,7464236253309738361193875993133090),(199,15772377134),(201,136903829119122),(202,23879015370789649801011222),(203,76473192153242926383783983),(205,123709286916241),(206,100955857835763100998164497),(207,8356632560472732714587165338910752),(208,1957934),(209,842273747646120104),(210,202317723639856),(211,58337607614449670245531799),(212,8276094665860160089348510792810521),(213,71333560175304735051579531),(215,124256223830062),(216,1080987069696835665),(217,1139534413333717165),(218,124258706964527),(221,102816619528342),(222,5030616993862445045968391117332506),(223,9298240006267967332398),(224,3925101312742167678799194081404364583195639833),(226,1013397337668722734),(229,32155801483842282775756505656489489113211845492768),(231,70730204160225930078437422),(232,98967590625448),(233,9224358436237267411098),(234,827035228701664509740657795086),(235,9334894775043940892811),(236,104580717454789900361154586),(237,76473192036149335736811567),(238,91280983579209279060885518),(240,123709890977992),(241,842267148361449518),(242,10589106706979375243290),(243,123709890822301),(244,71031992803183882004488238),(245,71938687037277818965770255),(246,16779141166),(247,132506251944093),(248,139103321710737),(249,9334894775043940933771),(251,16644522142),(254,16644522030),(256,116561924251783),(258,1053944571681431595),(262,5132068672287772248302136601739325),(263,13893034143),(264,3874266661626332119080),(267,8781492447333552603182),(268,8855365002462174257199),(279,1630431714076123171),(280,91819019944070),(281,94018043199622),(285,6774919089568719059797132448415758),(287,122105197422654854925770786),(288,92918531571846),(290,99515601338502),(293,2031809),(295,15101304989),(297,1917155),(299,161630893957126),(300,9298240005713647476766),(307,1013430326843285649),(312,1013431425616298014),(313,8782530966035846037480816169443342),(320,1085468126852882577),(331,1058448728984494237),(340,136905372598448),(342,7464521003396424265348751385165871),(351,747788326878469900157426458666),(380,130857051807879),(383,594281947732747471301391278111),(385,981886983817388059),(390,911158025053197449290488053794),(394,8892389092256384262289),(395,39881586417942278129982417954968698897),(398,3724613767408013140317429329878113640213905422),(411,100067639189650),(417,114859759342597481028821024),(421,14942272545964605792262),(425,86446239720617418101612558),(439,136901748514982),(442,16644497472),(443,9335178524913632362650),(444,1071980968410489001),(474,14351832620417824284678),(482,15052993577442018426905),(491,1010265462141132823407404638240),(492,1072086299564918101250582765585),(497,100616723611694),(498,4868253730072293132584077790273550),(506,179225227747334),(509,6490995052982603582574829605486622),(521,45639348037424201655902222),(525,75566645434550384353181864),(528,1855619943258259504),(530,5071144682122899533368505380626446),(531,12323141198251194712143),(532,309519165923820841466545692704),(533,623997346519066714166891987078),(538,14698143891),(544,16711606441),(552,14698340499),(558,102816619602070),(581,16712065191),(597,123708548309137),(604,12987016787981905813536),(613,37783211921949166198521888),(616,264946977058585738679398146062),(635,932345738851205255),(640,136905171419337),(641,14832787611),(648,1013410532143808657),(681,9298212975317508284491),(694,981871590654828571),(711,197919140020264),(714,16980517051),(718,139104932995297),(723,9224218816401273946282),(727,13355929156955920621615),(728,15975704609030874193934),(730,1121520013012025489),(759,102816619479187),(778,824246153520504977),(801,1117005966949605391),(821,12282224679),(822,932332544376094855),(823,9298140911124588765262),(825,8855364983772758269967),(844,76171550773456201677545533),(846,3318029),(852,3318037),(854,3318039),(855,75261793992482026695286798),(856,3318043),(857,3416349),(864,3514655),(868,3187015),(869,3186983),(870,11031603344631304355874),(871,16980492475),(875,3350823),(877,1499271),(884,3383611),(896,34155991687204313848209440),(899,711649014735487006),(901,1080944184179867760),(906,1072128616654514500039738646542),(911,15637733526),(914,2040049),(916,309519165923793816569373777949),(919,136349240868998),(924,1053922586415644778),(931,3416427),(942,3383667),(945,708163969013839053447290413078),(951,3416445),(953,932332544376094859),(959,34156139261156903793066016),(968,13577312604387119996975),(975,8855301948774091194429),(1007,23879015370781403396653070),(1023,2072811),(1025,100065357152390),(1029,864771402066083904),(1042,810742502202245148),(1054,1080984870673580113),(1059,8670811987840037240971),(1103,927840490828922958),(1139,3383583),(1145,3547457),(1148,3383599),(1150,16175161531),(1151,16711475350),(1156,3547423),(1159,11806425149669892284448),(1161,2482463),(1163,819742553490407558),(1166,11142315338119512449038),(1170,100615985512590),(1172,1080969473349263407),(1175,76473376688251951876759690),(1176,19647258443765338347929626),(1179,34154552733070276633559054),(1182,87421711687819),(1184,19647258394216945615552526),(1187,132506252337312),(1196,981884781506191435),(1204,309519165923766780675810918429),(1205,707150362641645626),(1206,3383643),(1209,3416379),(1212,1134987379708313724),(1213,8670816494189987397802),(1218,132506319249577),(1220,626472622134709627167821955244),(1222,3481903),(1225,3547439),(1229,120960977428627),(1230,9149841794328953159704),(1231,932347937941610635),(1232,9224426000128558121099),(1242,824241204979908742),(1245,111225787599529898595065903),(1248,16980492507),(1249,19647258394225192422604814),(1252,3383631),(1254,3416411),(1258,24181431293125797785845777),(1265,19647110820264355939139598),(1274,3481969),(1276,114860719424487787185266717),(1279,94905289007684416478355482),(1282,589330188904001239532652576906),(1285,75566497788544600430035082),(1287,117269494144196338226946082),(1295,19647258394225192691040270),(1305,1013416029702013078),(1323,2039913),(1324,810742502202261534),(1336,1013397337668722827),(1339,16711590067),(1340,9298023790046486437952),(1345,11806479192865420607517),(1346,1080987619922919581),(1352,32342344752912628957028366),(1376,1139513522008613021),(1382,111225344855148633803726895),(1386,1085496717980688557),(1388,2039977),(1401,123617277192009961460531234),(1410,1139540462862344379),(1412,16711606422),(1417,824246152782233734),(1420,1126002723327918234),(1421,100067639132328),(1425,16711606425),(1428,130857051480199),(1438,2039925),(1441,990912328303599755),(1448,14020088509751939129436),(1450,14631469254),(1451,16175087817),(1456,2040009),(1463,1058466873409249419),(1467,130857051955366),(1468,12282363950),(1469,1228935),(1471,9224214310052061986962),(1478,1786057),(1483,1925339),(1484,16779190507),(1485,1302663),(1487,842273196547989638),(1492,12282224775),(1493,72543851193611650849718416),(1494,9335124487215729164461),(1498,11806479192865622065184),(1504,13577312604388730609711),(1508,1657454962584191024),(1517,11806208973588706598929),(1520,102815075917971),(1522,15168299174),(1525,15772278971),(1527,123709823656093),(1541,927828394320977935),(1542,13577312602188029493265),(1544,1013412731167154326),(1546,8855274911783164182555),(1548,12322934001327489499150),(1551,7600923336362504347663),(1554,37783211921949165929889821),(1558,56826413423925238221193362),(1561,864790096045736000),(1566,130857051668551),(1571,8855419042361449373723),(1578,12322906976431257542670),(1584,824246152782291087),(1591,1080980472493310064),(1593,56826413423925238221193367),(1595,106115422920864),(1597,12282093703),(1598,76473782584190414391574709),(1609,5111761487560843624708091878440992),(1611,12765561280206010277919),(1612,86441553765684210439553055),(1626,134704805863570),(1634,1925307),(1639,1080977172481187921),(1642,927841589400035343),(1650,9298086840439994327101),(1661,309520072839559989372977274906),(1663,136351522848936),(1665,136902151053472),(1667,7600770212331275804806),(1669,124806650757288),(1676,15973703867),(1680,990912328102273181),(1681,14508844018487257410486286),(1682,6899906541816393212058),(1697,15200680128819680116784),(1698,8855364983771751915550),(1703,1139513522210095258),(1710,131405733748886),(1713,11806425149670160719904),(1722,7600900817820719300686),(1725,197919140020263),(1727,23878056036510077672480790),(1729,75259801672071071175933984),(1734,1013416029702013070),(1739,6125535305539773151177804836323362),(1755,18136064199188363872485390),(1761,130872971697813208642609166),(1773,136904835514480),(1776,10551893420373096783894),(1777,23878683284360327426474001),(1778,100615112966278),(1780,279807093454708262015361998880),(1783,34155991763780352463994912),(1789,309517351944682983435171766286),(1791,11806740428032691372064),(1794,792357796324418850233786949664),(1803,1080962878159519856),(1814,1117021362930966571),(1818,76473782561672416254763189),(1823,8855491099955487432747),(1826,7600896314764337471503),(1834,76473192157764120009621708),(1841,1135043456008986717),(1844,557105359801759038414996586510),(1848,1139540462862303419),(1853,106390084321065885076414496),(1854,116010692018355),(1862,9335133469124001595504),(1863,9298240005716868702286),(1868,98968060395688),(1874,279807093454649707523289243680),(1877,12322780866295170981919),(1878,14508844000472858901004305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2519689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe1c2d785c7025d 0xda473489ff0c52 0x29c102888306d6 0x1aec0a589730e8e) (w 0x21e460f80430f92 0xc400b88610fce 0x19e2021c0a30a9e 0xe5c32780b10312)) (q (w 0xd6c6ff8387022a 0x1d6c47380f90df2 0x1f1c13983530606 0x201443587e51c8a) (w 0xbd40988031002e 0x325c0b984fc814f 0x23404488990f9a 0x106a044c03106a6))) (q (q (w 0x107409a864f175a 0x9c400f84fd0ff6 0x18ac04487ed0f7e 0x1ba44b68367065a) (w 0x1be4116828711ce 0x169417a8d631262 0x177433c40898ada 0x4d432780b1104a)) (q (w 0x2241c3838d022a 0x17ec5cb8b8d014e 0x5c59180cd15b2 0x22609880430146) (w 0x1be4473876304b1 0x395408a8d630efe 0x11ec0cd84a50986 0x2740f0810d0ab6)))) (q (q (q (w 0xc0518031002e 0x39a2053c05b05ea 0x3914433886f0606 0x22ba07cc0310fca) (w 0xa2447387f51932 0xbd46b189310df2 0x1f3c0468e68820f 0x41c1c687bf0faa)) (q (w 0x29c03780f90ada 0x10c17a808916c2 0xd402d81310146 0xfd44ea40438006) (w 0x163c39e86c9076a 0xdc606803b0072 0x11434f87510176 0x1f9c43c87870912))) (q (q (w 0xc400b88611012 0x6744898050806f 0x9cc24487210eb6 0x21ac3f288650f0a) (w 0x302c00b8929100a 0x1ffc21540398062 0x2dba01dc6550bf6 0x18c2b04051849e)) (q (w 0x1144028803a80c7 0xc7201dc0030db6 0xc46058b5507e6 0x1e4c02288a080a3) (w 0x14448e803b0fea 0x108447388f91392 0x8841278a85107a 0x302c01b803900c6))))) (q (q (q (q (w 0x2c8c06680431252 0x4c401a8031002e 0x216a01bc00300b6 0xe601a803700aa) (w 0x30543cf810d1b6d 0xc00b80a3013a 0xc433987f710e2 0xe401b8b971c7e)) (q (w 0x1b8c360819c8077 0x1e5438a82bf0e42 0x7842ad847b0076 0x5c5cb8e3f16c2) (w 0x1fdc4518003006a 0xc401b80390ce6 0x27e409b88d88077 0x27344b980a30fae))) (q (q (w 0x21c464c86bb0ede 0xc401c88a3171a 0xdc01a87f71162 0x832021c03b0006) (w 0x236463784570c9e 0x3c45da8a85013e 0x2e34021892907ca 0x39a447388d10df2)) (q (w 0xec4588c471932 0x228c3fb80390ce6 0x5c01b888510e2 0x7201bc0030062) (w 0x14040bb81e1038a 0x1944129810b1006 0xc400b818f086a 0xd406d81a11736)))) (q (q (q (w 0x212200ec0370006 0x60c04d87c5029e 0x28c0f8812d024a 0x30201cc101038a) (w 0xbf45ed86fd13ea 0x212c42487830f8a 0x7fc0858031002e 0xc400e803900c6)) (q (w 0x760018035006e 0x82425581e10ab9 0x27d405f81d48073 0x1be437e88f91392) (w 0x1f14244808517b6 0x212c424884f0f06 0x20401dc031002e 0xe4494806303fe))) (q (q (w 0xc01a8031002e 0x324a01cc01d006e 0x4b42c6884b05ea 0x15842da847b0c96) (w 0xdc00b820903e2 0x10e00e8003006a 0x3c079807b1249 0xec09684e31756)) (q (w 0x10c494806303fe 0x5c5cd801d0072 0xdc00180350062 0xc0278510803b) (w 0xd601b801d10b6 0xdc00e810b10b5 0x2e5c3cf83168073 0x5c442800302d2)))))) (q (q (q (q (q (w 0x1e5401b80311146 0xe601c801d006a 0xc45d5812d09c5 0x216c02780350072) (w 0x540018037003a 0x185449e8de48007 0xd63928002803b 0x7da01bc1050351)) (q (w 0x645894039806a 0x21745d4812d086a 0x19ac4e140198072 0x1e5c321838f05e6) (w 0x2cc018887311b6 0x217400185f51382 0x660fe80190072 0x147446d87ff0379))) (q (q (w 0x31c3ec801f071a 0xc445288731166 0x7400c81fd0166 0x22fc01c885d1752) (w 0xbcc24380b8803b 0xfcc05c403b810a 0x4b4179848709ce 0x2cc45287970c86)) (q (w 0xe442e81fd0062 0x158200ec8bf003a 0x7401c8209095e 0x7bc00140438006) (w 0x236a001c01d0072 0x378c00f8e2d0ffe 0x1e5c00187d9071a 0x21cc44388a51166)))) (q (q (q (w 0x10c018801703fa 0xe01a80150032 0xccc001401786c2 0x761cf80028033) (w 0xa00fc3a90005 0x195c0014035874e 0x10e03280028073 0xa028c17d0005)) (q (w 0x5ac001405582ea 0x18e1bd800280b7 0xa032c1710005 0xdfc001406f82ce) (w 0x2161c180028103 0xa044c3810005 0xebc001409b8ca6 0x29e1c28002813b))) (q (q (w 0x572059c37d0005 0x196400140b9802e 0x2fe1b980028177 0xa060c0cb0005) (w 0xe9400140998132 0x32e1d08002818f 0xa066c3350005 0xeb400140f1852a)) (q (w 0x4061d5800281f3 0xa083c01712d5 0x2e7c00140d181a2 0x4565f580028217) (w 0xa097cb050005 0x31cc00140d781ae 0x4de61680028263 0xa07ac0f50005))))) (q (q (q (q (w 0x68c001414b97c2 0x5766928002829f 0xa0b0c9890005 0x353c00141658376) (w 0x5a610b800282cf 0xa0b5c3150005 0x3314001417191fa 0x5d60c3800282e7)) (q (w 0xa0bbc1d70005 0x2d0c00141338266 0x5f66ba800282f3 0xa09fc13f0005) (w 0x1654001417f9a42 0x61e2f780028307 0xa0c4c5a70005 0x3464001415382a6))) (q (q (w 0x5be0b78002831f 0xa03cc0790005 0x7cc001415582aa 0x66e73880028333) (w 0xa0acc1590005 0x5b400140f781ee 0x676423800282db 0xa0d1c99b0005)) (q (w 0x16400141a986de 0x6ae0d5800280b3 0xa0ddcb7f0005 0x2b5400141bd9582) (w 0x71622e80028387 0xa0cbc1970005 0x25ec00141b38366 0x6fe0df800283af)))) (q (q (q (w 0xa0efc6cf0005 0x31dc001402d805a 0x7ce58c800283df 0xa04bc0970005) (w 0x78c00141db83b6 0x69e0d3800283c7 0xa00bc0170231 0x267c0014007800e)) (q (w 0x7d660880028233 0xa0abc1570005 0x7a400141f7852e 0x7e6746800283d3) (w 0x912001c0d90005 0x282a06cc05b00de 0x2ec02181e3098e 0x7f6065813683f7))) (q (q (w 0xff45f280ab039d 0x341c07b40ab8086 0x13a205ac0e3016a 0x2de2071c0eb01e6) (w 0x3ae0d0811706f2 0x3ac129809701e9 0x542075c85d0142 0x2641298985029e)) (q (w 0x3ac05080430182 0x25c1f140eb90ba 0x2aa04bc85d01d6 0x94c0d086810176) (w 0x23fc04b40ab8086 0x1a0405d8b5481d7 0x4f40e8863d0342 0x25c060804304a6))))))) (q (q (q (q (q (q (w 0x3ac072834f0106 0x68434080bf0032 0x304129813d03a2 0x213a041c043012e) (w 0x216442f88530852 0x1dc054851510b6 0x74400c81670146 0x25c0218253027a)) (q (w 0x37ec42740778182 0x216442f88510f8a 0x214a054c0430fc6 0x131442d884f01ba) (w 0x28c03b80690fc6 0xfcc03e80ad0152 0x2ddc2c5808b0b1a 0x2fc05580830b0a))) (q (q (w 0x2640d086810176 0x7440f1801902ce 0x25c0218253027a 0x146c6f740778182) (w 0x217c428884f10a6 0xc9a041c2e910b6 0x22e05181e717de 0x534054c61d19f5)) (q (w 0x1f1442787290a42 0x2ae42c885f10a2 0x20c027808b0fc6 0x2ddc2c6803103f6) (w 0x59c03b80c90b0a 0x2640d081e30032 0x10c129813d03a2 0x36a00cc0c1012e)))) (q (q (q (w 0x94c0a240778136 0x5400c40438086 0x18c06d40198086 0x39f427140198032) (w 0x6ec05380ed0087 0x18e00c80bb03e6 0x7dc0dd81e91d31 0x2c6a041c03902a6)) (q (w 0x10a045c1370202 0x4c08080b30262 0x20c12981af0116 0x7b2009c0310032) (w 0x1f40b440438072 0x1f1442782ff1bf6 0x2c6c42c885f10a2 0x94c0d780838fc6))) (q (q (w 0x1dc0d080130086 0x4e01880630032 0x25c01a8a770165 0x216a01ac0190026) (w 0xe401a87e30156 0x18c018801303e6 0x36a009c01900ee 0x15fc07140358176)) (q (w 0x342c15e808701de 0x6840df81d7016a 0x64009803100ee 0x108c61e87de8087) (w 0x8c4383873903d6 0x1bc02d810702fa 0x6bc04181490342 0x1dc0d0804304a6))))) (q (q (q (q (w 0x6400980350062 0x148405487288087 0x217c42887c5109e 0x5cc3f1885b10b2) (w 0xc401a804301b2 0x4e03b80130292 0x2ca40ab81ed04a5 0xd60d0806d0126)) (q (w 0x6401a80150025 0x6a2009c0970e4a 0x1c04b80130142 0xaac3668016800f) (w 0x76c1a48e348027 0x143a00bc24d0136 0x741e740198176 0x1c44ac8eaa803b))) (q (q (w 0xd600384e707e6 0x1c129810f10b9 0x200c0bc81028087 0x3cc281814903b2) (w 0x2dec2718035097a 0x2d8442788590136 0x19e201ac72d0e42 0xc3442985c70162)) (q (w 0xa141c3833f033e 0x348c4f1894111ce 0x1d6c01a810d0372 0x200404d82f504e6) (w 0x21740038b6110aa 0xd642c885b109e 0x51c42884d10f89 0x4bc03485150a6a)))) (q (q (q (w 0x62407882bb125e 0x31c00b8ad91636 0x2d8401a884b03be 0x26c003884f10ba) (w 0x1f8c021803110b2 0x5c0188cd4802f 0x27240ea4017800e 0x1c0437c858d11f2)) (q (w 0xc3201ac2f5121e 0x1ffc00b40138026 0x10e0c282d2802f 0x107428a817f0f89) (w 0x1c8460c84b90a4e 0x37c084405b8e76 0x155c28a817880c7 0x2dec039803f1006))) (q (q (w 0x24246f0810d098e 0x213c667842500b6 0x16e05d885b000e 0x1b617a839b0efd) (w 0x1e0c17b80451a85 0x11ec036884b008e 0x21745b081e10ab6 0x16c429803d0f8a)) (q (w 0x216c2e48007109e 0xfc73d404790b2 0x1f1401e8853199e 0x216c02388511bf6) (w 0x5cc42c884f10be 0x11c09d885c808f 0x1c66a817304a6 0x5e01880170fc6)))))) (q (q (q (q (q (w 0xe541cc826b0025 0x25046bf8d2313c6 0x23417a82730eb6 0x95460581dc8027) (w 0x12c00381a90146 0x16e36d880a808f 0x315443d81970006 0x1be02588830e42)) (q (w 0x5240aa817700b5 0x12c0378909036e 0x16c220888680b7 0x21e460f887d02b6) (w 0x122c0d4405b8096 0x8042f3819a80df 0x32d4269867680e3 0xfcc04d84e116aa))) (q (q (w 0x1be03781de80ef 0x49c0688d5d030d 0x1be03780168107 0x172c13a840d0421) (w 0x155c3c8860f099a 0x1cec3ad80350ab2 0x232445f8141090a 0x229417a808d11a6)) (q (w 0x5c02d806f006b 0x47a02dc173000e 0xc0c580bd00e2 0x26c0fc8c7d1c2e) (w 0x1c8403b823a80df 0xaec04240719146 0x6dc0a381490336 0x1c454889090fae)))) (q (q (q (w 0x20c5b0806f1162 0x31f470b88d11146 0x77c220809b03f2 0x19cc0b98017000e) (w 0x235c02d88bd000e 0x19c405405b80b6 0x21ec0d1817f02de 0x12e473d851514f2)) (q (w 0x21f40ad86db007e 0xfe046804b1112 0x23424286af0351 0x63449b406f85ea) (w 0x6a2038c2f51386 0x5043ad807104aa 0x206445b88bb1182 0x110401f82f500de))) (q (q (w 0x1d6c02e403f811a 0x17602582191136 0x5bc3378b3d16a1 0x365c3a982830ede) (w 0xe546728399031a 0x23cc4c98dff121e 0x204444e844100ba 0x12c10c8879114e)) (q (w 0xfc450889b000e 0x16c0b98007002e 0x12c01a8886807f 0x5cc0038017007e) (w 0x6e40868b08806b 0x22141e386f911ce 0x4843dc403f8096 0xf5c1e2805d9612))))) (q (q (q (q (w 0x1be45e8105118a 0x1cec0378af3007d 0xbbc46c8823118a 0xfe003804b110a) (w 0xa0c000825705a5 0x1de278816f0172 0x22c411d80230695 0x1b2c39889c900ee)) (q (w 0x8fc507806f0d62 0x6dc1ca8af301be 0x2a0c1e38e050372 0xfc47989931212) (w 0x23644518823118a 0x22141778441117a 0x1c7a011c0070096 0x6e201fc64b0242))) (q (q (w 0x8fc39d890901f6 0xfc3dc835b0382 0x5d4132870b0092 0xbac17780230352) (w 0x228c41188c5000e 0x22f4025888511b2 0x2bcc1ae805c8047 0x14c37c83c90796)) (q (w 0x8c0a0873b00de 0x228c41188c5000e 0x235c025888511b2 0x5c02d80350ce6) (w 0xd62011c173000e 0x3417a808d0826 0xe1c00f8c33113e 0x26c0d9814f02b2)))) (q (q (q (w 0x99c4d0400d8096 0x5b40f0880b0ab6 0x1f246fd887b0176 0x220c003808d0146) (w 0x1d442448044806b 0x1b6c01a82ad0f0e 0x1104006888916c2 0x8c0258883000e)) (q (w 0x5ea01ac01702e6 0x2ec0f089a102f2 0x53404f87da807f 0x22d42338e6908f6) (w 0x504390803f0aa6 0x23446688d512f2 0x11ec4dd4045800e 0x78401f855b0e72))) (q (q (w 0x64c2714053800e 0x1ce40248013021a 0x12652b8bc08027 0x1d6c02980130b92) (w 0xbd4022808d0282 0x8bc40a4013800e 0x1b6c02280530026 0x6943a58b6102ea)) (q (w 0xbd40468dc30eb6 0x2bcc3304013800e 0x9b400287430c66 0x2f04241847f1af6) (w 0x162e489bb00e2 0x110400680130069 0x1c00b81730046 0x1e2c0518ce48027)))))))) (q (q (q (q (q (q (q (w 0x1d6c47983d91bfe 0x204443c8e8f0092 0x11040068013113a 0x8c0b980070096) (w 0x5c1ba8013802e 0x95c03181b6806b 0x1be4145802111ce 0xf2450f89c31282)) (q (w 0x9241348161070e 0x234c04681b3001a 0x236a006c2f5104e 0x209c464800d000a) (w 0x370c3ad877511a6 0xd445282f5011a 0x8c0b98007002e 0x31f470b40058026))) (q (q (w 0x3604d81b303f2 0x1c5441e872118a9 0x37ec3eb80a3049e 0x1b6c385803f1162) (w 0x110400688d916c2 0x13c45180070096 0x1433988d711a2 0x5cc00380170046)) (q (w 0x66c07c8a58800b 0x2b3428a85c7026a 0x1f9c39d875b0972 0x164274400d8096) (w 0x191c0018081196a 0x15ec2c0823101e2 0x31f40d48a5904ca 0x344798dff070e)))) (q (q (q (w 0x1c04d81df0106 0x11043fb804b0fce 0xa0c6cb4003802e 0x23cc4c9816f121e) (w 0x6041ca83990f7e 0x37a4752806d0eb6 0xc3fd85c91376 0x1fbc6a287f90882)) (q (w 0x1fd43f587f10fba 0x12c3f382f502e6 0x1c00287f7002e 0x3600f8c7c8007) (w 0x4e04d81b314b2 0x23cc4c9804707f5 0x1fec2e480490eb6 0x5cc3fa84410026))) (q (q (w 0x143fb804b0fce 0x1fe40018017000e 0x163928003800a 0xf1a009c061015d) (w 0xbac17781c115e6 0x7e37c8731006e 0x4e412b828b05a5 0x10a010c1110dae)) (q (w 0xbbc50786cb04ae 0xd6c1ca83c68047 0xdc39d88f30046 0x37c08882ef0042) (w 0x7c47381b71bc2 0x8600f88f9011a 0x1f641a1899d1505 0x33fc0b580239cc6))))) (q (q (q (q (w 0x1eec1408121038a 0xbcc177801f0f2e 0x209c025888705d6 0x1dbc0c188db1192) (w 0x7e47386f90d76 0xcfc1cc826b0395 0xf2c1e482d1006b 0x263437c8731003e)) (q (w 0x12c44386bf11ce 0x60c46d88c9104e 0xd5c2bf81c2803f 0x378408684e702ca) (w 0x22fc003808d003e 0x22cc05d81d2803f 0xfcc0ca841d0846 0x267454187d909ce))) (q (q (w 0x2340dc88e70df2 0x1d40098018806f 0x33fc28a8e6301ce 0x22fc01b833b0686) (w 0x1be435d876f11b6 0x1c04681b911ce 0x1444da40138f76 0x5240f288b302da)) (q (w 0x1e5c3dd81210026 0xbac17982ef0042 0x2324413804b110e 0x234c0c188db117e) (w 0x94c17c8b57130a 0x1400185f5003e 0x1c04681b9002e 0x250401a89e28027)))) (q (q (q (w 0x239c39880131afe 0x221c003808d0372 0x22fc46488270096 0xc0c1800511b6) (w 0x149c05c4013802e 0x3f40c840358a36 0x1ac37d86330d66 0x110c34c8a83184a)) (q (w 0x2ec039816f0172 0x1fa01bc14909e2 0x742021c08d0846 0xdc39781c501e2) (w 0xd402188b302da 0x1ab435881130002 0x8fc4ce869d0d52 0xbac086825305f2))) (q (q (w 0x236c01082ef05e6 0x1c46988c9104e 0x19c397400181be 0x39c0d1801902de) (w 0x6645f85151cc6 0xb4c31785ab1d55 0x139c12a84bd07e6 0x27243ae835709c6)) (q (w 0x1dd43b6833d1326 0xe5400c86630996 0x2340a480010c6a 0x234c46d88bf000e) (w 0x6086825305f2 0x1cc397801b0045 0x1dbc37c80bb02da 0x79435d88e71166)))))) (q (q (q (q (q (w 0xbbc0108001036e 0x209c003808d05d6 0x234c46d88bf1192 0x6086825305f2) (w 0xe6c50f85a90cc9 0x107405d81d30fb2 0xfcc0218eab1166 0x1c8446d801909ce)) (q (w 0x660468dc30eea 0x1440db81e51165 0x5d439780190292 0xbe4009810d0002) (w 0x94c469898516ae 0x221c45f88db003e 0x60c2fa80050096 0x1c04680170006))) (q (q (w 0x5c00283748003 0x43412a8eac8027 0x3aac1f984e70b16 0x1e5c1ec82f30e42) (w 0x108c6fd87d90146 0x232446d88d31166 0x63c1298013104e 0x1c046800102e2)) (q (w 0xc0c185f5000a 0x1fe2000c005114a 0x540188001000a 0xe11981ba8003) (w 0x214417a851d1b05 0x213c429884b0f8a 0x1a2002c85b000e 0x62c05e813302f2)))) (q (q (q (w 0x1404d800702da 0x35a002c17316c2 0x14004800b066e 0x26c0b9800d000e) (w 0x4e5cd810a800b 0x6b4081845f0cf1 0x2740a3833701d2 0x2d840098005037a)) (q (w 0x26c0008173001a 0x6640418142800b 0x5cc34080050882 0x1604d8001000e) (w 0x216c42c852712d1 0x214c42587c510be 0x4003802702e6 0x9340484017800a))) (q (q (w 0x6609f81bb066e 0x1ec00181250399 0x40ce8039000e 0x1ec48b81cc8037) (w 0x214200fc001000e 0x21645b0804d004a 0x214c42f885b0f06 0x7340e4811d0452)) (q (w 0x24a40dd806700be 0x1344284021801e 0x217c42d878310b2 0x7c01080bb10a6) (w 0x1c49480050002 0x45cd8173002e 0x57a002c0010026 0x4b42d880d505ea))))) (q (q (q (q (w 0x2f2407f401780fa 0x139c08083f30356 0x2c8c114815d0022 0x2dc49481b10eb6) (w 0x23c02f8057002e 0x2494016811b1626 0xd52010c441025a 0x2ea401080cd0246)) (q (w 0x860028001000e 0x19409680791369 0x14010802380aa 0x11e2002c0310002) (w 0xe405d867f140a 0x1dcc0ba8b128043 0x1600a8004804b 0x14443402790ba))) (q (q (w 0x22fc2428426806b 0x249400b88a50e42 0x140008007025a 0x1446b8027006a) (w 0xd60138001041e 0x15403280790e5d 0x140008035004e 0x9e0878006800b)) (q (w 0x40b1819d04a6 0x3141544035800a 0x52c0e6807b0186 0x1c01a800f024a) (w 0xa01ac0050002 0xe0008039033a 0x1201ac03510b9 0x139a01bc0391732)))) (q (q (q (w 0xd4017c12b005e 0x31ec0e640358002 0x1c9400240398252 0x229401d87968087) (w 0x139c63083f3117e 0x10c0ba802d025a 0xd40008007124a 0xd600080350072)) (q (w 0x94c01a80e1000d 0xcc0104039806e 0x2c052866d0032 0x1c01b80390012) (w 0x2004c0350002 0x40128009025a 0x2427b80350012 0x2172004c001006a))) (q (q (w 0x94c002800b804e 0x8c0044005806e 0x52a002c0050002 0xc000801b040e) (w 0x742001c0050096 0x2656c80cf003a 0x12c10380950391 0x2607880088037)) (q (w 0x7bc0d380cb0021 0x9340fe4021838e 0x7400840258096 0x2b640048025019e) (w 0x12c00d801f10ba 0x2c0028001000e 0x1400182530096 0x17c68180208007))))))) (q (q (q (q (w 0x81c03d40098392 0x3c092814b039a 0x1400080070006 0x2e01780008007) (w 0x12c08540038006 0xe0008003000a 0xe0018b9b0001 0x94c0da4011822a)) (q (w 0x1402580070022 0x1ec0e640038006 0x4604d8376800b 0x213c3c183871bc5) (w 0x3419b80891096 0x26c0dd8283000e 0xc00081f10b3a 0xfa006c17310ba))) (q (q (w 0x1c05d801916c2 0x14844b440198006 0x214442c885f1bb6 0x64325884b0f8a) (w 0x21740068173000e 0x12006c003007a 0x3c0a581250412 0xc000800d000b)) (q (w 0xa4459400d800e 0x1e5c45288d711a6 0x60c22080170e42 0x318401681990022) (w 0x1409689b500c2 0x15e40c7400f924a 0x139c392864b1756 0x2494630812d09c6)))) (q (q (q (w 0xbcc1cd80408023 0x443cb88db0fb2 0x7d403e8c61001e 0x4b4492802d000a) (w 0x40018173001a 0x160058031000e 0xac0258a71122d 0xc0008a331b1a)) (q (w 0x1ec004824a8017 0x3634519802b0416 0x251c12080d28013 0x1c09280090232) (w 0x28cc6c6802b0416 0xe00580030002 0xe00180150009 0xa002c0010026))) (w 0x280010046 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h108 h111 h115 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2519689 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3983 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,Z808,(R u115 (R u107 Z1792 107) 115),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z308,Z4072,Z308,Z308⟩,(R Z1021 u92 92),Z2016,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z489,Z1211,Z2308,Z3619⟩,⟨Z666,(R Z1496 u95 95),(R u115 Z2639 115),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z824,Z1855,(R u59 (R u57 Z2916 57) 59)⟩,⟨⟨Z342,Z4109,Z342,Z342⟩,Z1071,Z2047,Z3395⟩,⟨(R u107 Z548 107),Z1231,Z2339,Z3688⟩,⟨Z715,Z1528,Z2693,Z3921⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R u82 Z901 82),(R Z1903 u97 97),(R Z3015 u121 121)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R u82 Z1115 82),(R u57 Z2083 57),Z3465⟩,⟨(R (R Z614 u92 92) u108 108),(R u18 Z1302 18),Z2370,Z3799⟩,⟨Z755,Z1551,Z2750,Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4050,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u115 Z961 115),Z1955,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z424 1),Z1178,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3540⟩,⟨Z646,Z1447,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3841⟩,⟨Z786,(R u34 Z1715 34),Z2793,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z317,Z4078,Z317,Z317⟩,Z1038,Z2021,Z3321⟩,⟨(R Z509 u66 66),Z1215,(R Z2323 u111 111),Z3635⟩,⟨Z680,Z1501,(R (R u115 Z2645 115) u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,Z829,Z1874,(R u59 (R u57 Z2927 57) 59)⟩,⟨⟨Z346,Z4124,Z346,Z346⟩,(R u18 Z1081 18),Z2054,Z3418⟩,⟨Z555,Z1235,Z2356,Z3738⟩,⟨Z720,Z1533,Z2710,Z3925⟩⟩,⟨⟨⟨Z194,(R Z4034 u27 27),Z194,Z194⟩,(R u82 Z907 82),(R u34 Z1922 34),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨Z395,(R Z4149 u60 60),Z395,Z395⟩,Z1126,(R (R Z2115 u97 97) u121 121),Z3491⟩,⟨Z618,(R u82 Z1323 82),Z2376,Z3806⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2755,Z3946⟩⟩,⟨⟨⟨Z244,Z4056,Z244,Z244⟩,Z970,(R (R Z1983 u47 47) u55 55),Z3212⟩,⟨(R u65 Z440 65),Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3589⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z790,(R u98 Z1736 98),Z2800,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,(R u98 Z1828 98),Z2897⟩,⟨⟨Z329,Z4093,Z329,Z329⟩,Z1051,Z2039,Z3331⟩,⟨Z517,Z1222,Z2327,Z3644⟩,⟨Z697,Z1507,(R u115 Z2678 115),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),Z1886,Z2965⟩,⟨⟨Z350,Z4129,Z350,Z350⟩,(R u18 Z1089 18),Z2058,Z3447⟩,⟨Z559,Z1264,Z2361,Z3758⟩,⟨Z735,Z1538,(R (R Z2724 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4040 u27 27),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z914 82),(R u98 Z1937 98),(R u127 Z3153 127)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3498⟩,⟨Z630,Z1381,Z2446,Z3826⟩,⟨Z778,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2776,Z3952⟩⟩,⟨⟨⟨Z282,Z4061,Z282,Z282⟩,(R u18 Z983 18),(R Z2005 u111 111),Z3222⟩,⟨(R u65 Z449 65),Z1189,Z2276,Z3596⟩,⟨Z656,Z1480,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2805,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,Z820,(R u98 Z1841 98),(R Z2909 u128 128)⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,Z1063,Z2043,Z3341⟩,⟨Z543,Z1226,Z2331,Z3680⟩,⟨Z703,Z1515,(R u115 Z2682 115),Z3917⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,(R u18 Z886 18),Z1894,Z3003⟩,⟨⟨Z377,Z4134,Z377,Z377⟩,(R u82 Z1107 82),Z2062,Z3460⟩,⟨Z585,(R Z1286 u121 121),Z2365,Z3763⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,Z2744,Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4045 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,Z948,(R u98 Z1944 98),(R u127 Z3166 127)⟩,⟨⟨Z405,Z4164,Z405,Z405⟩,Z1161,(R u98 Z2160 98),Z3517⟩,⟨Z634,(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),Z2783,(R Z3959 u60 60)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4067,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1000 82),(R Z2010 u111 111),(R Z3227 u128 128)⟩,⟨Z459,Z1197,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z660,Z1492,(R u115 Z2626 115),Z3895⟩,⟨Z804,(R u115 (R u107 Z1780 107) 115),(R u127 Z2841 127),(R Z3979 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3984 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z809,Z1799,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z309,Z4074,Z309,Z309⟩,Z1023,Z2017,Z3317⟩,⟨Z491,Z1212,Z2309,Z3620⟩,⟨Z669,(R Z1497 u95 95),(R (R u115 Z2641 115) u123 123),(R Z3901 u27 27)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,Z825,Z1866,(R u57 Z2921 57)⟩,⟨⟨Z343,Z4110,Z343,Z343⟩,Z1072,Z2051,Z3397⟩,⟨Z550,Z1232,Z2341,Z3726⟩,⟨Z716,Z1529,Z2699,Z3922⟩⟩,⟨⟨⟨Z187,Z4030,Z187,Z187⟩,(R u82 Z902 82),Z1905,(R Z3016 u121 121)⟩,⟨⟨Z387,Z4144,Z387,Z387⟩,(R u82 Z1119 82),(R u107 Z2091 107),Z3467⟩,⟨(R (R Z615 u92 92) u108 108),(R u18 Z1303 18),Z2371,Z3800⟩,⟨Z761,Z1552,Z2751,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4051,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u115 Z962 115),Z1958,(R (R Z3200 u61 61) u64 64)⟩,⟨Z429,(R Z1179 u95 95),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3542⟩,⟨Z647,Z1464,(R (R Z2487 u108 108) u128 128),Z3845⟩,⟨Z787,(R u34 Z1716 34),Z2794,(R Z3964 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z318,Z4079,Z318,Z318⟩,Z1039,Z2025,Z3325⟩,⟨(R Z510 u66 66),Z1216,(R Z2324 u111 111),Z3639⟩,⟨Z691,Z1502,(R (R u115 Z2646 115) u123 123),Z3906⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),Z1875,(R u59 (R u57 Z2928 57) 59)⟩,⟨⟨Z347,Z4125,Z347,Z347⟩,(R u18 Z1083 18),Z2055,Z3424⟩,⟨(R u107 Z556 107),(R u57 Z1242 57),Z2357,Z3739⟩,⟨Z721,Z1534,Z2719,Z3926⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4035 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z909 82),(R u34 Z1924 34),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨⟨Z398,(R Z4150 u60 60),Z398,Z398⟩,Z1129,Z2117,Z3493⟩,⟨Z621,(R u82 Z1331 82),Z2377,Z3809⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2756,Z3947⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4057,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z972 18),(R (R Z1984 u47 47) u55 55),Z3213⟩,⟨(R u65 Z443 65),Z1184,Z2236,Z3591⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z791,(R u98 Z1737 98),Z2801,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,(R u98 Z1829 98),Z2904⟩,⟨⟨Z330,Z4095,Z330,Z330⟩,Z1052,Z2040,Z3335⟩,⟨(R (R Z536 u27 27) u43 43),Z1223,(R Z2328 u111 111),Z3651⟩,⟨Z700,Z1510,(R u115 Z2679 115),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),Z1887,(R u57 Z2971 57)⟩,⟨⟨Z351,(R Z4131 u60 60),Z351,Z351⟩,(R u18 Z1094 18),Z2059,Z3452⟩,⟨Z565,Z1267,Z2362,Z3759⟩,⟨(R Z746 u47 47),Z1539,(R (R Z2726 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4041 u27 27),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),(R u127 Z3154 127)⟩,⟨⟨Z402,(R Z4160 u60 60),Z402,Z402⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3500⟩,⟨Z631,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3827⟩,⟨Z779,(R (R Z1656 u95 95) u128 128),Z2778,Z3954⟩⟩,⟨⟨⟨Z283,(R Z4063 u60 60),Z283,Z283⟩,(R u18 Z984 18),(R Z2006 u111 111),(R Z3224 u128 128)⟩,⟨(R u65 Z450 65),Z1190,Z2285,Z3602⟩,⟨Z657,Z1482,(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨Z795,Z1746,(R u127 Z2834 127),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4000,(R u1 Z99 1),(R u1 Z99 1)⟩,Z821,(R Z1850 u108 108),(R Z2910 u128 128)⟩,⟨⟨Z335,Z4105,Z335,Z335⟩,Z1064,Z2044,Z3375⟩,⟨Z544,Z1227,Z2332,Z3682⟩,⟨Z704,Z1516,(R u115 Z2683 115),Z3918⟩⟩,⟨⟨⟨Z159,Z4025,Z159,Z159⟩,(R u18 Z887 18),Z1898,Z3004⟩,⟨⟨Z378,Z4136,Z378,Z378⟩,(R u82 Z1109 82),Z2063,Z3462⟩,⟨Z593,Z1288,Z2367,Z3764⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,Z2747,(R Z3938 u60 60)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4046 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u115 Z950 115),(R u98 Z1948 98),(R Z3175 u121 121)⟩,⟨⟨Z406,(R Z4167 u60 60),Z406,Z406⟩,Z1167,(R u98 Z2161 98),Z3521⟩,⟨Z639,Z1406,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3832⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),Z2787,Z3960⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4069,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1008 82),Z2011,Z3228⟩,⟨Z462,Z1200,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z663,Z1493,(R u115 Z2627 115),Z3896⟩,⟨Z805,(R u107 Z1781 107),(R u127 (R u115 Z2843 115) 127),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3985,(R u1 Z11 1),(R u1 Z11 1)⟩,Z810,(R u34 Z1801 34),(R u127 Z2852 127)⟩,⟨⟨Z310,Z4075,Z310,Z310⟩,Z1027,Z2019,Z3318⟩,⟨Z497,Z1213,Z2311,Z3632⟩,⟨Z671,(R Z1499 u95 95),(R (R u115 Z2642 115) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,Z826,Z1867,(R u57 Z2922 57)⟩,⟨⟨Z344,(R Z4112 u60 60),Z344,Z344⟩,Z1074,Z2052,Z3399⟩,⟨(R u107 Z551 107),Z1233,Z2343,Z3733⟩,⟨Z718,Z1530,Z2700,(R Z3923 u27 27)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4032 u60 60),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z903 82),(R u34 Z1910 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z388,Z4145,Z388,Z388⟩,(R u82 Z1120 82),(R u107 Z2094 107),Z3488⟩,⟨(R (R Z616 u92 92) u108 108),(R u82 Z1319 82),Z2374,Z3801⟩,⟨(R Z772 u111 111),Z1606,Z2752,(R Z3944 u27 27)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4053,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u115 Z963 115),(R (R Z1979 u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z434 65),(R Z1180 u95 95),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3543⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3854⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2795,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3989,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u34 Z1813 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z320,Z4083,Z320,Z320⟩,Z1044,Z2028,Z3327⟩,⟨Z512,Z1217,(R Z2325 u111 111),Z3641⟩,⟨Z694,Z1503,Z2647,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),Z1880,(R u57 Z2932 57)⟩,⟨⟨Z348,Z4126,Z348,Z348⟩,(R u18 Z1087 18),Z2056,Z3428⟩,⟨(R u107 Z557 107),(R u57 Z1254 57),Z2358,Z3741⟩,⟨Z722,Z1535,(R (R Z2721 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4036 u27 27),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z910 82),(R u98 Z1932 98),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨⟨Z399,Z4151,Z399,Z399⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3495⟩,⟨Z622,(R u82 Z1332 82),Z2380,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1653 u92 92) u95 95),Z2757,Z3949⟩⟩,⟨⟨⟨Z275,Z4058,Z275,Z275⟩,(R u18 Z974 18),Z1990,Z3220⟩,⟨(R u65 Z446 65),Z1186,Z2241,Z3594⟩,⟨Z653,Z1478,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z792,(R u98 Z1739 98),Z2802,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,(R u98 Z1837 98),(R Z2906 u128 128)⟩,⟨⟨Z331,(R Z4099 u60 60),Z331,Z331⟩,Z1057,Z2041,Z3337⟩,⟨Z539,Z1224,Z2329,Z3661⟩,⟨Z701,Z1513,(R u115 Z2680 115),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),Z1892,(R u57 Z2972 57)⟩,⟨⟨Z352,Z4132,Z352,Z352⟩,(R u18 Z1095 18),Z2060,Z3456⟩,⟨Z574,Z1273,Z2363,Z3761⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,Z2733,Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4042 u27 27),(R u1 Z212 1),(R u1 Z212 1)⟩,Z917,(R u98 Z1942 98),(R u127 Z3164 127)⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,Z1156,(R u98 Z2151 98),Z3505⟩,⟨Z632,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z780,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2779,Z3956⟩⟩,⟨⟨⟨Z287,Z4064,Z287,Z287⟩,(R u18 Z985 18),(R Z2008 u111 111),(R Z3225 u128 128)⟩,⟨(R u65 Z452 65),Z1191,Z2294,Z3604⟩,⟨Z658,Z1490,(R u115 Z2623 115),Z3879⟩,⟨Z796,(R (R Z1770 u43 43) u51 51),(R u127 (R u115 Z2837 115) 127),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,Z822,Z1852,(R u59 (R u57 Z2914 57) 59)⟩,⟨⟨Z340,Z4106,Z340,Z340⟩,Z1065,Z2045,Z3378⟩,⟨(R u107 Z545 107),Z1228,Z2333,Z3684⟩,⟨Z713,Z1525,Z2690,Z3919⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,(R u18 Z890 18),(R Z1900 u97 97),Z3007⟩,⟨⟨Z383,Z4137,Z383,Z383⟩,(R u82 Z1113 82),Z2064,Z3463⟩,⟨(R Z612 u92 92),(R u18 Z1290 18),Z2368,Z3793⟩,⟨Z751,Z1546,Z2748,Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4048 u27 27) u60 60),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u115 Z952 115),(R u98 Z1949 98),Z3177⟩,⟨(R u1 Z408 1),Z1171,(R u98 Z2163 98),Z3536⟩,⟨Z643,Z1411,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3833⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2788,Z3961⟩⟩,⟨⟨⟨Z300,Z4070,Z300,Z300⟩,(R u82 Z1009 82),Z2013,(R Z3229 u128 128)⟩,⟨(R Z483 u2 2),Z1202,(R (R Z2302 u47 47) u61 61),Z3617⟩,⟨Z664,(R Z1494 u95 95),(R u115 Z2630 115),Z3897⟩,⟨Z806,(R u115 (R u107 Z1789 107) 115),(R u127 Z2846 127),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z811,(R u34 Z1802 34),Z2859⟩,⟨⟨Z315,(R Z4077 u60 60),Z315,Z315⟩,Z1037,Z2020,Z3319⟩,⟨Z498,Z1214,Z2319,Z3633⟩,⟨Z679,Z1500,(R (R u115 Z2644 115) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4013 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z828,Z1868,(R u59 (R u57 Z2926 57) 59)⟩,⟨⟨Z345,Z4113,Z345,Z345⟩,Z1076,Z2053,Z3405⟩,⟨(R u107 Z554 107),Z1234,Z2345,Z3735⟩,⟨Z719,Z1532,Z2706,Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4033,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z906 82),(R u34 Z1918 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z389,Z4146,Z389,Z389⟩,(R u82 Z1121 82),(R u107 Z2103 107),Z3489⟩,⟨(R (R Z617 u92 92) u108 108),(R u82 Z1322 82),Z2375,Z3803⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2753,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4055,(R u65 Z239 65),(R u65 Z239 65)⟩,Z964,(R (R Z1982 u47 47) u55 55),Z3211⟩,⟨(R u65 Z437 65),(R Z1181 u95 95),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3582⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z789,(R u98 Z1735 98),Z2799,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z328,Z4085,Z328,Z328⟩,Z1048,Z2031,Z3328⟩,⟨Z513,Z1218,(R Z2326 u111 111),Z3642⟩,⟨Z695,Z1504,(R (R Z2671 u51 51) u60 60),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4017 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),Z1881,(R (R u57 Z2937 57) u61 61)⟩,⟨⟨Z349,Z4128,Z349,Z349⟩,(R u18 Z1088 18),Z2057,Z3445⟩,⟨(R u107 Z558 107),Z1262,Z2359,Z3756⟩,⟨Z724,Z1536,(R (R Z2722 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4038 u27 27),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z912 82),(R u98 Z1936 98),(R u127 Z3152 127)⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3496⟩,⟨Z628,(R Z1337 u92 92),Z2435,Z3823⟩,⟨Z777,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2767,Z3951⟩⟩,⟨⟨⟨Z281,Z4060,Z281,Z281⟩,(R u18 Z981 18),Z1997,Z3221⟩,⟨(R u65 Z447 65),Z1187,(R (R Z2247 u43 43) u60 60),Z3595⟩,⟨Z654,Z1479,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z793,(R u98 Z1742 98),Z2804,Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z819,(R u98 Z1838 98),(R Z2907 u128 128)⟩,⟨⟨Z332,Z4101,Z332,Z332⟩,Z1058,Z2042,Z3339⟩,⟨(R u107 Z542 107),Z1225,Z2330,Z3670⟩,⟨Z702,Z1514,(R u115 Z2681 115),(R Z3916 u60 60)⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,(R u82 (R u65 Z866 65) 82),Z1893,(R Z2991 u60 60)⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,(R u82 Z1103 82),Z2061,Z3458⟩,⟨Z575,(R Z1285 u121 121),Z2364,Z3762⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,Z2743,Z3935⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4043 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z941 u27 27) u51 51),(R u98 Z1943 98),(R u127 Z3165 127)⟩,⟨⟨Z404,(R Z4163 u60 60),Z404,Z404⟩,Z1158,(R u98 Z2152 98),Z3506⟩,⟨Z633,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),Z2781,Z3957⟩⟩,⟨⟨⟨Z288,Z4065,Z288,Z288⟩,(R u82 Z997 82),(R Z2009 u111 111),(R Z3226 u128 128)⟩,⟨Z455,Z1192,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z659,Z1491,(R u115 Z2624 115),Z3881⟩,⟨Z797,(R u107 Z1777 107),(R u127 Z2840 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,Z823,Z1854,(R u59 (R u57 Z2915 57) 59)⟩,⟨⟨Z341,Z4107,Z341,Z341⟩,Z1069,Z2046,Z3392⟩,⟨(R u107 Z547 107),Z1229,Z2338,Z3686⟩,⟨Z714,Z1527,Z2691,Z3920⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R Z3013 u121 121)⟩,⟨⟨Z385,(R Z4139 u60 60),Z385,Z385⟩,(R u82 Z1114 82),(R u57 Z2070 57),Z3464⟩,⟨(R Z613 u108 108),(R u18 Z1299 18),Z2369,Z3794⟩,⟨Z752,Z1547,Z2749,Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4049 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,Z960,(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z417 1),(R Z1177 u95 95),(R u107 Z2211 107),Z3538⟩,⟨Z645,(R (R Z1418 u27 27) u60 60),(R (R Z2485 u111 111) u128 128),Z3835⟩,⟨Z785,(R u34 Z1714 34),Z2789,Z3962⟩⟩,⟨⟨⟨Z307,Z4071,Z307,Z307⟩,(R u82 Z1012 82),Z2014,(R u127 Z3254 127)⟩,⟨Z486,Z1210,Z2307,Z3618⟩,⟨Z665,(R Z1495 u95 95),(R u115 Z2636 115),Z3899⟩,⟨Z807,(R u107 Z1790 107),(R u127 Z2847 127),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
