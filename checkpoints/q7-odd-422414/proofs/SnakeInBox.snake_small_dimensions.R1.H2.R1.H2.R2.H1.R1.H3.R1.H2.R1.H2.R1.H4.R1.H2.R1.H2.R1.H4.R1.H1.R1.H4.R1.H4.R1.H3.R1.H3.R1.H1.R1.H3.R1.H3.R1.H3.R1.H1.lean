import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2563737 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 12416622741) (lf 4501428942933745811482) (lf 3342711)) (node (lf 99516339658901) (lf 35738222010401) (lf 958565) (lf 827422)) (node (lf 53328528793629) (lf 6241755211) (lf 1990771) (lf 14630469699)) (node (lf 90068884532266470469812234) (lf 14295916693) (lf 1007735) (lf 15704490090))) (node (node (lf 13490069641) (lf 66524816023605) (lf 68725987057741) (lf 9664593936)) (node (lf 3246771085906328846344) (lf 1876173) (lf 127558852821158) (lf 917539)) (node (lf 88521223381137) (lf 4058707078566841499662) (lf 68727597867123) (lf 136353267253326)) (node (lf 11879686285) (lf 3468384250458863616022) (lf 3293443) (lf 11879686285))) (node (node (lf 25840603766799) (lf 67623924883483) (lf 6510338127) (lf 15369175064)) (node (lf 50031738740763) (lf 15503843527) (lf 4501501009324950503466) (lf 133052584837166)) (node (lf 125356406571176) (lf 62127843434513) (lf 13798705064518622167126) (lf 128657491050586)) (node (lf 96768768688294) (lf 53332287348761) (lf 3309875) (lf 96768768688294))) (node (node (lf 114910844559501) (lf 68723570860085) (lf 15101304993) (lf 10469810204)) (node (lf 8117414157133615939724) (lf 1663051) (lf 130307900154029) (lf 12483264570)) (node (lf 3825541159) (lf 63228026183699) (lf 8389615731) (lf 917605)) (node (lf 97318323159184) (lf 119311441666201) (lf 3277139) (lf 97318323159184)))) (node (node (node (lf 1630345) (lf 12416606375) (lf 120410684874907) (lf 85771570872336)) (node (lf 1237015) (lf 292768064398032928) (lf 2007269) (lf 917534)) (node (lf 35736342749201) (lf 13758980237) (lf 4501537042520553046066) (lf 917571)) (node (lf 129205167055019) (lf 14832803989) (lf 974959) (lf 136355683172466))) (node (node (lf 110511187435657) (lf 11511308765289616048152) (lf 123709890977949) (lf 85772107743256)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 66528037642343) (lf 102266258800686)) (node (lf 123156108083344) (lf 113813078204559) (lf 112434528969722038816768052) (lf 14362124374)) (node (lf 15906218125) (lf 119311441748167) (lf 3293449) (lf 15906218125))) (node (node (lf 43432789794827) (lf 4501284809600976371738) (lf 6376087583) (lf 133051108442136)) (node (lf 14631010459) (lf 5973286983) (lf 130307900137643) (lf 12482797626)) (node (lf 1324114368224616482) (lf 123709085573325) (lf 545000433883349080) (lf 14630748250)) (node (lf 1450033) (lf 53332287332377) (lf 3178821) (lf 1450033))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 1013430876934635680) (lf 10469900316)) (node (lf 52229017165851) (lf 99740291179273090748661770) (lf 7584211051) (lf 14630469696)) (node (lf 12416524455) (lf 133605361361107) (lf 8255332459) (lf 16643981413)) (node (lf 16308936883) (lf 123709622395033) (lf 3318163) (lf 16308936883)))) (node (node (node (lf 1368215) (lf 101167016493206) (lf 120410617757850) (lf 9664200720)) (node (lf 1252047977019793426) (lf 680003) (lf 4058752127208773959718) (lf 11677319203)) (node (lf 35736342732825) (lf 15906611405) (lf 134706483716275) (lf 117661569302606)) (node (lf 1417261) (lf 48934106587159) (lf 909375) (lf 1417261))) (node (node (lf 2885902347) (lf 16711622825) (lf 123709890863261) (lf 102264782405656)) (node (lf 1269787) (lf 118211393167559) (lf 1117020816129425576) (lf 117659421818926)) (node (lf 811043) (lf 114363102445710) (lf 1103514964915290292) (lf 14362214486)) (node (lf 4058562945784431853606) (lf 118761685926038) (lf 3178789) (lf 4058562945784431853606))) (node (node (lf 13892722831) (lf 103366643826842) (lf 1843297) (lf 10469269532)) (node (lf 103914654638235) (lf 15638012103) (lf 129758144315562) (lf 123157785346106)) (node (lf 1384615) (lf 123709085573265) (lf 16712114409) (lf 128657893703776)) (node (lf 62126769446959) (lf 103972048106303450790821912) (lf 3342661) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 103915929829532) (lf 106994141352965631956762658) (lf 11677319198)) (node (lf 3468267126628559306774) (lf 129207314784459) (lf 7449960551) (lf 15435874368)) (node (lf 15637815465) (lf 133055538430163) (lf 8255266875) (lf 128658296356966)) (node (lf 3825639475) (lf 8265118743802991411352) (lf 3342691) (lf 3825639475)))) (node (node (node (lf 1188989886728896521) (lf 12349390998) (lf 68725987057755) (lf 123154966773776)) (node (lf 1761431) (lf 1679561) (lf 128108608643239) (lf 14362001443)) (node (lf 35736342700049) (lf 1695823) (lf 134156727894194) (lf 126457662455886)) (node (lf 12684992683) (lf 47834326425623) (lf 2031840) (lf 12684992683))) (node (node (lf 112711552966797) (lf 1116994424494424216) (lf 995415378645057692) (lf 117657945423896)) (node (lf 32437673615379) (lf 14430052551) (lf 61030076801099) (lf 15369355310)) (node (lf 1876137) (lf 53331750412361) (lf 8121147479) (lf 123159932829786)) (node (lf 97318524510375) (lf 53332287348821) (lf 3162407) (lf 97318524510375))) (node (node (lf 2951695242168969052172) (lf 35738222026805) (lf 436900847076114464) (lf 113260167282716)) (node (lf 121506572181645) (lf 15638143177) (lf 68727060930667) (lf 128655343566906)) (node (lf 15503581351) (lf 1728595) (lf 16712016057) (lf 15033401440)) (node (lf 62126769446929) (lf 123709622509769) (lf 3195211) (lf 62126769446929))) (node (node (lf 5570224147) (lf 4228341807) (lf 133056343867619) (lf 13825064990)) (node (lf 1318945) (lf 128657491853515) (lf 7449927727) (lf 16643981376)) (node (lf 1400875) (lf 6241853525) (lf 563017031416119388) (lf 15436054630)) (node (lf 12685058227) (lf 51133398212635) (lf 3309941) (lf 12685058227))))) (node (node (node (node (lf 1171593) (lf 16443187381) (lf 4501428942383386017818) (lf 3187075)) (node (lf 117108525703317) (lf 292768064666533936) (lf 1876195) (lf 1875998)) (node (lf 18144022437905) (lf 14027432139) (lf 65428794531939) (lf 15033172035)) (node (lf 102816082665643) (lf 14832836821) (lf 1007727) (lf 16241279088))) (node (node (lf 11342651529) (lf 35737953443865) (lf 68725987057693) (lf 133050571571216)) (node (lf 119307280490633) (lf 1876181) (lf 127558852591782) (lf 16241279011)) (node (lf 123705863938201) (lf 4058707078566841466894) (lf 68727329415253) (lf 13825441870)) (node (lf 15906250925) (lf 4353854988144777773078) (lf 3326211) (lf 15906250925))) (node (node (lf 43432789811215) (lf 4501284810151336230954) (lf 6510338079) (lf 126454038577176)) (node (lf 85232590957988797898440714) (lf 15503909063) (lf 4501501008774590709802) (lf 136351119769646)) (node (lf 1368103) (lf 62128917192781) (lf 2039929) (lf 14630649946)) (node (lf 96768768688270) (lf 66526426882121) (lf 3326259) (lf 96768768688270))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 15101272273) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 130307833233612) (lf 548928)) (node (lf 2751782921) (lf 102158438020455122562727954) (lf 8389615723) (lf 1876080)) (node (lf 1466419) (lf 136903762043033) (lf 3342675) (lf 1466419)))) (node (node (node (lf 1237135) (lf 12416606359) (lf 120960977617098) (lf 9663922192)) (node (lf 17044108140563) (lf 292766964886405152) (lf 1892455) (lf 16241279006)) (node (lf 53328528793617) (lf 14832771277) (lf 4501537042520552914994) (lf 16241279043)) (node (lf 102266259734699) (lf 16443416725) (lf 974943) (lf 16241361010))) (node (node (lf 1812062219) (lf 12416622745) (lf 121510733455517) (lf 10200793112)) (node (lf 7969822186296669536392) (lf 56630151028807) (lf 62129454243913) (lf 11677466670)) (node (lf 319523) (lf 114363102478534) (lf 136905641320661) (lf 15369683030)) (node (lf 8707709976289488486540) (lf 119311441748119) (lf 3293455) (lf 8707709976289488486540))) (node (node (lf 43433863667727) (lf 103916399583387) (lf 6376054863) (lf 136349643374616)) (node (lf 14631256219) (lf 5973286921) (lf 129207851638955) (lf 113262180548666)) (node (lf 11745435815) (lf 114912858316945) (lf 545000433883349048) (lf 15033213024)) (node (lf 35737416622125) (lf 66526963769417) (lf 3227973) (lf 35737416622125))) (node (node (lf 7674638247921714299016) (lf 103916399665309) (lf 1859683) (lf 133051376877596)) (node (lf 52229017165839) (lf 99740291233316286277107722) (lf 7584211047) (lf 15033172032)) (node (lf 15637749927) (lf 133605361377491) (lf 8255332443) (lf 16644874360)) (node (lf 133603213615283) (lf 136904298930329) (lf 3162467) (lf 133603213615283)))) (node (node (node (lf 1630359) (lf 12349489318) (lf 1810525) (lf 113259361976336)) (node (lf 1253527) (lf 811075) (lf 4353927054535982366758) (lf 12482723875)) (node (lf 35736342732817) (lf 14832738445) (lf 134706483585203) (lf 119860592590926)) (node (lf 4094009387) (lf 52232775721031) (lf 778303) (lf 4094009387))) (node (node (lf 5033385995) (lf 16711622809) (lf 1008927827197329612) (lf 10201071640)) (node (lf 32437673631771) (lf 127007486189767) (lf 1049465172316979368) (lf 119858445107246)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 1117027413064843444) (lf 133055269191766)) (node (lf 4058562945784431853582) (lf 118761685827734) (lf 3195173) (lf 4058562945784431853582))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 53332555800657) (lf 95667980976156)) (node (lf 121506572230805) (lf 13490512009) (lf 1062978719843958954) (lf 12483076154)) (node (lf 15503532199) (lf 123709085556881) (lf 16712114361) (lf 15033303136)) (node (lf 62125695688721) (lf 123709622509781) (lf 3162439) (lf 62125695688721))) (node (node (lf 1812111379) (lf 4362592315) (lf 106994141370980030466244642) (lf 12482723870)) (node (lf 3468267126628559306766) (lf 129207314800843) (lf 7449960527) (lf 15704342592)) (node (lf 12416524425) (lf 133055538446547) (lf 8255135803) (lf 15435956326)) (node (lf 4094107701) (lf 9150593986187708924056) (lf 3309933) (lf 4094107701)))) (node (node (node (lf 1188989886728962057) (lf 11946737814) (lf 53332555816989) (lf 15369109520)) (node (lf 1253401) (lf 1745097) (lf 128108608413863) (lf 14630469667)) (node (lf 53328528744465) (lf 44535523106831) (lf 134156727763122) (lf 128656685744206)) (node (lf 11611234445) (lf 65426781003799) (lf 3162371) (lf 11611234445))) (node (node (lf 112161729937549) (lf 1531963) (lf 1008927826794610844) (lf 119856968712216)) (node (lf 50029859659795) (lf 15503794375) (lf 58830516477995) (lf 126455514972206)) (node (lf 1482925) (lf 62127843434569) (lf 7986896999) (lf 14630559834)) (node (lf 97318524510351) (lf 66526426882133) (lf 3309863) (lf 97318524510351))) (node (node (lf 2951695242168969052168) (lf 35738222026797) (lf 436900846807679008) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 68727060930637) (lf 12483166266)) (node (lf 1892519) (lf 63228026200147) (lf 16711884985) (lf 15435874405)) (node (lf 97318524526737) (lf 136904298930391) (lf 3244363) (lf 97318524526737))) (node (node (lf 3422773267) (lf 4228341791) (lf 133056612303075) (lf 14362001438)) (node (lf 18144022470681) (lf 128657491869899) (lf 7449731119) (lf 1015872)) (node (lf 32438747504683) (lf 14564368595) (lf 563017031416119356) (lf 15704391786)) (node (lf 12148170901) (lf 52232909905995) (lf 3342709) (lf 12148170901))))) (node (node (node (node (lf 1237129) (lf 12685058197) (lf 121510733439179) (lf 3219847)) (node (lf 116560313385109) (lf 292768064666533920) (lf 1908965) (lf 15435874334)) (node (lf 35736342749209) (lf 14832738507) (lf 65428660183091) (lf 15435874371)) (node (lf 129204361732267) (lf 16443449557) (lf 1007711) (lf 16643981424))) (node (node (lf 13490135177) (lf 66524816023593) (lf 123709890978005) (lf 136349106503696)) (node (lf 6789122479188201341064) (lf 125358554317000) (lf 127008761233574) (lf 16643981347)) (node (lf 123705863938193) (lf 4058707078016750108686) (lf 68727597867093) (lf 119861129461846)) (node (lf 12684992653) (lf 4353854988144777674774) (lf 3350935) (lf 12684992653))) (node (node (lf 43433863553039) (lf 4501284810151336230938) (lf 6376087639) (lf 128653061865496)) (node (lf 120409073885339) (lf 1646665) (lf 130307900334283) (lf 11677958190)) (node (lf 56628003282983) (lf 62128917192777) (lf 66528440393785) (lf 133055537627226)) (node (lf 96768768655502) (lf 66526426882073) (lf 3211577) (lf 96768768655502))) (node (node (lf 114910844690577) (lf 68723839311925) (lf 15101272225) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 130307833233580) (lf 13825065024)) (node (lf 3825606697) (lf 120410953392339) (lf 8389615707) (lf 16241279077)) (node (lf 11289920812058490978322) (lf 123709622493337) (lf 3178841) (lf 11289920812058490978322)))) (node (node (node (lf 1368207) (lf 12416508055) (lf 120960977617050) (lf 95667175669776)) (node (lf 47830836387863) (lf 581699) (lf 4353927054535982596166) (lf 16643981342)) (node (lf 53330676293663) (lf 15906513101) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 128654538801323) (lf 9003002018649834406036) (lf 974911) (lf 16644014200))) (node (node (lf 2885804043) (lf 16711622837) (lf 121510733389981) (lf 10200834072)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 136904835915977) (lf 11677491246)) (node (lf 352291) (lf 936862535504150670) (lf 136905641320629) (lf 126458199326806)) (node (lf 1433647) (lf 118211661586583) (lf 3162391) (lf 1433647))) (node (node (lf 9961448981879765196810) (lf 102816351084699) (lf 6376054815) (lf 10201563160)) (node (lf 51129237069837) (lf 14027399367) (lf 129758144512202) (lf 117660227125306)) (node (lf 11745435815) (lf 123709085573321) (lf 545000433883217976) (lf 15369764960)) (node (lf 35737416622121) (lf 53332287234073) (lf 3260741) (lf 35737416622121))) (node (node (lf 7674638256168252850316) (lf 103916399599773) (lf 63229100089443) (lf 136349911810076)) (node (lf 17044242358287) (lf 120410416455883) (lf 7584211023) (lf 827456)) (node (lf 12416589993) (lf 119861130461395) (lf 8255332411) (lf 1015909)) (node (lf 16308986035) (lf 136903761928345) (lf 3228003) (lf 16308986035)))) (node (node (node (lf 1630375) (lf 12349489302) (lf 53332555817045) (lf 117657408552976)) (node (lf 14429659287) (lf 630857) (lf 4353927053985891008550) (lf 524323)) (node (lf 53328528777233) (lf 15906480269) (lf 133605898215603) (lf 123159127523406)) (node (lf 7315365933) (lf 48934106488855) (lf 549504033107984446) (lf 7315365933))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 1008927827197329564) (lf 10201096216)) (node (lf 50029859676187) (lf 13893181639) (lf 1117020815994978472) (lf 123156980039726)) (node (lf 1417385) (lf 1712209) (lf 8121147507) (lf 136353804124246)) (node (lf 4058562945784431820814) (lf 118211594469526) (lf 3309861) (lf 4058562945784431820814))) (node (node (lf 13892968591) (lf 102816283967642) (lf 436900847076180048) (lf 102265050841116)) (node (lf 103914386186381) (lf 14564335817) (lf 129207784521898) (lf 15369453626)) (node (lf 1433767) (lf 123709085524113) (lf 136905641107641) (lf 133055940280416)) (node (lf 62126769446957) (lf 136903762043093) (lf 3342663) (lf 62126769446957))) (node (node (lf 1812127763) (lf 4362592303) (lf 133606435250403) (lf 524318)) (node (lf 3468267126628559273998) (lf 119860593524939) (lf 7449960495) (lf 917568)) (node (lf 15637881001) (lf 5973385299) (lf 68727732084829) (lf 133056342933606)) (node (lf 7852204085) (lf 1794139) (lf 3211631) (lf 7852204085)))) (node (node (node (lf 10268844169) (lf 1515577) (lf 68725718605853) (lf 126453501706256)) (node (lf 48929945346057) (lf 1876169) (lf 127008828350631) (lf 15033172003)) (node (lf 53330676293657) (lf 52232104534031) (lf 133605831098546) (lf 13825343566)) (node (lf 15906218155) (lf 65426780905495) (lf 3187075) (lf 15906218155))) (node (node (lf 112161730035853) (lf 33539064422427) (lf 6510338139) (lf 123155503644696)) (node (lf 32437673615371) (lf 127008023109831) (lf 4501501009324950700106) (lf 128654538260526)) (node (lf 1876141) (lf 62128917192783) (lf 7986896983) (lf 15369715802)) (node (lf 97318524477583) (lf 53332287348809) (lf 3326251) (lf 97318524477583))) (node (node (lf 114908697059465) (lf 35738222026781) (lf 15101305049) (lf 119857237147676)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 68727060930605) (lf 133053390143546)) (node (lf 1384489) (lf 63228026216531) (lf 136904835801273) (lf 15436914790)) (node (lf 97318524493969) (lf 123709622509721) (lf 3293515) (lf 97318524493969))) (node (node (lf 5570256915) (lf 4228243487) (lf 827491) (lf 14630469662)) (node (lf 18144022470673) (lf 1679437) (lf 110620845065368920025317422) (lf 13825065027)) (node (lf 58827831894059) (lf 14832804051) (lf 563017031415988284) (lf 133056611369066)) (node (lf 16443154611) (lf 4501428942933745877066) (lf 3162487) (lf 16443154611))))) (node (node (node (node (lf 1368201) (lf 16443220149) (lf 121510733439131) (lf 83572547584016)) (node (lf 116560313417877) (lf 292768064666468384) (lf 1941733) (lf 15704342558)) (node (lf 53328528793625) (lf 15906480331) (lf 4501537042520553046098) (lf 15704342595)) (node (lf 129205167038635) (lf 16443482325) (lf 1007679) (lf 1015920))) (node (node (lf 92919001391241) (lf 66524816023577) (lf 123709890977997) (lf 9664692240)) (node (lf 7969714099905612644488) (lf 1630279) (lf 1908841) (lf 1015843)) (node (lf 123705863905425) (lf 114912858300615) (lf 68727597867061) (lf 123159664394326)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 3178761) (lf 15906349229))) (node (node (lf 25840603750411) (lf 4501284810151336165402) (lf 6376087631) (lf 10201464856)) (node (lf 12483526811) (lf 5436416071) (lf 130307900334251) (lf 12482773050)) (node (lf 1324083581899038754) (lf 62128917192721) (lf 66528440164409) (lf 136354072559706)) (node (lf 96218677297294) (lf 66526963769429) (lf 3350935) (lf 96218677297294))) (node (node (lf 6493974569610265067656) (lf 68723839311917) (lf 15101206689) (lf 128653330300956)) (node (lf 18144022454287) (lf 50033081278475) (lf 130307430383788) (lf 14362001472)) (node (lf 11879653543) (lf 133605092925651) (lf 8389615675) (lf 16242221170)) (node (lf 12550840499) (lf 136903762026649) (lf 3277145) (lf 12550840499)))) (node (node (node (lf 1630351) (lf 12013854871) (lf 120960977551514) (lf 102264245534736)) (node (lf 47830836371475) (lf 614467) (lf 4353927054535982596134) (lf 1015838)) (node (lf 18143888220177) (lf 14027432077) (lf 134706483716307) (lf 1015875)) (node (lf 128655344107691) (lf 1761367) (lf 909407) (lf 128655344107691))) (node (node (lf 5033287691) (lf 12416524441) (lf 123709890928797) (lf 95667712540696)) (node (lf 7969822190145161560200) (lf 12027736546106405347394) (lf 136904835915945) (lf 113261375242286)) (node (lf 417827) (lf 114363102478478) (lf 134706483601589) (lf 128657222615126)) (node (lf 26941189349391) (lf 118761685926086) (lf 3244315) (lf 26941189349391))) (node (node (lf 11745239183) (lf 103366643826858) (lf 6375989279) (lf 10469228572)) (node (lf 88521223397525) (lf 14564270279) (lf 129758144512170) (lf 119859250413626)) (node (lf 127005338443943) (lf 114912858284177) (lf 545000433077911608) (lf 126458870415456)) (node (lf 35737416622097) (lf 66526963769369) (lf 3293509) (lf 35737416622097))) (node (node (lf 7674638256168252850312) (lf 103916332548268) (lf 106993846205060452603936802) (lf 10469998620)) (node (lf 34636696870935) (lf 129206509478091) (lf 7584210991) (lf 1876032)) (node (lf 11879653513) (lf 133055269994707) (lf 8255266907) (lf 1876092)) (node (lf 133053390684339) (lf 9150593986187843240136) (lf 3309923) (lf 133053390684339)))) (node (node (node (lf 891803995751956616) (lf 101167016493206) (lf 53332555817037) (lf 119856431841296)) (node (lf 14429659287) (lf 11953940565911115726914) (lf 128108608643271) (lf 13825064995)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 134156727894226) (lf 15369617486)) (node (lf 11879686315) (lf 65426915254295) (lf 2040033) (lf 11879686315))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 1008927827197264028) (lf 113259898847256)) (node (lf 50031738724379) (lf 127008023060679) (lf 1925227) (lf 11677769774)) (node (lf 1482921) (lf 53331750412365) (lf 8121147495) (lf 14362312790)) (node (lf 4058562945234340462606) (lf 1777753) (lf 3326245) (lf 4058562945234340462606))) (node (node (lf 1187857) (lf 1548349) (lf 436900847076180000) (lf 10469507100)) (node (lf 121506840682645) (lf 15638077641) (lf 1941613) (lf 126456320278586)) (node (lf 15503581351) (lf 1008921229187940496) (lf 16712016089) (lf 136354475212896)) (node (lf 62126769446953) (lf 119311441764505) (lf 3162443) (lf 62126769446953))) (node (node (lf 3422740499) (lf 4362592287) (lf 128658297356515) (lf 548894)) (node (lf 3468267126078467915790) (lf 128656686547147) (lf 7449927759) (lf 16241279040)) (node (lf 15637749897) (lf 6241820755) (lf 68727731888189) (lf 136354877866086)) (node (lf 12416622771) (lf 51133398278171) (lf 3285391) (lf 12416622771)))) (node (node (node (lf 11342585993) (lf 35737953542169) (lf 68725987057749) (lf 128652524994576)) (node (lf 48932092846103) (lf 1745101) (lf 127558852821190) (lf 15435874339)) (node (lf 53330676293649) (lf 4058707078566841499718) (lf 2007157) (lf 133054732320846)) (node (lf 12685025453) (lf 4353854988144777773126) (lf 3227907) (lf 12685025453))) (node (node (lf 1171471) (lf 67624059232299) (lf 6510338135) (lf 10201374744)) (node (lf 50029859659787) (lf 14430101703) (lf 4501501009324950700074) (lf 11677859886)) (node (lf 1876149) (lf 53331750412305) (lf 7986798679) (lf 126458467762266)) (node (lf 792729753094504590) (lf 66526963769431) (lf 3162419) (lf 792729753094504590))) (node (node (lf 114908697043081) (lf 68723839311931) (lf 15101305041) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 136351925076026)) (node (lf 3288670247) (lf 63227757748243) (lf 1121530463204868280) (lf 15705350250)) (node (lf 97318457409704) (lf 136903762043081) (lf 3342667) (lf 97318457409704))) (node (node (lf 46730922074131) (lf 35738356162593) (lf 893029) (lf 15033171998)) (node (lf 35736342749213) (lf 5436448843) (lf 62129856716849) (lf 14362001475)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 563017030879117372) (lf 136355146301546)) (node (lf 12685090997) (lf 4501428942933745877018) (lf 3252619) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad23c7c36b075d 0x1aaa3c8c61903a6 0x18423c9c1d303b2 0x1e4e3c9860d03a2) (w 0xc7a3cac4ed063d 0x1e5e19e84ed0882 0x1e6627584ed0e31 0x13bc35d80530c39)) (q (w 0xb54152479b89d6 0xccc166832e8f3b 0x1e8604a83b28f3f 0x1aea3d1c5370919) (w 0x1afa3d2c77309de 0x1e963d284eb09f2 0x3c23d3c1cf0511 0x10f408682770182))) (q (q (w 0x1ea63a3868d0dbe 0x14c3d5c34b065d 0x1ebe0ec82888f5b 0x127a3d8c0c10da1) (w 0x2c1d947b388ea 0xa923dbc3310f6b 0x14dc2a447b987c2 0x89c14447bb8952)) (q (w 0x434221845a8f7b 0x1f0613b80f48f7f 0x1f0e3b983470c39 0x1f1634483470c15) (w 0x16523e3c00d0661 0x2c19947c989d6 0x1f36179840a8f97 0x102a3e7c16b0969)))) (q (q (q (w 0xc0c3ce47d186d6 0xa923eac3310fa7 0xe7a3ebc34b069e 0x6240e347d9854e) (w 0x8523eec1550fb7 0x55410c47df83da 0x116a3f1c0930fc3 0x7b412747e5866a)) (q (w 0x1fa60e882888fcf 0x19ca3f5c2a70661 0x1eea3f6c6710312 0x22410a47ef877e) (w 0x1fce25385488fe3 0x1fd61a3811b08b5 0x1fde2b785710d9d 0x1fe629b85390e59))) (q (q (w 0x1fee27484f10ee5 0x1fe43bb853f0e69 0x1ffe06080f28ffb 0x14e43584801821a) (w 0x1f5419948038d86 0x128c0ba82128fab 0x110c33e480582a6 0x112433f4807887a)) (q (w 0x6ca403c8070e72 0x19c4339880982fa 0x43408486189017 0x9d413986a8901b) (w 0x20460ac84a2901f 0x16fa409c3510661 0x4cc0f285b10c06 0xec41c285168b7f))))) (q (q (q (q (w 0x97c141481586ce 0x20661018532902f 0xeca40dc1d10361 0x124a40ec2cd05aa) (w 0x12a42a744938952 0x19641798666903f 0xdec3e948218cba 0x20960ab84a09047)) (q (w 0x292413c277050d 0x9cc1434829845e 0x20b6222867c9057 0x20be36785650dc1) (w 0x16dc14b85a50ba1 0x20ce1a682a49063 0x20ca41ac2bd0655 0xf5c3dc4833884e))) (q (q (w 0x1bac21f86e68f73 0x20e61a482a4906f 0x1cda41dc6ef0dca 0x1c4241ec68f089a) (w 0x1b9a41fc679089a 0x19ea420c675089a 0x20fe41f844f0896 0x1e32421c1e30489)) (q (w 0x19d2422c7370a72 0x86a423c27304f6 0x14e43ab484982ae 0x15842be484b8e4e) (w 0x213e3958140909b 0x502428c5c9052d 0x14e436f48538ede 0x14e434648558d9a)))) (q (q (q (w 0x13b433c48578cf6 0x16942db48598d12 0x10fc33f45a58266 0x122428c45b7889a) (w 0x21760c481c090b7 0x1bda42fc18909a1 0x1bda430c6f90a6a 0x133a431c6e70a7a)) (q (w 0xd741ff486588ea 0x19c422686b090cf 0x1a0c226872a90d3 0x1b642b9874090d7) (w 0x9ec35447f78fee 0x9e4339486d8ce2 0x19c2437c86d04fa 0x19ea438c6af089e))) (q (q (w 0x1124392482d905a 0x1a1a416c82d089a 0x71a439c68909d2 0x13dc33c487582ae) (w 0x7b433948778d0a 0x1a3c2b085670d16 0x97c12e866e90f3 0x21f62b0859490f7)) (q (w 0x165c37c84a90de9 0x194c13486c490ff 0x19d413a86709103 0x9dc13e86aa9107) (w 0x11243a348839106 0x113c39048858d1a 0x113439a48878d1a 0x110c33d48898d1a)))))) (q (q (q (q (q (w 0x1a122dbc5b70e4e 0x1a1a445c74f0886 0x1d42446c68b08da 0x2234221875508da) (w 0x22460fd8086911f 0x224e34184430e99 0x145a44ac42d01b9 0x1dea44bc4830912)) (q (w 0x1cca44cc4f109d6 0x93a44dc53f0a76 0xc0c1ab489d83ce 0x227e198833305aa) (w 0x22863bd84f50d7d 0x228427784e90d79 0x1ac41df86c29143 0x1ad427a87509147))) (q (q (w 0x1d6420e8738914b 0x69c26848a78cbe 0xc3427348a98332 0xa7c1ab48ab890e) (w 0x14842a648ad8536 0x22c61608330915f 0x1042459c2690509 0x153245ac2e106b2)) (q (w 0x136425f48b7878a 0x22ee15f80169173 0xb7a45ec4d90af1 0x136426048bf82ea) (w 0x230e19a83309183 0x23160fb81ff04a1 0x166a463c17d036d 0x42d888c98c06)))) (q (q (q (w 0x148434648cb8266 0x166c00048cd8d1e 0x13642bf459b8b3a 0x233e00983308b3b) (w 0x10ea468c197031d 0x72414448d386fa 0x235e23684c291ab 0x11e246cc4130af1)) (q (w 0x95436844798906 0x2376179833291b7 0x237e22084430cf1 0x237c38a844f0cfd) (w 0x238640382f311bf 0x70a471c179038d 0x1e440d948e58312 0x23a60e981b291cf))) (q (q (w 0x164c2c788e70d69 0x1ad4221867091cf 0x1d44221868691d7 0x6640cf81c291db) (w 0x23c61ac850c91df 0x1aa479c3690815 0x180c2eb48f583ba 0x23de29087228baf)) (q (w 0x153a419c4251065 0x164c3d748f9894e 0x1afc0e786208f5f 0x23f61e2854e91f7) (w 0x23fe0d681d111f5 0x207a47dc79311f5 0x5e426049018b16 0x241623383309207))))) (q (q (q (q (w 0xec415883d30549 0x1f4c3e34907876a 0x541d983b506f6 0x1f4e37780111082) (w 0x1b92484c44f0ce9 0x3419989090fa6 0x242437247d3802a 0xcca3e9c7d31217)) (q (w 0xd3441d490d857a 0x109c207490f8dca 0x244e21382a49223 0x195a48ac4270815) (w 0x12a42a5491784c6 0x246e00a83b49233 0xe0c152491d8022 0xc2c40e83b1123f))) (q (q (w 0x3400a832c9243 0x249600a83b29247 0xcc2493c2cf0761 0x782494c6e5121e) (w 0xf4c1d9492b8276 0x208e41183b2925b 0x24be1e983d90549 0xed2498c21d0431)) (q (w 0x112433a4933857e 0x1bc249bc6e9126b 0xb6c45d4939894a 0xd9415f82a50766) (w 0x19d216dc2ed0dde 0x241c49dc6eb0886 0xbb43e986ef05b6 0x24dc42089090dca)))) (q (q (q (w 0x2426290850685b7 0x1bc249ec1e30435 0xbb449b493f91ae 0x1bbc42083b3125e) (w 0xb6e49d82db0652 0x242a194c1350471 0x22bc37d42db85b6 0x2506182840c9217)) (q (w 0xf6c37c89311215 0xdac37b83b3076e 0x21041da87d30b16 0xa924a1c9371276) (w 0x3c197494586fa 0x25264a182db128f 0x152a16dc2db0815 0x1be437d85211262))) (q (q (w 0xdac37b859710fe 0x1bc43e9858b05b6 0x1b9c4a186e90586 0xb6e4a486e50896) (w 0xb6c3e9c4251225 0x1b9422586e70572 0x1ba44a186ef1292 0x21fe2cb86f885b7)) (q (w 0x71216dc93505b5 0xd94483493583c2 0x1ba4372890f0692 0x19d44208449089e) (w 0x1b9216dc2db0dde 0x250c3758441057e 0xcb216dc2db106e 0xf4c497883b05da))))))) (q (q (q (q (q (q (w 0x2c00983af07b2 0x19d422786e50dde 0x24a241bc93b05b6 0xd9433a800b089e) (w 0xb6c49d8837075a 0xeb62cb86ea85b7 0x12f216dc2db126d 0xb6c420483788d6)) (q (w 0x20e61a6883885b7 0x20ee2c9858f1011 0xa5c00088c90b91 0x232610385329083) (w 0x952483c1ed0435 0x20c4099492983da 0x1abc22586b09063 0x1ac422286b2926f))) (q (q (w 0x250e20e857e9277 0x1ad223bc48308ed 0x10da4a4c6af0882 0x116a21ac435053e) (w 0xdac1d84437868e 0x25363dc87a09297 0x10344a7c3870a2d 0x161c142495186d2)) (q (w 0x2556179832a92a7 0xab435789579072 0xa9c35c84750d76 0x249e49383b492b3) (w 0x10424adc58501e1 0x23407849419282 0x7b428e495d889a 0x258612f824492bf)))) (q (q (q (w 0x14d42ca496384f6 0xb8c173884092cb 0xb5c16684a285c7 0x259e059895c85cf) (w 0x12f24b4c2f70815 0x25ae2b184e909b2 0x25b6060827b01e1 0xa924b7c0c10801)) (q (w 0x15324b8c3e907ca 0x93a4b9c4570502 0x3ca4bac1fd040e 0x2cc07849778086) (w 0xd9417a497984f6 0x3f4314497b854a 0xc036497d8c0e 0xaf41da497f80e2))) (q (q (w 0x159420c84009303 0x251e4a3832a9307 0x100a4c2c4fb0b29 0x18841a8832f05c2) (w 0xd7427787530ad6 0xfc02085950162 0x2c429e856b01e6 0x24053498784ee)) (q (w 0x118c23380831313 0xcbc19986531072 0x100c1ff82e1083a 0x3c401f862f0112) (w 0x1ad436280f312ba 0xd742b589870d72 0x16524c3c2770162 0x263635d898b8a6e))))) (q (q (q (q (w 0x14624c7c2ed0f55 0xdac359499183da 0x15842b286c11327 0x265e29584b4932b) (w 0x12324ccc0430f81 0x266e2f485ef08e6 0x116a4cec5650d89 0x106422b499f8672)) (q (w 0x268e083862e9343 0x115a4d2c4190af1 0x13dc2ca49a78846 0x26ae20c86c49353) (w 0x8624d6c0b112b9 0xa5a4d7c151045e 0x2a431745d18ba2 0x26ce2b385949363))) (q (q (w 0x127c4dac0150941 0x139c09a8997136f 0x265e14f84750a2e 0x26e627381350965) (w 0x1e8a4ddc7bb0d7d 0x1afc3d289bd8952 0x270604b862e937f 0x159428f84d71349)) (q (w 0x26fc35d49c38d8a 0x97c08e8284937f 0x271e19a8458938b 0x16524e4c41908a9) (w 0x203c2ca49cb8aca 0x165c35a49cd8d56 0x27460f689cc939f 0x67426a846b0919)))) (q (q (q (w 0x1ae435f84e70952 0x1abc27b89d3853e 0x275e23589be93ab 0x254a4ddc9bb0d75) (w 0x2641d8495381fe 0x19c24edc3d513b3 0x18bc20c8457020e 0xec449783d70d6a)) (q (w 0x10f414f86b90132 0x276449786b5076e 0x26ea1ebc29f0d72 0x277629586c30a3e) (w 0x258a4efc2330abd 0x1aac33889638182 0x78c0f686a90aca 0x277635989dd0a36))) (q (q (w 0x27864a3833508a9 0x26e611989b90abd 0x275635782ad13a9 0xc055821d0a95) (w 0x274c25482a70666 0x1b0c1c5851f0d7e 0x18bc04989d50a56 0x14fc29586c3078a)) (q (w 0x274428d49d3876e 0x24ec29f89dd13a6 0x159435d83d70d62 0xafc3e543d78d66) (w 0x1e941eb49d39266 0x275615387a287af 0x26921ebc3d70d89 0x27424d2c5650a3e)))))) (q (q (q (q (q (w 0x1b1449d85650f4a 0x14ac4ec87fd13bb 0x131428b851d070a 0x115a1ebc6b307ae) (w 0x10fc32986ab022e 0x1ae44dc49e38d6a 0x278c45183c10c5e 0xe1c35a89d90d62)) (q (w 0x104c21584250706 0x26e61eb829f0816 0x26ca4f1c9b30d51 0x1aac0f686a9101e) (w 0x27643fe86c5126e 0x1abc1c2852b09ee 0x131417985170a3a 0xf5e35d83d71372))) (q (q (w 0x1aa2262c24d0315 0x265c1eb49b9849e 0x147c2bc43d78d72 0x27641db8454932f) (w 0x1abc19e843d13cb 0x1ac429f89cc93cf 0x1afc0f6894713ce 0x10f42b287a50d76)) (q (w 0x265c28d49cd8832 0xc3418384d7139a 0xa9436284190aca 0x27424cbc6b907ae) (w 0x1aec2cb86c30a6e 0x111c36285650f4a 0x265c35a89470d5e 0x1ae41528307061a)))) (q (q (q (w 0x4410a49cd87ae 0x20644f4c21313cf 0xf5c4e6851b0b2e 0x265e4cb86b50d72) (w 0xc1c4cb840b0d65 0x1ae41eb82a50622 0x273619e8454932f 0x12bc4db49eb9146)) (q (w 0x7f40a0853313db 0x265c23a85170a3a 0x1ae41eb82a509c2 0x265e12f824287af) (w 0x1aa40bc86ab04e6 0x78c28a81ed09aa 0x3041ff49ef87ae 0x27ce086867093e3))) (q (q (w 0x26e612b825f1371 0x269428c84c70afe 0x159420c89ef0d56 0x251a263c4d70d8a) (w 0x131c35a49a5861a 0x27be156839e898f 0x203a4fac9470d5e 0x10641fe49f783da)) (q (w 0x131c17086c50aca 0x1ad41eb8359087a 0x27e621f839e898f 0x31404380930155) (w 0x50411b818b0046 0x103c287852d09aa 0xf0431783b70622 0x251c35782ad13f2))))) (q (q (q (q (w 0xa94186830709c2 0x1aec29f86b906d2 0x1acc1b586b106b2 0x277c35a83d7098e) (w 0x129c1e0862f076e 0x17a42f78473091a 0xef41dc82970b9e 0x12dc356835913f2)) (q (w 0xab435b86910a02 0xc3417e89470d5e 0xa943d286b5060e 0x1ac429f86b906d2) (w 0xf5c26386b306d6 0x228c4fa49df8d76 0x10fc183830d13be 0xda435882a50a7e))) (q (q (w 0x1ad426386b306d6 0x1aec1eb83590d72 0x277e1cf86b0898f 0x1652263c597098d) (w 0x49c31749f58892 0x27ee441859493f3 0x1abc22389fd8f4a 0xdac4ca86b3128e)) (q (w 0x17224cac6bb0a6e 0x172614b85eb0c06 0x27fe1568537073d 0xeec14b899b0b9d) (w 0x24dc15689ff0786 0x265435889470d5e 0xbf4183830d0d8a 0x140435b86910d5a)))) (q (q (q (w 0x14dc1eb8359096e 0x1b0c35f84a90f4a 0xff24cac6bb098e 0x1f9c407499b85c2) (w 0x16540ce81a70d56 0x1b1435c856509ce 0xd9c359893b0a6e 0x1e944ca82a506d2)) (q (w 0x131c36183d70d72 0x49c30644c78d76 0x2656170831e901f 0x1aba4ffc16d0431) (w 0x1b1441a8419139a 0xa943598307061a 0xf5c35c836706d6 0xdb2500c58b098e))) (q (q (w 0xb8426a4a0386fe 0x139c502c3fd033a 0x10641b68a07853e 0x16041ac86b907ea) (w 0x4c10d4a098b16 0x56c0f684a51417 0xc1c27084d50316 0x283623a8369054a)) (q (w 0x28343598a090d89 0x11d41eb86b91402 0x1162500c6bf098e 0xcf435589f30b16) (w 0xc1c18688350d5e 0x1ae43588367054a 0x282620c84c707ae 0x14b415284e10281)))))))) (q (q (q (q (q (q (q (w 0x28140a04a0f86fe 0x14642af81e9095e 0xf0431782331406 0xfd420c8a09071e) (w 0x11d41eb83590d72 0xedc2c58581098e 0xf5c35c8a0c9407 0x280c3624a05898e)) (q (w 0x281435986bf1402 0x54c2504a01939e 0x14b40f485189407 0x1354262840e940b) (w 0xa94183831109c2 0xa5a262c47506d2 0x27dc2ca45cb8b96 0x1abc27689d09413))) (q (q (w 0xdb4183830d106a 0x15941fa84c7054a 0xf5c35c86c5087a 0x10644e18519140e) (w 0x131c23a8359087a 0x1b142b28a010d7e 0x270e4e786b907ae 0x131428c89ed141d)) (q (w 0xf5c35c89c30d66 0x26da4e1c4c708ea 0x1292500c135096a 0x1f3c2524a078582) (w 0xdb41eb47cf893e 0x11d43e782c307ea 0x28364e184c70d72 0x283414f8a0109cd)))) (q (q (q (w 0x270c26386b908ea 0x4dc25a89b4941b 0xda426285190a66 0x270c3e78a0d0d66) (w 0x131c23a83d70d72 0x131619e89e487af 0x2722263c0f10ce1 0x47422d49b5887a)) (q (w 0x26d619e89b49387 0x19c24e4c2ef13a5 0x47c35549a39346 0x283621e89ca93cb) (w 0xedc35f89b50d5d 0xa944e486c513b2 0x252426249b58d72 0x102c20989d30d5e))) (q (q (w 0x11444da86b305e2 0x273c35f86b9054a 0x26d62aa8214898b 0x862507c0c10491) (w 0x740344a118466 0x285617789469427 0x165250bc2a51072 0xbc448a4a198f4a)) (q (w 0x12ca50dc6b3122b 0x14fc4fe4a1d82d6 0x1594358843f0d76 0x8cc0498214943f) (w 0x4044ae862f1443 0x159c35481ed0ce2 0x14fc3d288830b2a 0x2c4358843f0d76))))) (q (q (q (q (w 0x194c35c82a51282 0x1acc178840b085a 0x131435c82a5143e 0x14b40f4851a898b) (w 0x1b1426289ce943f 0x26440c8214898b 0x273e43781ed0a36 0x272635c89c90549)) (q (w 0x102a2e7c5cf052d 0x104c20c86b305e2 0x25244ec83b7139a 0xa9435a89c90d5e) (w 0x18ba4e4c6bf0d72 0x15944fa4a23844e 0x273e35c89ce93eb 0x145c28e81fd0a65))) (q (q (w 0x289e4df86c2944b 0x14dc33889cf13e9 0x286c35d87a50d86 0x131435c82a51392) (w 0x1abc17789e09393 0x11144518419139a 0xab43d149cf8d62 0x1ad450b86af0f47)) (q (w 0x12a43d282a5139e 0x11ac35d86bf0d86 0x1ac435c84c5144a 0x24dc4f549cf9392) (w 0x109c4a386b50d5e 0xbc420584130616 0xa944e489cf0d66 0x131626286bf0d72)))) (q (q (q (w 0x272611381110509 0x1162262c4c50d89 0xfd44ee49cf93ca 0x276c35d86b10a7e) (w 0x2776262852b0a36 0x1344208824d13c5 0x278e156879693c3 0x278417082f30d5e)) (q (w 0x14ac28d89f70d8a 0x276c358843f0a7e 0x1ad435f87a50d56 0xf5c4ee86b30b2e) (w 0x25ba4edc4c50d76 0x12a43d1496f8ae6 0xe36041838c8f47 0x24dc4eec3d313b1))) (q (q (w 0x5e412149499292 0xbd426649e589a2 0x1b0c29b89fc93d7 0x1b142b286bb13b6) (w 0x1aac11389c093fb 0x286e1c289d89383 0x16542b381ed0d51 0x1aa2514c53709ee)) (q (w 0x22042c1824d13ca 0x10ac26889e10822 0x28a435787cd05e6 0x78c36286ab13ee) (w 0x14dc26283d70a36 0x1acc35d89db0d86 0x203c23449e193fa 0xc7a407c3350682)))))) (q (q (q (q (q (w 0xa124f2c6bb09ee 0x49411388811106 0x11a4306862f01f2 0x279419a8341101e) (w 0x1aec15686bf0d56 0x1ad43cb86be901f 0xb8435782ad101e 0x27841c3840b0f9a)) (q (w 0x1aec4ed86c3098a 0x203e35889fd0d66 0x1abc36288831451 0xe141c1851b0f9a) (w 0x1b0c26286bb101e 0x203e4fe86b313b6 0x27624edc2f313a5 0x286c4f049e58706))) (q (q (w 0x1ad2407c4c5101e 0x24ec21f87cd084a 0x25244ee89e18d62 0x10f44ed86b293fb) (w 0x25244f089fd0d6a 0x1f32262c4c5101e 0x28040c5480f884a 0xb0417a840d049a)) (q (w 0xa7c1c3852b0f9e 0x252635c851d0a2e 0x1ae44a485971449 0x13144328475099a) (w 0x228c3f9494987ae 0x27643618803136e 0x145c29583850a3e 0xaf41d747f38d6a)))) (q (q (q (w 0x131423a87f293b7 0xa9c3cb47f39292 0x1abc35f86b90f9e 0x27842a889b693c3) (w 0x1fcc15282ef0a2e 0xb8435c89490d6a 0xf5c2628475099a 0x1fce29f89ee898b)) (q (w 0x1aec358853f1431 0x1b1435985651276 0x122429849499106 0x206624488188a63) (w 0x1e62299c4890a65 0x1214258479b8f36 0x12ce24284b28963 0x139a25ac4850969))) (q (q (w 0x121c27144e7890e 0x139624384e489c7 0x5fa1c3c3871191 0xa3c175417f825a) (w 0xba614782e885d7 0x14a20c0c12d0301 0x4bc0f245298902 0x51e095814683cb)) (q (w 0xd8a23fc47f09bd 0x4ac0a443638522 0xabe14682ae8293 0x11ba238c13108e1) (w 0x4c4239446f8262 0x11ce224896c8263 0x260a26fc093135d 0x9cc40b48c9887a))))) (q (q (q (q (w 0x20062218800902f 0x202a097c12f0b7d 0x10fc1d245bf90de 0xb8e14782e29017) (w 0xff24b3c27b12cd 0x110422d496d8aca 0x25de22789769307 0x3c24d0c43d1341)) (q (w 0x13ac24649af8886 0x271613989c493c3 0x22d0c5a10001 0x167c00045a38b46) (w 0x167e2d881328003 0x4ca2d8c5b30265 0x173414b41338b6a 0x13f62fa84fc852f))) (q (q (w 0x15022d9c6010a81 0x180c2f545418bfa 0x173630185d28b6b 0x16e22d6c6030b59) (w 0x180c2a045b98c06 0x174e30285d88a83 0x17b22d8c6050b61 0x17fc00045d98bfe)) (q (w 0x172e2ff85ca8003 0x16a214bc5f7052d 0x17a42d545a98bd2 0x17762f485dc8b57) (w 0x173a2d0c5e90b41 0x171c2de45cf8bd2 0x170e2e385c28b7b 0x11c22d1c5c70b45)))) (q (q (q (w 0xa4c23744718526 0x4c6149813088df 0x11ba238c47d08e1 0x11f4098446f88fa) (w 0x11ee241847a8263 0x20021c3c489070d 0x11244b7447d84f6 0x17a608589768b8f)) (q (w 0x25222f5c44b0fe5 0x1314152836706d2 0x112433845ed8d72 0x17de153832a8beb) (w 0x220c3d285651319 0x165c36286c30bea 0x165c51345fd8d66 0x256417884cd08d6))) (q (q (w 0xdac17886b1099a 0xa7c26283d70bfa 0x165c3e745ed8bda 0xa941b482f50582) (w 0x17fe161836c8bfb 0xa7c17885970f9e 0x133426286b90bfa 0x17b62f683d708ea)) (q (w 0x152a2fec4f10b29 0x165449d88151382 0x147c4fb84a90a6e 0x145c35586bf0d86) (w 0x13c423b85970a3a 0x15bc35c82a50d76 0x18062f686bd0d66 0x24ec29f89d10a31))))))) (q (q (q (q (q (q (w 0x18041b3837f0d62 0x13c423b86b30ade 0xa942f686bd0d76 0x21a42ca46018d72) (w 0x14dc4ec86ab13ee 0x14ac36286c30ac6 0xda428e8517070a 0x11dc35c82a50c02)) (q (w 0x17b435e86bb09e2 0x180e17283fc8c03 0x95412881990319 0x1fce11e84c08c0b) (w 0x100a400c25f1055 0x17d44c5481585ca 0x15bc2cb86c31106 0x1af435d84f10d66))) (q (q (w 0x24dc4fd49498bda 0x251a4b7c5370692 0x24dc2ca498d85da 0x14dc4b78883131a) (w 0x2894361856306d6 0xa7c4a485970d8a 0x13c423b86b90c02 0x18062f686bd0d76)) (q (w 0x253a4a4c5630b29 0xdfc28e494f86fa 0xb944b5496f8a32 0x27f6450859493a3) (w 0x19c2500c4f30b29 0xbe41954a1b81e6 0x28a64018594944f 0x1af4515c96b0d7d)))) (q (q (q (w 0xd9c4b486b2945b 0x24de3578937088e 0x28be1b483671275 0x10bc518c8810afd) (w 0x1b1426c85630826 0x28d6504896e9467 0x28ae35e8a2b0d89 0x1aa433880c112c1)) (q (w 0x11ac4b781e312be 0x1acc17288831456 0x28cc362856312d2 0xa9435586bf0d5e) (w 0x25862f686bd0d72 0x1afc515c46b12d5 0x200c1728a350d7a 0x165c1b483670d66))) (q (q (w 0x1abc36285631142 0x25842f686bd0d56 0x26e24b0c6b9054a 0x158c25f857b02f2) (w 0x147428d846b0a3e 0x136445086ab13ee 0x26e635f86bd0d8a 0x16524fbc2670b49)) (q (w 0x158c4ed88031372 0x165c45086bd0d8a 0x200c504851a9373 0x1aac4dc83d3070a) (w 0x1b142b185971142 0xb0419949b98d7a 0x1e4c44082869413 0x28de40189fa946b))))) (q (q (q (q (w 0x18044b089b906ce 0x165c45086b9054a 0x17b435e86c50ac6 0x1af4519893692c3) (w 0x10944ed893a926f 0x28ac3e749b98706 0x102c17082c11457 0x165c30086b91276)) (q (w 0x1afc2f686bd0d8a 0x24ec1e989da9277 0x258451789371372 0x18042f686ab0d7e) (w 0x250a49bc6b9054a 0x11ac3e7493b84c6 0xcd418f84bd054e 0x104c2188a3092c3))) (q (q (w 0x1e4c3de49b98ade 0x1ef609181250c5e 0x250a517c0f90d56 0x28bc4a1c6531102) (w 0x13644b089b908d2 0x165c35586bf0d86 0x180435c84f305ca 0x17b435e856f126e)) (q (w 0x20d451449619106 0x1aaa4dcc349060a 0x1b0c35587bd1286 0x13644dc846901f2) (w 0xd242cb86bf1142 0x180444189610d5e 0x17b435e856f126e 0x25860ad82189287)))) (q (q (q (w 0x27424dcc1750969 0x251c3574a3188d6 0x1f62519c2e105ca 0x11ac51287cf06b2) (w 0x1ac44018a3312d6 0x1aba519c6bf0d72 0x28e617082e5106a 0x1afc35c82c31455)) (q (w 0x18042318a390b2e 0x118c51985ed0d7a 0x24dc14f86010b2e 0x17b435e8943076e) (w 0x250e2d185e28c03 0x1532515c3590a35 0x3ec4ae4a33844e 0x28ee082895c9473))) (q (q (w 0x84a300c6010d89 0x228451b44998932 0x17b435e86c50ac6 0x97c06286a8946f) (w 0x28f645982850ca6 0x89c51e81050ce1 0x28941708836947b 0x136451b836b0816)) (q (w 0x1b1435f88a10ac6 0xa7c2f686bd0d72 0x24dc30086b3084e 0x18062b189fc8bdb) (w 0x28de05883590819 0x1aca2f6c5970bd9 0xb0c1da45f58bea 0x102c1768870947f)))))) (q (q (q (q (q (w 0x17d4213886906d6 0x141a2f6c9370bda 0x22042be493788da 0xd841714a418d56) (w 0xd862b5886685c7 0x10bc36284131481 0x148421286b30ad6 0x1ae415286c50d82)) (q (w 0x25b2433c6c30bda 0x165c4334a4185ca 0x2de05b83fe90cf 0x19c41e2808d0745) (w 0xd82521c1230c5e 0x15f21b0c671016a 0x29162b5841d04d2 0x14d435784ed13f5))) (q (q (w 0x17b436086bf0ad6 0x1aaa524c6c3148f 0x1b0c522c521148a 0x18bc04180de9497) (w 0xa24143822704ae 0x11443388109130e 0x11a41a8860d0d56 0x1e4c52586531106)) (q (w 0xa942348a4906a2 0x1b1435f88670d72 0x261e36185ed0d82 0x290c329841d06c1) (w 0x14d41ae86c5130e 0xd862f686c10d86 0x139a4c3c08901e1 0x292626a8a43833a)))) (q (q (q (w 0xc9c23c8a4b899a 0x26c2526c3af13b6 0x1aac10e89c1044e 0xa2408486709363) (w 0x220c52683811362 0x291c1a8860d0f26 0x219c35c82a508d2 0x1aac1b086b10d7e)) (q (w 0x16521b0c6c30bda 0x14d435789b189da 0x29143de86529383 0x1b141b080f91106) (w 0x17b436086c30d56 0x2241d943618d7e 0x15ac29a89fa8f7b 0x228436185ed0d82))) (q (q (w 0x78c3f8436186c2 0x27ee08c82888fe3 0x1aac1138535115d 0x1b1411388ae948b) (w 0xedc36185350d56 0xa941b083e50c5e 0xd862f686c10d72 0x17ca523c9ef0d75)) (q (w 0x6560ca847f0b9e 0x103a23fc35d13dd 0xd641cf45f385e6 0x29362b4859493df) (w 0x1b142b089c10d7d 0x11b435d49c18d86 0x1af423d8a2d0f9e 0x102c3e682e1064e))))) (q (q (q (q (w 0x2592527c6c10d72 0x24c0544a518ac2 0x295610e828894a7 0x424529c6ab14a6) (w 0x1e4c30686ab0ce2 0xe04433846906a2 0xf1431786b9054a 0x2966274859494af)) (q (w 0x29140848a530c5d 0x293c1c08a570ce2 0x27041a8860d0f26 0x1aac35f86b9054a) (w 0x17b436088830d8a 0x1acc43384690d86 0xd944ec49c186c2 0x1b0c29a89b0948b))) (q (q (w 0x1b042b086bf149f 0x1f344fe4a538bda 0x251a52bc5610a6a 0xbcc4fe4a5b8812) (w 0x1abc52b8a5b081e 0x1ac44e0846714a6 0xa943628561148a 0x1b0c29a88670d72)) (q (w 0xd8435985ed0d82 0x15b42ca44679106 0x1aac51e86c49383 0x40c4ae4a3d881a) (w 0xf9451e862e94a7 0x1acc441846706f6 0x219c35c82a506c2 0x291443443618d86)))) (q (q (q (w 0xf4c43443e58bea 0x1ae4152836107ca 0x137426d883086c3 0x119e4b286c287cb) (w 0x1afa26dc22713f5 0xd7435845f59362 0x219e04680f49063 0xaba4b2c53d0b29)) (q (w 0x16522eac5a30baa 0x2c420749b18a76 0x28f61798a4a93f7 0xffa1b0c59706c1) (w 0x392522c0b5083a 0x3c1da4a4b810a 0x1af41ac860294af 0x29762b584668c07))) (q (q (w 0xeba52fc35907f9 0x1e5c1fe82a706b2 0x298e1b883ae94c3 0x15e442683370329) (w 0x1b144f9852108b2 0xf2c35686b70d56 0x14d450086c3078e 0x21320cac6c3149e)) (q (w 0x1aac362852112e6 0x65636181950a6a 0x115a4b9c46b0a11 0x652527c6ab13e6) (w 0x8ac10a41959356 0x299e0ad84a494cb 0x29ae23a8a698586 0x13dc35d82c30f41))))))))) (q (q (q (q (q (q (q (q (w 0xedc1e7862f141a 0xec4535860294db 0x29b429b86bb012e 0x228c1e7862f0d8a) (w 0x65436086c3076e 0x180e4f986aa832b 0x28920cac195149d 0x11d42664a6b88ea)) (q (w 0x6564d5819494db 0xc8c18f802f0b45 0xe9403c83629357 0x26ac2f14a6f873e) (w 0xe7c1d2807906c6 0x1314162829680f3 0xe7c53783590bc2 0x178636086ad0d6e))) (q (q (w 0x1ae415283690989 0x29be15d87b28bc7 0x17d2538c1e312e5 0x13b435f4a739006) (w 0xc7c01782ea94eb 0xc240344a778646 0x268e04a89a294f3 0xdac51fc099147d)) (q (w 0x14dc29a86bb0d82 0x1acc53986c30bea 0xa9c1d94195832a 0x29f61b589d894f7) (w 0xeba53fc2f10bc5 0x97c2be4a81856e 0x29ac14d84c49507 0x148445e4a858d72)))) (q (q (q (w 0x1b042b086c4917b 0x139a544c195150f 0x13541eb819d0532 0x299a545c47514da) (w 0x2a2c17885e30576 0x1292546ca8908ea 0xaec4dc4a8f8576 0x2a4625284a10432)) (q (w 0x116a549c4a7136d 0x158c3624a95867a 0x6545468a978d7a 0x1aa42b386c4951b) (w 0x131414d85329533 0x146c23b84cb12ea 0x2a6420581ed12be 0x2a660ca8a89151a))) (q (q (w 0x94254dc81913d1 0x146c21d8387018a 0x13140f682990536 0x158c2b386bd0d52) (w 0x2a241c3c4510d8a 0xab44f781951532 0x6542c08a8d0d76 0x1aca546c8a30d62)) (q (w 0x654546899d933a 0x29b418289ea951b 0xb0c1d94a9988ea 0x2a7e15c83b2953b) (w 0x19c2550c2b90549 0xed404489a3135e 0x15c435e84c5059e 0x261c1da49a38162))))) (q (q (q (q (w 0x2c453e84c5059e 0x19c406286530202 0x1aa454b836b081a 0xdac53e840d1346) (w 0x261e54681951512 0x261c544836b070d 0x6544ce8a8d032a 0xa7c1b78914832b)) (q (w 0x75c1128816870f 0x2a141708a5e930f 0x28d4355499d9516 0x194c44089c89347) (w 0x1aac08989a29393 0x27e24d1c60d0ca6 0x27e635589a31392 0xa0a51ac7b30d75))) (q (q (w 0x14941f2822503ae 0xf962bf857d0a4e 0x29aa292ca2f13f1 0x27e635c8a8b080a) (w 0x268a52fc3b70a9d 0x288c52f4a8586aa 0xb5c2344a2387d2 0x26542074a8985b2)) (q (w 0x11a419a8a85018a 0x1aec15684a91446 0x1ac43618a8914de 0x17b42b386a90b06) (w 0x158c35e86ab0d7e 0x159435985610d82 0x1ad44018a730d8a 0x24c0564995832a)))) (q (q (q (w 0x3fc3384a23843a 0x18bc0148a231166 0x17b436289c91346 0x1aac214865308ba) (w 0x1acc36189951347 0x29cc2b086c10aca 0x1afc0ca86b50d8a 0x1ad429286c2932b)) (q (w 0x26564ca86bf032a 0x1b042b085350be9 0x298a511c6c30d8a 0x11a2537c29b056e) (w 0xadc4eb45258a4a 0xdac3c78a25054e 0xf6414d86c30d72 0x272c35949d78bda))) (q (q (w 0x288c35f84ed13ae 0x1b140ca86b5132a 0xadc04c83b293af 0x1b0c4eb85370d76) (w 0x265451185ed07b2 0x103a0cac1950d6a 0x7b4109499585ee 0x288e1ec8a2893af)) (q (w 0x1162514c2e50641 0x8741424a738846 0x10b421582a4950b 0x13541888a428857) (w 0xcf422c4a89899a 0x29dc2eb8850951b 0x278c1de82ad0602 0xde61bc833d09ee)))))) (q (q (q (q (q (w 0x175e35d853b1351 0x86c10c81f703dd 0x116a54bc15b1353 0xcf435f4aa3876e) (w 0xf7c1ea82a4954b 0x1354270818a87ab 0xedc3df4aa7899a 0x259627689648f7f)) (q (w 0x2a72554c4ad093d 0x1efc3588aab8132 0x1afc355833d12ca 0x1efe33886b50d82) (w 0x259620f83b908a9 0xf9e1f683e70549 0x175a556c08d135d 0x1e722ebc6c10f7e))) (q (q (w 0x102a3cec3830616 0x27407a47bf86de 0xedc4c1409d80b6 0x2ac65528454955f) (w 0x202a2ebca870bad 0x165c0ca4a87811a 0x27cc22c45d78bae 0x2ad6355833d1567)) (q (w 0x2ade36284190d7e 0xd8255cc0270159 0xb8a55dc29b053e 0x14ec23f42e386b6) (w 0x11fe23a89b686b7 0x2ac24dac9b50a31 0x13144c983b70832 0x1aec29f86b107be)))) (q (q (q (w 0x6542eb855708fe 0x131416883ae9327 0x29fc5454abd86d6 0x14fc35d8a7f895a) (w 0x1aea55fcabd0d62 0x29f4358853f08fe 0x264c55b86b3157e 0x175c35a81950d8a)) (q (w 0x2ade55b86b49327 0x2ac635a83b71561 0x2aba55fc089135d 0x18bc3388107154a) (w 0x17242384aa587c6 0xaa63ca896b0552 0x6522e4c09312c1 0xb844b54aaf8aae))) (q (q (w 0x2b0e35e840b1583 0x1454562c15b0425 0x156c4db846b1586 0x1ac429f86bb155e) (w 0x1acc5588413154a 0x175c35a8993156e 0x2a9636286bf032a 0xa92557cab30d55)) (q (w 0x104c2bf4ab18616 0x1aa4170825f0816 0x146c23581ed12d6 0x175c2a886ab0a2e) (w 0x2ace0ca86bf09b2 0x18bc35583c11385 0x126428c49c38466 0x91420989fa8933))))) (q (q (q (q (w 0x7b4354825f0afe 0x1544355849903c6 0xbf415482e11386 0x25945598369054a) (w 0x12b435f833d09b2 0x140435686b70d72 0xaa635d85d7032a 0x65224cc1ed04a1)) (q (w 0x56c25145519386 0xb843cb82a71387 0x1aec2c088d90816 0x1af426c86b10a7e) (w 0x143c4db48d98a3e 0xcf42a8855f11b2 0x1ac429f82a90d76 0x1b140ca85d714fa))) (q (q (w 0x2a9435f85810d7a 0x1ad44c98ab70d66 0xaa42b285f48553 0x1af42b18a008aa3) (w 0xdac1ef84c50beb 0x154435982a9032a 0x29b452348d98bae 0xf5c2f1835905e2)) (q (w 0x1af21ebc6b3098a 0x29d41eb89499292 0x15441db82a905b2 0xf5e46c86b10bae) (w 0xfb43178a870ce1 0x1ad44f783b7098a 0x1aec15683b70552 0x175c0ca83d708fe)))) (q (q (q (w 0x1e21ebc8d90d62 0xf5c2fa407992ca 0x16521ebc2a90d8a 0xab451a43ed8552) (w 0x29d41f644c5854e 0x176c1de85ca87db 0x12dc2628a770bc2 0x154628086ad0d6e)) (q (w 0x13142a884530bc1 0x43402644538a02 0x17bc22c85ab023e 0xc8c01789e10262) (w 0x1aac156833d13c6 0x29d42808a7f0d76 0x1acc55e86b1094e 0xde403c402f8d7a))) (q (q (w 0xcf401786bb055a 0x2af435886bf14fe 0x140434886ad0d6e 0x158c35e86b314ea) (w 0xd4033402f8d8a 0x1afc55a86b4809b 0x107c53a845280f3 0x1e453e86b10842)) (q (w 0x1b142b186bd0d66 0xf5c55b83ed005e 0x175c0ca86b50552 0x1e61b68516805f) (w 0xba154c1ed13d1 0x17da017c1950b2e 0x6561cf83fd05c2 0x28f4544829f0f7d))))))) (q (q (q (q (q (q (w 0xf5e15e849e86f3 0x1f321f6c35d073d 0xfc50d445386f6 0x1ad41db8a4e898b) (w 0x16ae0ce818a8aa3 0x12922ebc2bf0f6d 0x178615e83b30022 0xd142e585230a0d)) (q (w 0x174c2ec84fd08de 0xbfc01982e90bb6 0x1ab435b83fd07fe 0x2aac35d42e98ad6) (w 0x13f629e853b0d62 0x175a291c051065d 0x1abc4f986b5138e 0x1aac2a886b5005e))) (q (q (w 0x176629e887c8ba7 0x11622fac21d0abd 0x14f401789f305d2 0x1b1425b85d906ba) (w 0x176628f85f485d3 0x27f424582e90d55 0xba629e86c50ac2 0x14f417487a510f9)) (q (w 0x1ad435985d30d62 0xde2174c6c10d8a 0x148c306437985e6 0xbcc4f98459068e) (w 0x1aac35f802f0d5e 0x13f44fe89f3138e 0x1b14355856105d2 0xba62a886c10d6a)))) (q (q (q (w 0x13f600980090155 0xe7a2a8c42b081d 0xd740ca42af855e 0xac453141958d62) (w 0xe0c22945d38536 0x17d6159832a88a7 0x103a2fbc2f3128d 0x1ede17987cd14b6)) (q (w 0x213246cc2bd0f8d 0xc9c205484d8a42 0x25961ac83b4864f 0x264e0ea81d70b49) (w 0xcc2097c1f1025d 0x278616089c780a2 0x17e62e785f90a51 0x25c4f7c2bf0765))) (q (q (w 0x293c35a49f387c6 0x286e04c89809403 0x1af251ac2f31515 0xcd455746018c02) (w 0xb045334a478bae 0x148a52dc475149f 0x17bc238896b05c2 0xd1c1a1860d0b9e)) (q (w 0x1ab435b8aaf066a 0xee41de848b0a02 0x1abc1db8a470d62 0x296c35e86c5005e) (w 0x148e01786af0d7e 0x1ac22e7c52b0a2d 0x1aec1db853f148e 0x296e15a8330948f))))) (q (q (q (q (w 0x178a531c051069e 0x144531832f0696 0x291c50c45e385e6 0x273a531c02f0d5e) (w 0x1acc2f1860d068e 0x148c35f8a630aca 0x1ad41748a010d8a 0x291c4a4802f0d5e)) (q (w 0x1abc36285230f4a 0x280417486b5005e 0x148e17787aa85d3 0x17f22f1c2ef0655) (w 0x25b22fec6bd0ac6 0xc144a247ab85c2 0x252629f89f4928b 0x15942ca899d0f49))) (q (q (w 0x1f9446c496d8d8a 0x26c246cc2bd094a 0x1eda4cec8a10ac2 0x106435984130fca) (w 0xbc35786b505d2 0x267446c86ba8fcb 0xbc35787e508f6 0x28f23f2c6c10d6a)) (q (w 0x2c54e8479154e 0x103c06282bf0666 0x178435d48d985e6 0xedc46c847b133a) (w 0x108c32984130fca 0xba436284190d66 0x1b0401786af0d6a 0x22b40288a088bc3)))) (q (q (q (w 0xbcc1bc87bf08f2 0x1ac429e89fd0f6e 0x104c01786af0bc2 0x1ad417484190d66) (w 0x178636286c10ac2 0x1edc19a845b0d69 0xbc35782e90826 0x19c455f89328f7f)) (q (w 0x104c1b5840d0162 0x1acc2f0802f0d5e 0x1ad417486c50832 0x10643df86b28fcb) (w 0x236635a82e90d8a 0xa9425682b51385 0x103c20682ed06d2 0x1314199499d8d72))) (q (q (w 0x2c4160896b05c2 0x1aec527846b133a 0x1acc20988030a7e 0x1ad417486c50832) (w 0x1ac42f0802f0d5e 0x236435e86bf0fca 0x56c16084a2898b 0x13143df860091b3)) (q (w 0x1ad436284190d66 0x2c426344c585d2 0x14fc1cb86bb133a 0x28b2263c02f0d5e) (w 0x1b1420782e105e6 0x27f2300c02f0d5e 0x159c01786af146a 0x11c430080c50d52)))))) (q (q (q (q (q (w 0x108c32985010916 0x1ad436284190d66 0x17f2300c2e90826 0x1abc362840f05e6) (w 0x9840f245fd805e 0x168c0168249048e 0x170c078808f01e6 0x31435486710ace)) (q (w 0x180435d85fd0162 0x174442885b5098e 0x1ac426288a3077a 0x194c2f085010fca) (w 0x108c20f84210d66 0x1ab435b86c50832 0xba420986b50d22 0xba61bd837084c3))) (q (q (w 0x131624f82d90f9d 0xa92263c2b31551 0x180c13045b5861a 0xd741d142618d6a) (w 0xaf441884028b87 0x15ac197833105c2 0x17f61ae87d88bc3 0xa9c15e83f713bd)) (q (w 0x6522f0c3310bc2 0x2aec41c8813057a 0x14d42b283b70d72 0x26ec02885970d86) (w 0xedc2cb86c30a42 0x1ae455d883908d2 0x98401786af024a 0x18064b68a26832b)))) (q (q (q (w 0xa641ec82cf1006 0x1b140ca86c10bda 0x2aec41c84690b2e 0xbc35781250d72) (w 0x26ea0cac6b304c2 0x1b0429085350bc2 0x20e440982cf0bda 0x1ae401786af1576)) (q (w 0xedc13085970d86 0x1b14359819500a2 0x1ae455d883908d2 0x98401786af024a) (w 0x263c1678360832b 0x11a40ca80511026 0x49435c8abb1072 0x656130802f0d5e))) (q (q (w 0xac43d287fd0b29 0xbc35788130566 0x1442b282610b2e 0x10c41b0802f0d5e) (w 0x9840ca84290d66 0x266c19541958d8a 0x20d417788a08bc3 0x2aec41c892f14a2)) (q (w 0x1b0c35c802f0d5e 0x11ea301c2610b2e 0xa643e7832b05de 0x17f629a85010bfa) (w 0x17f44b88a330c5d 0xedc4dd86030d62 0xbc3578abb1072 0x148429a86ab0d72))))) (q (q (q (q (w 0x17f613085970d86 0x98455d88390bc1 0x159435c802f0d5e 0x165c52e45e18d66) (w 0xacc2f0460384c2 0x1ac41ae86030f4a 0x104c21883610ba6 0x20e428085fd08d2)) (q (w 0x1ae401786af1576 0x18ba2f0c6b304c2 0x17b436183e909b6 0xa6430044db84c2) (w 0x175c40184690826 0x1aac47d86b309b6 0x178436085ed0c1a 0x2aec41c81950d8a))) (q (q (w 0x165c01786af0d72 0xacc50c45fd84c2 0x136c2eb88030bfa 0x20e42f086c10bda) (w 0x1ae401786af1576 0x1aac0ca88fb0c1a 0x1acc2b282610b2e 0x1b0c35f8a2f0d8a)) (q (w 0x119a0cac2610b2e 0x1af42b188a10b2e 0x288c130446784c2 0x136c517846889b7) (w 0x158c23386c10bda 0x10a43db86bd1142 0x165c35f86c3032a 0x1abc1308abb1072)))) (q (q (q (w 0x65636286b9005e 0x194c359841d0af9 0x65435588810ac2 0x9842cb86c30a42) (w 0xacc23c44678d8a 0x109c1958a8906c2 0x119c4fe87b705e6 0x15842cb86c30a6a)) (q (w 0x98455d88390a02 0x1b1435c802f0d5e 0x11ac4ac89be8567 0x18ba1b0c9f9147a) (w 0x17b40ca83e91392 0x1b0c35582b30d82 0x14921f4c2610b2e 0x1abc55d88390872))) (q (q (w 0x17b414c86b9005e 0x1b0c35f82b30d82 0xfa40ca82610b2e 0x119e158878e832b) (w 0x2aec41c83610f6d 0x165c36182990d72 0xfa40ca84670d62 0xacc36082610bda)) (q (w 0x200c4fe802f0d5e 0x1abc1f4819508ce 0xacc36085ed005e 0x268a0cac2610b2e) (w 0x1af435987b708c2 0x1b0c0ca85630aca 0xacc36085970d7e 0x1abc1308abb1072)))))))) (q (q (q (q (q (q (q (w 0xbe36286b9005e 0x12fa0cac1e30425 0x5c425a426182f2 0xc2401d42b385b2) (w 0xfa623a87ce86c3 0xeca233c1790365 0x2a8c1d844db87ba 0x62412a45258882)) (q (w 0x17f600881c48bc3 0x1f52300c47509a9 0x24cc15f83b306f6 0x18360ec82868c07) (w 0x10fe1e0843f08b5 0xa1a2cec5630b39 0x2f42d1469183a2 0x99414246a98172))) (q (q (w 0x2fc2d046af8442 0x10bc15246b38176 0x87c14246b58862 0x73409946b784b2) (w 0x14ec4e046b98396 0x94c0fc82548d77 0xe141bd85168d7b 0x1afe02781c4870b)) (q (w 0xdb2361c18904a5 0xe0c48946c586f6 0x71446881c68f6f 0x1f3e18182f88f7f) (w 0x1f66267830705e9 0x2403447e589aa 0x11562c284549007 0x20c653684751491)))) (q (q (q (w 0x7022a6c58d0a99 0x170a440c1c3001a 0xb9420045c38a7a 0x1b440f687549147) (w 0xeca468c5670ac2 0x237a489c2190ab6 0x23a24acc5b7057e 0xc34268868902f2)) (q (w 0x182c47582a508f6 0xdac1b2881d094a 0x2c006805100aa 0xaf4199803f13a6) (w 0x224c2c78593106a 0x110c40388df0b6e 0x133440e85b491d3 0x1fa416d481d92aa))) (q (q (w 0x193c08a8219043a 0x1a240e985bf018a 0x14402a860b11d6 0x164c199803f001a) (w 0x11e440e88ed0b1e 0x24cc1b288e906d6 0x237c4038443057e 0x14322dfc8930b6e)) (q (w 0x23a62c2858b127a 0x251c3ce85bf081d 0x16dc44982bf0766 0x16fe33f880711be) (w 0x2641da8921064d 0x224c152836511be 0xd2c1a788070b6e 0x5f425f432791be))))) (q (q (q (q (w 0xafc028832c9243 0x263e15f89c692db 0xc9e46f85b7064e 0x16da4cdc1430369) (w 0x16dc1da899d8132 0x268e46f85b7057e 0x16142c588cd0a0d 0x1ebc2ec85069363)) (q (w 0xf5416b82db023e 0x17662c2858b054a 0x237c199800b0b7d 0x224c2ec82ed0b7f) (w 0xc9c305867f11be 0xdac345836506b2 0xc9e34485b7100e 0x237c4b582e10655))) (q (q (w 0x23b434789b1064e 0xdac345888f0d12 0x268c1ac85b7100e 0xc9e46f85b7057e) (w 0x6744ac88ab12a9 0xdac23c84cd09aa 0x238440388df0b6e 0xc9c47089d30bb3)) (q (w 0xc9e24588df0b6e 0x16fe46f82bf0b7d 0x15223d7c0110765 0xedc1ea868d119a) (w 0x127c25284a70f5e 0x224c2c5868b08f6 0x16dc1938685057a 0x237c40382ed11c2)))) (q (q (q (w 0xdac4ce89808a93 0xc9c34288070a92 0x16dc2df85b711be 0x1d541ac88e8864f) (w 0x201c2db836b0a93 0x223c19384431346 0xdac2458479103a 0x1f54204800d0756)) (q (w 0xea4449880706ca 0x16fe46f89a30b6e 0x129423d846709a1 0x23ac3c885bf0e9e) (w 0x1540068051061a 0xcac01f82d5054a 0x163c2c984090faa 0xc9c22188df1126))) (q (q (w 0xea4403836506d6 0x103a233c9a30b6e 0x12922dfc80711c2 0x237c44987d5001a) (w 0x16dc1d4880706ca 0xeac2a4481d9346 0x11ec40e888b111e 0x16dc40389a306d6)) (q (w 0xc9c22184670b7e 0x237c44987d5001a 0x16dc1d4880706ca 0xc9c22187531346) (w 0x16dc3e583b288cf 0x237c15f88df08ce 0x26741d945498b6e 0xd9417682a50562)))))) (q (q (q (q (q (w 0x119c2db88931346 0x119e46f88070a92 0x5e40be81e311b5 0x14446f45498a1a) (w 0x162c2a488e68b7f 0x101c3aa83590b0a 0x176444788ed08ce 0x268c1b583270886)) (q (w 0x23ac44585b7100e 0xcaa203c5bf007e 0x119c20288df12b2 0x1d4a195c8071346) (w 0x237c202879f080e 0xd94233830b054a 0xcac19384431126 0x101e2db88071346))) (q (q (w 0x164c203899b05cd 0x1043a987910b1e 0xa941a7861911d6 0x268c1b284670616) (w 0xcac44988070b6e 0xc9e193844311be 0xc9c203c0550665 0xcac18582a50562)) (q (w 0x268c1b28467080a 0x224c2db88df100e 0xba617483b2864f 0x1044207837d1561) (w 0x63a166c2cd0657 0x1f3c1984405826a 0x119e41183308887 0x14722a4c36b0a39)))) (q (q (q (w 0x16de1b5851703fa 0x20022dfc1931195 0x55c10c45d983b2 0x97c12886cc8f23) (w 0x47431d47cb84ae 0x24cc1bd83b28f9f 0xb842614807857e 0x208e2c98286903b)) (q (w 0x16ae26a85ab0999 0x1252445c2bd0949 0xb34197488f854e 0xadc15242cd8666) (w 0x22ae18583569127 0x120c24283d70eb9 0x243423389809197 0xea43ea4467857a))) (q (q (w 0x72440048db86f6 0x23860be824291bf 0x26a2473c1a709cd 0x3c25248e9801a) (w 0x7440d948eb801a 0x256600984a491db 0x13024cdc1430361 0x50c0ca499d85c2)) (q (w 0xdba0cac1b10486 0x50c49e49a386fa 0x16142c58936927b 0x26c62cb8326926f) (w 0x14224ddc24d0435 0xc1c26a49bf88da 0x12c3054307899e 0x1043094045808a))))) (q (q (q (q (w 0x3d2022c0450cf2 0x268437449c18096 0x19d408586109387 0xbc448849c78dd6) (w 0x1a2405986689223 0x239c12949c98db6 0x157a473c307099e 0x265a4e7c2d505ae)) (q (w 0x12c33a49978ace 0x1d9c0a049df8dca 0x27f636a814093f3 0x504500c1831101) (w 0x8ac4418a198d06 0x288e4238673045e 0x28b613481130515 0x31433e835d0a15))) (q (q (w 0x161c2908a2d0c9e 0xdf41b8450b8b1a 0x142c26d867a945b 0x1a2c007868f0b32) (w 0x182c0f181ed038e 0x76c12781550126 0x8cc346821d032e 0x19cc51181c90cea)) (q (w 0x502285c883108e 0x142c1294a2f8d06 0x288c5178197033e 0x211c339822f0456) (w 0x288e1a08a288a17 0x152a519c41d0b39 0x16340f6868b119a 0x60c0a04a358d1a)))) (q (q (q (w 0x2462524c6ef148f 0x25cc4754a5d8b1a 0x25ce52e86f1038e 0x1bd252ec6ef0281) (w 0x82437b852112e6 0x161c12781e303da 0x8cc37c821d0b1a 0x220c42386c71492)) (q (w 0x9dc37d822b045e 0x24c10d49738a16 0x16445114a6382aa 0x25bc40c4a238b26) (w 0x67c44048198a32 0x292452e897314eb 0x8bc28582770d8e 0x142e42388830456))) (q (q (w 0x5a4b9c4190b39 0x11d42524a7f8582 0x1bc415686e69517 0x2a9623a84a09547) (w 0x702554c1ff049d 0xdb2557c16d02d2 0x940534ab186fa 0x71c0c287be9567)) (q (w 0x2aa60fb8aa8956b 0x2ade0b68169037d 0xcfe19f83470e39 0x106e20c841b0cdd) (w 0x1bd255dc155038d 0xf3c31d4abd903e 0x7dc10d4abf8e8e 0xec42aa85169587))))))) (q (q (q (q (q (q (w 0x16942f884708aab 0x10444a082f6958f 0x2b260aa821a85ef 0xba600782e914ad) (w 0x106c32e84230e91 0x23de47b871e8837 0x19c037830f0079 0x1f960c487e49597)) (q (w 0x10e2515c51f1455 0x229a566c2990536 0x16743a1441b8836 0x1536466854c914f) (w 0x1a1a567c46b097d 0x5640e24ad189b2 0x1afa56ac8eb15a7 0x2b5e0c18a2f029a))) (q (q (w 0x2b5e56b804f0385 0xa9256cc04f037d 0x17f256dc35306aa 0xb2c00d45fd8016) (w 0x4d40c78aae8037 0xb2e2c2845a831f 0x2da514c4471451 0x5f440e40b78ae6)) (q (w 0x2b76172867c903b 0x123256fc0c50819 0x3143394ae18a76 0x2b8e134825f0c9e) (w 0x15740ba82d90969 0x6cc01582468abb 0x2b960be84f50ae2 0x1282573c4190cf9)))) (q (q (q (w 0x5d410c4ae9895e 0xa7c2ff8a2495d7 0xb043418aed85ea 0x21bc4c24aef88ea) (w 0x2bac51781850ce2 0xda428b852f10f2 0x215c57782f1054a 0x5400989b7107e)) (q (w 0x11d434182c30576 0xa92297c2c10cf2 0x11d434182f112a2 0x14bc12682bb15da) (w 0x14be16084750d06 0xaec15282f106d9 0x14bc28e896f0586 0x12d2297c4750d06))) (q (q (w 0x133c27389b7026a 0x11d429783070576 0x19c640c82148a5f 0x21be23a836d1449) (w 0xb0c437829f1061 0x139a437c52f0d06 0xf0c2e54985853e 0x29dc1cf85db0776)) (q (w 0xd64035860b0682 0x216425a8a2502e2 0xbf418a830d0d12 0x23ac0048985054a) (w 0x19ec41f8857136e 0x12dc34086770d06 0x1a341608679054e 0x14bc26a8a6d033a))))) (q (q (q (q (w 0xb0c43783f508ea 0x156410c406b8576 0x4c23a89b70577 0x299a035c06b002a) (w 0xcba035c06b08ea 0x14c19743bb85e6 0x159c34743c386a2 0xb5c25a452f8ce6)) (q (w 0xefc1e2863c8b97 0x192c1e087568d03 0xf3c31c46818d02 0x21be34087350e4e) (w 0x261631b83c10e21 0x299e32483c10ea9 0x1a2a575c1ef0425 0x14d43428aed80d6))) (q (q (w 0x5ac0e24aef8a6e 0x47c33f416b82e2 0x912406c80d0c16 0x2022131c2630166) (w 0xf643db480989ea 0x1b161d586c48f6f 0x271a50ec4851439 0x58c00d49c7901a)) (q (w 0x58e22285c28037 0x29122e1c0991591 0x11243ff4a458892 0xd6e223835a8fff) (w 0x1ada1f6c53d07d9 0x110454a46b784e6 0x24862b88920952b 0x28924adc58712b5)))) (q (q (q (w 0x159c49d4a25912e 0x22f62b488bc9277 0x2a1a240c4810bf1 0x9d447645f98782) (w 0x2a1e08b89a691db 0x100a52bc00b14ad 0x10f422c4af1888a 0x2bd613a81b295e7)) (q (w 0x219a139c273132d 0x112c1cf4867889a 0x2bde13a87e8932f 0x65257cc44f0b29) (w 0x1594522419584f2 0x9ee13d87fe84f3 0x2a321f6c44507d9 0x13d449044458882))) (q (q (w 0x248627788ec8fff 0x2932522c56314b1 0x14cc28c4a4d8a7a 0x5544d44a8d92de) (w 0x2bf617983c295f7 0x128a4dec4eb1379 0xbcc1664aff8026 0x2c060aa81c4859b)) (q (w 0x1de24cbc2ad132d 0x12d2581c723055a 0x862582c4a1151e 0x163440f4b078016) (w 0x2c2e184803c9613 0x62c2674b0d80da 0x18641a08714961f 0x2bc61ae8af09623)))))) (q (q (q (q (w 0x233a589c8cd0f75 0x20443424b1580aa 0x139a58bc2a7055a 0x50258cc4cf060e) (w 0x58c3934b1b8ed6 0x1cda58ec7550e72 0x204258fc7330a42 0x25c10a4b2191f2)) (q (w 0x2c960f688189647 0x275c546815308ed 0x10c44974b2783da 0x1d9c290876e9653) (w 0x120c0a04b2b8ed6 0x2cbe0f38140965b 0x1432298c37f0a61 0x14843c14b3188da))) (q (q (w 0x5e44ce4b338f0e 0x2cd60c48880933b 0x103a59bc36b0a2d 0x9a42ce4b39818a) (w 0x94c1368b2e9677 0x13c0e34b3d84aa 0x2d060098218967f 0x8525a1c9e713ad)) (q (w 0x2d160088151165e 0x28bc597822d0425 0x217c23d4b478d06 0xc8415382e1094a) (w 0x71c0d1803f0646 0x164c2c881830382 0xcf42cb867e9693 0x67c3f38b490d12)))) (q (q (w 0x19cc0c181570382 0x15433c4b49908e 0x28bc0c188751692 0x211c3398231045a) (w 0x2d2e02a81c69693 0x2b8c1454b4d8306 0x4643478a230cfa 0x86410e850b0c56)) (q (w 0x19d426786870016 0x94c01f86790c16 0xa2e0c18b4d038e 0x19cc44185fd120d) (w 0x17f410d4a23908e 0x19cc0c18683165e 0x571c883108e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(13,1188999232510689289),(23,95663820357678),(34,113259361722383),(38,53199119357155448965939336),(53,133606435250206),(60,9003105606939157643476),(78,15620234283016632912183898308027228174),(91,3468402267056396263453),(151,34458075464564892649193490),(152,194621209395299),(153,14905419600110310195234),(163,161631296618535),(164,161635054714919),(177,517963990832963606),(181,128104850071694),(191,10994736874783114616842),(192,10994736881380184383498),(199,1053944579802652841),(202,455598810753072131985264468010),(242,1378164161628233746),(304,6309335972843594014818),(305,37783433147766762685849629),(313,562985691509047338),(316,562999986703556637),(317,409860003831472142),(325,2631795579926961203944897438975410899794657310),(331,14794739153262386675778),(340,16308986040),(343,6612357715470792692375182931247176),(345,136355079987377),(349,136904835383446),(357,553996086386753568),(358,8670996655768945770638),(365,778304),(369,284756435538809092576119423010),(371,127007620407462),(372,1089990971020722319),(373,12175328519691929477130),(379,1053962723422486682),(387,129207784546474),(403,1835103),(404,1116994424494465176),(405,8412701700842472407194),(415,113256207884305),(429,4243215057748501389391),(432,111611974123661),(433,12470512453668838203410),(444,8929282601847367581903),(450,133605831155925),(451,8929282601297611768013),(454,73752592536779443454320793),(470,16710893632),(477,1058466322915647630),(481,1013423729169260689),(490,1121521666105204940),(491,1044962122311327951),(498,1393962652810086960464033542832548501860614178),(499,1121521666105114777),(500,74962366992199753001402566),(502,517963990832963654),(514,128655344099497),(515,113813011087535),(525,123159933321309),(533,1026942225773822109),(538,123160135155868),(539,4169401061505165950993),(543,436896997979717657),(545,8634058125027915120782),(546,508960090381475872),(553,1058466323519676623),(554,553996086655254608),(563,8523422700980246069390),(567,194620672491619),(568,194621209362531),(569,409860003831472150),(571,15705358563),(572,16242229475),(573,16242262243),(574,3579078213603831308302),(575,133606435258599),(576,297140974714950986839901093940),(585,36574359983911165934223398),(588,133603280773274),(600,136355080093864),(601,128108541313192),(602,136355079848104),(610,9150625517433354133702),(611,1121523315976560841),(621,1013428126947156118),(623,1384601),(625,15906717900),(626,15906717868),(627,15906472108),(638,972886933268275348),(645,12416393279),(657,1058459725644046478),(658,64987511112390551941013536),(660,13724918087124272185396),(663,12483256350),(664,134706416476340),(665,136355885252788),(672,14352107386729908715606),(676,1094498968963571890),(678,74957865446135186430820382),(680,8412701696994047139994),(682,75264598406562216347639958),(686,15638143161),(717,1751936541212688394),(718,563012083009683516),(719,14315123789751604543522),(720,1823994135250616330),(721,1842008533760098314),(722,15089887040847405711394),(724,3318025),(725,1058470170803519662),(726,3186967),(728,14499591230488700059682),(729,15053083661530871677014),(730,1067478470241165512),(731,1094498968963571893),(732,3186983),(734,3350827),(735,2028404386888390116774549011972106),(737,14429864111),(739,414381198463688735),(740,15503655065),(741,136355079921832),(742,3187015),(743,1121529913046376658),(744,15052993570294320398402),(745,8929206035155875651785),(746,252563344724350999822212415498),(747,118761685909711),(748,4612194960923368357905),(750,3318091),(752,1058448728716075162),(753,1058460275534569670),(756,3579024168757156331537),(757,463919145969926223),(758,1094498417932353582),(761,1058466873409659034),(762,1040445877025063113),(763,129207314809039),(764,4353868498392762802201),(766,11812593815),(767,1040451374918820039),(768,1094503917571096746),(769,1026938926433222798),(770,1053945129088696474),(774,4169256928723025002513),(824,1117026313418719382),(832,1117015863091470423),(840,4169256928723025125408),(852,15089733922307694649371),(855,4612230989720588820512),(857,14942272563556993196059),(858,1026944424931295389),(859,292766414929133593),(860,122105197422654854925770786),(861,4243246589543365197883),(862,102816485294234),(863,96768768655505),(865,1058449279075868826),(866,119861331779735),(967,1094495120471548102),(968,127005942472854),(969,95667176218673),(970,4169387543009098809414),(971,508960089509019718),(972,126457662546031),(973,1035906536960811024),(974,125359158403281),(975,113813011112078),(976,118761685827737),(977,36574175502955781330493519),(978,15436464239),(979,2398355983548618637329),(980,74961444434258654094958614),(981,7489941095562720534610),(982,932357836364963985),(983,118761685827751),(984,8264979067335235330075),(985,1094503917638443206),(986,118761685827727),(987,8412728729038447386839),(988,1026940026482163865),(989,544999334170386520),(990,118761685827607),(991,1053944579131490446),(992,3468280637427441385486),(993,1035907085978312785),(994,79171347423262),(995,114363102445735),(996,4501537040870480265278),(997,64684099083895969310842941),(998,1058466873409683663),(999,8043465016613079097377),(1000,1094495670428688586),(1001,1026944424931451080),(1002,8412692695292820635790),(1003,1026937277300465809),(1004,8670987648019868508330),(1005,1058448728514674830),(1006,129205167054990),(1007,133603213639830),(1008,12349464726),(1009,12349464729),(1010,8670987648019868377263),(1011,133603280773290),(1012,4169256928722756689952),(1013,114363101986887),(1014,1058439924568932382),(1015,4464634545523806445655),(1016,12348448791),(1017,302090619030650835145106874395),(1018,4169401061505165893649),(1019,128657491705979),(1020,126458199482487),(1021,15435948139),(1022,136354878636151),(1023,486447590205251631),(1024,562985691509030944),(1025,7674741838959682371724),(1026,127006882021545),(1027,118211795869846),(1028,3947882487389555646478),(1029,4353868498943659786262),(1030,123154966519841),(1031,8670983144970466771151),(1032,127558852591791),(1033,1013423728900579470),(1034,36876185524866361928048666),(1035,562985691509096496),(1036,1117026313418776754),(1037,34156212980577554080808998),(1038,61357486846451205206925359),(1039,4464643552723061112888),(1040,7490080713748104462364),(1041,427877702755024928),(1042,127558852821167),(1043,292766964349403167),(1044,6235720156976914792584),(1045,292766965087731744),(1046,14631485535),(1047,119859250683962),(1048,1094503917571113162),(1049,8412728729038447321295),(1050,1040449725382910154),(1051,8375371309099063795786),(1052,1026944424327389391),(1053,3948031106177258872846),(1054,14362312799),(1055,14362984543),(1056,247613398103517356855681761290),(1057,6604483851631446155290),(1058,136353804157047),(1059,516155),(1060,127005539819670),(1061,1117015867252465760),(1062,563016481593065532),(1063,963869287847886934),(1064,14315123807345938333762),(1065,98967590600828),(1066,1117010367815278650),(1067,136353804115998),(1068,13825335326),(1069,133606032556210),(1070,1058448728581857446),(1071,1062978718233223343),(1072,136355683164224),(1073,133055269232704),(1074,1094504467595583658),(1075,3210012709596625575950),(1076,117659421892654),(1077,15369683039),(1078,102266258841646),(1079,1117015867252736089),(1080,113261375381550),(1081,15704383518),(1082,127005338452110),(1083,126457662529566),(1084,12013494302),(1085,85766269542459),(1086,4612217506412718964798),(1087,15100477504),(1088,11812593834),(1089,1425471),(1090,136354072559711),(1091,136353267253343),(1092,136353804124255),(1093,1040455773166624934),(1094,1089999759597133854),(1095,7342335626572483805222),(1096,116560246309013),(1097,8523422700980582056135),(1098,66196252509633430609363084),(1099,16309330130),(1100,15704383591),(1101,133055269232743),(1102,103366643851434),(1103,8265118739953760731278),(1104,15704899695),(1105,36876185524866912287842330),(1106,1053965469784858720),(1107,8043343424920832655420),(1108,129206173802669),(1109,1008927826593251472),(1110,123159598211216),(1111,4612231018861204013112),(1112,127007553347726),(1113,4611978786491785805853),(1114,120406858686539),(1115,4464643554371254550553),(1116,37783433377478385054007338),(1117,7933032288087505485960),(1118,4612231017211802509404),(1119,65289669010057027776749704),(1120,37783433377478385053810730),(1121,113812742193233),(1122,102816753819802),(1123,33249407921889691792883726),(1124,563003285842771994),(1125,125908511481958),(1126,136347294523422),(1127,114363102060686),(1128,1008904731211292768),(1129,1008927826727501980),(1130,797172872333688864),(1131,36876480744837932821069866),(1132,15571149007),(1133,8412692696942356586638),(1134,1058466322848465038),(1135,797205857883873312),(1136,36876185380734129878220847),(1137,96218408665131),(1138,1058448728581857422),(1139,1058470169796755610),(1140,133053390438543),(1141,15503999119),(1142,4169459592354651783182),(1143,103915594293390),(1144,7785075503138874343474),(1145,1094495670428672202),(1146,62870599741574576577020040),(1147,1089984367642452046),(1148,1049405241550372920),(1149,95667175825457),(1150,4464643547774184783897),(1151,79169199677487),(1152,4464621029226829250616),(1153,6309335972843594014794),(1154,1013423728900710542),(1155,133603213492374),(1156,37783433413511580656353362),(1157,4464643553821565911096),(1158,1040449725315760270),(1159,1013426478417297472),(1160,1058469622188712090),(1161,1121514518004154518),(1162,1058469622188753101),(1163,702630265642000443),(1164,4464643554372999766072),(1165,118211594215574),(1166,14430126247),(1167,1026942225639637192),(1168,508942495175229454),(1169,114363102478503),(1170,118761685573782),(1171,118211594494102),(1172,133603213525146),(1173,99517681959056),(1174,1013428127954157718),(1175,1026944424662982860),(1176,11141300281),(1177,118211594543254),(1178,6457135137304368775310),(1179,4280162597888548659282),(1180,1017922378577788992),(1181,563009333156601885),(1182,10066747431),(1183,569489294552019764384471973930),(1184,120410617782426),(1185,1526756559844163594),(1186,1026942225236975816),(1187,13960339658),(1188,37782990610574173048127519),(1189,1094495120471548054),(1190,1026938926232289433),(1191,133605831188693),(1192,1094498968963555482),(1193,4538191809097435963421),(1194,1058466322915647686),(1195,71032804631087402479902918),(1196,127008760971415),(1197,553960348433203222),(1198,3210012709596625584153),(1199,133605831098555),(1200,15503655062),(1201,37783433278374451018612767),(1202,118210788769875),(1203,3209999198797743497241),(1204,8634067138824709456076),(1205,563012083009732682),(1206,968388282987135121),(1207,133605831123122),(1208,1026944424662892697),(1209,4612194984015663161404),(1210,134702725243050),(1211,2914864804417272758289),(1212,3468253615829677219862),(1213,68916704768358342830153928),(1214,5756068777307792465944),(1215,936845490254913676),(1216,1040449725517127830),(1217,436897547735916576),(1218,7896134288640320413774),(1219,4612231016109069262889),(1220,7969889744139572134036),(1221,4501550550020094935102),(1222,120410483581133),(1223,118211460325521),(1224,134156727894203),(1225,123616834470152191827386402),(1226,8634067138824441004186),(1227,4353895520541424107599),(1228,28412671639259001760432145),(1229,6161707950666083065898),(1230,7490148276539950465131),(1231,3579091737048439660576),(1232,563003285842886688),(1233,133055739773139),(1234,130306021105866),(1235,4612122919274195189789),(1236,133053390569622),(1237,8295777903114884582873340615868434),(1238,5718882510104550432793),(1239,3578947591070816616470),(1240,2039903),(1241,4612217503662865891387),(1242,9187573047676185755798),(1243,15571149026),(1244,136355079848121),(1245,842267149703798934),(1246,544997684231815238),(1247,36876591452328371157786674),(1248,28412671625756449282711574),(1249,8043343419423005868064),(1250,4612122903329330626585),(1251,15033565217),(1252,102265051283483),(1253,4612217503662866128958),(1254,4169401061505434845263),(1255,1121530461661241528),(1256,4612194984015730270287),(1257,118211594543306),(1258,7342349137371433066594),(1259,133603213639846),(1260,14497276114),(1261,1040450275608510671),(1262,123709488275666),(1263,113253993013263),(1264,127007553347729),(1265,4169428084752130891850),(1266,121510465020114),(1267,12349489319),(1268,1507506),(1269,8707921672962785788108),(1270,136904701657257),(1271,118761685901462),(1272,36875705900513246224801823),(1273,136903627759769),(1274,4612217503662664564767),(1275,1012672734756945604285477224482),(1276,1089970077414260850),(1277,120960977551387),(1278,837768498281513018),(1279,97318121816214),(1280,102816149790893),(1281,127558852821161),(1282,136905506963637),(1283,127008761307302),(1284,127007486197902),(1285,13356122278),(1286,4612217503663067455550),(1287,36875595084923220812709919),(1288,136900338983062),(1289,7674566194725924225164),(1290,129206576603341),(1291,8670996659067816632520),(1292,6899893028269067665438),(1293,127008023134415),(1294,128108541313191),(1295,136905506832565),(1296,16711565465),(1297,1094471477614862366),(1298,1117026313418997970),(1299,8634058125577939419334),(1300,4058765631409378418702),(1301,133602609111123),(1302,133055739805907),(1303,98967590600734),(1304,8375384821547146109007),(1305,4612194984015260254237),(1306,74960300704592088336367646),(1307,120960976576539),(1308,3210012709046735552537),(1309,3210026236888182112281),(1310,1058470171944542412),(1311,15503909074),(1312,37782879889577884168896591),(1313,15906472107),(1314,4612217505313006010430),(1315,8412557569709665771688),(1316,6899893027719043416128),(1317,544757697290793403921059741836),(1318,4243246591742388658238),(1319,15503999183),(1320,4612231017211601076286),(1321,3210012709046534217745),(1322,833201669352587296),(1323,14430126223),(1324,4501537040870748700734),(1325,114363102470286),(1326,98967590600768),(1327,977347647512576056),(1328,35893516906349038996672578884435828810),(1329,11946811545),(1330,99517748945046),(1331,8929233021562488823895),(1332,15503999191),(1333,74962366992199753001500882),(1334,1094504467595583690),(1335,8929264583050610270409),(1336,8375628020875564843123),(1337,4612122919273658318877),(1338,103915594293418),(1339,6693467548053696636604553487810630),(1340,62871706699349633019265160),(1341,118761685434439),(1342,133605361385687),(1343,8523328098446211137672),(1344,1040450275608510665),(1345,4612235521359776063547),(1346,833201669352685600),(1347,4612122919274195460125),(1348,129207784677578),(1349,1094503917571063974),(1350,1117026313418735794),(1351,127008761258150),(1352,1117019716348854422),(1353,15503999081),(1354,508960090113040416),(1355,133056410632342),(1356,73450951463264434129682638),(1357,136355885252786),(1358,127008090284182),(1359,118761685852310),(1360,1026938926769209543),(1361,1035945567341568064),(1362,1094503917638443174),(1363,8670987640872774353070),(1364,102816753819818),(1365,15503917271),(1366,29319661138364354112208921),(1367,101716571013289),(1368,121510666354899),(1369,7969898751338826875028),(1370,837765749569536142),(1371,833262149740863630),(1372,65288783422205408773849233),(1373,11745443982),(1374,4464643547224496144440),(1375,9150566928848098377817),(1376,914299451417124962),(1377,101716973633686),(1378,15503655090),(1379,282281160255261575416230772770),(1380,11946811542),(1381,53199082463666751791022216),(1382,121510666248348),(1383,8375371309099063795754),(1384,1053911039865626654),(1385,127005405601934),(1386,127008761053359),(1387,6899893028269067477022),(1388,792729753094504593),(1389,1026944424327389329),(1390,981843547941068830),(1391,990912328639144093),(1392,4243246590093725286470),(1393,6494024121852159844382),(1394,32341053341204886864650251),(1395,981853444753825822),(1396,1121523315976249510),(1397,1089973376754548902),(1398,129208119345182),(1399,129200737411102),(1400,4501523517975896342554),(1401,436899747497377824),(1402,4058576456583313965070),(1403,508942495779250208),(1404,4501537039219601948703),(1405,133053390643350),(1406,8670983144970063831185),(1407,127558852329623),(1408,11812593806),(1409,1035941172315086919),(1410,1117019716348870822),(1411,12349390991),(1412,4464621029226359283768),(1413,111611974221965),(1414,515044415822092257841722302606),(1415,8707921672960638042284),(1416,8265069165717538734161),(1417,74957865446148933010784286),(1418,114363102257303),(1419,8560077427970079776798),(1420,129207784276138),(1421,1116991675178483832),(1422,73148277209932459902959638),(1423,1089988765688963158),(1424,69822771781594486984605752),(1425,118209849475225),(1426,1117026313418793145),(1427,74962366987671961165267113),(1428,8412728729038313152669),(1429,136355684065397),(1430,124806650757288),(1431,1026923531391565992),(1432,36876591447820373215297586),(1433,133049028092016),(1434,129205167063215),(1435,1099011914909573335),(1436,990912328102273181),(1437,4612194984015327404061),(1438,8412557564211637756058),(1439,96218677297297),(1440,13356171430),(1441,133603213639858),(1442,1026923531727110311),(1443,9187320816406950625310),(1444,9187518981937849425950),(1445,113811198918822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563737,get4 s2563737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c33e835905ed 0x164c2c68b1706b6 0x211c33988830312 0x2594286435b8cf2) (w 0x170c0e281e3001e 0x16342c385fd02aa 0x8742a645939106 0x80c28c454d8d1a)) (q (w 0x52c0ab8a2f08ee 0x60c0c481ed1446 0x259642386731106 0x52c517822d0a99) (w 0x220c42386730306 0xedc44783b29447 0x834342888d1446 0x16442c6814302ae))) (q (q (w 0x220c42386730312 0x22342c9488f8a02 0x11ec0e288eb0d0a 0x211c3398189111e) (w 0x2d1a2c9c5011106 0x223e42386730462 0x17f410d824d06b5 0x2b8c1e2817500aa)) (q (w 0x23ac342888f0d1a 0x142c3158183038a 0x19cc0c4850108f6 0x164c33d8883108e) (w 0x1a341e2854c86b7 0xd6c0a58a2f045a 0x220c42386730306 0x164c33d850b0c56)))) (q (q (q (w 0x153640f868886b7 0xec41da82cf123d 0x223e45b867a8b27 0x7fc517818314e9) (w 0x22de44188470ce6 0x76c104828b0d11 0x286412781c90346 0x8e43f38b4908f2)) (q (w 0x211c339813b0306 0xa2e45b88830a16 0x1a2c46685c3111d 0x8742c68477164a) (w 0x624346850b0c56 0x223e44188470ce6 0x19ec40883c511f1 0x55c10d85c30026))) (q (q (w 0x19cc2c6824f111e 0x142c315821d108e 0x58a447c68d1106 0x8b444748f9878a) (w 0x22dc1458b2f145e 0xa2e42386730d06 0x7044b2835b0d15 0xa2c441816d02d2)) (q (w 0xd6e16184a28517 0xcb2447c00d160d 0x2aec44148b7856a 0x133a48fc28b111e) (w 0x27a24b2cb190346 0xa2c4238673049a 0x5ac5974a19923e 0x1a0c0aa888f0426))))) (q (q (q (q (w 0x19cc44181830516 0xbda0b5c91f108e 0x157c33e8597113e 0x143428f835906ba) (w 0xa2c2c685870a12 0x247c42386730312 0x89c51a4a199432 0x1a2450c868d0952)) (q (w 0x26400981dd0cf6 0x8640e281e3165e 0x22340aa888f0426 0x18ac0b588250d0a) (w 0x19d414586830fc6 0x62423d868b0306 0x247c42386731106 0x1f8e0ab821282d7))) (q (q (w 0x211c33982a902d5 0x54c597416b8516 0x15f2145c2150432 0x1a1248fc3ff1456) (w 0xab433c4a1989d6 0x1a2c03586869447 0x2aa45578b2c9457 0x8b41188b2c946b)) (q (w 0x5d4009828a95c7 0x2c1e0a984a1094a 0x50258bc5970c95 0xe7407a4b478c82) (w 0x1d7c0a0439d8b1a 0x2d3638b81409693 0x1dc25a7c847048d 0xba5a8c4f909ea)))) (q (q (q (w 0x211c404486d90da 0x238642388e09013 0x15c40be84f50981 0x1c54172873896a7) (w 0x2d5e2b8824696ab 0x19e25acc2e50b8d 0x1b325adc4470892 0x2d763188673011a)) (q (w 0x2d7e08181070c31 0x5025b0c8470365 0x1d740a04b638e9a 0x5f40208b6096cb) (w 0x164c2064b6189ea 0x1e3a2c9c36b1282 0xc924a0c2d105b2 0x211c4d94b67889e))) (q (q (w 0x6c401685be9367 0x211c1224b69836a 0x2db6049821896d7 0x26425b7c5670eb1) (w 0x1f9a5b8cb250aa6 0x10244544b73830e 0x146c0c3824f04aa 0x2dc42cc855315c6)) (q (w 0x2dbc36888d10552 0x15843aa85650e72 0x22a63ac85630ea2 0x234651a819f0381) (w 0x16942f88131091d 0x2dd6082828496df 0x5fa5bbcb450431 0x211c12182450062)))))) (q (q (q (q (q (w 0x2de618a84e682ff 0x1f025bdc04b0e29 0x9dc0b54b7d8082 0x2e0613e816a96ff) (w 0x16525c1c8470b29 0x1e4c37a4b85864e 0x205c379479391fe 0x13d438d48ff8f02)) (q (w 0x5b40ef4b8789f6 0x1ffe26c87fe9713 0x1b4034816f03bd 0x190c082868482df) (w 0xab427b83229717 0xca609d8328971b 0x163412c82210505 0x6a40d1806c971f))) (q (q (w 0x4d40a18b049723 0x2e4e0bc818b0362 0x2e56193886f08b5 0x9ea0a6c14d0389) (w 0x10433d4b97807e 0xcbc1a88b998c2a 0xfc2ca831d0e22 0x1cc4373892104ea)) (q (w 0xc7624587f905c2 0x1b34490cb710551 0x2e125cec8471737 0xc7624587f9063a) (w 0xc723fcc81913d1 0x11ac39b8563173a 0x11b439984bb0972 0x1694293854a863b)))) (q (q (q (w 0x12e628081310be2 0x1ca425c8b1f0a95 0x7b43fc44b98d32 0x1ccc5cec6cd0ff3) (w 0x1cdc5cfc5610ace 0x2e8e086867a9743 0x147c58f89910d99 0x159c59a86cc974b)) (q (w 0xbcc3924ba78e6e 0x2eae5d182869753 0x2e824fbc26513ed 0xd4c4c64ba188d6) (w 0x20fc0848a3d0c2a 0x22025d6c67b105a 0x1b345d7c18912ca 0x6244b24bb184be))) (q (q (w 0x25962b38ba70d9a 0x1ff43e48bad0b31 0x122c3978731050e 0x2eb43e44bb388d6) (w 0x166424587fd0512 0x2b41838970975b 0x8645bb8007030e 0x89c31c81230126)) (q (w 0x1b3432d8bad043a 0x1cdc12f82690b32 0x1cbc235872b1766 0x2dde5d087350e62) (w 0x1cdc39a87fd0971 0x20b41bc883e8973 0x11ac5d6c5951743 0x4c4280872f0ffa))))) (q (q (q (q (w 0x12e411089930be2 0x13ac25481d503ae 0x1ca434c87350916 0x1ac45d38b770e62) (w 0x1cbc5bb81c903a2 0x1cda25cc6e70e62 0x264458f496592ca 0x9d43734b778a3e)) (q (w 0x211c3668baf0d62 0x12e6235872f0972 0x1cdc40b8ba50a95 0x914074867a974b) (w 0x147c28c80e983c6 0x91612f88010af6 0x87412282a90d99 0x1cdc39a8595174a))) (q (q (w 0xb8448181c2974b 0x291441f83c300a6 0x76430a84d90ac6 0x122c3fe8ba50392) (w 0x158c39a84a909e2 0x240e2cc873709b2 0xc74260817d1739 0x13c423589030d62)) (q (w 0x158c39a846d0e66 0x1b9c25c873709b2 0x12e64c985fa863b 0xaa22fdcba30511) (w 0xc743984b9d843a 0x2e9e5bf86e6863b 0x226c43e431d863a 0xb40c04bb38e66)))) (q (q (q (w 0x6065d18800805b 0x23245d44bb58e6e 0x165c1938bb29753 0xc7439884eb0e6e) (w 0x1b342fd821d0552 0x165c39386e7176a 0x7c40bf4bb5863a 0x4c42f885bd1326)) (q (w 0x159c2758b848263 0x1ac42cb8baf0d9a 0x1cdc3988bb503a2 0x11ac397831d0dce) (w 0x5fc29d813082ff 0x2e8c3668567050a 0x7543588bb1175e 0x1ca43978bb503a2))) (q (q (w 0x165c393846b0d32 0xc7439887370dce 0x76c0ee884e8263 0x7c62cb8b8482ff) (w 0x108420f81f50901 0x158c2ce857b050a 0x107c2e8499389b2 0x12e42944b858842)) (q (w 0x11642bd841f03ea 0x12e41a289928973 0x1a6439486ff050a 0x12e65d184d90ac6) (w 0x2ed425c825f1735 0x11ac098846d0e66 0x165c39383270a86 0xc7439887370dce))))))) (q (q (q (q (q (q (w 0x18e2098c6e716fe 0x89c3c8831d8126 0x4c43968817043a 0x12e636685970e6a) (w 0x14a62cb8b93099d 0x8842d2817b0329 0x13bc40b8987043a 0x159c12f84b90d62)) (q (w 0x17c434c87290d9a 0x1cd4398813108de 0x24c145417b8b2e 0x88431c85a50322) (w 0x1ca410e8225044e 0x17c439686990e56 0x165c39a813108de 0x6c401681b4832b))) (q (q (w 0x16940ae8b050286 0x654141826504ce 0x8ec5d786b109de 0x11ac34c872902f6) (w 0x17c42de872f0e5a 0x165c398813108de 0x5761e5899e805b 0x18e20bdc1810e4d)) (q (w 0x169411181818b92 0x874143826504ce 0x2e8c34c87290bf6 0x14d43fc8732832b) (w 0x65439343cb8e6a 0x11bc2f8872d005a 0x744398402d8262 0x12e62808aea88df)))) (q (q (q (w 0x4c4396846b15a9 0x16f423786b08b7b 0x1cc2016c02d0392 0x11be2cb832714b2) (w 0x15ec2908527158d 0x158c26c81d503ae 0x264e0ac8a068b7b 0x16524cfc56308dd)) (q (w 0x9162bd8b1f048a 0x13a412f856308d6 0xb44cf873509b2 0x2c1420281c0940f) (w 0x267c2de8734880b 0x1a643948731140e 0x1b3412f802d0262 0x11ac5bb857a8b7b))) (q (q (w 0x16f44cf87350ac6 0x2c1a503c02d09b2 0x29660ab8b05026a 0x1e42503ca070e61) (w 0x11ac5bb4b078bfa 0xa04549854a9727 0x267c39a8b9308d6 0x1cb401685bd140e)) (q (w 0x20c1b7454b8262 0x31456f850101be 0x48c2f8882d08e2 0x89c11286390b4a) (w 0x15e4209854b0512 0x13642cc86990e52 0x1cc427485630b2a 0x196c4cf87351726))))) (q (q (q (q (w 0xb412b826504d2 0x16f450382670262 0x152e0a481b08247 0x20b417084291671) (w 0x22040bc85950982 0x13a426c81d10d62 0x267c2b187310b32 0xb42de82690cb6)) (q (w 0x48e50381230392 0x55c58281710809 0x7d45634405904a 0x75c142857b0a06) (w 0x1c9c5d18bab03aa 0x1a6439484050b2e 0x12dc098872d08d6 0x1cc426c81230ac6))) (q (q (w 0x7d6366825f005a 0x141403d85a30b65 0x150c572824316ae 0x158c09886990dfe) (w 0x5f40e8825f0246 0x15142bd4405805a 0x1cd4282c2830983 0x7d435881d1080a)) (q (w 0x48c2b186cd04be 0x7d6016873109b2 0x147c28189910e65 0x2674129440588d6) (w 0x106439280c5081e 0x196c20285790826 0x1c9c5d5825704d2 0x48c2c485630b2e)))) (q (q (q (w 0xb4398840589b2 0x1564109450383ea 0x27b44128157165e 0x140c0e488810306) (w 0x1cb4235872b14b2 0xb2098c1f50262 0x1ac40e881f5080a 0x7d41e587310262)) (q (w 0x2c1a016c12308d6 0x55c582817102ea 0xb439b4123904a 0xa1a016cba70dce) (w 0x1c9c5d187371762 0x238c25f41318b2e 0x55c4ac82ba83eb 0x248444d4405904a))) (q (q (w 0x1cb440086cd148a 0x2e8c098872f080a 0x165c19387270e6e 0x84c40c8ba08263) (w 0x90c24781e30286 0x133c0bc802d0b2a 0x1cb425484eb0ffa 0x25945d887350246)) (q (w 0x10165d786cd0262 0x135c5d28b1f0af5 0x1ff45d88965080a 0x48c39684a909d6) (w 0x1c92202c1310e6a 0xfec17084130816 0x24dc4b588bd06b2 0x240c3998b1f0b2a)))))) (q (q (q (q (q (w 0xb4202872f0ac6 0x48c39684eb0ffa 0x4c637381310e6a 0x1cda18ec31d0431) (w 0x200439b41318262 0x94c062882c87f7 0x196c2ca84bf02f2 0xa0c202c25704d2)) (q (w 0x2eca281c8170d9a 0x6c42a5814313ae 0x1c922d9c59f0b72 0xb8405880c51192) (w 0x165c39384d511ce 0x6c40b085b28b7b 0x1a6439485bd02f2 0x196c10e8597064e))) (q (q (w 0x99413482670d9a 0x2e8c2fd82871002 0x1ac427785970e4e 0x874113831c8b67) (w 0x5e40d881430506 0x1cd427784d7099e 0x13bc2b38244863b 0x2eb2122c31d0e6a)) (q (w 0x1b343fc87330ac2 0x16cc35884ef048a 0x1b343fc8bac848b 0x1ac4277824504be) (w 0x1412122c5b3173e 0x1ac4277852909ae 0x97c3fe8b9f0e6a 0x16cc12283cb0d9a)))) (q (q (q (w 0x4c437385b30b32 0xc7606285f2848b 0xf2e416883f0852 0x15ea122c2450e5d) (w 0x2ddc20284d90ac6 0x1cd401687ff0d9a 0x13bc2b184d903e2 0x91409886b10dce)) (q (w 0x1294160871083e3 0x1c94396815b05ca 0x1f9c32d80c51136 0xa1c12b826904a6) (w 0xb44b584bf02f2 0xfec36684d90ac6 0x13bc2cb87271746 0x7b44ba8a8c87f7))) (q (q (w 0x12fc36681791322 0x158c277802d0ffe 0x1cd429a873309b2 0x1ac437381f107f6) (w 0x4c639b82450262 0x7c62cf85b90a95 0x1f6a122c8010d99 0x2e8c12243fb80aa)) (q (w 0x101610e8282848b 0x2c7c28481e30426 0x1c9c2cb87350a53 0xb439b825f048a) (w 0x13ac39681570b06 0x55c1fd86cd0e66 0x13b4396871108ea 0xaa2122c72f09d6))))) (q (q (q (q (w 0x22040cf854b95c6 0x1ccc36681890fce 0xc9c2ca85610ace 0x14a439945b38b2e) (w 0x159c016847502ae 0x84a294c73704be 0x2004141821d01d2 0x1cb4254848f0286)) (q (w 0x97c2ca852901d3 0x16cc39a802d0ace 0xfec41f45298e6e 0xfea2dcc15707f7) (w 0x1cb4254848f0286 0x1cd401685950b72 0xaa21fdc7370b66 0x1f9c440819f146a))) (q (q (w 0x6241fd85610e66 0x91439b85290d9a 0x196a122c6b10e5e 0x10642118725063a) (w 0x95c141431d8826 0x108e062865a87f7 0xf2e13483cb0cb5 0x91609882450dcd)) (q (w 0x50c0da80eb0cf5 0x2004141821d0426 0x1ccc58f850903c6 0xc9c2cb8735005a) (w 0x1cdc12f84ef0b2a 0x3ac23a80e881d7 0x1cd439b802d04be 0x13bc2ca83270b2e)))) (q (q (q (w 0x3ae10e8ac481d3 0xa0a1e5c3cb064d 0x2c7c28481e301d6 0x1cd4016873308f2) (w 0x1b341e583270b2e 0x10144eb40eb8e6e 0x1cb4254848f0286 0x1b341e580eb08ea)) (q (w 0xc9c2cb873501d2 0x1cdc277802d0b2a 0x9a421187ca81d3 0x3ac5ce828281d7) (w 0x1ccc39286cd03da 0x3a42b085650ace 0x3a609886e70e6e 0x2bda075c21d0b91))) (q (q (w 0x3a412243cb843a 0x165c0bd40e98e5e 0x1ccc29a873502f7 0x1c441648a76848b) (w 0x1064210831d170a 0x1ca437f845b08b2 0x2e8c0ca85df0e5e 0x1b3439a85970e4e)) (q (w 0x94c0588ba8832b 0x95c4a382e10996 0xcd419e8711050e 0x2e8c12286cd032a) (w 0x14d439a85970e4e 0x162c2c4873308f2 0x5ec3fe41958e5e 0x5ee397819508ea)))))))) (q (q (q (q (q (q (q (w 0x5ec3668b9d0511 0x1ff42cb87271746 0x1cdc397819508ea 0x3a609886e701d2) (w 0x1364274802d0a05 0x89c0c0417b8ac6 0x11bc39a817b043a 0x12dc23b86e70ac6)) (q (w 0x5ee39b813101d2 0x151439385970e69 0xa1c40b857b1746 0x1cdc2c084d904be) (w 0x55c02987be8303 0x6060c086cc832b 0x1f9c12b85810a09 0xfc50442458e6a))) (q (q (w 0x19ec17280f30e22 0x196c05880c50e4a 0xa1c12b826904a6 0x9142cb87271746) (w 0x136417084bf02f2 0x11ec274802d12d6 0x162c2c084b708ee 0x3a40bd81810e6e)) (q (w 0x1afa016c1310dce 0x87458340e982ae 0x1afa098c1c9050a 0x76430a81c902aa) (w 0x1b9c01681d10d62 0x5ee27489b2805b 0xbcc51e89a50999 0x91602a87be8303)))) (q (q (q (w 0x2c0218ec0551601 0x15141424405911e 0x108c2c0857c8847 0x2dfc01687308847) (w 0x2f42cd402d8dce 0x123e0a78ae888df 0x211c14244bf88ea 0x162445c450384be)) (q (w 0x14744b7836c8a53 0x16ce0588b6a8a8b 0x26322dcc03f0389 0x159c5b545bd8692) (w 0x211c13145df84be 0x22ac19742638ace 0x74440045f18f3e 0x11be05c846e8be7))) (q (q (w 0x12c0db45fb8b3e 0x1a6602385a08c73 0x159c20c80c1123d 0x159c42380c11086) (w 0x65c0d184d08d63 0x90c03d812e8d7f 0x21d203dc847048e 0x211c35d412f82f2)) (q (w 0x1aee29a87328487 0x280a394c8d50381 0xedc54a47cb82ea 0x7e40ff82129087) (w 0x22e6025827a9157 0x22f641c83690f99 0x1fee3fd88990ee1 0x22663be84f30e3d))))) (q (q (q (q (w 0x238e2b185650e81 0x1d12481c9c30df5 0x14f43c449218ac2 0x87446a49378a72) (w 0x9540cc827091ab 0xd0c240425184a2 0x42d780c28903 0x16be2b2891e8187)) (q (w 0x247e1468291074d 0x209a4acc1cf15e9 0x1545694827839e 0x1a240358a1892cb) (w 0x1384268496f90e6 0x24862b2892092eb 0x26362b185610ef9 0x25d24cec189167d))) (q (q (w 0x277c07a499f830e 0x1d0a4d2c675005e 0x13a438e49c389d2 0xcf43104a0389e6) (w 0x1e2a19fc33f0c26 0x248649087490ad6 0x70a503c4af0945 0x28660c18a0983b6)) (q (w 0x2aa0a6c1dd0299 0xffa013c027046e 0xe4622b80f10722 0x115c07883f70745) (w 0x13ec277871c87ef 0x2a4e20c8af294b3 0x2b1631384190c2d 0x1e1a563cae70d1d)))) (q (q (q (w 0xe42569c66904d2 0x2daa1c8c0c10ae6 0x159c3a44ae583c6 0x2ba60a98aea95cf) (w 0x200412381af04f5 0x6be2b980c104be 0xa24123c1431261 0x9ec3744af3836a)) (q (w 0x2bd6363867513be 0x275a0d8c1610361 0x9dc1444b0182a6 0xbfc2004b1f821a) (w 0x29fa59fc41708b2 0x74049805102b6 0xa143f48ad294ff 0x1e9423a88a08fd3))) (q (q (w 0x1e1c2b386da95a7 0x2dde01b80dc96af 0x2d825c9c0810149 0x15cc5734b61839e) (w 0x2e6e29a871e95cf 0x2c8a55cc22f1571 0x6ba5cfc22b03d2 0x1fc45b541af84ee)) (q (w 0x24dc35d87348fe3 0x1cd64cd82188d77 0xffa5d0c15b08ed 0x1de2171c40105c6) (w 0x158c3bd44018832 0x15bc3c04ba38f0e 0x1d0a471c8e30e92 0x28ba5d2c7870aca)))))) (q (q (q (q (q (w 0x1c725d3c26d04d6 0x11125d4c71b09b2 0x14f43ba4bab822e 0xa1a396c89b0e5a) (w 0x14dc342489b84ea 0x69406e4bad8d1a 0x40432b41a584de 0x283e0be8a0e8203)) (q (w 0x1e025d8c1970281 0xefc4054bb38ad2 0x15c4339480b855a 0x440534bb58d0e) (w 0x2ee62b386d8976f 0x2eee2b885630dc1 0x2ef636d817d0ef5 0x2efe34385630d1d))) (q (q (w 0x2f06365804b0ce5 0x20ba5e1c56d0d15 0x15cc33e482f95ce 0x121c5874ae78ce6) (w 0x27f42b38852978b 0x15b42b3878a978f 0x1b842b086dc9793 0x159430b4bc99792)) (q (w 0x2f362b2873e9797 0x1c825e5cbcb0c4d 0x47437a4bcf8a72 0x41c3194bd18c8e) (w 0x4743154bd3821a 0x2341fb4bd5821a 0x1d8c0a043f78782 0x219e025886697af)))) (q (q (q (w 0x502451c56f1145 0xf3c36f4bd98e7a 0x18040ce8a6c879f 0xf3e1e7863097b7) (w 0x1cda5eec2f9116d 0x213a5efc64d0782 0x640504be18a72 0x42c08d862a97c7)) (q (w 0x182c08386068237 0x2f3c388411b8236 0x1c9429f873e8e23 0x1cdc29f8778979f) (w 0x2f9e1e0864297cb 0x2fa63a385390e49 0x2fae33685390cb5 0x2fb639885390f09))) (q (q (w 0x15fa575c8ab15d5 0x2125d4c7231752 0x2fbe06d80e10712 0x16aa5dccbbb1771) (w 0x2c4834bf185e6 0x26345d9878a97e7 0x2eec5dc8780931b 0x246e48d82189767)) (q (w 0x1d225ddc4190889 0x2b125fac6e10182 0x13141d94ac58082 0x1b5c29b86de97ef) (w 0x2fee028860297f3 0x10430b80c10c1d 0xfca5fec0f501e2 0x56c4834bff853e))))) (q (q (q (q (w 0x14dc3ba4c018132 0x14ec3c44c038a6a 0x188c29a8624980b 0x1e1c5288782980f) (w 0xaf44658bf69813 0x1b840be878097ef 0x30362e583309817 0x2ba25fbc48b17ed)) (q (w 0x26845ec4ae9826e 0x300c6028776981f 0x3046242849e980b 0x1e12604cc090f09) (w 0x30563c18c138a6a 0x1dca5cdcb9b0e41 0x30663c18c178a76 0x306e38c853b0e3d))) (q (q (w 0x307638f85610e45 0x2d3a60fc2bd0765 0x15cc3894c2182fa 0x2645fb4c238d96) (w 0x2dcc23b8b24984b 0x1dec59989be984f 0x11cc32e49bf8f06 0xd7c0614b3392f2)) (q (w 0x54c0b884a08187 0x30a62b0885286bf 0x19ea615c6630281 0x14dc3ae4c2d8a7a) (w 0x191c1e08730985f 0x1dcc29f87309863 0x199429f865a9867 0x18c41e086cc986b)))) (q (q (q (w 0x18a41e0865a986f 0x138c1868b908cb7 0xdac52b44e389ca 0x2de1ac80b689cb) (w 0x1e4a5bcc1a916f1 0x211c1244793835a 0x112e2258b8c8493 0x5721cec58b0739)) (q (w 0x9d43d3415d8882 0x23862b888e08883 0x2df2413c109104d 0x15bc5074b7d8212) (w 0x2e3613a8282941f 0x153a4e0c44f1381 0x4dc593454f8a6e 0x276081809c964f))) (q (q (w 0x235a4dfc537137d 0x15ac17148d789e2 0x10f621e86b085c7 0x228a358c4750a2d) (w 0x9f443348a3888e 0x283e4238a0e9723 0x108a61cc27d1381 0x2e8c4df44238b1a)) (q (w 0x235e2b488d6937f 0x1eea171c44705c5 0x26fc3b9444791ee 0xa7c4ca49bf8f0a) (w 0xbde17b836f06fa 0x18924cac19d0281 0x2c6a30ac6150a72 0x288c3424be197c2))))))) (q (q (q (q (q (q (w 0x18941e286069447 0x256e058895a9877 0x30f636b82ad0d95 0x30fe33d853d0d15) (w 0x19f430b81030c75 0x310e08186089883 0x310a4bec97d0c55 0x112a621c97d01f6)) (q (w 0x247c37f4c458682 0x21760a5885c923f 0x1b42623c1571609 0x1c72366c6cd077e) (w 0x1e663cc877309ee 0x1dd2624c5210c99 0x1c52625c77d09e2 0x1e1a626c74f09ee))) (q (q (w 0xa9c3de4c4f8ac2 0x245449789d88f7b 0x2c44bb4c5186d6 0x3156025880898a7) (w 0x30e2540ca810549 0x253c5124c578112 0x316e279871898b3 0x25f4327810f0c15)) (q (w 0x13ac36b410f9886 0x13ac3a7497d8db6 0x5344fe4c438ea6 0x2f0e5e1867298bb) (w 0x1b7a62fc56d0db5 0x1b3436f4c618ada 0x23c60f188f08d9b 0x98224ac93d0929)))) (q (q (q (w 0x2643ef426188d6 0x24f62ae84a28fbf 0x318e3c284eb0eed 0x19d2632c22715ed) (w 0x18c25eacbd317aa 0x1ba2633c6c7023a 0x24c457b4c698ade 0x16542a38af69263)) (q (w 0xefc1d8802c8a8f 0x40433a4c6b876e 0x31b60f182488203 0x13fe22d84ff0511) (w 0x31be36385730dd1 0x193a27fc4ff0b29 0x4060808117021a 0x31c6372810d0cf1))) (q (q (w 0x31ce378810d0d09 0x1bcc37488150dc9 0x31d60868c6e902b 0x31de37884f10de5) (w 0x2a0a211c25f0845 0x1b92541c4190a42 0x108c3bc4c799546 0x108e5fc85370de2)) (q (w 0x30f23b8cc5b0ee1 0x1b1a61ecb030ace 0x1c6a62dc84716fe 0x1dc63b884f109ee) (w 0x1cfa62dcc5b0b29 0x100629b84230802 0x12c211c5670e45 0x2b9a63dc52f1782))))) (q (q (q (q (w 0x253c2194ae798ea 0x1a0c08686ee98eb 0x10f612f843c98fb 0x1cba63fc2e116cd) (w 0x2552640c687089a 0x1c4a641c2f30656 0x2d6e5ad867d089e 0x2d3a45ec8bd0775)) (q (w 0x5f42c2883d04be 0x208e0e88822990b 0x1bc03481a103bd 0x182c315801d09be) (w 0x208c07c81130222 0xb3423b89511072 0xc9c063864f04ba 0x19cc16d886910d6))) (q (q (w 0xb4226883f0d12 0x20e452d82a484bb 0x321405889510b7a 0x10a445e8c8108ee) (w 0x19cc435832704ba 0x21a4016844d107e 0x1ffc41e425d85b6 0x1294035846b1902)) (q (w 0x1a2412e815b0582 0x11343398869107e 0xb0423c425d805a 0x16f617988dd0b56) (w 0x11b434487ff0d1d 0x3204226868b0d0a 0x9742de847b149e 0x20fc016844d0ce6)))) (q (q (q (w 0xdec1b7425d90d2 0x117c28a87cc86df 0xc9c17989550b56 0x16f441d8c808b7b) (w 0xb43c9844d0ce6 0x2c00789a90436 0x97401f800d00a2 0x27fa12ec83f10d2)) (q (w 0x2bf446e81e10026 0x1540e28ab50f7e 0x20fc193825d02aa 0x163c1c98ae084bb) (w 0x1a2c44688cd0f76 0x1a2434284a90ff2 0x222423b802d089a 0x20121c9c25d1362))) (q (q (w 0x11ec2e5844d83da 0xb0425284a31162 0x9744d8839302b6 0x23ac1c9458f907e) (w 0x34005890708f6 0x223a12ec25d0b1e 0x128c46e85cb02ea 0x28f423c815b0582)) (q (w 0x20cc41c87cd06d2 0x97417989470692 0x26c4193886b107e 0x2cdc1e9853284bb) (w 0x26c41938a7d0b6e 0x23a4196439384ba 0x2cac3dd453385da 0x24bc3b5875d0ec6)))))) (q (q (q (q (q (w 0x14ca2c7c3b7064e 0xe4c4d8858f0692 0xafc1d9832708ee 0x912299c25d0132) (w 0x113c38b45b782aa 0xd9455045bd8d06 0xc9c49789d90766 0x1a24632862a9047)) (q (w 0x113c223871c9077 0x113c38c44479076 0x2c4c345483b8d0a 0x41431b483d8d12) (w 0x111c41e844f107f 0x136c1d983b7088f 0x21c44d482db002a 0x26c44438099064e))) (q (q (w 0x2642998afb1076 0x14ce23b839304ba 0x1de22a6c58b0a99 0x26fc4808775115e) (w 0x2cc43c4483d8b16 0x78c41e87770efe 0x248c447821b043a 0x163c1a482ed065a)) (q (w 0xe4c4d885850b16 0x24cc1ac832708ee 0x26415f83b3076e 0x111c16d458584ba) (w 0x111e41d888710e2 0x78c10e8901137d 0x111c0aa85c30432 0x26419383b707ba)))) (q (q (q (w 0x111e41d89b1110e 0x113e344844f0e39 0x3140878891014d 0x11a41818adb0656) (w 0x109c14f829901f2 0x2bdc16d410f864e 0x291a195c44f10e2 0x163e0e281c702da)) (q (w 0x79c10e810f0656 0x3c004821b0432 0x208c22383b3002a 0x26429985850b7a) (w 0x43e23b839304ba 0xb0c1b5847b0949 0x974087815b147e 0x245444b8822821f))) (q (q (w 0x134a195c32706d6 0x121c2de818b05e6 0xbc45534393827a 0x11e41c98823088f) (w 0x97404c810f0656 0x208c51e85bc8727 0xc9c41c894689a7 0x2d1412689748a67)) (q (w 0x16161508099042a 0x267c10d824d1631 0xecc10e8a5e8b7b 0x12a42de80150b0a) (w 0x14cc41d844f110e 0xa8414f891105e2 0xc9c2c5839309a6 0x43c19584791362))))) (q (q (q (q (w 0xc1a1c9c25d0132 0x55426989a90312 0x43c19584790726 0x7ba1c9c25d0132) (w 0x4dc09a82170516 0x113e24284b50aba 0x2aac16184a307b2 0x43c195839302b6)) (q (w 0x26c4193825d0132 0x2a8212ec82d021f 0x24bc4ec83b306ce 0x1124342432b864e) (w 0x310457b43938e7e 0x1442a684490e86 0x87411c81731176 0x221410d821903d2))) (q (q (w 0xedc26d89b1021e 0xc9c2f682bf0766 0x97404c832b0532 0x3446d42db85b6) (w 0x24cc087839305b6 0x97404c82bf0766 0xb6c02a88da85b7 0x26415f89330766)) (q (w 0x201c499837104ba 0x97404c810f16b6 0x1a0c224873c85b7 0x24ca16dc10f05b6) (w 0x2f12195c80706e2 0x85a1c9c483027a 0x222c28a84a30aba 0x56c04c8b5b0893)))) (q (q (q (w 0x2aac1e983710586 0xb6c51f810f064e 0xe04053410f84ba 0xb6e60884c484bb) (w 0x2762193c7cb15d1 0xda44b444c586ce 0x46432344d3853e 0x68401e45338c42)) (q (w 0x1e3a2a6c06900de 0x2cec37045859126 0x162e32a86d90db6 0x16722dec7630549) (w 0x121c266482384be 0x804043482d8906 0x165241dc0a7015a 0x228c3a44595821e))) (q (q (w 0x1dea41ec7810e46 0x1d02434ca0309da 0x20f41ff886b914e 0x3c3da43ff821e) (w 0x20f60878b328f6b 0x21c608480ff0c11 0x1c62442c10f13e1 0x2212443c7210a6e)) (q (w 0x171c33f488986b2 0x19d22e3c75116aa 0x2d7c33f488d9002 0x1c5208dc11b0c7a) (w 0x434379489398e2 0x43437448a78ea2 0x1b9412f8ba8915f 0x1d4c41187509177))))))))) (q (q (q (q (q (q (q (q (w 0x47c37447518dd6 0x171c39c48bd8c2e 0x23a65ac86888b8f 0x1a1a457c8af0cf9) (w 0x74440448a7914e 0x19f407f865c9203 0x18cc07d86749223 0x41431440fb8cae)) (q (w 0x254608789b29247 0x115a3e7c7cf0dd1 0x97c4354975821e 0x23a43a1486b8dd2) (w 0xb943f988a291d3 0x228e08684448fe7 0x26c608788471395 0x11d4188894f0871))) (q (q (w 0xa6c21949b39532 0x13cc37949bf8532 0x22bc39c49cb8dca 0x11d41888c74948f) (w 0x2b9428d4a5f9532 0x2b865d689b09543 0x1bc24d8c5371361 0x2b82572c6e509ee)) (q (w 0x2762570c359110a 0x11ac62c4ae99112 0x2c664d8874e9627 0x290244bc8971501) (w 0x14dc3784a41821e 0x2b845124a818df2 0x104c5558477129e 0x104c435823b105e)))) (q (q (q (w 0x280c434871a95c3 0x1fca570cae11407 0xd643d547f389b2 0x253c5128a890f57) (w 0x43c209879908ea 0x8ec4178b829657 0x2dc3324b31821e 0x14dc20989b313b2)) (q (w 0x43c5708b2b1662 0x1eae3d58830816f 0x104c3b1877314d6 0x1eac44b4b33821e) (w 0xf923d5c10f0826 0x1a7c382875b108e 0x1d7435a82c50de2 0x8ec41784130f56))) (q (q (w 0x2dc21784311666 0x2b845958b310a6e 0x4ec1078a8c8f57 0xadc2738a8f0766) (w 0x1bc435a8a9908ea 0x10c43d5825f0dde 0x2cac5988537016e 0x30455040b795c2)) (q (w 0x104c12f851f1112 0x1a3412f84130afa 0x8ec41780b70df2 0x43c3cc8b82816f) (w 0x1d3c63984008f57 0x8ec41787ab0a6e 0x1eae0878b828803 0x1d5c37c843d0d19))))) (q (q (q (q (w 0x2dc52f84011113 0x120c54640b795c2 0xaac53b4401827e 0x2a64099873f0bba) (w 0xcec26b84dd0a4e 0xf942bf857d052a 0x12dc4238413130e 0x13b434d873b0e02)) (q (w 0x20bc087825f0e26 0x1ba43a387430476 0x165c05bcae1016e 0x1bd43f986f2852b) (w 0x23a219dc25f0dca 0x228c34343e58b3a 0xf961f2877b0de6 0x1c54372843d0cf1))) (q (q (w 0xf961f285c689bb 0x1112293c2331645 0x1a2433f852717aa 0xc142668515110a) (w 0xd641be84330622 0x2dc20983e513b2 0x8ec417829509ba 0x97c5748674816f)) (q (w 0x8ec4178413016e 0xf965688688816f 0x116226ec4450cfd 0x1ed45094527821e) (w 0x3e445e87cf0afb 0x10cc18583130a4e 0xcf420989d906fa 0x1d0c38982950e72)))) (q (q (q (w 0x43c53040b7816e 0xd644f8868e852b 0x8ec417841313b2 0x2de08780b70e92) (w 0x248a22cc10d08b1 0x117405b457f81fe 0x177628a821a8b8f 0x2f423e7c5c70b31)) (q (w 0x1dea2cec9750b3a 0xcec3a8859d139a 0xf8c50188bb10d6 0x20bc2098a5f0f9e) (w 0x171c05b83b70476 0x14dc3b9433b821e 0x1ce445784568b3b 0x26844d88c728ea3))) (q (q (w 0x21da3e7c8891632 0x1f3c5728c4d087a 0xedc2098751076e 0x43c19d85c7016e) (w 0x10f65ea84568677 0x1d4c0e8840510d9 0x200428181c9043a 0x1bac33f863d020a)) (q (w 0x10f408783e30476 0xedc209833b07c6 0xcee08780b70b8e 0x10f6389833d0e85) (w 0x104c22b810d0d1d 0x1bec05b8759076e 0x2de08785c70676 0x1b9433c81090c25)))))) (q (q (q (q (q (w 0x8ec45c886c8677 0xae44a64457821e 0x197c07f867e8b8f 0x1e42080c1010dd6) (w 0x43c0784613950a 0x16762ce878481e3 0x2a7a3a8cc2f0ed5 0x7b454d47cf8132)) (q (w 0x162c36347f39322 0x18ac088864e8b17 0x2aaa07dc0fb0afe 0x1fe2088c43508ba) (w 0x2dc2c5811108ee 0x118421a41118826 0x15fe1be89dc88c3 0x162e417810f18b5))) (q (q (w 0x26cc3cc80b717f2 0x2494483486b8222 0x1143c981b290db 0x267c0bc87b502de) (w 0xc4c185879909a2 0x217c44184610bda 0x10e4188830510d6 0x2b3421a89b30afe)) (q (w 0x44621a845d0222 0xc4e33780ff0df5 0x44221cc2750d21 0x19ca088c4350b2e) (w 0x7b42e14435821a 0x3ce08780f288c3 0x1b422bfcc010d9d 0xff221ac6c7086a)))) (q (q (q (w 0x1b144da43fd821e 0xd6458989d08bdb 0x1b6437086db1482 0x2dc60084130d96) (w 0x53e0a78a068d23 0xb0c362c1590949 0x2b8c0a9821290bf 0xf8c14a486b83da)) (q (w 0x1b44172844518ce 0xa5636586d90db6 0x17b60f685ed12bd 0x1a442cb8c010529) (w 0x15fc47180b70826 0x2c4079457f816e 0x1b6452086e08d23 0xd643fc84130d96))) (q (q (w 0x15fc23b894f144a 0x147c4c84877816e 0x1d043a184d90af2 0x104c43b87490d9e) (w 0x15fc23b88e3016e 0x165c209829490ef 0x17b404c886c852b 0x2dc4718877052a)) (q (w 0x111214ac57f08ee 0x104c2cb8739115e 0x21dc14a87430e26 0x2ca43e786b4852b) (w 0x2dc36a81110aff 0xcf422c86728bdb 0x104c36385ed0da2 0x43c05b86cb0db6))))) (q (q (q (q (w 0x11660e48880816f 0x15fa2f6c37d13c9 0x2dc08881ed0802 0x5445cf8b2c8223) (w 0x264436890707e6 0x10cc3f98305133e 0x44414a89bf0bda 0x4244bb4111816e)) (q (w 0x10062cb811087e7 0x2dc4cf8ae30fbd 0x10cc1888305099a 0xa5420081110bda) (w 0x44602580f2816f 0x182a14ac10f1331 0xa22089c64f0226 0x434346431188b2))) (q (q (w 0x2b7434344018eae 0xf3e1e78a948867 0x1c82089c8710225 0x2ca4537445991ee) (w 0x43c07a457f8d6a 0xe7e087839e81eb 0x3da22dc10f08b5 0x43c3fa40f7821e)) (q (w 0xe9608783a48bdb 0xe8a1d3c10f074d 0x43c20143a3821e 0xe8608783a08807) (w 0xc8a190c10f0641 0x43c18f4323821e 0xc960878324863f 0x21f23e0c10f0f81)))) (q (q (q (w 0x43c21b47cf821e 0x1f7e0878a50886f 0x1e523f9c10f12f1 0x43c4d54795821e) (w 0x21b60878a728feb 0xba121c10f0485 0x43c157402f821e 0x21c60878a86855f)) (q (w 0x293243bc10f1489 0x43c0bd487d821e 0x16be08785ae82f7 0x26921c8c10f0721) (w 0x43c59f4885821e 0x225e0878b7c9113 0xfda04ec10f0139 0x43c4c543f7821e))) (q (q (w 0x1f2608787c89147 0x2ff2457c10f1811 0x43c4d348bb821e 0x23a6087891e917b) (w 0x13fa40ac10f1029 0x43c2a344ff821e 0x83c00581c6821f 0x23de0058aba8a8f)) (q (w 0xba48fc0b10805 0xd641cf49238386 0x253e00a8b40924b 0xab419249798662) (w 0x262e0e2802e930f 0xc824ccc08901e9 0xab41d2499f85c2 0xff617083fc934b))))))) (q (q (q (q (q (q (w 0xba24d3c04101e9 0xa9c19142e98016 0x1ef63de83229357 0x15fa4d8c5970ea9) (w 0x26ce3b3857f8852 0x26d61e483cd0ba1 0x1c7a4dfc58d0511 0x2c1c01749cd888a)) (q (w 0x3d24eec21d0392 0x277414249e5807e 0x1f024eec2870872 0x76c07449f1807e) (w 0x284e400878a940f 0x1e9a520c1d10f05 0x217423d47a78212 0xca4597816d0f96))) (q (q (w 0xca60ab87910436 0x89c3d3802f0132 0x1e242c687670c92 0x165c35d86f7180a) (w 0xf7454e47a78d16 0x1aec60287cb812e 0x25dc38f485d8b2e 0x29360ab89a8948b)) (q (w 0x301452684410d81 0x1924113868b0212 0x165c60387890dee 0x1aec60387a70132) (w 0x1aec60287cb0b2e 0x290437b47a78b2e 0x30140ab87cb8d82 0x1a2c08289bf0b2e)))) (q (q (q (w 0x1bdc42e8649044e 0x1c7a4dfc5970f12 0x290601f804b1026 0x37407088ab0109) (w 0x24bc01b80f30162 0x4944d9846907a6 0x1e9c602858d0ece 0x2174324868b020a)) (q (w 0x26fc2cb86bb0dee 0x1634459878a9367 0x1bdc113868b020a 0x26cc33585970f12) (w 0x3d2459c85d0c92 0x1c7c2c4858d0f7a 0xcd456d835107a6 0x1d9c01f87bd9166))) (q (q (w 0x192434581050f4e 0x165c35d86f710ba 0x1e9c3b387bc9167 0x2174324868b020a) (w 0x1ef62cb86bb0dee 0x12c52082bd0e3d 0x1f6c04c8a9690bb 0xbc0a68b0508f6)) (q (w 0x26fc45987bd10ba 0x165c35d8c050b1a 0x1bda3d3c7a70d16 0x8cc2e447bd83a2) (w 0x24dc533872d10bb 0x242459c38f0f4e 0x24607a80f300ea 0xe042af80270965))))) (q (q (q (q (w 0x1c7c15882a506fe 0x244020804b0c46 0x150414b848b05fa 0xecc2f285e70b5a) (w 0x8cc04b83d10762 0x1c2c3b287670136 0x22cc39983b70b1a 0x1d5434586f7021a)) (q (w 0x27ba013c5430f4e 0x12c38f80918132 0xa2214bc7330d16 0x192414b80f5013e) (w 0x22cc1db858d004e 0x1d5434586f7021a 0x43c3c440278f4e 0x16042c4858d004e))) (q (q (w 0x1d5434586f7021a 0x12c19140278f4e 0x9e0138782813f 0x14c202dc34700b5) (w 0x7f610a83b103fa 0x266214bc3350a4d 0x16344f2437f8b1a 0x14c604c872c87a3)) (q (w 0x1b722a0c7e1160e 0x53c0cb8b2f1426 0x55c109801311ee 0x7243b380990e5a) (w 0x1bdc345810d0a82 0x2f8a0a7c7a70eaa 0x53c3f0407380e6 0x150604585a2829f)))) (q (q (q (w 0x1d540c189c50db9 0x27e410e86f70f4e 0x8cc3248231045a 0x2cf22a1c78b029e) (w 0x150c18845ad818a 0x8741198649023a 0x1e9c3aa858d029e 0x2f543e0414f8dee)) (q (w 0x150e04480970d16 0x1bdc3d387550f22 0x301443a803f0d76 0x150c3aa45e5829e) (w 0xa222a1c6f70f4e 0x27e40ed8623023e 0x150c10d816d03ee 0xfc0e485e5043a))) (q (q (w 0x1d542c688750382 0x55c35d86f70f4e 0x26a208fc14f180a 0x8643b3822f0652) (w 0x150e0a78c0502ae 0x150c4fc81831351 0x86410d81f7023e 0x2640a78c0502ae)) (q (w 0xf4208fc14f0d76 0x132c23d414f8112 0xf46009832d094a 0xf442a1c33508b5) (w 0x14c404c87331166 0x53c1bf804b0e3e 0x1b043d387550d16 0x47c3e5414f823e)))))) (q (q (q (q (q (w 0x1b044cd814e86ff 0x16240bc858d023e 0x434345414f86fe 0x1bdc3d3875506ff) (w 0x21020a7c14f07a3 0x1c7a1bbc37700fa 0x11c1bb83a10fd6 0x1d9407880f5007e)) (q (w 0x2244e086a30e16 0x25d42c6811f0d82 0x22cc22d8343068a 0x1e9c3aa83d10d16) (w 0x1ccc45987830a86 0xd0e1e887a70eaa 0x1d541e683c9004d 0x9e08f86c10f4e))) (q (q (w 0x1ce2d480730d31 0x4cc12d82530db9 0x88c12b80b100e6 0xa2414380f103e6) (w 0x1634351870b0eca 0x22408f86c10dee 0x9c02b814f07a2 0x1a2c1a180970c92)) (q (w 0x1ef4013845b068a 0x19241e887a70eaa 0x47c3608343012e 0x2242c680f50f06) (w 0x188a013c68b07a2 0xf443458027134e 0x47c360858d0112 0xc40b085be804f)))) (q (q (q (w 0x3cc0da81b300ea 0x300a02bc1f301ea 0x22c399822908ce 0x16c42cd85c5011e) (w 0x1c2c3b287670b3e 0x1cd2039c0270d46 0x1b042c4858d0326 0xa1a045c027023e)) (q (w 0x116a02bc28900ae 0x16042c4858d021e 0x8740138960821f 0x1ef437b858d0512) (w 0x53e3c1811f0d82 0x2420b0c1b103e1 0x64e0a7872d076e 0x6c60a780910e59))) (q (q (w 0x174400c807f0141 0x1cc2d4845b068a 0x22c5b485a50266 0x87c11182190286) (w 0x1d941448287043a 0x16242c686a30e16 0x11c17e80270dee 0x1ef40c986490bda)) (q (w 0x1d5408f86c10f06 0x1d9c0d883d50f4e 0x53c396803f180a 0x16242c68af30d16) (w 0x1e0c3de80270dee 0x1cb44f9811f0d82 0x157a00cc14f180a 0x287410c407383fa))))) (q (q (q (q (w 0x1fe1d9807305a2 0x1fa045c3e30466 0x1e0c36086f70796 0x9c0a7872d180a) (w 0x12c02b4027823e 0x2861db845a80ff 0x6438f833d004e 0xdfc3d387550f06)) (q (w 0x663d387550dee 0x1652013c4ef0b29 0xdfc37b411f8032 0x64e00c8026829f) (w 0x3920d8c0c101ed 0x12c07b41f180c2 0x42434541f384fa 0x88e37b81fd8c46))) (q (q (w 0x1d543b38a5b0d69 0x1a2114c00b029e 0x8a405380d900a2 0xa422e845f01f2) (w 0x1a2c07f866b0d6a 0x1d543b382230dee 0x13b42ca4223829e 0x2484111871f0453)) (q (w 0x2dfc07f866b0852 0x53c3aa80190d16 0x1dd2111c7830dee 0x1f24006800f0946) (w 0x28c06280691242 0x1b7433580e501c2 0xa0c40b825704d2 0x28e3c587830032)))) (q (q (q (w 0x248212dc4eb023d 0x96c168c98d070e 0x1e0c1ee876712e2 0xbf65bf86f684b7) (w 0x28c12d80eb0ee9 0x165c15986f705fa 0x1d5411180f908d2 0x3fc34540a3829e)) (q (w 0x28c075c0370cd6 0x88c23489710dee 0x53c3aa876701f2 0x25c407586f68147) (w 0x25fc0a787550ece 0x88c07c84690146 0x29a051c14f0eaa 0x20c00e80eb8126))) (q (q (w 0x2de40d380e484b7 0x96c33542fd89ce 0x118c56d868b01fe 0x1bdc07c80a304b7) (w 0x28e0a787550ece 0x1d5437b80f904b5 0x1dd212dc767029e 0x25c416887c901d2)) (q (w 0x6412d846907ba 0x74401781c901f2 0x1d543b382230f06 0x1bdc051827f029e) (w 0x1a2a051c6f703fa 0x1bdc0518649020a 0x53e11589f88147 0x2d9a0fec2750b29)))))))) (q (q (q (q (q (q (q (w 0x2bdc3c142238096 0x744051807e84b7 0x1c2c35185870b06 0x9a421c427f8eca) (w 0xdde27781fc8687 0xb3e16a82cf12a9 0x205216ac121014d 0xe9c18c858701de)) (q (w 0x12dc1fa86750b1a 0xeb437c40ef855a 0x1bc21bfc3c50782 0x86c0098b091642) (w 0x170c37c86e7078a 0x163c597822d0dea 0x16343778a19029a 0x142c319821d1106))) (q (q (w 0x2af21d0c8470d8e 0x8b437c821d0b1a 0x1b1c377858f0de2 0x163a1d6c883108e) (w 0xeb41e286f9045a 0x220c42386c70dde 0xe921d6c50b0c66 0x110c19943c9878a)) (q (w 0xbde12682f6879b 0xc8a1e8c8f71105 0x10742d745318682 0x3be1ae80ee883b) (w 0x24e22a1c1551105 0x1f6c379847b01de 0x211c363800b0026 0x26437386f71106)))) (q (q (q (w 0x211c36382a90a86 0x150e2a1821881df 0xbdc47b40ef81de 0xc640aa800b0fb6) (w 0xbde42386c71106 0x84a1e4c3c90df1 0xaa404c815505ee 0x1b1c07786e90a86)) (q (w 0x24fa077c883108e 0x5e419984a505c2 0x5545a580550026 0x3bc37285910b0e) (w 0xaa423d86f30dee 0x3be42386c71106 0x3bc17bc18911ed 0x1f8444188470d8e))) (q (q (w 0x2b2444140ef9106 0xaec00788108a87 0x1baa194c3290b1e 0x19d42c685970bf2) (w 0xf24077850b0c66 0x142c319808d0b1a 0x15463c867501de 0x3bc1048883075a)) (q (w 0x79c1048329071e 0x3bc285854303da 0x1bbc42386c71106 0x8742c6890a8653) (w 0x163a1d6c6f901de 0x3bc2a181e70412 0x1bbc42386c71106 0xeb42ad80ee8413))))) (q (q (q (q (w 0x1b9c10487b5076e 0x150c0f686f70652 0xf44104c8470d8e 0xeb600582088653) (w 0x7140b683a103c1 0x1b1c1948183075a 0x8241068883108e 0xd0419040ef81de)) (q (w 0xca62b585948413 0xba1d0c0fb01e1 0xb9420143ad8222 0x8dc11a81408793) (w 0x8de1708af0846b 0xba104c2090c21 0xcd419043d1904a 0x150e02080f28a17))) (q (q (w 0x16522b5cb510b29 0x2dfc07745918ad2 0x211c2b685948b3f 0x16be5e687788b53) (w 0xc422d8c53f0b29 0x5c425843118312 0x16fe0c28a088963 0x3c22e2c0ff0cb1)) (q (w 0xe64192439b8736 0x167c2ca439981ee 0x179e08480f28bcb 0x17b62208311005d) (w 0x1cd6027801d00dd 0x25d2218c43116ed 0x24c41447a78826 0x4ec0ef47bd8046)))) (q (q (q (w 0xd1c29347eb826e 0x21062b185949053 0x1f6a441c4e90b29 0x2d2a459c0f3007e) (w 0x13cc2ca490b82b2 0x24e627a8594926f 0x174249fc18d049d 0x1a224b0c3b9077a)) (q (w 0x67c5eb499981e6 0x266e0ff81c1155e 0xa1a4d3c1090511 0x167c39449b38212) (w 0x1a24084821d0e53 0x5542c7804f0c42 0x1bd43b187e103ce 0x1dec5018590937f))) (q (q (w 0x163c02a89bf0312 0x79c2cf87830ec6 0x5544838c150fc2 0x27164758874937f) (w 0x15a44e28c190b29 0x1e0c3bd847b1406 0x60c5a5859f120e 0x1f844df823117ae)) (q (w 0x17b22b4c15503ce 0x15a44ce86210a66 0x1f8410e89bf0466 0x14ce2cf81550dea) (w 0x15a6115822f17ad 0x14ce0aa85330435 0x2243b189e50b1d 0x191c34481050b3e)))))) (q (q (q (q (q (w 0x15a4299820d0dea 0x4144d688c48bdb 0x170c39886890b3e 0x14cc10585ed0dea) (w 0x93a2b4c5690c8e 0x82c2b481831336 0x84c2b4c533041a 0x16522f6c54702aa)) (q (w 0x444eb499b8ff6 0x15a62b482a8935b 0x15a43bd85910f05 0x280c4c987fa8b23) (w 0x16462b4847b0b22 0x17b629981890bd9 0x14f42f6859f0b21 0x1e0c29980990e62))) (q (q (w 0x244437445338ad2 0x16464b884688ad3 0x1441a888030661 0xf2184c9710612) (w 0x1a415a81a10d6a 0xd44028801d0662 0xd441848469060a 0xf41a88946807b)) (q (w 0x1be407f866c807b 0xc2629c8594860b 0x17b63a180c10db5 0x14a2401cbd30dd5) (w 0x14ec00c45298b02 0x26fe1df89749223 0x22401f84670e65 0x282627a87aa93df)))) (q (q (q (w 0x20aa509c5830365 0x7440258a13047e 0xc0c53c423f908e 0x29062768320943b) (w 0x2762526c0250155 0xbcc3cf44098812 0x160c2c3807e94a3 0x70c0b387da80ff)) (q (w 0x8ac5ec4a5f8312 0x1940f84a61845e 0x299e1df845a83e3 0x29be11581e70429) (w 0x262e0e481d11315 0x234e20788d30821 0x1652539c9210b29 0x4144014a778f4a))) (q (q (w 0x2f5431e867f1007 0x1cdc433864c94f3 0xe8a433cb810d1e 0x3d407880470186) (w 0x1c9439c83c1117a 0x30e5c0863b0cfa 0x22f633f8c390e29 0x2a5422d88c30cf1)) (q (w 0x230e31586890782 0x2a1e32685610c91 0x263446e89c11839 0x2a6629e8018952f) (w 0x165452c88dd1141 0x2f544618a971532 0x223c04481ed005a 0x4c04c80930416))))) (q (q (q (q (w 0x165254bcb81035a 0x22f42b088dd114a 0x82c44780890eb2 0x14f45c081ad0026) (w 0x26439381ed0eaa 0x24c31e867f1006 0x2a642ca48a5952e 0xb425287fb131a)) (q (w 0x167c01787db08f6 0x223c10781ed114a 0x229600980990416 0x1f6c1e68a030bc9) (w 0x22f60168a991242 0x2a5e3a983770dd5 0x27d43a2869b0185 0x2a642cf88e917aa))) (q (q (w 0x1d245ef81628187 0x10fa061c0c30f16 0x29644588647066a 0x230c06187a509de) (w 0x22f40178a9717aa 0x22411d802d1532 0x24c105888f041e 0x229449080130132)) (q (w 0x30e2cb859f03da 0xb2107cc310ea5 0x74437d48a59532 0x137433c48bd8f0e) (w 0x19fa26ecac70d12 0x31f43a648c3958e 0xcfc588875293eb 0xc3e187832c867f)))) (q (q (q (w 0x1bc434288270c39 0x209e0c484ce865b 0x1f2254bc5350b29 0x159c3bc4a9b8a6e) (w 0x259c33f4a9f8dae 0x1b4431e87270cbe 0x2a862b9873892cf 0x9e605a839b04f1)) (q (w 0x9a413c89dd0d11 0xe6c13c86848737 0x9e433a439b8a7e 0x1bd213cc59f0736) (w 0x32c071439b89b2 0x1ac403c838106fa 0xfd41b6407988ea 0x38c636851c81c7))) (q (q (w 0x1b1c06080790a56 0x38e0c3819b0332 0x5e44f68a050282 0xe6c379886508ea) (w 0x2a641c7858109ae 0x195c29c86f907ea 0x1bc433a86ef04f2 0x5e4071439b8a7e)) (q (w 0xe3c0a086750b02 0x11d450289ed0dde 0x1bc41fa85390df2 0xba071ca990a7e) (w 0x209437282a70446 0xa9425684c70f66 0x69c5b980790a56 0x38c26783070352))))))) (q (q (q (q (q (w 0x28140a08bdb05c2 0x16242cf847513da 0x1be41fa8a99071e 0x1bc433a86ef0a72) (w 0x10641c840e38a7e 0x1bac29c887e834f 0x9b43f341a9834e 0x8c411681411492)) (q (w 0x131e377815713ae 0x1f9c0bc8acf0a89 0x7b41c785810b12 0x8c458046b19532) (w 0x24fc1358a5c9493 0x2af413686b0957b 0x1b1c0f684c71492 0xe6c07186f30352))) (q (q (w 0x1be432b86750de2 0x14e429f8a990b3e 0x1a22071c27907ea 0x241c0448af701e2) (w 0xbc154815b043a 0x12643f380b10306 0x9420d4ca9904da 0xfd42cf81a90192)) (q (w 0x2a640f6813b01c6 0x2dcc23b85448353 0x7b41c78c3504da 0x9e41fa81a91532) (w 0x275c46a81c48353 0x1512128c47702ae 0x1f74128439b83da 0x152c3fe42519532)))) (q (q (q (w 0x131e54c838f08ea 0x95c0ad8a8513ad 0x944263893f08ee 0x94654c81ed007e) (w 0x1dda263c2a91531 0x14fc2638ae302b6 0xe3c54c839b0a72 0x2243e0868c898f)) (q (w 0x131c4eb890715c6 0x2a641cd82510a72 0x23140a04251871e 0x6a412844c782d2) (w 0x6a607183f50b3e 0x1b2c01f8ac10665 0x22420c844501ea 0x165c15d84970da2))) (q (q (w 0x11d436c846b0abe 0x1b7c54c85110db6 0x94629f86d70a72 0x1b7c2cb89a10da1) (w 0x84c12883b70a72 0x30dc4ba42518ce6 0x165c36844978832 0x1b7c1288233092e)) (q (w 0x167c1c781a90a72 0x6a429f86d702b6 0x14fc4db86d684a3 0x19cc5e08056892f) (w 0x74436986c90d26 0xee41de84808a97 0x10644d085270af2 0x277413285970da2))))) (q (q (q (q (w 0x14fc36b853d0b02 0x1b6c36485390dbe 0xa9429580788773 0x133c177819b0332) (w 0x135c26c86d917b6 0xe3c36d83b90daa 0x125c25789fd095a 0x1b7c502853f0dae)) (q (w 0x1e654c83f50a72 0xee60ab88eb1569 0x1e41dc854b005d 0x281424b84af13fa) (w 0x195436f82510db6 0x16242cf81a90dae 0x9e429c853f1532 0x296c50b407981c6))) (q (q (w 0xc0c19840e39072 0x2243f941a98666 0x9e600a87c684a3 0xc0e0208c3b1731) (w 0x862240c7f101e1 0x4c48344978186 0x156425a44d7802a 0x152e40284a305ce)) (q (w 0x15e6154847716e1 0x3241368ae30b31 0x151426587e704aa 0xccc2a5857911ba) (w 0x4404c800b0662 0x1ac626b82a903da 0x326596826d0191 0x132c3f382551552)))) (q (w 0x3446e81510552 0x2dc426b81ed0436 0x340ad83330af2 0xaa40f686b10436) (w 0x6b189ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(12,16241320050),(13,1188999232510689289),(19,549504033309048879),(22,1753174),(23,11677450286),(30,68917073685209472639901841),(34,113259361722383),(38,53199119357155448965939336),(43,149740858133960220158534775420191645097998),(45,34155733288653949279256584),(53,133606435250206),(57,75264561540096216784109718),(60,4612221996816663003168),(61,2474736252199820223822533220450344),(63,20438908871767922594345081297543888927),(69,9187568546275447218326),(72,14497276111),(78,220377507796802436481744510990),(79,4058644027621698297887),(80,119303521828896),(81,16241279009),(91,1094496220117393614),(97,136901748482199),(100,68614583894829489020272795),(113,8670996659067816632462),(116,127005405601937),(117,972865490711117960),(119,524351),(120,279240771163602966),(121,279240771163602958),(122,279240771163570190),(123,279240221072211982),(125,10470228001),(128,15033663521),(135,299617459219596615550576746528),(136,2914864812663677116442),(137,85771571175457),(141,123155504037921),(143,1089938187684266046),(145,136354945843375),(151,127005338222635),(152,69821922735938697848823840),(153,14905419600110310195234),(163,161631296618535),(164,161635054714919),(166,96218610016398),(167,8929057392175762055282),(174,544988886527975456),(176,149741191130553663760414387449564330541090),(177,517963990832963606),(181,516126),(183,62870562861605474578579596),(189,563014832191529019),(191,7896017208799139078230),(192,129207784661199),(199,1053944579802652841),(201,8928773633509708775471),(202,8634116671821929898129),(210,544750745893543643508466991252),(211,309514329630169992153807454239),(212,113813212414094),(215,37782289463144991374442527),(216,3357586677029708939278),(242,1378164161628233746),(248,66498631664601462463430801),(249,355810211166109718),(250,433329189410821919893883805794),(254,549504033107746863),(260,43525498965726703334719502),(263,1008923974476628057),(273,4058639521273291857951),(276,549504033309188158),(282,1121521663957368985),(283,7489927596308643373082),(287,304567404733485990960005644319),(289,63229301415995),(290,1053956124741853350),(291,10066796583),(292,549471593488007194),(296,680075981473701917),(301,8928737577770829602848),(302,65289853522512868277403784),(304,8375591992078008942699),(305,562982392370028573),(313,562985691509047338),(316,13960339623),(317,409860003831472142),(319,599200157689443801897040732191),(325,8523422685585539956886),(330,2914878315216154837009),(331,114905475416096),(340,16308986040),(343,807172572689278726433099333704),(345,136355079987377),(349,136904835383446),(357,553996086386753568),(358,8670996655768945770638),(359,1058466323519627465),(360,1089994819244761211),(362,65287787225962336526409864),(365,1117019716349272262),(369,284756435575738609520355852314),(371,127007620407462),(372,133055538454671),(373,12175328519691929477130),(379,129205167054999),(382,8744747595017273712788),(385,614082942625356764696279244815),(386,1116978477548183583),(387,129207784546474),(388,549505682375368766),(391,7637875395503328444557),(392,71031291772808704465240096),(393,85770228736031),(398,13892976815),(399,495439944778072134),(400,495439944778072078),(401,495439944778039310),(402,495439394686681102),(403,1089998118584795305),(404,531487985331036222),(405,1089990971021189270),(406,1035907085978009647),(413,113259361976353),(415,123159127916625),(417,4612194960922563051549),(429,127558852731046),(431,127008761061545),(432,111611974123661),(433,12470512453668838203410),(439,133055471337683),(443,549504033309073455),(444,8929282601847367581903),(447,48934106431513),(450,133605831155925),(451,8929282601297611768013),(454,73752592536779443454320793),(456,240188176272914178472988114975),(457,129207985717422),(460,2231280483056645078669690939850766),(461,1094498968896454843),(462,4390716941745265041422),(463,531473140380483654),(464,5756068732227681468438),(465,531473140380483606),(466,531473140380385302),(467,531472590289027094),(470,6419822756108494430234),(476,1040455771220205741),(477,1058466322915647630),(481,1013423729169260689),(484,4501487489178541875226),(485,833228057832972320),(486,1053962173465280654),(487,614074480144479855103802032160),(488,1044962122310074414),(490,1121521666105204940),(491,1044962122311327951),(498,128651249950750),(499,1121521666105114777),(500,74962366992199753001402566),(502,517963990832963654),(505,2914878331708829286417),(507,292183169080174668303407767577),(509,851216067862134832),(510,914297800740266066),(511,579421832443335014048724385818),(512,1117015860943790113),(513,549489187821797402),(514,12349472943),(515,113813011087535),(516,986407080080007323),(525,123159933321309),(526,73448811145478948190920730),(529,113257952690235),(533,1026942225773822109),(536,68009641239055374371422353),(537,1053962164874338334),(538,123157785034785),(539,508960090112655377),(540,508942496047685664),(542,981897974974726225),(543,436896997979717657),(544,292764765259038737),(545,8634058125027915120782),(546,508960090381475872),(547,8670987648569557074094),(548,4929197527577664523124847410462870),(549,463918595744325646),(550,1094501716333125801),(551,614091408094858490588043722902),(553,1058466323519676623),(554,553996086655254608),(555,6419876808651683659807),(556,1117025762320228430),(557,53332220182560),(560,133605092712623),(563,8523422700980246069390),(567,14351864159359312584731),(568,194621209362531),(569,409860003831472150),(571,15705358563),(572,16242229475),(573,16242262243),(574,3579078213603831308302),(575,133606435258599),(576,455598808982184700908073639962),(583,1121523315976298665),(585,36574359983911165934223398),(586,45339072162602579942490163),(587,1121499123901948070),(588,133603280773274),(600,136355080093873),(601,128108541313192),(602,136355079848104),(604,837770697841623155),(607,9187573052624927580329),(608,37783433413512129942093881),(610,133605160050901),(611,8412557572458243481754),(617,8966171583096624423118),(619,16309084347),(621,1013428126947156118),(622,8265123242996853375006),(623,1384601),(625,1067481765285863566),(626,133605361377423),(627,15906472108),(638,972886933268275348),(639,2474746159650508610282520186388512),(641,562985691509096480),(642,2535603294400441290637055250366512),(645,941312800562167822),(657,1058459725644046478),(658,64987511112390551941013536),(659,53332488618016),(660,4612222008912633413674),(663,12483256350),(664,4169459600052776476686),(665,12550791280),(672,123615100178952994213257226),(673,2287607951916737445905),(674,1094498968896454834),(675,98418036129943),(676,1094498968963571890),(677,8523337123240001028262),(678,62871669612204502599975048),(679,544992736429408312),(680,8412701696994047139994),(682,75264598406562216347639958),(686,15638143161),(692,119857237147681),(693,8634112121488494018607),(700,133606368133307),(702,65289927295978364233457804),(703,73148535509391543813988509),(706,601708682971479263127449272524),(709,119859250643054),(711,68915671633582329186009230),(712,68917073743773313178796185),(713,8966144560948835467414),(714,67078129041470),(717,1751936541212688394),(718,136354877857904),(719,63),(720,1823994135250616330),(721,1842008533760098314),(722,15089887040847405711394),(724,64878904459323),(725,1058470170803519662),(726,8412701688745696755869),(727,126458467934310),(728,549499634591653950),(729,698125016478736434),(730,1067478470241165512),(731,128656753508527),(732,96768768655375),(734,116561924391024),(735,1058442131310518414),(737,14429864111),(738,7600761162795520892959),(739,1026938926232314009),(740,15503655065),(741,136355079921832),(742,3187015),(743,1121529913046376658),(744,15052993570294320398402),(745,8929206035155875651785),(746,252563344724350999822212415498),(747,118761685909711),(748,4612194960923368357905),(750,1094499518182113430),(751,562985691509047322),(752,1058448728716075162),(753,1058460275534569670),(754,8188248174),(755,2398355969803313881102),(756,3579024168757156331537),(757,463919145969926223),(758,981886980864598043),(760,8265136754352538648718),(761,4612194960923368480800),(762,1040445877025063113),(763,129207314809039),(764,4353868498392762802201),(765,2028404386283927211470834052096027),(766,11812593815),(767,1040451374918820039),(768,1094503917571096746),(769,1026938926433222798),(770,1053945129088696474),(774,4169256928723025002513),(777,69821923118746315577065504),(778,1117010364996706320),(796,33248374904214966652682271),(813,7895909108658951888924),(824,1117026313418719382),(832,1117015863091470423),(840,698092029250625550),(844,122406174417886809864421391),(852,15089733922307694649371),(855,4612230989720588820512),(856,133605696856251),(857,14942272563556993196059),(858,1026944424931295389),(859,292766414929133593),(860,122105197422654854925770786),(861,136355683942519),(862,102816485294234),(863,129206173704365),(865,1058449279075868826),(866,127008761233583),(870,9150593984536695742522),(904,1117010369157455950),(916,6457126128998823690272),(918,133056343752823),(922,7674638264415596781713),(936,136354878759031),(952,128658297176175),(967,1094495120471548102),(968,127005942472854),(969,9664077871),(970,508950743660183622),(971,508960089509019718),(972,15436726383),(973,1035906536960811024),(974,125359158403281),(975,113813011112078),(976,118761685827737),(977,36574175502955781330493519),(978,15436464239),(979,121502545149984),(980,74961444434258654094958614),(981,67078129041467),(982,932357836364963985),(983,118761685827751),(984,8264979067335235330075),(985,1094503917638443206),(986,14497276047),(987,8412728729038447386839),(988,1026940026482163865),(989,544999334170386520),(990,92919471218836),(991,1053944579131490446),(992,292751570045681678),(993,1035907085978312785),(994,79171347423262),(995,114363102445735),(996,549504033309384766),(997,133052584837169),(998,1058466873409683663),(999,563014832325771326),(1000,1094495670428688586),(1001,1026944424931451080),(1002,8412692695292820635790),(1003,1026937277300465809),(1004,8670987648019868508330),(1005,1058448728514674830),(1006,129205167054990),(1007,563016481593212990),(1008,12349464726),(1009,127005942497455),(1010,8670987648019868377263),(1011,133603280773290),(1012,5755676919061778128928),(1013,12148154542),(1014,1058439924568932382),(1015,4464634545523806445655),(1017,265729972281516054),(1018,1012668200547315341821214998546),(1019,128657491705979),(1020,136355751149755),(1021,15705358447),(1022,136354878636151),(1023,4612194984015730008111),(1024,562985691509030944),(1025,1008889881629548569),(1026,127006882021545),(1027,118211795869846),(1028,481917598943272974),(1029,36574359938868021761269782),(1030,123154966519841),(1031,8670983144970466771151),(1032,127558852591791),(1033,1013423728900579470),(1034,70730204155680543035883546),(1035,562985691509096496),(1036,1117026313418776754),(1037,34156212980577554080808998),(1038,61357486846451205206925359),(1039,4464643552723061112888),(1040,7490080713748104462364),(1041,4612194984015327404091),(1042,127558852821167),(1043,1062978719843836079),(1044,508960090381090833),(1045,292766965087731744),(1046,15772459210),(1047,14631256187),(1048,1094503917571113162),(1049,8412728729038447321295),(1050,1040449725382910154),(1051,8375371309099063795786),(1052,1026944424327389391),(1053,65289816399338940839149704),(1054,8043483010116975058966),(1055,7600743148397011410975),(1056,563014831990202430),(1057,977343248056573984),(1058,136353804157047),(1059,516155),(1060,127005539819670),(1061,1117015867252465760),(1062,563016481593065532),(1063,963869287847886934),(1064,14315123807345938333762),(1065,98967590600828),(1066,1117010367815278650),(1067,136353804115998),(1068,13825335326),(1069,133606032556210),(1070,16711999641),(1071,127008761372847),(1072,136355683164224),(1073,133055269232704),(1074,1094504467595583658),(1075,7895891078866071314464),(1076,128656685785167),(1077,75264598429086810010648745),(1078,563003285104230429),(1079,1117015867252736089),(1080,563003285641371677),(1081,15704383518),(1082,127005338452110),(1083,563014832191529022),(1084,12013494302),(1085,85766269542459),(1086,517974437468495934),(1087,15100477504),(1088,11812593834),(1089,549504033309417534),(1090,7600842219892030832662),(1091,1117019165250478158),(1092,4501442453181932240922),(1093,1040455773166624934),(1094,562982392235819038),(1095,1507471),(1096,116560246309013),(1097,123159127375905),(1098,66196252509633430609363084),(1099,292759816382890001),(1100,1089999766509469807),(1101,292766964349526048),(1102,103366643851434),(1103,8265118739953760731278),(1104,15704899695),(1105,549505682375499838),(1106,16242098295),(1107,128657893703713),(1108,15033393248),(1109,12685058214),(1110,123159598211216),(1111,1117025756011937854),(1112,127007553347726),(1113,581888342203303770540000665626),(1114,120406858686539),(1115,936862535504175246),(1116,3357663238224448061471),(1117,539798077491979422358560825366),(1118,8321900591),(1119,65289669010057027776749704),(1120,37783433377478385053810730),(1121,123159932805150),(1122,102816753819802),(1123,33249407921889691792883726),(1124,563003285842771994),(1125,125908511481958),(1126,136347294523422),(1127,114363102060686),(1128,68613513974664914764382374),(1129,8265127745504016564378),(1131,517972787932512298),(1132,15571149007),(1133,8412692696942356586638),(1134,1058466322848465038),(1135,797205857883873312),(1136,481918149437308975),(1137,15705260155),(1138,1058448728581857422),(1139,1058470169796755610),(1140,117655663566870),(1141,15503999119),(1142,4169459592354651783182),(1143,103915594293390),(1144,7785332210516859183202),(1145,1094495670428672202),(1146,62870599741574576577020040),(1147,11745443991),(1148,4464630029828476837910),(1149,95667175825457),(1150,4464643547774184783897),(1151,1053900590880849968),(1152,4169446081556575019022),(1153,981838050986819616),(1154,1013423728900710542),(1155,133603213492374),(1156,37783433413511580656353362),(1157,127007485976746),(1158,1040449725315760270),(1159,1013426478417297472),(1160,16241320039),(1161,1121514518004154518),(1162,1058469622188753101),(1163,702630265642000443),(1164,4464643554372999766072),(1165,118211594354838),(1166,14430126247),(1167,698125018559299658),(1168,16242131067),(1169,792727002435534894),(1170,950324398467506246),(1171,118211594494102),(1172,133603213525146),(1173,99517681959056),(1174,1013428127954157718),(1175,1026944424662982860),(1176,6124994634542446141472),(1177,118211594543254),(1178,6457135137304368775310),(1179,549504032906534974),(1180,549504032906395695),(1181,563009333156601885),(1182,1040450824223269030),(1184,1094502817254269129),(1185,1526756559844163594),(1186,1026942225236975816),(1187,13960339658),(1188,37782990610574173048127519),(1189,1094495120471548054),(1190,1026938926232289433),(1191,1630392),(1192,68727396483131),(1193,4538191809097435963421),(1194,1058466322915647686),(1195,71032804631087402479902918),(1196,4058576456033222402062),(1197,698125564355272726),(1198,3210012709596625584153),(1199,133605831098555),(1200,123314123386405015691821122),(1201,37783433278374451018612767),(1202,127007485984943),(1203,67707741942638084270850080),(1204,8634067138824709456076),(1205,563012083009732682),(1206,968388282987135121),(1207,16308363294),(1208,1026944424662892697),(1209,4612194984015663161404),(1210,53332488683552),(1211,2914864804417272758289),(1212,114363102331022),(1213,68916704768358342830153928),(1214,126456320352314),(1215,936845490254913676),(1216,1040449725517127830),(1217,436897547735916576),(1218,7896134288640320413774),(1219,4058747614811778531342),(1220,7969889744139572134036),(1221,6124958605745427300401),(1222,16242262139),(1223,118211460325521),(1224,134156727894203),(1225,127008761307311),(1226,1067478468093370536),(1227,4353895520541424107599),(1228,504437245273653262),(1229,1053968764830138430),(1230,1058448728514674833),(1231,914291202865094670),(1232,563003285842886688),(1233,133055739773139),(1234,4353895520541424082966),(1235,2398355983548685738001),(1236,133053390569622),(1237,896276804355612686),(1238,133603213639831),(1239,3578947591070816616470),(1240,136905438937184),(1241,2398355985747708993553),(1242,123314123386405014953541657),(1244,136355079848121),(1245,842267149703798934),(1246,544997684231815238),(1247,544988887400505376),(1248,2914864812663677116438),(1249,119854217388122),(1250,127008761045162),(1251,15033565217),(1252,102265051283483),(1253,128656685785152),(1254,73147612658715919842508832),(1255,1121530461661241528),(1256,4612194984015730270287),(1257,118211594543306),(1258,7342349137371433066594),(1259,133603213639846),(1260,14497276114),(1261,1040450275608510671),(1262,8522904704549994856480),(1263,113253993013263),(1264,127007553347729),(1265,4169428084752130891850),(1266,644048833722179606),(1267,12349489319),(1268,1507506),(1269,8707921672962785788108),(1270,136904701657257),(1271,599232802892854403298370969615),(1272,644050482989621270),(1273,136903627759769),(1274,15369764897),(1275,123617277192009961460531234),(1276,1089970077414260850),(1277,120960977551387),(1278,837768498281513018),(1279,97318121816214),(1280,102816149790893),(1281,15705161839),(1282,136905506963637),(1283,127005338476689),(1284,549504032906371119),(1285,13356122278),(1286,4612217503663067455550),(1287,3948013091778883608607),(1288,136900338983062),(1289,4538178291700880195598),(1290,129206576603341),(1292,842269349196734606),(1293,127008023134415),(1294,7564079388915934544008),(1295,136905506832565),(1296,16711565465),(1297,1035941169831927838),(1298,1117026313418997970),(1299,8634058125577939419334),(1300,4058765631409378418702),(1301,127001244287006),(1302,133055739805907),(1303,98967590600734),(1304,8375384821547146109007),(1305,4612194984015260254237),(1306,8375664084311025746090),(1307,120960976576539),(1308,3210012709046735552537),(1309,3210026236888182112281),(1310,1058470171944542412),(1311,15503909074),(1312,508950743660183566),(1313,15906472107),(1314,599225242899971096030614863889),(1315,123159932780577),(1316,1121529913381707945),(1317,544757697290793403921059741836),(1318,7969898764532966408340),(1319,15503999183),(1320,1058466322848489614),(1321,3210012709046534217745),(1322,833201669352587296),(1323,14430126223),(1324,13825335343),(1326,98967590600768),(1327,1058448728514699406),(1328,981886435136315482),(1329,11946811545),(1330,99517748945046),(1331,544988887064903712),(1332,15503999191),(1333,74962366992199753001500882),(1334,1094504467595583690),(1335,102816485154966),(1336,8375628020875564843123),(1337,1089990964510834750),(1338,103915594293418),(1339,1035923579995078718),(1340,15033630753),(1341,118761685434439),(1342,133605361385687),(1343,127007485796497),(1344,136354877857856),(1345,309521886523473348041890078779),(1347,133051108515864),(1348,129207784677578),(1349,1094503917571063974),(1350,1117026313418735794),(1351,127008761258150),(1352,1117019716348854422),(1353,563003285842821152),(1354,508960090113040416),(1355,549505682711101502),(1356,16241320023),(1357,549505682576826430),(1358,127008090284182),(1359,126456320450662),(1360,1008926171553595451),(1361,1035945567341568064),(1362,1094503917638443174),(1363,8670987640872774353070),(1364,102816753819818),(1365,15503917271),(1366,29319661138364354112208921),(1367,101716571013289),(1368,121510666354899),(1369,7969898751338826875028),(1370,837765749569536142),(1371,833262149740863630),(1372,7969754636150751019153),(1373,11745443982),(1375,9150566928848098377817),(1377,101716973633686),(1378,65891770268190812672352271),(1381,53199082463666751791022216),(1385,133605897912431),(1386,127008761053359),(1387,6899893028269067477022),(1388,792729753094504593),(1389,1026944424327389329),(1391,990912328639144093),(1393,136904432885932),(1394,126457662529600),(1395,981886981603336225),(1397,1089975026156241062),(1398,129208119345182),(1399,129200737411102),(1401,371415259644009463922613813262),(1402,8043708259919479562272),(1403,508942495779250208),(1404,4501537039219601948703),(1405,133053390643350),(1406,8670983144970063831185),(1407,127558852329623),(1409,1035941172315086919),(1410,1117019716348870822),(1411,127005942481071),(1413,111611974221965),(1414,515044415822092257841722302606),(1415,8707921672960638042284),(1418,114363102257303),(1419,123705259655192),(1421,1116991675178483832),(1422,73148277209932459902959638),(1423,436884901741330463),(1425,118209849475225),(1426,1117026313418793145),(1427,9150679563924799946921),(1428,8412728729038313152669),(1430,124806650757288),(1431,1026923531391565992),(1434,129205167063215),(1435,1099011914909573335),(1436,990912328102273181),(1438,8412557564211637756058),(1441,133603213639858),(1442,1026923531727110311),(1443,810742502202212376),(1444,1053941280395296874),(1445,113811198918822),(1446,927840490828922958),(1447,549472143847800858),(1448,128658296397871),(1449,486447588594638895),(1451,12483256432),(1454,963872585039691799),(1456,3947895998188370518033),(1457,1008905284121591904),(1458,1035926881885814886),(1461,549472143847866394),(1462,12349391001),(1463,1315899153751657848273188707196727697388912674),(1464,133605830910137),(1465,1094503914685292717),(1466,2398355985748245864473),(1469,8265069139324829949967),(1474,123315045737123898500644930),(1475,128656685785135),(1476,101716705263788),(1477,1035911484024561697),(1478,292766964886405167),(1479,4464648029931456340016),(1480,3210089279036695240729),(1481,55617266144289887205113992),(1482,74961665921305920362119200),(1483,644064778452729887),(1485,1117025762320244814),(1486,16308985913),(1488,15705333927),(1489,15704481904),(1490,14630740080),(1491,851283145185796126),(1493,4169401060405050613789),(1494,136354877857822),(1495,129207784399023),(1496,1026919682966642856),(1497,15704998011),(1498,128655343706142),(1499,7969745628951496261768),(1500,128655343722619),(1501,4612194978517702271008),(1502,1053944574902657067),(1503,15704481822),(1504,927843781712404495),(1505,133053390217246),(1507,837768498281513083),(1508,16241868923),(1509,119856432111632),(1511,1035947775424913498),(1517,1094503917571096749),(1518,70730204164734479723208846),(1519,963853891463290969),(1520,9150548929847785488503),(1522,126458199507063),(1523,8486186877131357364311),(1524,1117012568717582426),(1525,1117010365802012700),(1526,136353804116080),(1527,56826155070416369027842188),(1528,8670987648569691291822),(1529,133603213492367),(1530,981886981669904411),(1531,9150625516333104226454),(1532,1117019163908300858),(1533,1026938926433222801),(1535,9150593986187239162008),(1536,133606166683835),(1538,136355684073591),(1541,1053944575707963435),(1542,9150634513085857333390),(1543,539796265136745092988350955552),(1545,136347428741232),(1547,126451824091248),(1549,1089997567486255182),(1551,1040450275608486038),(1552,4501487472134567878682),(1553,981897980947685454),(1554,1117019716349255887),(1555,74962366969658112612966573),(1556,810742502201974899),(1557,810742502202245148),(1558,117655731068958),(1561,126458199466096),(1563,7896044216647773003834),(1564,355810211233259542),(1566,8486430117692468551751),(1567,133055269232670),(1569,126458870489184),(1570,4169428079254035374094),(1571,1117019716348928168),(1572,684613671666475032),(1573,1089999768120082543),(1575,8255332464),(1576,8966176091094701007063),(1577,5718846481307531468817),(1578,3947959048583220944927),(1579,680086977596620831),(1582,56221692228171294584193082),(1583,102262836715632),(1584,1116994970424639603),(1585,136354877866095),(1587,837753100084658209),(1588,119855022694464),(1589,945838393240854617),(1591,119859250683968),(1593,126450683093025),(1595,128658296397888),(1596,1035945575864393792),(1597,927843786074480655),(1599,7489873533320495882254),(1601,71032804604059206840533146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b410d81510191 0xbc3c982828193 0x23562b288a28fe3 0x1fc437d86f90dd2) (w 0x23dc01787a5065a 0x95455482570192 0x237423a84cb0fce 0xaa410e84d703da)) (q (w 0x15e40ad854a8193 0xcc419988130192 0x2dc42cb84d703da 0x2fca064c2a90d62) (w 0x256c2ca454b801a 0x15643888239118a 0x2dc423b88050946 0x2240f6859f1406))) (q (q (w 0x18dc3728105120e 0x1f6c57b802e8af3 0x18dc33c81050af2 0x167c48380930132) (w 0x152c154821d09ae 0x206a2bcc6e50e3a 0x309a358caa902f2 0x167c3588b4d07f6)) (q (w 0xfee37281d1043a 0x21c45b9826d0cb1 0x2d343d78723130a 0x8b42ad82330e2a) (w 0xaa426b83fb0b2e 0x5440a186e50e3a 0x56c3cc8155005e 0x167c2a580c90af2)))) (q (q (q (w 0x1c84443891887f7 0x11dc28c851f0aa6 0x15e40ad871907f6 0x8742a580c90e3a) (w 0x3260f6859f0552 0x18421fdc83f0cf1 0x2cb442d455386a2 0x24a40cc84c70af3)) (q (w 0x131e0ff816903da 0x1ac614280f30ce9 0x85410d84c70931 0xf0443844c783da) (w 0x184430386270c12 0xf9c52647f18c32 0x92c44048058466 0x125e24b8212907f))) (q (q (w 0x24c0a8822f0421 0x544118849690b7 0xd441b289689103 0x28ec343491995b6) (w 0x11dc600893f805a 0x80c37986451322 0x12640588b430456 0xaa24adc98d0b0e)) (q (w 0x256e4c6895b03fe 0x1bca4b4c24b0c09 0x1a1c154821d12a6 0x24a412b80c50cce) (w 0x254e471898d12d2 0x2d224b4c2a91319 0x55455b81bf033e 0x263412589690a96))))) (q (q (q (q (w 0x1912125c95312b6 0x8bc34386f316ea 0x60c4d68b49043a 0x254c12584c71252) (w 0x256c4c6858704ae 0x170c49f86448497 0x2d0c5a4822f0de6 0x1f9c4ad85870306)) (q (w 0x263412584990162 0x161c51d86f2927f 0x24c39786450162 0x263424c86870132) (w 0x254e06288e28e5f 0x5e42c186390191 0x1f9c39789070286 0x92c2c3893f005e))) (q (q (w 0x1932125c687131a 0x2efc33787371472 0x254c12585630b0e 0x18e605880990126) (w 0x163a397c98d1252 0x15e60e2816d0af2 0x15e249fc4871329 0x126446286050332)) (q (w 0x8344c6854b0c72 0x322106c72f12d2 0x19c42a4823310ce 0x56c07f802f08ee) (w 0x19bc5df86fb02aa 0x158c2c388e3018a 0x131c48389690496 0x8365d9898d041a)))) (q (q (q (w 0x92e36385710de5 0x18422bcc3b70745 0x44c32b867501fa 0x18e618c886881fb) (w 0x27a04dc09b1005 0x494218409f89f6 0x88e27d82228863 0x124a298c4ed0a61)) (q (w 0xa642e3449389d6 0xf6093803c8b8f 0x6ca338c2751035 0x9f445d472f84fa) (w 0xca629e832884fb 0x2692401c53d0749 0x9342a3481b8a7e 0xe4642383908a8f))) (q (q (w 0x284a1fbc10707ed 0x9d43f44867908e 0x21a607788848fd3 0xffa224c4491301) (w 0x211c30943ff91c6 0x15e13b80568c27 0x124a13ac27515e5 0xa742e342778a6e)) (q (w 0x171e27786708927 0xa52338c86b13d9 0x24c40242958212 0x112615e8448900b) (w 0x113a045c0970115 0xf7453e42d985b2 0x21ae63486f2889f 0x25940b880551819)))))) (q (q (q (q (q (w 0x21a442c2c11022 0x7242dc4087819e 0x73c020872e8b73 0x33e06780aa9177) (w 0xcba4a9c7d7131d 0x25422dac79f0b6a 0x21b432d495b8a72 0x1b42436c45b17be)) (q (w 0x19ea4b4c7590ace 0x2c724c2c6850a7e 0xf044c1499588b6 0x2f7c20c863a9307) (w 0xe3c22d85270782 0x26b663386d0934b 0x1b7a0d2c1a501bd 0x189a4dbc631044e))) (q (q (w 0x285e30786111002 0x2236339888d0d1d 0x19e438980c10d95 0xf2606083c89473) (w 0x1cbe3c980450e5d 0x28ee37485650df5 0x1b920b3c16713fd 0x1ba437d8419088a)) (q (w 0x100437c44198dea 0x27fe63785948803 0x1652526c8010eb1 0x7643054a5b905e) (w 0x2234542c6750d12 0x2aa65bd867e911b 0x2ade344804b0e39 0x21ec32a82690dc1)))) (q (q (q (w 0x19f42b2868e90f7 0x2b060ac87be957b 0x1dda06fc0cb01bd 0x10423bbc72109ee) (w 0x23ca4d1c40f1346 0x255417988391066 0x133449f84d491e7 0x1bd427586f0927f)) (q (w 0x1e1c2758778958f 0x2b3643783a29593 0x1bda083c1071721 0x1bea567c6c70ada) (w 0x30f41cf4ad18ace 0x15cc36a4add8b02 0x159c3184ae18e7a 0x123454f4ae98c9a))) (q (q (w 0x16042c1846b08ea 0x474568448d9766 0x1b924d6cae9135a 0x1e3a578c6f5067a) (w 0x1ecc61e802d07be 0x2ecc4178bc9054e 0x108e21186ca8f67 0x1114579c10d0a5d)) (q (w 0x104c36d86c71603 0x1e1c58086fa9613 0x25a42098b090ace 0x1e7a580c4230b2e) (w 0x20bc58082f3111e 0x31c4694b019766 0xbcc54484830856 0x234c1858a1491a7))))) (q (q (q (q (w 0xc2e5808bb3105e 0x10ac3378bab0df5 0x20bc20985670ede 0x108c4b48b571602) (w 0x11145ab48d38616 0x1b1a544c42312d2 0x10ac32a8a89022e 0x25a418588d30daa)) (q (w 0xc2e580882f0826 0x1bec08b887b0509 0x25a4215866f0b0e 0x20bc3e9830b043a) (w 0x1bea08bc5670ede 0x1114469c96915e6 0x104c4b4856716ae 0x1e3c0164a898846))) (q (q (w 0x2bce41782a7187a 0x189a544c5971511 0xa2401781d900a6 0x159c37d858715ee) (w 0x1e7c2cb88d3043a 0x45c5808a8905e6 0x2d5c5d9882f0ace 0x1e7e08686c6822f)) (q (w 0x149c36583350775 0x2d72469c03f088a 0x2c404485930466 0x2f242c380f301ea) (w 0x14bc3cf86d5105e 0x234c08b89690616 0x104c4b4852f0f3e 0x45c5ab8bb3105e)))) (q (q (q (w 0xcf436d41178b2e 0x4e409e8bc68617 0x159c363479f827e 0x25a408688d38df6) (w 0xc5c01c80c69513 0x25a454482cb066a 0xbc408b840f09c2 0xedc297882f1766)) (q (w 0xe63cf83e707d6 0xe7a165c9970845 0x2b7402a8333054e 0xbc420583590b02) (w 0x2f2425f882f022e 0xfae5e3802d1766 0x180454f8a150595 0xbc401685810316))) (q (q (w 0xd645e4882f1766 0x45c5d982f10816 0x13445d942cb905e 0xb2c18684bf8316) (w 0xf8c1db803907d6 0x2ecc3cf83e705e2 0x5449a4039905e 0x2b7402a87ad0666)) (q (w 0x4dc08b840b06b2 0xc3425f8bc914da 0x2ecc41782f10276 0xfae253848c8597) (w 0xd642c08997153d 0x45c5d982f10816 0x11fa246c423105e 0xb45e4848d0aae))))))) (q (q (q (q (q (q (w 0x1e7c1f383b707c6 0xe416589471766 0xf8c1f3802d05e2 0xedc3cf8bb3105e) (w 0xb2e1ac8adc8073 0x2d5c1db8a950845 0xe42cb8969135a 0xb3c22983f088ff)) (q (w 0x2ecc417859708fe 0x189a01cc38f0072 0xf521f8c60f0ace 0xe401687d105e2) (w 0x2ecc41781171792 0x278c4b440398f3e 0x9404380ac88ff 0xb42cb847e804b))) (q (q (w 0x2a7c21182e114fa 0x2f2401c82f308ea 0x21e5ab882f1766 0x11fe57489ad1305) (w 0x165c5ab879712d1 0x2ecc179842305c2 0x11fc211448d905e 0x25a44178bb305e6)) (q (w 0x24c119802488ff 0x12b43d94025900a 0xe453e802d187a 0x11fa25fcbc9105e) (w 0x165c5ab8969067a 0x145c152852d004a 0xb43cf80870b9e 0xbc45e4803914fa)))) (q (q (q (w 0x10345d982f30846 0x1232043c82f022e 0x21c1b482a5097e 0xbcc3cf82f11792) (w 0x102a043c82f1766 0xf040438581124a 0xe453e802d12d2 0x2ba45e48117105e)) (q (w 0x1b14553447f8b2e 0x14ba246c4751062 0x1f5c01f811b01e6 0x123457989550666) (w 0x103c20580b106d2 0xa9c043879f0b0e 0x2ecc01c847f0b2e 0x46e5e48117105e))) (q (q (w 0xbc297810b0a85 0x1f5c085c05507e2 0x123457989550666 0x103c20580b106d2) (w 0x161c153859712d2 0x20bc5d980390f3e 0x11fe0438bc9022e 0x23cc3eb810b12d1)) (q (w 0x20bc2c389550666 0x1332085cbb30f3e 0x5400985b50bba 0x2ecc085879f001e) (w 0x103c058840b06d2 0x2f240438117105e 0x14b40fd8518897f 0x2400980ab178e))))) (q (q (q (q (w 0x12342d58235091e 0x2ecc5e4847517b6 0x21c08d80390f3e 0x12cc296855e891b) (w 0x123e01c8bc9178e 0xfc02188f507e1 0x22406780ac89c3 0x14bc06384e101ee)) (q (w 0xc3418a848f0046 0x67452182350532 0x1e7c2c384cd0b56 0x2c408d8bb30072) (w 0x20bc08b8087081e 0x8e24684bf0846 0x11fc01c83eb0abd 0x45c043840b0a1e))) (q (q (w 0x8cc01ccbc9105e 0x46a011c11b0046 0x8c26a80390466 0x2e12011c0871766) (w 0xe64ba845b0672 0x21e31582270d19 0x28ba067c18d0fcd 0x2b5c08bc1db03ba)) (q (w 0x63602788e48237 0x16520cec59710ad 0x9ac08d423582d6 0x2a6c344430d81f6) (w 0x1a142cb868d02d6 0xc560748a79177e 0x45a19cc98d0b29 0x8d218ac31503ce)))) (q (q (q (w 0x170c10683eb90ae 0x21cc53c83150b2e 0x2cd444e8116862b 0x6b418a847f8fda) (w 0x2c32186c30d0476 0xd441e180531432 0x246461f8876862b 0x1a1c0b587d309a6)) (q (w 0xd4c3418adb06aa 0x19f2246c68f0d12 0x1a3c134848d1466 0x2cd434386750d12) (w 0x40418a864f0e6a 0x46a18ac0f9061a 0x984127411b826e 0x233434581eb0a32))) (q (q (w 0x1a3c2cb857b0a3e 0x21643438bbf07ca 0x7ae33a868f04d2 0x6b40f587ed1139) (w 0x1a0c01e81170476 0x6e60dc88aa83d7 0x1464027887508ed 0x165c2bd88cd0d16)) (q (w 0x95c0dc8bbf0d1e 0x1a3c1f2820703f2 0x4405241b9822e 0x7fc0dc899d003a) (w 0xc5408b81eb040a 0x3e4186864f0202 0x8ec0d6847e814b 0x21cc5df82348373)))))) (q (q (q (q (q (w 0xc340f38a6283d7 0x6ac02784e283ff 0x45c5178183006a 0x2e9c0dc80f903fe) (w 0x256208dc0a50236 0x144017860b02fa 0x19d401f816b00aa 0x5ac02a802f09ea)) (q (w 0x6e62cb8bac8357 0x6ac339406b80d6 0x1ac34383190192 0x1e744a289da80d7) (w 0xaf44868331069a 0x1ac3418597175a 0xf642c281b880d7 0x2dc3e98427084a))) (q (q (w 0x1ae0ce868300d6 0x6760b587c90d11 0x1b620d5c4eb0eb9 0x29a0dcc6db09d2) (w 0x1d1a0ffc0ad0402 0x1bc2103c73f0f46 0x8d663786f51536 0x98637481090c2d)) (q (w 0x1e4c310810900ad 0x1bd435087610e12 0xa9c1f48c78861b 0xb941cc8402862b) (w 0xf96025859f0ade 0x11fe34683c50c55 0x1b92246c2270cad 0x123431443fb87f6)))) (q (q (q (w 0x6c23785a6891b 0x2740da80f300b6 0x16200dc04103a6 0x1661a38829019a) (w 0x16e22982cf0549 0x1bc204ec50105d1 0x33637380ef0b62 0x1b9c29f84f90f55)) (q (w 0x2b943d541d38de2 0x31bc0e9802f00aa 0x2c07789070d8e 0x2a2c37886e70a7e) (w 0x27fa0e9c00d001e 0xf6c54080ef120e 0x2a2c0e9800b0766 0xba167c00d001e))) (q (q (w 0x3bc27c8ae500aa 0x14542f042e98de2 0x2c406086c70fca 0x15430886e50bd2) (w 0x1ba433a80ef009e 0xb3c37581d314ae 0x340078a8b05d2 0x123e540859488a7)) (q (w 0x2bd40778a7907c6 0x2c1d9854b18de 0x2a2c17482cf03a6 0x114c017800d001e) (w 0x271c481445381de 0xb3c375845300a2 0x2c0e983b3076e 0x340078a8b05d2))))) (q (q (q (q (w 0x1b1c2b380cc83a7 0x74c27286fb120e 0x340078a8b05d2 0x3bc24740cd8016) (w 0x8d611a86f883a7 0xb3e31081090d11 0x8cc5b642e98dea 0x123e16686e888a7)) (q (w 0x127e24f855705b5 0x1be225fcc770b29 0x745db44cd94ce 0x81610280e089c3) (w 0x143e0ad82bb11b1 0x22c40d4859706ad 0x12b4160850f0016 0x1be429f86f111b2))) (q (q (w 0x2074017450f8a72 0x32419986c70f7e 0x129423583190b3e 0x56c54586f300a2) (w 0x14fc378850f0582 0x1b9c2c4858110c6 0x18cc53c843e8a1f 0x21f221fc6eb0126)) (q (w 0x283437d45178b3e 0x145c37982f30dd2 0x146637b86eb0b3e 0x1bcc0ad899d1351) (w 0x13bc2748ac7005e 0xd4437a843f0a32 0x167c1998331066a 0x20c16a443f80a2)))) (q (q (q (w 0x23405a86330cae 0xfb41d38403076e 0xb84374892106ba 0x1bdc02889470776) (w 0xefc50886f885ab 0x18cc1bc86e907da 0xb541a886eb0bf2 0x1b9c3778523054a)) (q (w 0x4c02884790dee 0xb0415a80150012 0xb045638339054e 0x1b9c287859f087e) (w 0x282401742d58cea 0x12dc2b883798f7e 0xc6406486c70b3e 0x1bcc1798a5a887f))) (q (q (w 0x167c4a38ac7087e 0xd4445883190192 0xd4413c80510dd6 0x14ac2af443f8dd6) (w 0xedc1df86f90466 0x167c2b888828a33 0x1bd418c80c90d8e 0x16c1f382348a3f)) (q (w 0x24c00e8083014e 0x3e453c810114fe 0x8d622886ef0b3e 0x29fc26f84b30a31) (w 0x116a1bfc37f0c66 0xdfc18c80c9046a 0xdfe21587cc846b 0x1f5c28f82350de5)))))))) (q (q (q (q (q (q (q (w 0x1bbc19a834f0696 0x30446486fa846b 0x1b1c2fb86e90cea 0xc644a382e10192) (w 0x1b9c287843f046a 0x92c1bc434b85aa 0x1b1c2cf834b0de6 0xcc400a83190192)) (q (w 0x143c16a843f046a 0x31a11ac0510dce 0xa6c166836906fe 0xd2e060840285ab) (w 0x92c379859f1271 0xd3c2db802e869f 0x30433a434f8b3e 0x8441158bb086f3))) (q (q (w 0x18cc0f1809310b6 0x5e43778a530492 0x1b1c308859f0cea 0x1540aa81c51696) (w 0x2c41bc848e8493 0x2b4412443798dde 0xd3c363805506f2 0x1bc425489d48493)) (q (w 0x33423a86f911ba 0x1bd42358acf0046 0x2fc437a84ef0b2a 0x1bd21bcc59f005e) (w 0x31bc1bfc59f004e 0x9241bc859f005e 0x24841bf4249869e 0xc642cf802f0192)))) (q (q (q (w 0x1b9c28782350492 0xde602a87dc869f 0x31407e85430ce9 0xbcc06489a30162) (w 0x167c1bc802f069e 0x8d412486110632 0xce21a7c6e70a1e 0x167c01784f50192)) (q (w 0x143c11a82490632 0xdfe1a786f30dce 0x167c23d8a4f097d 0x100e18c80c910d6) (w 0x163a21fc3190191 0x294c10886330456 0xccc058824d0026 0x1bc446b82e11346))) (q (q (w 0x19d437b847b149e 0x2d2c0bc84030192 0x1bcc1bf805502aa 0x8d43088249069e) (w 0x167c37786e70a1e 0x167c4cd42118632 0x293c126c98d0493 0xc64064837908f6)) (q (w 0x100e020805686ff 0x123e385868b0c46 0xbc23d8a4f0ad5 0x3244c6859f06fe) (w 0x73c20144bf8632 0x188c2b08626839f 0x11e426a81791176 0xaec4dc4403805e))))) (q (q (q (q (w 0xb9c46e800b111e 0x251c0ad82c111b2 0x100c2f2450f85e6 0x1872201c2f30b3e) (w 0xbc20184f90a86 0x31408980b10b3e 0x1a3a089c2f31346 0x1a2c34284f90f9e)) (q (w 0xbc25f850f0226 0x324108859f06fe 0x26ec26a41138632 0x268c23c80150026) (w 0x324179850f11ba 0x8e21bfc0510632 0x86400e817303ce 0x157a201c0170436))) (q (q (w 0x7411980ab0716 0xdec053438b8126 0x11a41b7840c86f7 0x1cb4126436f8852) (w 0x3241bf847b149e 0x2294089424d8632 0x44e18c80c9049a 0x93618c80c91149)) (q (w 0x23e21bfc559092d 0x1e0c3a187850112 0x137c013828b0c8e 0x24842e5813502ea) (w 0xa2e0ad837f090a 0x9c31082cf0881 0xa2c458888f043a 0x11ec1bc802f005a)))) (q (q (q (w 0x8442cf88d9149e 0x44c18c80c91242 0xb5c5ee428b849a 0xefc1cf42cf8532) (w 0x24842cf8a7685af 0xde418c80c9049a 0xccc08981a905f2 0x1106145888f129e)) (q (w 0x163c1e681e71415 0xde602a815506f2 0x782130c2610cf9 0xde40e281830272) (w 0x29dc02a81551696 0x324490859f0882 0xa2c12681130632 0x188402086888517))) (q (q (w 0x1fec471859486f3 0x86c0ba8b2e879b 0x1a2a220c4850432 0x41434644bf81e2) (w 0x248453b44d58c96 0x167c08987fd087e 0x21bc22689948a33 0xcd41a885cb14f2)) (q (w 0x22453f88d90226 0xb04028815b0806 0x1464458828b0a32 0x12d2201c28b00a2) (w 0x1ff41e642cf859e 0x26740a682cf11b2 0xa2c028840302aa 0xe2a167c59f0226)))))) (q (q (q (q (q (w 0x9e40d487d707ce 0xa6c259438b80a2 0x2b405581211122 0x3241268a72879b) (w 0xc642cf81130f4a 0x56c1bf88d8849b 0x16c2126c2cf049a 0x293c0bf8b650ff6)) (q (w 0x125c4718ae3045a 0x5544ce81c51432 0x1441678881049a 0x44e2cf81130516) (w 0xf0451e8c0f10a5 0x2d8c5a38b2d0542 0x1efc55a802d0282 0x29e402a81550226))) (q (q (w 0x106c4ba896682ff 0x934306820e849b 0x100e01687f110f6 0x2fbc1b0830f0075) (w 0x237413780cb0806 0x5b40a6894f0252 0x2ad4108859f02fe 0x5540e281130f7e)) (q (w 0x36a094ca7900aa 0x78458a806500c2 0x22ac09b8055038a 0x8b410981fb0432) (w 0x23740658ab502aa 0x1540aa87bf129e 0x1860898129045a 0xf0461b87f30c55)))) (q (q (q (w 0x18412689670cb6 0x8640448a79005a 0x4a4116894f11ba 0x1540aa81130f7e) (w 0x1b42030c15508a6 0x35c21d4065949a 0xf9c05580ad0712 0x1d7a06bc2330126)) (q (w 0x133c3b1876f1046 0x4f424386d50316 0x84420980d70906 0x340d480070226) (w 0x35e0308453002a 0x1d7c06dc25f11c1 0x27a4267876f03c6 0x4f424386d50316))) (q (q (w 0xf341c541298906 0x5440ad82330126 0x6a0bfc007002a 0x116c3c3870f0d4e) (w 0x2524370401b9002 0x285c00d86d70d9e 0x144c2068065111a 0xd5c47d8025139e)) (q (w 0x7ec0f7817f115a 0xcd401689e90f4a 0x3e405580d704f2 0x56c09483e7015a) (w 0x844089859f005e 0x18400a800d0352 0x8cc0498453000e 0x1b5c2f987788037))))) (q (q (q (q (w 0x960168c330a7e 0x19635b85fb12b9 0x8c2cf806114ed 0x19434440ab8226) (w 0x1c243b086a10db6 0xa240e681cb0c8e 0x44c016821115ee 0x6c2cf8061005e)) (q (w 0x116c19a897880cb 0x19cc07a803f01af 0x44c3688c3716ba 0x19410e801b0b3e) (w 0x23ec404802e80cb 0x6a44f0803f00aa 0x4a6160859f0692 0xd4401f82e904f5))) (q (q (w 0x4a417c8a270666 0x4a63a1877b0582 0x6c3a98a79034d 0x8442cf87870252) (w 0x2a640ad82c11516 0x1d0c08986db005a 0x36c01741298d12 0x84c122878703c6)) (q (w 0x1b6c46c859f0ab2 0xb040ad8a8b0ef6 0x1d4c556864681b7 0x302c0b0417f8d12) (w 0x200412c876d0d4e 0x74414480650872 0x2b4c108819101b6 0x29e40f48141005e)))) (q (q (q (w 0x172410982450132 0x2a2c15d85590b2e 0x122c18c859f0192 0x12bc52782c102b6) (w 0x11ea06dc8d9090a 0x36e52780db0a1e 0x26454e84490655 0x26943ac416182b6)) (q (w 0x8440e880651002 0x167c030802f005a 0x36c0b0801b14f2 0x1a242f6817e80cb) (w 0xb42cf8a7900ca 0x36c0b0801b0226 0xf2c44788b080cb 0xbc1088065066a))) (q (q (w 0x6c53c80610b3e 0x1a22032c0db02c2 0x191c3a1812907ee 0x167c00d80650ea6) (w 0x165c06d8161005a 0x36e00588ce80cb 0x244016801b17cd 0x116c2cb8065076e)) (q (w 0x242094c0650f86 0x4a429f802d0142 0xcd413c89128143 0xb404c82bf0142) (w 0x6d2050c1290a7e 0x25d44898143158a 0x23ec2cf836b0f8a 0xedc04c8933057e))))))) (q (q (q (q (q (q (w 0x165c05080ab0122 0x4a603281ad0f4a 0xa942de83470c35 0x251c094832b05da) (w 0xf7c04c8807066a 0x165c05080ab0122 0x2441db845b00ca 0x1942cb80a10156)) (q (w 0x2ac57b8c328143 0x4a610e80650b2e 0x4a6094855b0121 0x35a0b0c09917f5) (w 0x1224242855f076e 0x35e050812900a2 0x2aa094c1610225 0x35c0948161004a))) (q (q (w 0x962cb80650142 0x227c00b80630661 0x1840488099057e 0x165c02a8155038a) (w 0x943a6816080c3 0x165c2cf8061005e 0x18640e7867e80c7 0x1d2c38187a500c6)) (q (w 0x165c012869d00ca 0x18e2cf8061005e 0x18c393853f0155 0xbc2cb80250e9e) (w 0x9603280610b3e 0xedc4a984370c21 0x1bac0488099100e 0x9437782110dea)))) (q (q (q (w 0x27cc00d40258b2e 0x6e2cb802514f2 0x25343eb8a1d12d9 0x27d400e8051057e) (w 0x96049880701f2 0x7c2031c22b1725 0x1f5c04180a70706 0x13401a819f00d2)) (q (w 0x20c15a83ee809b 0x5443de8ab9002e 0x27d4031804d0282 0x14400e80250202) (w 0x24c00d80f9138e 0x961208542802f 0xe041bd404d90ce 0x1b7c012868c80c7))) (q (q (w 0x9650989bf0c4a 0x19fc30c804d0da1 0x1962728602809b 0x263410681ed1765) (w 0x2ae04c89328143 0x29e206bcaa10da1 0x255c2cc4017802e 0x24cc40380c906e2)) (q (w 0xc641678099057e 0x26403241298036 0x104c4fd810a80cb 0x4240268025115a) (w 0x23ec297802f11e6 0x14402a800f07e2 0xbcc5e4859f007e 0x1662012c82f0bee))))) (q (q (q (q (w 0x844016802501c6 0x20bc00d8bc900ca 0x1662012c0a10252 0x20bc0128369101e) (w 0x28400d81291792 0x24844c88ae0804b 0x122441682f3009b 0x9605080250906)) (q (w 0x19631d85650c99 0x1bbc34180ff0cc5 0xa94004806281c7 0x3f426d835506a6) (w 0xf7407c80970762 0x42e07180fb0202 0x25c3e98a2d0761 0xf7408580e308d2))) (q (q (w 0x4a608080f901f6 0x1f4c09485d7016d 0xf74085846901c6 0x4a608080f901f6) (w 0xdf409482d31075 0x136c1ee84690762 0x40407c810b012e 0xf4037412981f6)) (q (w 0x5861a88051003a 0x199a0bfc5390bc9 0x724500418b90ee 0x1fa4144887b005e) (w 0x56c24b4241850a 0xddc3f0802e848b 0x158412286651222 0x19bc0f680c30cd6)))) (q (q (q (w 0x279c334859f0cae 0x237c20240c3892e 0x195408085f3005e 0x19bc33485970186) (w 0x2082061c59f0cae 0x248a122c5650ac6 0x902126c1c903a2 0x8c43148c2b023a)) (q (w 0x165c32f8233045a 0x167c061821d0cae 0x9060e88b8c8187 0x142c2344259805e) (w 0xad609b892a84f3 0x1e42087c10f03f9 0x94c43d41fd812e 0x1fe443d42cf84ae))) (q (q (w 0x23840c88b6e85a7 0x78c0f4802f1856 0x211c27584a90a6e 0x199410a814302aa) (w 0x24c26f82190caa 0x88411282a90b92 0x1944330821d091a 0x19a428080c30cda)) (q (w 0x19c0cd8aca8323 0x7240ec824d0c12 0x1c142828301f2 0x8963348191001a) (w 0x744304804f0ca5 0x894141898b03b2 0xb4a0c8c1910cd2 0x6462cf81910186)))))) (q (q (q (q (q (w 0x2c12112c15b1521 0x1992169c4a102ea 0xbe633482ed8f92 0xbe422a85750fdd) (w 0x19b41df86690cca 0x64432b42f98186 0xb740bb84b48323 0xb41b589d282ef)) (q (w 0x19744a3833505f2 0x19943e48565048a 0x196443b866708ea 0xedc22a42458322) (w 0x19743e8841314fa 0x12342a742dd8aca 0x198c53e83b70f72 0x11d433280c30cda))) (q (q (w 0x197416e82f10322 0x19b433284a90aca 0x11d417c802d0186 0x1654122833d0322) (w 0x62e0c5824509da 0x220c333847505d9 0x245449742458322 0xab4016836b0f1e)) (q (w 0x198c15388f30cb2 0x26f40c884750cca 0x199c32e84750cca 0x197c12285630aca) (w 0x11ac061866d0316 0x8620c5c66f0322 0x2e8455582c3127a 0x2fac332809908ea)))) (q (q (q (w 0x19b42cf818b0a6e 0x62e33481910186 0x15840618a970cd9 0x62e0c5866b0cde) (w 0x199432c88850ca5 0x19a427584ed09de 0x30e2cf818b0186 0x1ba20c5c09315f5)) (q (w 0xedc21b41919776 0x1a2c2cf83f2848b 0x5644ce871f0c46 0x2c423c81891216) (w 0x1bda16ec18904a6 0x167c08f42ed850e 0x47401289cc823f 0xbe632487830dee))) (q (q (w 0x1e0c360859f0325 0x1e2a17cc2f90327 0x74408e889b0aee 0x64c3c186c10dee) (w 0x165208ec64905f2 0x96c3604193804a 0x26c212dc6f70146 0x96c1138789023a)) (q (w 0x1e0a08ec6f70c92 0xb4212dc6c109de 0x19aa17cc97107ba 0x123a187c4290686) (w 0x1bdc36087650d46 0xd0e12d87cb0146 0x11a41a8807f0e3d 0x1c2c3518343024e))))) (q (q (q (q (w 0x28c37b86c10eca 0x1f2c3b3811d05f2 0xc3c345825b023e 0x2484051878b0f06) (w 0x1bdc360825b023e 0x1b0413f86f684b7 0x28c14b875484ff 0x2c7a14bc41304b6)) (q (w 0x1f341c084fd043a 0xcbc02d82a5052e 0x1d9c528852311ba 0x74408e825b0eaa) (w 0x248417986c10dee 0x14413f871f131a 0x13bc2ca827f0e3e 0x476360859f0032))) (q (q (w 0x96e348899f0821 0x73a08ec11d0f05 0x1c2c351878309de 0x188c37b80a30eca) (w 0x47634586c1023a 0x73e52f89f10ded 0x9fe3be84e90f05 0x26342cf80190b2a)) (q (w 0xa5e08e82f70033 0x4742cf81311001 0x4c636e878b04be 0xc8a0a7c22f029d) (w 0xbe654a833d072a 0x234324814f0f21 0x17a20a7c11d0112 0x7744fc430f8b3e)))) (q (q (q (w 0x21d21a1c11d03b6 0x3cc0a7803f030a 0xd5e08e859f097e 0x26d21b0c1f71091) (w 0x2cd408e437b8a82 0xdf608f898d1792 0x724051859f05d9 0x2912176c25706fa)) (q (w 0x167c1a186230516 0x1b0c058837d0146 0x4744c682ed0d16 0x93c1c781e7023e) (w 0x4744c682ed0312 0x2c4187428b823e 0x263417686c30d16 0x101a187c11f023a))) (q (q (w 0xd0a15fc2f3057e 0x1c7c187862303ce 0x93c1458733057e 0x263408e818905da) (w 0x2f241be811f1242 0x2594625411f823e 0x79e08e811f1132 0x6243e080891351)) (q (w 0x1bdc0e281c1007e 0x1a2c051811d02ae 0xc7438f41e783ce 0x47c0f3877509ee) (w 0x167c07941e7823a 0x12fc1ab89ee8517 0x28c2cf876701e6 0x1dd4276871f0d16))))))))) (q (q (q (q (q (q (q (q (w 0xafe08f878309d6 0x3043a282f30d7d 0x4740cf86c30dba 0xafc05881e70d16) (w 0x128c2ab82b285db 0x119c60f82bd037a 0x13ac3ba814f0e66 0x1a2c08f811d0ece)) (q (w 0x1e0c04482ed03ce 0x7e40e789f8829f 0x4740c486c304aa 0xafc058868b0146) (w 0x13420a7c14f05da 0x103c0dd842d09ce 0x19ac3a282f3059a 0x53c36e80b30182))) (q (q (w 0x1a2c08e876705da 0x53e15f80b103ce 0x53c38f84ed0f05 0x47e08f827f023e) (w 0x1bda0a7c3490bc5 0x28d2051c0a30262 0x23443c84131833e 0x2ebc0c4829702ae)) (q (w 0x1bdc16e811d0146 0x6408e80a3175e 0x1e2454d87828033 0x26345d78bc88147) (w 0x47600c8479023a 0x1d542cf85970145 0x47400c8775023e 0x1f8c098824e8033)))) (q (q (q (w 0x822051c1570382 0x2cbc35f81db05c2 0x1f6c01f86ef02da 0x2d2c37284ed0382) (w 0x223c0c486f502ae 0x212208ec1570fb6 0x4760c4811d11ee 0x1be208fc1b10dd1)) (q (w 0x218c2538ae311fa 0x128c25286330dce 0x24c2e18ab51516 0x1f8c10e80130016) (w 0x4c608e81571092 0x6c637a84ed0b51 0x64363834f0dca 0x6f63558863023a))) (q (q (w 0x2ec452e81a310c9 0x11d40f48ad502e2 0x4c40ab86ef154a 0x55c04c89a88263) (w 0x4c40de8131023a 0x11ec475411d8d56 0x4740ab87bf023a 0xd7c2fe41318d56)) (q (w 0x4c40c18b2f0882 0x11ec41281570dde 0x2122098c6ab023a 0x11ec36281310026) (w 0x2712098c6ab023a 0x1aac098811d08f6 0x68e02a86aa8263 0x1bec0dec52902f5))))) (q (q (q (q (w 0x2b542a5846b0d8e 0x1aac0ab81c102f2 0x1bd4098811d0de6 0x14e443f89c6839f) (w 0x1ba43c786e7073a 0x14c415385951452 0xd0433a80ef0aba 0x14c20f3c6110dea)) (q (w 0x79c40881f9854e 0x7840cf87e70496 0x272c37981bb02da 0x1bd43558131023a) (w 0x73c30881a30dca 0x9142af41a3911e 0xd1c4e38a670df2 0x21da0ddc6110dd6))) (q (q (w 0x165c37c86fb0a72 0x1b9415e86e70376 0x20443f1851103f2 0x7841af817102da) (w 0x47437980ef0dea 0x21d40cb86110262 0x1aac0ab81a3038a 0x6ee02186e48347)) (q (w 0x68c30886750422 0x19d415e81ba839f 0xfc0e281711022 0x7a42e1417182ae) (w 0x65c0e7817114ba 0x68c01f8875038a 0x4c435581570c22 0x7a404c884882e3)))) (q (q (q (w 0x76c0ee8a5d0262 0x1b9a0cbc1710d56 0x8b437c81970612 0x13a40f487e3041a) (w 0x76c0ee86f514ba 0x47437986ab01de 0x5c407481710262 0x83418440e98d56)) (q (w 0x2643734171954a 0x1bcc27a8171032f 0x3bc1058175154a 0x5c637c815301d2) (w 0x47e36380ef023d 0x3dc1d18429146d 0x47c07a809b01f6 0x3bc0cb83c50a72))) (q (q (w 0x275c37c86330112 0x26e33a815302e2 0x10430880990469 0x3a433a809b13be) (w 0x11ac0de86f48137 0x11d4379817d0df6 0x26c33886c713da 0xe9204dc0e9026a)) (q (w 0x2b1a08fc3c50a72 0x1eea0b8c4ef01d2 0x2354326417d9892 0xea432189150c76) (w 0x24bc17785e3106a 0x167c1ed864b0c82 0x210432641978c6e 0x14dc32284f10b3e)))))) (q (q (q (q (q (w 0x68e1ed864b0c86 0xf6c280847b1849 0x181a0d1c6370346 0x254c017862b16c2) (w 0x32431986310b6e 0x18dc322859f0c82 0x68e1e981a30032 0x190c32384eb032d)) (q (w 0x20e40d182ef106a 0xf4c320892f0c6e 0x192c0be8018832f 0x1942cf8a9a82fb) (w 0x19041db817d18a2 0x191c1ed864b0c86 0x192c3ef801882fb 0x65c32384ed07b6))) (q (q (w 0xfa41d48a6a8347 0xf641ed86410346 0x167c326817d07a6 0x68e0e88c5482fb) (w 0x158c49b81d90a09 0x7244bf41bb89b2 0x13642b184c1102e 0x1654318825f0c8a)) (q (w 0x18a40dd8607006e 0x192c318825f1276 0x191426c856309e6 0x6f660080188377) (w 0x13cc32585950a6a 0x24bc0dd864d0ac6 0x167c0cb83db0c82 0x191c319846508c6)))) (q (q (q (w 0x6ee0be86450c9a 0x28920e7c53510ed 0x1f441b582e1106e 0x6ec31d81cf0032) (w 0x1934323856309b2 0x192c1e9859f08ba 0x5f432284f307b6 0x21dc3224197832e)) (q (w 0xf6c325853702fa 0x191c32681970c86 0x78c3f1417d8b3e 0x167c5748594832f) (w 0x14dc55586428377 0x6ec0be85970c96 0xbc44286368377 0x13ac27784ed0c86))) (q (q (w 0x167c32385970376 0x10a404483a08377 0x18ac2cf817d1296 0x79c21f80b683cf) (w 0x213458b41e78376 0x7e632680190826 0xff445b41e783ce 0xd341d783590f6a)) (q (w 0x18ec03280b70562 0x5f432084290d6a 0x29f431d42098826 0x5f43158629016a) (w 0x2d60f381f90412 0x2d413482090c51 0x27620f3c64d0c66 0x11b44e841f986e2))))) (q (q (q (q (w 0x4cc35982e28413 0x74402581b5028a 0x8243228baf0c5e 0x190c23c86370f32) (w 0x79c00c857f0ba6 0x10a435a863b058a 0x9a413382650c52 0x18d4316864d016a)) (q (w 0x191c0be86410c7e 0x6ec31586330b3e 0xbdc30140b58826 0x191401786370f6a) (w 0x190427484ef09da 0x2a1c53e80648267 0x516518812280cb 0x14dc0258643005e))) (q (q (w 0x18ec17288771482 0xd441a986371232 0x2d4315859f0c82 0x191c25b85970c96) (w 0x118401741e78c9a 0xa1c0e781d10032 0x49431482690413 0x18cc0f3846901f2)) (q (w 0x1934323859f0376 0x165c325817d016a 0x7440c6802e83cf 0x9a40c6c2870392) (w 0x18cc07c81250c52 0x1934323859f0376 0x620f3c1e70c8a 0x191c0998a97098a)))) (q (q (q (w 0x11a456d864b00ca 0x167c0be864103ce 0x79e2cb80b50376 0x1934134818d0c8d) (w 0x6341048644831b 0x3e4092862904d2 0x18cc0f3833508d2 0x1934323859f0376)) (q (w 0x165c325817d016a 0x3246298498816b 0x63454b8018831b 0xa1c12b81090c96) (w 0x191c09981d90212 0x1942cb80b50c0e 0x5f4319862b0376 0x2a2c00c40658b3e))) (q (q (w 0x105420b8850816b 0x5f62a480188267 0x1f4a0c6c51d0031 0x31120ddc0b71282) (w 0x15455d41e78086 0x301423087fc8413 0x8744d386248417 0x724447804f0d1a)) (q (w 0x21d40ab80e90382 0x82e105858d035a 0xce2106c1c90381 0x167c0aa820b0fb6) (w 0x13c4d986248417 0x834346859f0416 0x1ddc12b81550df2 0x82612989290412))))))) (q (q (q (q (q (q (w 0x1af41298a751635 0xbdc3c8420b8312 0x6241058209155e 0x1a342f386f88413) (w 0x189410480b1007e 0x2c2a104c59f009e 0xf403681c30336 0x3f402983c306a2)) (q (w 0xc120cdc0f901c6 0x4a401685390b2e 0x1b920e1c1010cea 0x13bc276802f0336) (w 0x66e08080fb0b3e 0x1bd40cd81c30b29 0x82e37d85670b3e 0x1ac1ee810b08d1))) (q (q (w 0x1ae2cb80f910ae 0x3ec03580ff0185 0x402035c1c30202 0x5d4057410b8b2e) (w 0x1b92057c177096a 0x66c2ca41778b8a 0x70e035859f0dea 0x2a8a106c3510775)) (q (w 0x224064890702b6 0x11a41db839f0746 0xda41b58adb005a 0x134a11ac0f906b2) (w 0x2b6c1aa831f062a 0x3fc0e14245866a 0xb8412241c38186 0x11a456d83690816)))) (q (q (q (w 0x1532122c0cd041a 0x117c21387d30052 0x25c411a891484cb 0x5dc132844f048a) (w 0x1bcc2b480cd041a 0x66c0e185630aca 0xc4c10586f50d8e 0x3f407180f901fe)) (q (w 0x404061806b01f6 0x2e7412c40e38216 0x167c2ca852f014a 0x1a244b7806b01fa) (w 0x38c347867504d2 0x7a408b406b8186 0x1bc2052c7e3160e 0xc8a071c61d0212))) (q (q (w 0x23414a410b808a 0x6840cf8a4a822f 0x182c082860682ef 0x464084862a8337) (w 0xfcc37d41198336 0x66e391862717ea 0x1c920d0c0e915c9 0x2c0c4de41c3840e)) (q (w 0x70c2b287370f1a 0x620e1c5af0b06 0xdac00c420790ca 0x7be28081ee8417) (w 0x620f4c1e90031 0x11d400c420d8a36 0x916280847a846b 0xdc212cc5150031))))) (q (q (q (q (w 0xd9c00c42658a02 0x9a61b4801884cf 0x6213fc50106e5 0x140443041ed83da) (w 0xac62808478852f 0x62159c95f0031 0x241c00c42bf944a 0xb3650f8018858b)) (q (w 0xe1a16eca6b0031 0xfa400c42e38a02 0xc161c2801885db 0x62184c5011351) (w 0x155400c430f9062 0xc7640c8018862b 0x6219ccb250031 0x29f400c4341951a))) (q (q (w 0xd3659b80188687 0x62154c2a90031 0x1f9c00c434f9322 0xd7e4eb801886af) (w 0x621b3cb270031 0x164c00c43699296 0xdc65b8801886d7 0x621b9ca050031)) (q (w 0x180400c437d8a8a 0xe164b780188707 0x1cb21c3c5010d75 0x140445743898a02) (w 0xe3e2808c048717 0x2e6a1cec5011835 0x140457543a18a02 0xea62808bc8874b)))) (q (q (q (w 0xcaa1d7cc510031 0x112400c432b8a02 0xb6628082d88787 0x621e2c5011785) (w 0x140419343cd8ff2 0x2de05b8018864f 0x11621ecc7d10031 0x140416843df8a02)) (q (w 0xf9e494801885a3 0x22a039c50100e5 0x2a9400c408b8a02 0xfbe24c801887d3) (w 0x62064c0c90031 0x107400c43f39492 0xff6263801887ef 0x2632201c5011241))) (q (q (w 0x140454344058a02 0x10462a58018880f 0x268a20ac4d70031 0x113400c441d8a02) (w 0x33e0678018884f 0x2bea066c0cd0031 0x14041b744378a02 0x10ee227801886df)) (q (w 0x620c5c5010315 0xb5400c439b8736 0x10fe272801885ab 0x62098c5010261) (w 0x14040fc409b8136 0x6ee0dd801883f3 0x62035c06b0031 0x6ac1524019814a)))))) (q (q (q (q (q (w 0x1e6449f82ef0b7a 0x48444a40a58ff6 0xbbe29d85948357 0x1d02224c4030b29) (w 0xd1422d444d9386 0x114e14c8bfe889f 0x11a2224c53d0891 0x115604180d915b6)) (q (w 0x164222cc19f04dd 0xa435a803700be 0x25c422a80a680bf 0xbc459c4455806e) (w 0x56423581f488c3 0x1a220acc04f0246 0x3bc01341f5804e 0xf6c15f40ef8d56))) (q (q (w 0xaba15fc3050416 0x13b436d42af86ba 0x11d60448274860b 0x1bea23cc2e50e8d) (w 0x1dba23dc87b122e 0x20943ae448d84be 0x12660e88762891f 0x12c40489eb0ebd)) (q (w 0xf5c1a787170daa 0x4fc3b58be10a6a 0x4f424481390906 0x126424384850542) (w 0x120c412802f0b2e 0x28bc2cf8a5d090a 0x128609f813d0272 0x1284253c5970ea1)))) (q (q (q (w 0x1d7c413802e8943 0x121c24184f109f2 0x120c1a784030b2a 0x2d94250859f0912) (w 0x12a609c813f027a 0x1654259c4eb0ec5 0x167c2548ae1097f 0x4e409e8b650942)) (q (w 0x120c02644a9827e 0x1d8c27785950912 0x12842548825005e 0x1362cf84850906) (w 0x232c4128a59005d 0x121424184b30eba 0x165c54b876a8943 0xd34614859f0942))) (q (q (w 0x4fc241804d0912 0x21f2250c13d0272 0x209c5b2875f0966 0x167c2438485104a) (w 0x12241a784a1109e 0x4f409c813f0906 0xbc01387628953 0x213c29e859f0952)) (q (w 0x12241a78c290942 0x4f409c813f0906 0x12ce2148ade8953 0x1234143c59f050d) (w 0x4fc09e8a5d0daa 0x12fa246c1390952 0xbc4128b650a7e 0x12a45e3848d0932))))) (q (q (q (q (w 0x121424184a1109e 0x4f409f813914ba 0x129c2ca448d8b3e 0x24c11244998b3e) (w 0x41432085970906 0x4e452e848d145e 0x123624c813d027e 0x13a438b8a3d0ebd)) (q (w 0xa84241876309da 0xd3c3cf404d809a 0x13424684999852 0x4fc09c84890906) (w 0x120c24c404d827a 0x4f409f81390912 0x29427783d0891b 0x4e414e8483027e))) (q (q (w 0x1d8c2cf84850546 0xa7604c8436814b 0x123a151c0990655 0x2942ca432b8a76) (w 0xf46246859f014b 0xcae24284830655 0x184395834d13d5 0x20945b287510a7e)) (q (w 0x120c09f83930656 0xa8409e84890272 0x1861e88487090a 0x1cac1a689730e79) (w 0x12242418b650a7e 0x97c3b1804d0e9a 0x4fc09c8a5d10a6 0x1843af86d5027a)))) (q (q (q (w 0x120c41283d10656 0x27d42f94061890a 0x1b544298061005e 0x4f409f813914ba) (w 0x1863b1804d0b3e 0x1ca150c04d13e9 0x1ce04b823307c6 0x121424483cb0abd)) (q (w 0x4f409f813914ba 0x1c5c15088430ec6 0x1dac395875d07ae 0xd3c29a853d0a76) (w 0x1d3424284890906 0xbc3b18061009a 0xcac1a7404d8b3e 0x1842448483009a))) (q (q (w 0x136246859f014a 0x186049801b08fd 0x18400d88570745 0x18633d83590112) (w 0x242052c597010d 0x18603080918756 0xe8c181835110dd 0x23742db802f01ea)) (q (w 0x2c06d87fd005a 0x2242cf801b0226 0x24c048806106b2 0x9f4409886e8273) (w 0x4f6017802d0746 0xb209fc7fd0b3e 0x20ac4be427d959a 0x241406e887b0bca)))))))) (q (q (q (q (q (q (w 0x3763fe803b04fa 0x5040f48a550425 0x2ad40e480dd029a 0x2c065813f038a) (w 0x2242cf801b0226 0x44030802506b2 0xe0414f8ab10422 0x24409c827f06da)) (q (w 0x4f206ec093009a 0x167c13f80b50b6e 0x4e6089801b06b2 0x91417382690549) (w 0x129446e80db0352 0x215209ec04d0016 0x4f409c8be908e6 0x6c089800b0126))) (q (q (w 0x244030808901ba 0x2c40940618022 0x1840498a790232 0xe9a030c0910422) (w 0x4c03040918a7a 0x37626686ea80c3 0x4e623d887b0d8d 0x4f63a184eb0e7d)) (q (w 0x1be209fc7a90df1 0x2da08fc633023e 0xea42ca426584ca 0xa7c216826484fb) (w 0xa8602682a484ff 0x1ee2152c04d0fa9 0x13441c42e7809a 0xcae026892e8607)))) (q (q (q (w 0x25c21a6c04d12f5 0x13416e434f809a 0x506026814085bb 0x10aa1c9c04d07a9) (w 0x13417643a3809a 0xeae026860285db 0x236a1e5c04d08cd 0x13456d43d1809a)) (q (w 0xf5e026883287ab 0x2cf2215c04d165d 0x1345a2442d809a 0xdae026836a88cf) (w 0x15421d7c04d075d 0x134641447b809a 0x121602687d28907 0x1ad2243c04d1651))) (q (q (w 0x1342d64489809a 0xf6026803c891b 0x1f5a247c04d1761 0x1340b04499809a) (w 0xb5602682d482c3 0x6ea02dc04d00b5 0x13402f41bb809a 0x1156026845480bf)) (q (w 0xd8a026c04d0f6d 0xe9c1ba807d1286 0x3c401582ad1036 0x46c406407d81ea) (w 0x1a3c0b587ce8237 0x8b4233849682d7 0x25ac38743638276 0x24221bac293051e))))) (q (q (q (q (w 0x307a250c2910526 0xd2a252c9db00c2 0x88a1a5c291051e 0x88e37e828f051a) (w 0xb5e148828d05ad 0xd2e33b85730695 0x1c3a253c9bd0e19 0x25ac38344a98ac2)) (q (w 0xa3c1468796897f 0x13163cb87028983 0x131e17b80550755 0x1c12253c597094d) (w 0x8d44c944cd8f92 0xa44149850c899f 0x53e0a7832a89a3 0x1c3a269c7970df9))) (q (q (w 0x1b240f180b10bbe 0x1b8c159818d081a 0x111c15044d7846a 0x56c05a8a8f082a) (w 0x135c1348447846a 0x9a4212844684d3 0x9a41ba870684d3 0x8d425f42698e12)) (q (w 0x1c242cb870f0246 0x9a6149828f04d2 0xa4c14684a70e11 0x322134c2690e0a) (w 0xdd613487030982 0x13a435684cf0e0d 0x94266819309de 0x1b2442384c10dfa)))) (q (q (q (w 0x64e134870306ea 0x14e4386801b0df9 0x64e37f87090326 0xa3414782690989) (w 0x64e384819304d3 0x1bf2134c2690e11 0x64c10582690156 0x9a651a83388327)) (q (w 0xa3406485970989 0xff21bac709051e 0xe9c0448425923e 0xa44147828d0a72) (w 0x1c042b283750e1a 0xa3c21243758326 0x1c0438785650522 0xdd437f80990326))) (q (q (w 0xd2c38043758e1e 0x64e1ba86c90326 0x12a40c9434b89a2 0x1ab4277870886eb) (w 0x1c3431a82330f22 0xe7c16b80890782 0xa4414686ff11d2 0x13ac38442d78b12)) (q (w 0x14ec2f2839f8e0a 0x1ab21e0c7050326 0x1bf436489c105ee 0xf04012856d080a) (w 0x19dc086859f0112 0xbde0c987030dc6 0xbdc1ba84950695 0xa34382853b073e)))))) (q (q (q (q (q (w 0x1c2217bc1930526 0x1c321bac59f004e 0x64c1ba85350036 0xbc41a6840c86eb) (w 0x19dc1ba8222869b 0x26404886fe8447 0x2240c98291051a 0xaf426987088123)) (q (w 0xa3c146853d0dfe 0x12dc12286c50e06 0xbdc11186ad0326 0x21d404489e48523) (w 0x130c0f181791092 0xa4c14782910696 0x1b8c33b810d0b3e 0x88c35682f70e06))) (q (q (w 0x1bf444582d68523 0x12dc122829109e6 0x1ab40ab87030326 0x3d2148c2f70446) (w 0x1c22149c2890b72 0x1c0c147828d0f2e 0x8741888308851b 0x4342cf81930f22)) (q (w 0x55c38186e30cee 0x1c1c17b82230d5a 0x1bf2048c0910522 0x2460488025051a) (w 0xaf425283d30549 0x1c3c29a84a08447 0x2440c985970e1a 0x502048c1930952)))) (q (q (q (w 0xa361b181939102 0x1ebc14d836d05b9 0x8d42cb849f05da 0x54582428f816a) (w 0xa4611a84e7026a 0x8d41478307040e 0x17fc16e42078b2e 0x27aa152c28f0b2e)) (q (w 0x8d4152829f0582 0xa7c187428f851e 0xa94103828f0992 0x12405f80f2840f) (w 0xa3e0488540817f 0xa964bf819f03bd 0x5bc062809d0821 0xa9409b813504de))) (q (q (w 0x5be0928037035a 0x5bc52587eb12fd 0xdc14f81ad024a 0x61c146859882df) (w 0x1bc39742a591c6 0x1c2328463157a 0x26410d83b31712 0x5e40f680250b06)) (q (w 0x100c20a82a90822 0x238c0c4802f030e 0x70c5d242d78b3e 0x238c10380250192) (w 0xb5c201839b08d6 0x238c0c3828d054a 0x22444b8a3a8387 0x19c162802f1796))))) (q (q (w 0x54452f816d02e6 0x2af40a084110552 0x34406a826b04da 0x100c47181c306ae) (w 0x206a0e1c59f018a 0x3dc016867908fe 0x2641968113008a 0x8d416280670112)) (w 0x8bc0b68173005e 0x504134833902a2 0x167c20882a90326 0x22c35704ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231652362),(11,15034081313),(12,8523224520602248167454),(13,2040015),(17,16711630971),(18,1695867),(19,549504033309048879),(22,1753174),(23,11677450286),(28,1010196854678518973768973959200),(30,1013423727491358865),(34,4766829300840843610169992251588634),(38,1013431426891849943),(43,18278913346430690420807794767205490702),(44,279803767100653159093612191758),(45,1058466323519627468),(47,68007981018575742002372745),(48,14161666199),(49,7859263322892843270280),(50,123709487775768),(53,10469916705),(57,1121523864993734771),(60,4612221996816663003168),(61,2474736252199820223822533220450344),(62,1315899152588258791310512746724929727933702166),(63,20438908871767922594345081297543888927),(67,1116976274834137118),(69,1121522765482106995),(72,67),(77,8523156953963856543808),(78,119861197004915),(79,360331405596942367),(80,1917051),(81,8523418181985509957802),(82,1013393483404615710),(85,14430126287),(87,74961997971732838896312468),(90,1058472919313989746),(91,995415378846400626),(95,3357663239872708861963),(97,1277980),(100,12550291534),(102,129202213765184),(103,8633923006042031358066),(107,1008926175781675104),(109,13960339607),(110,9150593914710593634336),(111,66498963705999737239085204),(113,1035907085977788447),(116,15502671918),(117,972865490711117960),(119,783693413291532352),(120,279240771163602966),(121,279240771163602958),(122,279240771163570190),(125,10470228001),(126,10470162465),(128,15033663521),(131,3579060206901097914393),(133,62264992867886575626272815),(135,2474753587291223978450729214271520),(136,2914864812663677116442),(137,14362992827),(139,3210089288932232732689),(140,83572547919905),(141,8264983614363827183646),(142,129208118935598),(143,9150269655536751869974),(145,136354945843375),(148,14429683745),(151,127005338222635),(152,127001311051822),(153,117269494288334069109948482),(156,12483526717),(158,126458467835994),(159,9150566947541339611158),(160,12081004712),(162,614088081408554799066157637711),(163,161631296618535),(164,161635054714919),(166,96218610016398),(167,8670983143871089336518),(172,614088081408644876006708838507),(174,544988886527975456),(176,1013423726350508177),(177,517963990832963606),(179,11879653526),(181,64878904459294),(183,37389000043940650892118541474141970479),(184,7584211008),(187,544757696995631995089851752600),(189,563014832191529019),(190,1017933926738837618),(191,67078330368087),(192,129207784661199),(197,102266326687859),(198,124258908258418),(199,1053944579802652841),(200,65891069363975806918328352),(201,136901748490412),(202,8634116671821929898129),(203,127005942472755),(205,65894058065304362206871583),(206,67078128984094),(208,113257147269166),(209,34156102363165156679475231),(210,66497783078335928956305556),(211,309514329630169992153807454239),(212,113813212414094),(213,542279700448223087761007190156),(215,37782289463144991374442527),(216,531487983250440251),(220,128655343607866),(221,8597196169775274377330),(222,127008022945906),(225,102814874558587),(231,4612231017211802509374),(233,1117019159613259840),(242,1378164161628233746),(243,4169428079254035488785),(244,12148170866),(245,15704440862),(246,12550824050),(247,102266662445171),(248,66498631664601462463430801),(249,355810211166109718),(250,549504029886373918),(252,981903480452710515),(254,1040449723772035225),(255,7969808679346279465096),(258,66497598520821549844570252),(259,1058472921126355058),(260,9150643509288452087928),(261,120410953375858),(262,134154512908402),(263,1008923974476628057),(264,14362992704),(273,1040455223410811022),(274,136354945843350),(276,549504033309188158),(282,129208120270962),(283,7489927596308643373082),(287,304567404733485990960005644319),(288,508942496047759407),(289,63229301415995),(290,15705333875),(291,10066796583),(292,128658296488054),(293,128655343706176),(294,6272532558335103713329),(296,680075981473701917),(300,124808731189362),(301,4442367671264627556832459066957838),(302,65289853522512868277403784),(304,119856431841313),(305,562982392370028573),(306,8154442783510117376206),(307,118211795902578),(308,74960300731652726079176818),(313,562985691509047338),(314,45338776812005177365364750),(315,544997684231585830),(316,557139516568214004570562052110),(317,409860003831472142),(318,837734409595371582),(319,8154429270511809306781),(323,35738154827808),(325,17594266632206),(326,16711639212),(327,15089589791725851959306),(328,74962145631270866876162162),(329,433329186569753086873055780886),(330,355820106770726929),(331,136347428741184),(334,118209983668339),(336,14228750536),(337,119861197529203),(340,12550865010),(343,6612357719400096767539256075337800),(344,15436898419),(345,124258908332146),(346,12148154512),(349,136904835383446),(351,8338941751643963318386),(354,102815478497394),(357,69521020081684069051203671),(358,136903292002418),(359,765697708895248445),(360,1013427577660858483),(361,1117019716349010086),(362,71032472535644281364398194),(364,74961998039296179558334579),(365,1117019716349272262),(369,8670983144970533838963),(371,119311441690777),(372,9664593953),(373,12175328519691929477130),(375,549502383840616510),(380,279807697917595551329597710350),(382,8744747595017273712788),(385,123709286916303),(386,102262031114298),(387,129207784546474),(388,102265722683507),(389,837722862441324602),(390,5313166756862910259214),(393,85770228736031),(394,75263971167721363864731762),(398,1117016964818419826),(399,495439944778072134),(400,495439944778072078),(401,495439944778039310),(402,495439394686681102),(403,1040455771220156531),(404,517974436394754110),(405,123709622509772),(412,1117016964952694898),(413,113259361976353),(415,123159127916625),(416,1117016964482875506),(417,120411020517490),(422,581898317464849825275187888282),(423,123709622419609),(427,103366643761266),(429,127558852731046),(431,102816686588018),(432,1040433230896291990),(433,16711639221),(435,9150639005689428910194),(436,986407080079573106),(437,986406526230118514),(439,557139214263188324893569794163),(440,124257364811890),(441,136904365744242),(443,549504033309073455),(444,79172353777679),(445,16617317561419301641822435184342130698),(446,1017933376915914866),(447,136904835555494),(449,1058472919582457970),(450,7651319838),(451,136353804116083),(452,126458199466099),(453,1116955937023574078),(454,73752592536779443454320793),(455,136354877857907),(456,29319845736439718850330655),(457,136903762043084),(460,2231280483056645078669690939850766),(461,1017933376915988594),(462,1035941171979771982),(464,1117005965272440910),(465,121510733349021),(466,851282596503797875),(467,531472590289027094),(468,12483256435),(469,118211392749710),(470,6419822756108494430234),(471,1058469622188793970),(476,1040455771220205741),(477,1058466322915647630),(481,69823472938060555264114802),(482,102262836715550),(484,36876185511350615042121759),(485,1040449725315334286),(486,136354609979506),(487,614074480144479855103802032160),(488,977399330801049742),(490,123709286916241),(491,1013431426891784399),(492,990912328974811250),(495,1117005965138223182),(498,272379150766157629824814014490),(499,102815746965618),(500,1058473471284396146),(501,1117010363520237598),(502,517963990832963654),(503,103366643630194),(504,102264246067216),(505,1121523313359003762),(507,53801811172329814988398618),(509,113259898847265),(510,102814673191026),(511,70730204155664050361434138),(512,136354475212833),(513,14630740083),(514,15704481907),(515,83571139043352),(516,986407080080007323),(520,12550529138),(522,13356195954),(524,981897974974513184),(525,123159933321309),(526,986405979695562867),(529,113262180917326),(531,1040440378124476530),(533,102816351092904),(534,842266600082219162),(536,8301958157414907936913),(537,1053962164874338334),(538,123157785034785),(539,102266326663283),(540,508942496047685664),(541,1013430327111262322),(542,981897974974726225),(543,120410952818802),(544,1049441529058607254),(545,8634058125027915120782),(546,508960090381475872),(548,981847948068053054),(549,463918595744325646),(550,128657491091546),(551,508960090112991264),(553,1117015867454496920),(554,557121380504172481232485064840),(555,6419876808651683659807),(556,103916332548273),(557,53332220182560),(560,8670960626971792859293),(563,102816686637223),(567,14351864159359312584731),(568,194621209362531),(569,409860003831472150),(570,33247858332330507330838542),(571,15705358563),(572,9150566911256583331915),(573,986399382491603098),(574,3579078213603831308302),(575,1116976276444995614),(576,455598808982184700908073639962),(577,8670956116774760267930),(578,123709890977992),(579,1013431426757615773),(580,123709890822301),(582,986391134141218973),(583,98967926169768),(585,14430052505),(587,136901748523174),(588,116562259992721),(594,127008090284239),(600,136355080093873),(601,1013430326775996573),(602,136355079848104),(604,837770697841623155),(611,1058464123825119407),(618,1116976278525190177),(621,1013428126947156118),(622,8265123242996853375006),(623,1384601),(624,7969745628951496261777),(625,1067481765285863566),(639,2474746159650508610282520186388512),(641,562985691509096480),(651,63229301448791),(658,64987511112390551941013536),(659,53332488618016),(663,12483256350),(665,12550791280),(675,842271548354289815),(681,1013424829015523344),(692,119857237147681),(700,977345996164579350),(702,65289927295978364233457804),(709,119859250643054),(717,1751936541212688394),(718,136354877857904),(719,63),(720,1823994135250616330),(721,1842008533760098314),(722,15089887040847405711394),(724,64878904459323),(725,1058470170803519662),(729,698125016478736434),(731,128656753508527),(735,1058442131310518414),(737,14429864111),(739,508942495175229478),(740,15503655065),(741,136355079921832),(742,3187015),(744,15052993570294320398402),(746,252563344724350999822212415498),(747,118761685909711),(748,4612194960923368357905),(752,1058448728716075162),(754,8188248174),(757,463919145969926223),(758,981886980864598043),(760,8265136754352538648718),(761,4612194960923368480800),(762,1040445877025063113),(763,129207314809039),(770,1053945129088696474),(777,69821923118746315442839584),(778,1117010364996706320),(796,15704383567),(832,1117015863091470423),(844,122406174417886809864421391),(852,15089733922307694649371),(855,4612230989720588820512),(856,2287666511906099904526),(857,14942272563556993196059),(860,122105197422654854925770786),(863,129206173704365),(865,1058449279075868826),(866,127008761233583),(870,9150593984536695742522),(904,1117010369157455950),(916,6457126128998823690272),(952,128658297176175),(968,127005942472854),(969,9664077871),(970,508950743660183622),(972,15436726383),(973,1035906536960811024),(976,118761685827737),(978,15436464239),(979,121502545149984),(984,8264979067335235330075),(986,14497276047),(991,1053944579131490446),(992,292751570045681678),(994,79171347423262),(995,114363102445735),(998,1058466873409683663),(999,563014832325771326),(1004,8670987648019868508330),(1005,1058448728514674830),(1008,12349464726),(1009,127005942497455),(1010,8670987648019868377263),(1012,702597279756181536),(1013,12148154542),(1018,1012668200547315341821214998546),(1019,128657491705979),(1021,15705358447),(1022,136354878636151),(1023,4612194984015730008111),(1024,562985691509030944),(1025,517962341498273814),(1028,481917598943272974),(1029,36574359938868021761269782),(1032,127558852591791),(1033,1013423728900579470),(1034,70730204155680543035883546),(1035,562985691509096496),(1039,4464643552723061112888),(1045,292766965087731744),(1047,14631256187),(1053,65289816399338940839149704),(1054,8043483010116975058966),(1055,851283145722814619),(1057,977343248056573984),(1058,136353804157047),(1060,127005539819670),(1061,1117015867252465760),(1062,563016481593065532),(1064,14315123807345938333762),(1065,98967590600828),(1066,1117010367815278650),(1067,136353804115998),(1068,13825335326),(1070,16711999641),(1071,127008761372847),(1076,927837185045168150),(1078,7895909108658951815200),(1080,563003285641371677),(1082,127005338452110),(1083,563014832191529022),(1084,12013494302),(1088,16711639209),(1090,136354945687727),(1091,1117019165250478158),(1092,4501442453181932240922),(1095,1507471),(1097,123159127375905),(1098,66196252509633430609363084),(1101,292766964349526048),(1104,15704899695),(1105,549505682375499838),(1107,128657893703713),(1108,15033393248),(1109,12685058214),(1113,581888342203303770540000665626),(1114,120406858686539),(1116,3357663238224448061471),(1118,8321900591),(1119,65289669010057027776749704),(1120,37783433377478385053810730),(1121,123159932805150),(1122,102816753819802),(1123,33249407921889691792883726),(1129,12483256384),(1132,15571149007),(1134,1058466322848465038),(1137,15705260155),(1139,1058470169796755610),(1142,4169459592354651783182),(1143,103915594293390),(1144,7785332210516859183202),(1149,95667175825457),(1151,1053900590880849968),(1152,4169446081556575019022),(1154,1013423728900710542),(1158,1040449725315760270),(1159,1013426478417297472),(1161,1121514518004154518),(1162,1058469622188753101),(1165,118211594354838),(1166,14430126247),(1171,118211594494102),(1174,1013428127954157718),(1176,6124994634542446141472),(1183,1058470170803470504),(1191,1630392),(1192,68727396483131),(1197,563016481257480251),(1200,123314123386405015691821122),(1201,37783433278374451018612767),(1204,123157785567328),(1210,53332488683552),(1211,2914864804417272758289),(1214,126456320352314),(1215,936845490254913676),(1216,1040449725517127830),(1218,126458199466014),(1219,4058747614811778531342),(1220,7969889744139572134036),(1223,118211460325521),(1225,127008761307311),(1228,504437245273653262),(1230,1058448728514674833),(1232,563003285842886688),(1237,896276804355612686),(1239,3578947591070816616470),(1242,123314123386405014953541657),(1243,9150422813657874776121),(1251,15033565217),(1252,102265051283483),(1253,128656685785152),(1260,14497276114),(1262,8522904704549994856480),(1263,113253993013263),(1264,127007553347729),(1269,8707921672962785788108),(1270,136904701657257),(1272,644050482989621270),(1275,123617277192009961460531234),(1278,837768498281513018),(1281,15705161839),(1283,127005338476689),(1284,549504032906371119),(1287,3948013091778883608607),(1293,127008023134415),(1294,7564079388915934544008),(1296,16711565465),(1297,1035941169831927838),(1301,127001244287006),(1306,8375664084311025746090),(1308,981897980947316763),(1311,15503909074),(1315,123159932780577),(1319,15503999183),(1323,14430126223),(1324,13825335343),(1326,98967590600768),(1328,981886435136315482),(1329,11946811545),(1330,99517748945046),(1332,15503999191),(1335,102816485154966),(1336,8375628020875564843123),(1340,15033630753),(1341,118761685434439),(1343,127007485796497),(1344,136354877857856),(1345,309521886523473348041890078779),(1346,9664077854),(1353,563003285842821152),(1354,508960090113040416),(1358,127008090284182),(1359,126456320450662),(1364,1008919572671488015),(1365,15503917271),(1367,101716571013289),(1368,121510666354899),(1369,7969898751338826875028),(1370,837765749569536142),(1371,113257214238735),(1372,7969754636150751019153),(1374,14630739998),(1375,9150566928848098377817),(1376,1053969318881386638),(1377,101716973633686),(1379,15435948096),(1380,15436054639),(1384,8254914619),(1388,792729753094504593),(1391,990912328639144093),(1394,126457662529600),(1395,981886981603336225),(1396,102264782938136),(1398,129208119345182),(1399,129200737411102),(1400,113256207884352),(1403,508942495779250208),(1404,4501537039219601948703),(1406,8670983144970063831185),(1407,127558852329623),(1410,1117019716348870822),(1411,127005942481071),(1415,8707921672960638042284),(1425,118209849475225),(1447,549472143847800858),(1448,128658296397871),(1449,486447588594638895),(1451,12483256432),(1454,963872585039691799),(1461,549472143847866394),(1475,128656685785135),(1477,1035911484024561697),(1479,4464648029931456340016),(1482,74961665921305920362119200),(1483,644064778452729887),(1488,15705333927),(1489,15704481904),(1490,14630740080),(1494,136354877857822),(1495,129207784399023),(1497,15704998011),(1498,128655343706142),(1500,128655343722619),(1501,4612194978517702271008),(1502,1053944574902657067),(1504,927843781712404495),(1511,1035947775424913498),(1522,126458199507063),(1524,1117012568717582426),(1526,136353804116080),(1527,56826155070416369027842188),(1531,9150625516333104226454),(1532,1117019163908300858),(1545,136347428741232),(1547,126451824091248),(1552,4501487472134567878682),(1553,981897980947685454),(1554,1117019716349255887),(1558,117655731068958),(1561,126458199466096),(1564,355810211233259542),(1566,8486430117692468551751),(1569,126458870489184),(1571,1117019716348928168),(1575,8255332464),(1579,680086977596620831),(1582,56221692228171294584193082),(1583,102262836715632),(1584,1116994970424639603),(1585,136354877866095),(1589,945838393240854617),(1591,119859250683968),(1593,126450683093025),(1595,128658296397888),(1596,1035945575864393792),(1597,927843786074480655),(1599,7489873533320495882254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c04d81190509 0x5b40b98477058a 0x87419c8151045e 0xaa40c98141008a) (w 0x354135826d0822 0x2c41ab825701a2 0x76c56c40458b3e 0x26e0ab88b280cf)) (q (w 0xea420281551165 0x356214846881a3 0x1a3c07f80d10759 0x34605881c30cde) (w 0x3de0e581cd0b49 0x1bec1d4858701a1 0x3462b080250e46 0x226a0c9c18708cd))) (q (q (w 0x64c37d82cf117a 0x158410e80990432 0x70e1d480d1080a 0x64c0e181510919) (w 0x100c10e80990432 0x313a0a8c3a9080a 0x15840a886fb15ee 0x64e1ea846882a3)) (q (w 0xf74259842906ca 0x43432686270eb2 0x3e409481050212 0x1bec1d4840302a2) (w 0x4a62b0868f0ac2 0x704557819f03c1 0x2640aa899d0fc2 0x4a401781890d86)))) (q (q (q (w 0xea4202858701a2 0x4a608286fa81a3 0x2a520a8c0c7081d 0x40c33a41c398d6) (w 0x40e08c86330c22 0x1a3a08cc41b0889 0x56c05a41e18252 0x8d45d042a58586)) (q (w 0xb3e049839b058a 0xef401580bb0ba9 0x58c07a80f1074e 0xae048835d0a7a) (w 0x58e37081391099 0x243216bc7710bc9 0x26843c342dd8886 0x1e94263879885db))) (q (q (w 0xc3e2cf899885ef 0x20ac142816500f5 0xc6c22d407b8b3e 0x23407a820f1006) (w 0x1d4c08687310c8e 0x167c1c541658b3e 0xc460828646841f 0x1dea187c9c9061d)) (q (w 0x17c22a431b88da 0x1c740b286f4865b 0xf741d841658d12 0x1bc02f806c8697) (w 0x280a02fc351007a 0x3ca036c799040e 0x167c344802f06f2 0x3c62cf80f080df))))) (q (q (q (q (w 0x6ca079c59f0369 0x167c0db41b38b3e 0x6de2cf8288836b 0x3d2141c59f0505) (w 0x167c14240f58b3e 0xa262cf87ce850b 0x2be21bac59f135d 0x24400043798b3e)) (q (w 0xe2e04885a08003 0x21421cfc0910b45 0x2442e843a78122 0xef6048859a875b) (w 0x25da1e0c0910fe9 0x167c01744258b3e 0x110e04886b2805f 0x1aa2223c59f0d5d))) (q (q (w 0x167c43b44558122 0x11b6048869888cf 0x228a237c09108dd 0x167c27f44958b3e) (w 0x15e0488056893f 0x2772194c59f0651 0x2444da44a18b3e 0x12a60488960894f)) (q (w 0x12020d3c59f034d 0x24403f44818b3e 0x12fe2cf86b080ff 0xe6201cc0910071) (w 0x167c01343998b3e 0x9362cf824c804f 0x66a12dc59f04b5 0x167c114419b8b3e)))) (q (q (q (w 0x4462cf81108453 0xdea099c0910265 0x167c0e7437b8122 0x7d62cf81f4839f) (w 0x9f2177c59f05dd 0x167c224427d8b3e 0x13062cf88c68893 0x1f6048859f00f9)) (q (w 0x2fa048c59f0525 0x167c04d40bf8b3e 0xae2cf802a8137 0xba149c0b101e1) (w 0x1141f344c59872 0x82c3d3840c808b 0x131e0868343076e 0x31433488710f0d))) (q (q (w 0xedc3a986f5098e 0xd0a263c6890686 0x82c263840d009a 0x19a437a80ff0526) (w 0x22410584c70966 0xebc23b42938d12 0xda41da82bf0586 0xa4e10584c70526)) (q (w 0xafe1498ba50491 0xa942ce82f70bc9 0xb0e1ed8293174a 0xf6c0de859d057d) (w 0x10541d942bf8586 0x1a2215fc2bf0587 0x1d4c17bc6f5021a 0xb0c1db82ec86d3)))))) (q (q (q (q (q (w 0x1d0c15f875306d2 0xc6406442938526 0x2adc08280f4857f 0x25c01786470d12) (w 0xa4c04482bf0a66 0x99455842938dea 0xafe29b880a84cb 0x16209dc13b02ed)) (q (w 0x14d42f24059822a 0x5de27983e4822b 0x1792161c4ed05f1 0x56c18442ed8a7a) (w 0x5d40f7821685f3 0xba09bc5cb026e 0x8f40d941758872 0x17920f7c28b050e))) (q (q (w 0x2ecc2f24217871e 0xf6e01185e4847b 0x10321f2c08901e9 0x7450e44398416) (w 0x131e27d85e48967 0x42424481930c4d 0x19341ee86fb0626 0xa6434780f903c2)) (q (w 0x43437d4193853e 0x1a3c0c98759053f 0x20c15c82a08327 0x4343ac84db1312) (w 0x1a3c07c86fb0626 0x64c0f0864d05ce 0x78608486fa8327 0xf5418980d506d9)))) (q (q (q (w 0xd3c07c81e10c4e 0x42400e86268993 0x3e426480630df6 0xa0a031c1930d1e) (w 0x214c12b8199049a 0x39410e817300ba 0x2a405384690406 0x10bc1c6832d0f0e)) (q (w 0x3e437d83130106 0x176031834f0d1e 0x174031c1e10c4d 0x18c347405d8d1e) (w 0x20bc42285e480c7 0x99421684ed0762 0xf40b6848f0e46 0x2b419680d300e2))) (q (q (w 0x165c23480a703fe 0xf54014831301aa 0x3e4150878700c6 0xa602e834f0d1e) (w 0x1a3c01481290c99 0xf620182ee8053 0x17623b8259147d 0x1e343df855b0f69)) (q (w 0x86442f87790a6e 0x18e2e1815500ba 0x18c00580110f7d 0x8c455a81408023) (w 0x244c0f48219001e 0x2642e181550f1a 0x4415287790a6e 0x18e058828a8023))))) (q (q (q (q (w 0x32462b83fd0096 0x6f416740a98dc2 0x66423b83ef018a 0x8bc1a08853030e) (w 0x11415482330456 0x7b4082806b0c9a 0x95c14240d38df6 0x4a6054802e81cb)) (q (w 0x28a067c0e5019d 0x11dc0f681290306 0x5ce370868f0672 0x55c42480890121) (w 0x33c23b81ed0df6 0x87437d868f02e6 0x12fa067c6e10672 0x95c05888ef007e))) (q (q (w 0x62412785e104d2 0x1b840f680a9005e 0x2a634780cf043a 0x4a2067c04b005d) (w 0x39412741298476 0x8b411888530306 0x8ec154821d0152 0x1a3c09486fb03da)) (q (w 0x2a4069868e8153 0x34e29f85e48153 0x1792072c03f0515 0x7240db41298ffa) (w 0x6660d1802e82e7 0x17920d1c8590bc9 0xa6417a41e18712 0x11042cb86bf096a)))) (q (q (q (w 0x70415884a302ce 0x5543f281890822 0x59e02a800b001e 0x1792115c2f9040d) (w 0x59c21b423b8806 0x1ff42c5424d8016 0x11940d280c2849f 0x2dc1318267010a)) (q (w 0x441da84db0766 0x162c3fe8bf9175a 0x165c3cc81e303d2 0x32c115824d0436) (w 0x2c007815502ce 0x2d7414a401180aa 0x193205bc6cb0c1e 0x9cc3918627022e))) (q (q (w 0x8e45578179016e 0x61439440b7805a 0x2dc43c85e4822f 0x55408b814109be) (w 0x78c10e87990ffa 0xbc41a78278816f 0x6140e086bf05c2 0x3f426f84290282)) (q (w 0x2dc07c81030676 0x223c10d879903d2 0x10fc06680b50b2e 0x2c007803f02aa) (w 0xc240088055009e 0x68a05bc00b02aa 0x82404d853510f2 0x94c15885970162))))))) (q (q (q (q (q (q (w 0x67c07e8baf0436 0x1545578141091a 0x2c00882b50822 0x2dc0c481c1009e) (w 0x502005c88f02aa 0x2b0c0e2821902da 0x1f6c10c8155156a 0x242008c1550016)) (q (w 0x5543398597136e 0x2c0b981c48137 0x89c3c640b782aa 0x2dc2cb88010c9a) (w 0x4404480930136 0x2c3ed81c50392 0x8440d0409b82aa 0x6b42f2809b016f))) (q (q (w 0x4404c802d0a7a 0x55400587db0752 0x216427683108137 0x204c2f283fb016e) (w 0x6b41d4809b0206 0xb429e80930026 0x2c3ed80110132 0x9bc5f7409b82aa)) (q (w 0x241406582b50076 0xee46e88130352 0x21e454f81e707e1 0x5342f2842316ae) (w 0x55455a81410682 0x1e642cb87fd005a 0x7a418e8212816f 0x2de2cb8155016e)))) (q (q (q (w 0xd640f8857908d1 0x8042c5820d0852 0x7a409282130406 0x102a08bc799056a) (w 0x179412c882f0852 0x5540e2816d0426 0x5044558116824b 0x1e6405b84cb024a)) (q (w 0x2ad40e281c70076 0x1f6c01680930112 0x2d42cb87fd0016 0x2640aa80130136) (w 0xb7c242403b8022 0x20bc0a8845f08ba 0x1e6405b85e50996 0x1ff400281c70fb6))) (q (q (w 0x2c0e284b10132 0x55400980b50b2e 0x2de04d80110076 0x17941c2883d12f9) (w 0x1ac05b802511ba 0x2d42cb87fd0076 0x22404c80130136 0x55400587db0022)) (q (w 0x4604c83aa8017 0xbda01dc451002d 0x114401d889309da 0x26e14f868e8077) (w 0x179205bc33d04b5 0x13dc4c34117804a 0x1294229805a824b 0x5463c8802e80b7))))) (q (q (q (q (w 0x59e38984ed0e85 0x5ce3c384ed0e45 0x17920c2c3610f21 0xd1409941a1873a) (w 0x69601e87188347 0xcdc19083010a4d 0x79e0e880568353 0xba0f8c02f0096)) (q (w 0x30436342019022 0xef409942098dd2 0x2ec1fc831f0592 0x44401740bb817e) (w 0x8ae0a180f2817f 0x7fa126c2ef0e9d 0x1792131c095003a 0x9c01742658a5e))) (q (q (w 0x80c0fb820c84d3 0x80e442802e83ef 0xec2106ca590bc9 0x179212ec83b04ba) (w 0x254559426f81a2 0x1efc017427387c2 0xcac1d7810302de 0x247421f834307ba)) (q (w 0x82c0358adf0872 0x271c25982e684f3 0x3e41ec827914f2 0x29e213cc43f0686) (w 0x9e424383a307c2 0xe8a13cc06b0686 0xa0e53c81010926 0x3ec15c809509b5)))) (q (q (q (w 0xa0e1418429090a 0xbc042816f1129 0x1a4038804f0fd6 0x40c195803707a6) (w 0xa0c23483dd01f6 0x814218429581f2 0x141844205806e 0x4ec0a08205018a)) (q (w 0xa5400f800712fe 0xcac07d8103006e 0x3e423483dd07a6 0x224a14ac28304f2) (w 0x100429a8051098e 0x31413c83a907c6 0xdc034804f005e 0x7407c810105ce))) (q (q (w 0xa6614a89c714f2 0xda445381cf0325 0x29e404a810108c2 0x6ac070808108b2) (w 0x100401b80710532 0x9e407c83e305ce 0x271c00e81010506 0x502040c29514f2)) (q (w 0x1c4070816d033e 0x50415c88be81c3 0xd601b80350542 0xd40c9c7b500d1) (w 0x98c05380ad0106 0x271c04a801d0102 0x3e414a8a790202 0x6ae07c857c8103)))))) (q (q (q (q (q (w 0x271c23484930911 0x64a0d5c0f90356 0x40c23484890042 0x64e07c81ab14f2) (w 0xb7c2eb81f90375 0x10bc24482b90042 0x3e453c810308d2 0x36413940218102)) (q (w 0xd206cc4690912 0x98c05680a70106 0x25406c89c7003a 0x8607c81930042) (w 0x3f404a801d04b9 0x8607c802101f6 0x38201acc730e9d 0x25420882190196))) (q (q (w 0x1fac040809d001a 0x1c40288a5704fe 0x3e400e8069009e 0x271c08082e7006e) (w 0x10c2006c02107ba 0xbc3f5816f010a 0xf4c0348071009e 0xcac0818037090e)) (q (w 0x3ec07c8a790042 0x138c18b4069801a 0x81406587db05f6 0x25fc09d81df0282) (w 0x1a400f80070006 0xcac2438037131e 0x29e407d810307a6 0x3e40408021001a)))) (q (q (q (w 0x40c26d89c68007 0xf52003c0050012 0x1c00e8a79125a 0x160018009000a) (w 0x10cc07381051029 0xa9c4f5831f0646 0x2a741d982b10f32 0x27641ac8003066a)) (q (w 0xe0417e80990806 0xfec4ec836504ce 0xd4c1a8848907a6 0x40c032835507aa) (w 0x1e00180f901f6 0x7140e3816d091d 0x24085802e8013 0x136c3da82a7002a))) (q (q (w 0xcec0ff80ad066a 0xf5454e83030f32 0xf7404a80a70106 0x1c001800501f2) (w 0x1c04a83dd04ba 0x1662001c00501f2 0x1407c80ad0466 0x160018a79012a)) (q (w 0x29e400283e30b31 0x2b9c06b40038006 0x1e04d8758800b 0x3651581090c3d) (w 0x179200ac1bf005d 0x863a9801f89d6 0x179201bc4d50df1 0xedc53d4069852e))))) (q (q (q (q (w 0x20627781e680e3 0x2161d983d10769 0x600085db05d5 0xc601880330985) (w 0xf0204ac4e90bc9 0xba04dc08f072a 0xe1c2f2409d8306 0x2f3c03e873e815b)) (q (w 0x2af42f240cb8d36 0x366281868e81af 0x1e2070c7f70bc9 0x17340994079834e) (w 0x116c1f682c7055e 0x97c25040e792ea 0x16ea07ec75301f7 0xbb401641018716))) (q (q (w 0x42e3d887388207 0x311a09dc03f00c5 0x25f42f2416d864e 0x12a4047839e82df) (w 0xae073802b1112 0x1e4c186805701dd 0xe2c35c40e7805e 0x4b409581b481df)) (q (w 0x64e194802c8307 0x1e420cec19d0d09 0x2b1c2f241ab8012 0x6ee5428800836b) (w 0x116a01ac0d30069 0x26c25441bf872e 0x71e0e5807a8137 0x6aa0e7c613005d)))) (q (q (q (w 0xfc0d5c157030a 0x7e6044828b03bf 0x7fe08880f1005e 0xb2102c1f901e1) (w 0xe0a0bfc00302fe 0x1b7a12ec1790fb2 0x2243094263822a 0x64a133c25f08e6)) (q (w 0x9ec044803f0796 0x2241ba427388e6 0x6bc133802e84f3 0x293a13fc723035f) (w 0x3941114283846a 0xa660608204852b 0x43a05fc0c1017e 0x2640d5429f94b2))) (q (q (w 0xa6614c82688543 0xc22157c3a1004d 0x8a436d42b582ae 0xb1e0b385e48573) (w 0x1b2c36f85350571 0x2fc13f42b98806 0x4543a3427f8572 0x456201827f02ce)) (q (w 0x11c1e5802b0059 0xae0178089007e 0x9fe1db84a50d99 0x127c10e85c9136d) (w 0x14d436d86d104fe 0x132c43a427f8dbe 0xb26005802e8573 0x9fc13184ef0372)))))))) (q (q (q (q (q (q (q (w 0x98e08a84030db6 0x2e5c13fc0990795 0x45429a83870e8e 0x81401542cf84c6) (w 0xc64245827b08e6 0x2214037402b8182 0x1d84015406f8182 0xb7e20187530d42)) (q (w 0xedc1df84a50059 0x13bc10142e7893e 0x45416f82730407 0x8ea16fc2cf04c6) (w 0xb7c3a18203059e 0xd444f04203822a 0x98a037c06f059f 0x912139c11504e6))) (q (q (w 0x13bc017816d0016 0x98c037827305bf 0x1d22037c1150406 0x1d0c08ac4a104be) (w 0x53a037c26300de 0xb20a7c4a5057a 0xfc111832f046e 0xba101c0c104f6)) (q (w 0x191c11d8a590316 0x1bc0018387020a 0x1bc00181928317 0x11ac1ef8506846f) (w 0x13bc276802f02da 0xb4201835d046e 0x62c0378003070e 0x29840cb85088477)))) (q (q (q (w 0x100c0b68a0708d6 0x7ec06f4197870e 0x37e10984b9074a 0x87406f804b0455) (w 0x65c01781d10482 0x97c290884d0826 0x15a4130863b0e92 0x59c38986cf0e8e)) (q (w 0xc08280f90476 0x29e206fc18b00de 0x37c03789c714fe 0xba453f86468317) (w 0x65c16f8236832f 0x1bc0c580df020a 0xbc277844883f7 0x98431d805f00a6))) (q (q (w 0x62c0fd87430ad2 0xc016810501be 0x1b92029c06f01f2 0x1baa037c4030452) (w 0x1bb434a84030056 0xae03786c70dd2 0x9ec10180410aa5 0x1bc01586c70262)) (q (w 0xca2015c6e90806 0xac001802d02e2 0x14c14b86f50dd2 0x212402e82d28057) (w 0x22e401781570f22 0x17b40ff4041854a 0x9640e140538e3a 0x1b7c3c8884905a6))))) (q (q (q (q (w 0x25c1e7405d82ae 0xcf414f802f00ba 0x1b2c36f86d110aa 0x77c017405d8b02) (w 0x1be17288b90642 0x1dfc15281bf0059 0xcf4239808900de 0x1be2c487210eae)) (q (w 0x10206fc47300b9 0x14e401680df0112 0x1702020c05d00de 0x2e3c03b81e50716) (w 0xbc0e88047141e 0x224152871b0356 0x1a5c13d8473007e 0x1bc29c802d0082))) (q (q (w 0x8d4091404180ba 0x1be55f8a9480bb 0x1bc04b89f10355 0xb4c12c852480df) (w 0x1bc04487911092 0x10f414f802f02ae 0x1c4c3a3873917d2 0x149a020c5810082)) (q (w 0x13b40ff8a950176 0x1b4c34986d1067a 0x174017406f817e 0x308c102826880ef) (w 0x1be020806f1472 0xb1c3fb823f00ed 0x10403787130d9e 0x26da020c0530056)))) (q (q (q (w 0x55c048821d03fa 0xd2c11c406f898a 0x2124169818f04b2 0x2460ab8791030a) (w 0xbc05dcbc103cd 0x1bc044809101bf 0x14c369869310aa 0xac020820700da)) (q (w 0x97c391406f817e 0x5c6048802e817f 0x1b2c0c2c0bf0941 0x1be029806f0317) (w 0x1b4037820701c1 0x242037c02b0082 0x2fa40f882070132 0x1a6c39d87130bca))) (q (q (w 0x1fdc036805300de 0x1060158041040e 0xdd401f80890109 0x2fb43a982bd04f6) (w 0x183a029c6db0bda 0xcd41a3833100a2 0x8d42db802f021e 0x215425282bd05b6)) (q (w 0x162401286df0da2 0xb403c878c80db 0x1be0158757054a 0x1bc29c8c250059) (w 0x1be020802b046a 0x11c1de844f0265 0xbc1cb8391011e 0xfc1e581ab005a)))))) (q (q (q (q (q (w 0x1d5c09f847d0112 0x14c03687690d4a 0xb7203cc02b0082 0xb415e827b007e) (w 0x1b403780790a72 0x14e020802b00a6 0x1b6c5f68b970445 0xbc4db8af680db)) (q (w 0x215425285b707ba 0x97c3c6406f840e 0xa5401640798942 0x1bc06080790a72) (w 0x104015805300da 0xcc4028861680a7 0xbc0878335068e 0x88c01f805680a3))) (q (q (w 0xbc0e880510e72 0xaf416d82350b6e 0x1d1c3a18be9094a 0x1624029869b0e76) (w 0x14602080250056 0x1dec2db8a09005d 0x14e01286db0506 0x1b6012805d04d1)) (q (w 0xa6401281b90bc9 0x94015805300da 0x1d0a029c0510082 0x11342f2406d80da) (w 0x104012802b00da 0xba020c05300a2 0x8240ff405186ee 0x1baa029c0410dca)))) (q (q (q (w 0xfc11183cb04f2 0x68c1c8406d84f6 0x1be37686eb01ba 0x81c37987ff0df5) (w 0xef42f7847100de 0x11cc023808f08da 0x3a4036802d04f6 0x1ba434a802b0916)) (q (w 0x10437a86c70412 0x110c0bb404180a6 0x11c409185ef005e 0xb9426c84bd08d6) (w 0x81c3fb86d90dc2 0x1b2c21a86db09da 0xc016848b0d26 0x6ca023c0410056))) (q (q (w 0x13b40e8804b04ba 0x1744498753005e 0x14e0868207046a 0x13645a98145005d) (w 0x2fb43bf82e50f1a 0xc01687110a72 0xfc0978b4e80db 0x1e1c017839904be)) (q (w 0x1dec17281770792 0x304001802d0e3a 0x1efa037ca030ae6 0x78c5314085807e) (w 0x414322878112c6 0x119c0cd408f8ae6 0x3760278ac08123 0x1b4037808f0122))))) (q (q (q (q (w 0x104015804700a6 0x22412388fe80db 0x1c6c02581f301e6 0x5dc05f8c20811f) (w 0x1b401781d1011e 0x3040298a0300de 0xc01680470ae6 0x662023c0410056)) (q (w 0x1d043a484d902b2 0x291c13082070fee 0x59c38986cf0e86 0x11e020802b008e) (w 0xa045b581e306f9 0x205c00340538006 0x42c01781d100a6 0x8d402e84350ea6))) (q (q (w 0x104086802b040e 0x229a029c047004a 0xc3a9884b012a 0x11c0128041021a) (w 0x2404017406d80a6 0x1dfc02f8195007e 0x14e430a8855006e 0x424001802d01f2)) (q (w 0x1ac036819700a6 0x10402381050056 0x187c233862680df 0x65c03782cf0212) (w 0x104082805300da 0x14e41144047808e 0x31bc3728003005a 0x10402386f90dea)))) (q (q (q (w 0xac103801680a7 0x5fa015c0530082 0x1bd401586f309d2 0x1040238c6f0df2) (w 0xcdc21085268057 0x11e25380388083 0x14e020821f0b4a 0x131a036c0131021)) (q (w 0xd3423d406f8ada 0x76402c828a811f 0xae40b640598086 0x24601f804b005e) (w 0x1e1204ac0b103fd 0x2ea05fc56d0452 0x2ee27686930da6 0x120a070c04b0101))) (q (q (w 0xaf413f83e10276 0x1e1202dc05b094a 0x58a03cc6df00f2 0x103a079c4130852) (w 0x25636580f3012a 0xadc06182510765 0xac2428429009a 0x140c0ff8722809b)) (q (w 0x2aac1ee8065044e 0x254026840f0162 0x136015859900f2 0x134178832b1555) (w 0x1b7a026c02b0b32 0x7fa032c721017e 0x1c7203cc0c30166 0x10a409c80790942))))))) (q (q (q (q (q (q (w 0xddc38e40798056 0x2c4005802f0222 0x2542b68079081e 0x1664026838700ca) (w 0x22415a40658056 0x24404080f5005e 0x1b4c34986cb0db6 0xcd41b7407980ca)) (q (w 0x19a432383210242 0x2cc04681d111f6 0x44461c81ef0162 0x244005802f14b2) (w 0xb84026802d0b32 0x19603c802b00ca 0x19438e800b00a1 0x1341c380790ada))) (q (q (w 0x13b413e404d8b32 0xa4409a8b0e80a3 0xbc40ad80b5160a 0x17602e82350b56) (w 0x13602680658056 0x1e624283d70be9 0x1f3403081370bed 0xbcc03c815b11b2)) (q (w 0x2c4072833280c3 0xbcc03c840f0582 0x1360158599009a 0x13436382970361) (w 0x1e6032804d0dca 0x13403c814f0421 0x144174404d8b32 0x1e600183870676)))) (q (q (q (w 0x29a028c0510c8d 0x2bc00e84e115fe 0x11a41aa83d50106 0xfea048c429069e) (w 0x3e403c809100a2 0xe1c07f80c3020a 0xac026800305c6 0xac2cc80610b32)) (q (w 0x1bc098405180ca 0x14e42d4406f8a72 0x1b94037802c80f3 0xc02886c70df2) (w 0xec03c406f809a 0x1be43758003005a 0x19402680510d8e 0xec030806e8077))) (q (q (w 0xee015805d0056 0x13040af81010291 0x277c05e80b91012 0x122c098804d83fe) (w 0xe2028c6e50d2a 0x1040ae83ad078e 0x1961228a4e80c3 0x3094056406f8076)) (q (w 0x2461058a3e80f3 0x1a8204ac20b1435 0x2282053c12b0b8e 0x92c2f240af8b6e) (w 0x1e140b681f0817f 0x14d41d087690d4a 0x17cc39140e5848a 0x101407285e481e7))))) (q (q (q (q (w 0x39601d8a030076 0x1b1c37989cb00a1 0x2112028c03b01ca 0x39642a8bed01f6) (w 0x8f401580510122 0x13437240518076 0x1a5436386f301d2 0xec2458a0300a2)) (q (w 0x1dfc06e8198809b 0x1c4442a8bed0c2a 0xb4084823d0a72 0xec0268a030006) (w 0x1be44ad86fa80a3 0xb450180510d8e 0x13601d804d0006 0x132028c387022d))) (q (q (w 0x254072406f80de 0x97c0e34091822e 0x1d843c38bbd1002 0x2bc04840dd8db6) (w 0xac037804d0076 0x1bec29c817a8123 0x1b1c37c86f30dea 0x254016803b0122)) (q (w 0x246015806f009a 0x25408b82cf0c29 0x13a40ca800c815f 0x4140cb80af1142) (w 0x25404882110212 0xec015804d00de 0xae10b800d8b32 0x179201dc38f02dd)))) (q (q (q (w 0xba026c38f18c2 0xea401d406f853a 0x1de400f87868077 0x13200fc3a9071e) (w 0x4f42f2404d98c6 0x34026838f1506 0x85c0c08798809b 0xac401d801f009a)) (q (w 0x1d3a00fc3a9001a 0x341c7801f0042 0x16dc017401f8752 0x17943b88b510043) (w 0x3400f83a9071e 0x34564802a803f 0x1584015403b8752 0x2c3d2402b8076))) (q (q (w 0x3400f802b0ff6 0xac0068ac6803f 0x2fe42f2401f803e 0x14dc3bc402b801a) (w 0x494076807c8077 0x1e3401d85e4809b 0x2641b5403b801a 0x25600585988123)) (q (w 0x2ecc211823f005e 0x1b8401d80250f0e 0x8640f480088077 0x2be04c81550b86) (w 0x87424040e5805e 0x45e0f48a648203 0x2ba090c20b0155 0x31fc1ec4125887e)))))) (q (q (q (q (q (w 0x249c1da83a3054e 0x82c0488099018e 0x2a541db8342818f 0x13e027802e8257) (w 0xb22080c1010509 0x20bc015412f8222 0x1f84077802e8263 0x884113863b012e)) (q (w 0x1cec4008285043a 0x2f405c87470d36 0x97c080825f0182 0x93c01d882f0262) (w 0x2f0407240ef801a 0x17aa072c03f0242 0xafc0768325116a 0x1b5c36f89690d9a))) (q (q (w 0x2440168c3d0d96 0x2ee2090c0250162 0x9436584c50016 0xbfc01980008017) (w 0x1d4076844b064a 0x30f4090800b0003 0xfd40588091005a 0x1b2c2b186d70d26)) (q (w 0x394063400b804a 0x3bc01580250d96 0x16fc62e4033803e 0x31ec1f8802f022e) (w 0x2d741458425007e 0x2c01980f10112 0xac5dc80250d96 0x3bc00f803b001a)))) (q (q (q (w 0x31c05780ce8017 0x82c21f80ab110e 0x159c09485670bca 0xec00f800d0016) (w 0x2543fd400b81de 0x2e006800b0f4a 0x2c5408c6f0369 0x340e9402b801a)) (q (w 0x2c3638ad10016 0xee06682d48067 0x12642f883d90421 0x33417983bb0076) (w 0x1d4572803280eb 0xac006800b003e 0xb4170804c8067 0x195c21483af081e))) (q (q (w 0x1b1c34a80b10166 0x7c372812f07ea 0xac00686f11502 0x243a026c00b0066) (w 0x33418c83bb0076 0x2c00f8033009a 0x31dc05f401f8056 0x340058a81003e)) (q (w 0x7e00181288017 0x1e6c3b9402b801a 0x38c3328b8b00be 0x1e6407f810901f2) (w 0x191c0b082e88067 0xee3cc803309d6 0x310c00580050055 0x16005810d001a))))) (q (q (q (q (w 0x7e006801f0015 0x34002882f0076 0x16005810501f2 0x2c08688a9003d) (w 0xd3c16589148057 0xee5d980d5076e 0x118c1ea808301d5 0xfc4574801d0076)) (q (w 0x1ac001802d01f2 0x7c002802b0752 0x340058109020a 0x2ba40b083f0803b) (w 0x3e400f802b003a 0x7600581050212 0x1e943fd8afd05d1 0x310c3cc803309d6))) (q (q (w 0x340868005003a 0x254437d40058016 0x2c36380030ffa 0x14563800d000a) (w 0x60c02b4005801a 0x3613384568017 0x7619e87870db6 0x7400fc18b0e39)) (q (w 0x3f43ac401d887a 0x2a4c370402b8da2 0x1e1a01dc6cf0067 0xdd2006c743001a) (w 0x45422b80c103f2 0x7400f803b001a 0xc2c365400d8056 0x7e0e8800a803b)))) (q (q (q (w 0xca01dc03d0e7d 0x22e40374033803a 0x64c00681a50066 0x2ba01dc00d0076) (w 0x1c7201ec27b007e 0xf401788b901e6 0x11cc04d8a94807b 0x1e1c3b686a7067a)) (q (w 0x1c8c1c88417034e 0xcc01e802d034e 0x5340a040338076 0x3c489403d8b7e) (w 0x13604c8155015e 0x97c08082ad0001 0x1343a4802d0196 0x38401786cf096e))) (q (q (w 0x1a6c39d87130e86 0x1242000c0230e7e 0x51c3ca807b0976 0xe9c2dd84ab0556) (w 0x75c070846f0716 0x2e405e828703aa 0x18ec119894e809b 0x2a541db837b0766)) (q (w 0x3c4044828b0092 0x149c210841f009a 0x1d0c367874904be 0x1a6c39d843d0e26) (w 0x43a080230e7e 0x2f3c2f24001800a 0x8c01d80330002 0x402000c00d000a))))))))) (q (q (q (q (q (q (q (q (w 0x14011875904be 0x6000810b0da2 0xba006c15b06b5 0x1a4c369829d03ce) (w 0x2f0403740338db6 0x26ac36240338066 0x8c01981028077 0xee44fe4033800a)) (q (w 0x27b405d8373005e 0x1b2024c6cb046a 0x9643f188490ab2 0x55c042803b016e) (w 0x1400e80490d96 0x1b6c01980df0db6 0x7600086d30d26 0x23a019c3a3061d))) (q (q (w 0x12b4019830f00c6 0x12c150802e8067 0x7ba019c033007e 0x1bc01dc04b03a2) (w 0x96a024c0050066 0x124006404d807e 0x29a2024c001003a 0x8c0818049048a)) (q (w 0x61438e4049800a 0x12600e804900bf 0xfa405a80130575 0xcfc026401382b6) (w 0xee40ed887504b2 0x1f8c0f48141091e 0x1362578559160e 0x134408800f0f7d)))) (q (q (q (w 0xba026c01302ae 0x134017803b01ba 0x12400280130046 0x7402f8001003a) (w 0xbc025801e803b 0x14ec60b875b053a 0x1401185e5003a 0xee16180f4803f)) (q (w 0x14011801f03c1 0x90c365401f803a 0x7e00e801f0e32 0xdd404483151235) (w 0x244058803d08ee 0x2dc01f80430c1e 0x14fc016820b059a 0xf600286d70db6))) (q (q (w 0x10e000801f0249 0x16ca024c1bf01e9 0x1360c6840d03c6 0x17e22a84a908b5) (w 0x17c1ba83971529 0x1a7c5f284450842 0x30cc29f833d0eb6 0x7401e8043005a)) (q (w 0x8c2f28001003e 0x34c016403d800a 0x18c62b836a8087 0xcf4619405f8096) (w 0x17c016804b0092 0xf401780230bca 0x400f801d000a 0x97c0928174807b))))) (q (q (q (q (w 0x1b2c38e87230093 0x7c01e87190086 0x140008023003a 0x1d3a00fc02b003b) (w 0x74368801f0486 0x1b440248758803f 0x8cc3f0403d8ea6 0x224046802f0c7a)) (q (w 0xb429f807d01c2 0xac3a78753007a 0x1a743a58715003e 0x41fa8005003a) (w 0x7618286ca8003 0x1de200fc993005d 0xba015c73f1776 0x624017403d8296))) (q (q (w 0x1260aa802e8087 0xba02ac055005d 0x714017405f8382 0x1b60ab802e80c7) (w 0xba037c1ad0f49 0x76c017407583ba 0x1f60d688a080f7 0xba041ca63005d)) (q (w 0x170c01740858fb6 0x24651a802e811f 0x21a204ac123005d 0x6b4302409b835a) (w 0x2be2f0802e8157 0xba059c533005d 0x20fc01740b58a8e 0x2e65d7802e816f)))) (q (q (q (w 0xba051c0a3005d 0x46c01740198032 0x19e033802e8177 0xba05ec1ad01cd) (w 0x49401740098012 0x2fe001802c805f 0x1a22060c0230369 0x1a3a063c68509d6)) (q (w 0x502065c6890be6 0x21642d440cd82d2 0x1b1c0008672819f 0x1b2c27d843501a7) (w 0x37618d877281ab 0x7a06fc1bb0d1d 0x31c121401f848a 0x31e00286850ce6))) (q (q (w 0x1252070c38f0491 0xe14342868d004a 0x542063c0c7000a 0xb9c10e80870126) (w 0x19d433f83c515de 0x31c00286890d1a 0x8200fc0c7003e 0x6c063801f00ee)) (q (w 0x2eb40ce4017802e 0x1de2cb8005003f 0x5e01082c9002d 0x9457783770d11) (w 0x1400b868d0cea 0xcd44f087c48043 0xf0a071c689021e 0xcac1a487c701b6)))))) (q (q (q (q (q (w 0xaf425280e30cfe 0x1a241bb853510ae 0x1a1c27a80250d1a 0x19d406380170042) (w 0x9c00b4021800a 0x840018857004a 0x5e0028689000a 0x86378853b0369)) (q (w 0x1bc200bc01b002d 0xbbc34240c78486 0x396616837681b7 0x861d4811d0041) (w 0x254429d84a10d09 0x4344868f04be 0x8400b80d301cf 0x1e6407d801c81d7))) (q (q (w 0xcc00640ed802e 0x592019c0170e3a 0x3b401980ef90ba 0x21643cc81af02ce) (w 0x840758173003a 0xb200ec0170b32 0x1b1c4a8853f005e 0x1bc437d801715ca)) (q (w 0x1bac20c801d023a 0x4ac4c24021802e 0x5c33c867312a2 0x1374576868f0d12) (w 0x7400b80010cfe 0x4c3cc40218042 0x5c00e85990042 0xa9c1d9802c8027)))) (q (q (q (w 0x27c01d8089076e 0x1b9433a809b152a 0x76578801713be 0x4c010c6f50dd6) (w 0x4065402f802e 0x4c52c80d5005e 0x3a40634013802e 0x1bd2017c0171406)) (q (w 0x34c375802f003a 0x39c00980171406 0x5c0098a0301a6 0x40608004803b) (w 0xbe00b80131406 0x26402483150431 0xb40c880050416 0x11dc37d802f0a7e))) (q (q (w 0x1b9437580e90de2 0x4c50180010dea 0x11da017c01d002e 0x82c0268099039e) (w 0x1b4031403384be 0x7240278033130a 0xa1c30584131186 0x1a3c12f85d9088a)) (q (w 0x1a2433f8bb503d6 0xbc33986750cf2 0x7600e80170026 0x4c50180010041) (w 0x19d2000c01d002e 0x4009c6730196 0x5c1064001803a 0x8603b8000803b))))) (q (q (q (q (w 0x8401180050a5d 0x4e00280128043 0x8400c821d01b1 0x6600286750ce6) (w 0x143398017019d 0xbc00c80de805f 0x165c00286730cea 0x5c10680198002)) (q (w 0xbe00c837711a6 0x84000805d040d 0xbc1d48bb30067 0x2e8c62f8032805f) (w 0xf6c00c802f003a 0x6600b801914b2 0x14d4577809902e1 0x64000868d10ae))) (q (q (w 0x165c0098021000a 0x215c13240018002 0x5c42c80050006 0x2fa002c001000a) (w 0x8c0008013806a 0x165c00b8799000a 0x217453c4017800a 0x165c0028001002e)) (q (w 0x67c1464001800a 0xac41ab83e7016e 0x402185990172 0x5e1358000800b) (w 0x200cc1870001 0x314000401d8086 0x8e12980008043 0x2017c2550001)))) (q (q (q (w 0x274000403383da 0x10e1368000806b 0x2026c2b30001 0x239c000404f858a) (w 0x18e042800080bb 0x203bc8c50001 0x10ac00040858672 0x2761ab80008137)) (q (w 0x205bc35f0001 0xdc400040c186ce 0x2460488000818b 0x2063c3cd0001) (w 0x2ac00040cb837a 0x33e1f380008157 0x2057c0af0001 0x2cc00040d3891a))) (q (q (w 0x3561f780008167 0x205ac0b50001 0xfcc00040c98192 0x37e440800081b3) (w 0x2073c4970001 0x29bc00040eb87fa 0x3ce208800081db 0x207cc4150001)) (q (w 0xaa400040fb884e 0x2e605c800081fb 0x2080c37f0001 0x44c00041038736) (w 0x28e05180008213 0x205dc0bb0001 0xa34000410b86c6 0x1160228000821b))))))) (q (q (q (q (q (q (w 0x2054c0a90001 0x23043c640018526 0x84061410f8efe 0x42402a80108227) (w 0xcf40418b948023 0x38605080e080ab 0x1a0202ac0550165 0x1d3c39385eb0106)) (q (w 0x1340be835900aa 0x11dc07080c90066 0xf40734055800a 0xd4086403d8462) (w 0x21b208ac055006b 0x23c0418067067e 0xf4069810d0092 0x46e02a81150036))) (q (q (w 0x47600280a10491 0x12403380590c39 0xe7437886850cca 0x46c04d811d0a76) (w 0x6c01e80d30166 0x1fec1268055022a 0x5202cc0050142 0x9c40cf804901e6)) (q (w 0x34c02c809d06e6 0x11dc02a803d022a 0x1fec0508013000a 0x4416b4013800a) (w 0x1c8423c877e802b 0x2ec33a403d821e 0x238c1c780148093 0x40a00ac013000a)))) (q (q (q (w 0x540198055811e 0x16009800508ee 0x179429d802b0739 0x1dc400984030166) (w 0x5615880b90022 0x224c024838906f1 0xae3b884030006 0x1dc401580150499)) (q (w 0x100c15880b90022 0x11408c40118026 0x5605980c9003a 0x2c412b841b07fd) (w 0xd4067809d008a 0x5423b804d06b2 0x4406483190026 0x95c1fb4005800a))) (q (q (w 0x11405480c30162 0xcc00e80af013a 0x5423b8054802b 0xcc00980050e72) (w 0x20c53c40058022 0x160088033000a 0x4600b80430281 0x1792009c2c90009)) (q (w 0x1ec04d40158142 0x4c070401780ea 0x165c0098477018e 0x840354005800a) (w 0x67c048888e8027 0x18c00e805f0046 0x140368095048a 0x8744e381b68047))))) (q (q (q (q (w 0x8c05a82190592 0x17c05181c9002e 0x1b40748245003a 0x2200bc005012a) (w 0x1b405b807701e6 0x17940788856803b 0x12d414d836d0026 0x2407d84a303ee)) (q (w 0x7405880f301f2 0x28431c8089011e 0x324019804f016e 0x1b404a8017046a) (w 0x4041004013800a 0x39c1168009001e 0x16002806d0026 0x2609680a70d29))) (q (q (w 0x1bea007c0270009 0x210c55540138512 0x2aac16c800c802f 0x24c200ec15b0132) (w 0x8e3e0815b0112 0x2aa43a580810dd5 0x224038402b8d3a 0xcf461c8a95013e)) (q (w 0x56c080800c806b 0x41c42e8406801b 0x9c00285610e46 0x14015853d000a) (w 0x1664006802d01de 0x12c23a8c388057 0x1262cb801c8087 0x6402e8a71005d)))) (q (q (q (w 0x49c0768ab914ba 0x2340588633069e 0x7fc05e85210112 0x1bb437c85611872) (w 0x1bec37289df0d2a 0xe1c016800514b2 0xac02482e30b2e 0x1c8c0258022809b)) (q (w 0x1401380050ac2 0x132c06987e88047 0x191c20e821d045e 0x2340588219044a) (w 0x56c07a81ff0112 0x1340118ab70e3a 0x14024802d070e 0x502011c02b0b2e))) (q (q (w 0xbc03b81530032 0xaa016c2150436 0x744021402f8092 0x100c01780ac8093) (w 0x296401585970046 0x3400e4023800a 0x30b452c816a803b 0x14011801d803a)) (q (w 0x1b9401a86ea8047 0x102417a402b8dea 0x6402e83070726 0x37c085810d127e) (w 0x9a017c0230562 0x13600280d1071e 0x15c22380f700c1 0x1e1c3a980558f0a)))))) (q (q (q (q (q (w 0x1343b08ab70e3a 0x2964017802b0012 0x9ba004c023000a 0x242cb838f14b2) (w 0x1b9a004c0050046 0x1b944ef86eb0076 0x22f403f402f8dea 0x1a9c3b687230df6)) (q (w 0xe242f280050ac2 0x8c0028a590012 0x1a1429d816a8013 0x1452c80230012) (w 0x1bac01a802e8013 0x296402140238dca 0x124157403583a2 0x1baa021ca590077))) (q (q (w 0x5e52c8049002e 0x296400b8049005d 0x8740ad80e6802f 0x5c00286e515ee) (w 0xac0174017800a 0xac01a81a08057 0x10140028a59002e 0xec01140178012)) (q (w 0x1400b840514b2 0x126c07340178012 0x191c1d9823300e6 0x1d8401c84a7076e) (w 0x25c32340238ea6 0x1d8401c84a70046 0xa144fb87530082 0x1e1c38e86a10ec2)))) (q (q (q (w 0x8e00286f5039a 0x1cc04b849b0765 0x14c323402b87c6 0x8c10e80e70056) (w 0x1d8400281cb039a 0x1bd43c3871d0d42 0x1452c800b0ea6 0x1cc2005c6f50ec2)) (q (w 0x8e3bd8a590a2e 0x191c018828f008d 0x22c0d480f50222 0x1452c800b01ba) (w 0x1c743508761080a 0x1543bd87530f0e 0x1e1c37a87530046 0x1d843508ab70e3a))) (q (q (w 0x240028a59002e 0x5e1f282748017 0x1a2011c5970015 0x24202800514b2) (w 0x101400280430046 0x83a011c0230012 0x8c0028a590b2e 0x1400e800b8016)) (q (w 0x24202800b01b6 0x1a3a004c00514b2 0x6c004400b8ac2 0x5e0e880168037) (w 0xb44c0846b11e1 0x2c4084802517ee 0x6c07a80890516 0x5c14b401d8012))))) (q (q (q (q (w 0x6c002801d1826 0xfc13f8050802f 0x5e004801b002e 0x5c012824500f1) (w 0x9410b801b0012 0xa8a00bc01b0012 0x6c004814f00b6 0x5c002806f00fa)) (q (w 0x19fa00bc0090212 0x340a7868d01c6 0x13bc33a8009004a 0x39400280170d12) (w 0x19d401280050d12 0xbba006c009002e 0x14006868509f2 0x3600b8009004a))) (q (q (w 0x13d406d800900ca 0x9400b800d0d0e 0x4a004c0050012 0x296400480bf0a7a) (w 0xa24003400d800a 0x1e52c80bf0a7a 0x101c16880930051 0x1c2f280030ac2)) (q (w 0x2fc29e800d020a 0x1e0028a590012 0x1c00480030211 0x12005c00b000f) (w 0x2405f853d03ea 0x3f2003c00b000e 0x2bdc0024009843a 0x22405880ea8017)))) (q (q (q (w 0x3240028c390516 0x324002804b000e 0x31407e400d800e 0x19d2009c007046a) (w 0x6e53c8017801a 0x24005c00b0d11 0x1c53c801b001a 0x34052800a8013)) (q (w 0x47a005c009002e 0x19d43198c79011a 0x165c05f80030026 0x191a00bc00b0012) (w 0x13ec025810511da 0x1140bc80050192 0x11fc40f401b800e 0x2e2c00d8689010e))) (q (q (w 0x165c3fe8037002e 0x2c00180bf00d6 0x2e00380130012 0x165c01380cb1759) (w 0x140018001001a 0x2400580a1000e 0xcc05580048003 0x2340f94017800e)) (q (w 0x1433a86330dce 0x5c05880070192 0x1200dc00b0002 0x7600380c90222) (w 0x44c32281770c75 0x7405f810501fe 0x2c400380c9000a 0x5e00d800b002e)))))))) (q (q (q (q (w 0x5c1f585970011 0x2c5c380a10002 0xc640644001800a 0x2884000c0070002) (w 0x1664004c0070066 0x4003843a8017 0x288c0a18276802f 0x5c049867b009e)) (q (w 0x1a3406483190002 0x4c34280070d12 0x240068bad01ae 0x2c06484fb0026) (w 0x2004c007000a 0x45c06640138126 0x64009804f042a 0x40038033008a))) (q (q (w 0x26003800900d6 0x1c06c822f0181 0x4406a40138002 0x2400a40118042) (w 0x1400380c909f6 0x2fb429c803c802b 0x4c0bc8011002a 0xc05f806b008a)) (q (w 0x13ec18c80a1001a 0x14004800b0b2e 0x52002c0070192 0x1400680030ffa) (w 0x212001c00b0b2e 0x2c8c3d0804f093a 0xcc00083dd012e 0x3a000c597000e)))) (q (w 0x284344800110ae 0xc004800b0b2e 0x2842cb8003003e 0x90016) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h67 h69 h79 h91 h95 h96 h120 h126 h128 h184
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2563737 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1328 82),(R Z2300 u173 173),Z3857⟩,⟨Z497,Z1618,(R u34 (R u18 Z2561 18) 34),(R Z3973 u79 79)⟩,⟨Z781,(R u34 Z1910 34),Z2912,Z4083⟩,⟨Z1048,(R u98 Z2152 98),(R u63 Z3237 63),(R Z4161 u126 126)⟩⟩,⟨⟨(R u67 Z174 67),Z1407,Z2343,(R Z3914 u120 120)⟩,⟨(R Z587 u140 140),(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),(R Z4009 u120 120)⟩,⟨Z814,(R Z1982 u167 167),Z2966,Z4112⟩,⟨(R u82 Z1114 82),(R Z2192 u171 171),Z3325,(R u82 Z1114 82)⟩⟩,⟨⟨Z308,Z1467,(R u63 Z2390 63),Z3933⟩,⟨Z634,(R u67 Z1791 67),(R Z2724 u181 181),Z4031⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2021,(R Z3042 u27 27),Z4128⟩,⟨(R (R Z1177 u95 95) u119 119),Z2230,Z3560,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z395,Z1507,(R u128 Z2477 128),Z3953⟩,⟨Z721,Z1852,Z2789,(R Z4064 u126 126)⟩,⟨(R u18 Z972 18),Z2083,(R u63 Z3125 63),(R Z4145 u120 120)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2258,Z3703,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u91 Z1369 91),Z2320,Z3896⟩,⟨Z512,(R (R Z1631 u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),(R (R Z3977 u79 79) u120 120)⟩,⟨Z785,(R u98 Z1938 98),(R Z2934 u185 185),(R Z4095 u120 120)⟩,⟨Z1064,(R u98 Z2161 98),(R u63 Z3241 63),Z4165⟩⟩,⟨⟨Z185,(R Z1418 u27 27),Z2359,Z3918⟩,⟨Z614,Z1751,Z2652,Z4018⟩,⟨(R (R Z828 u79 79) u96 96),Z1997,Z2989,Z4116⟩,⟨(R u82 Z1121 82),Z2198,Z3357,(R u82 Z1121 82)⟩⟩,⟨⟨Z315,(R Z1473 u157 157),(R u63 Z2398 63),Z3937⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u34 Z1801 34),Z2736,Z4051⟩,⟨(R (R Z941 u3 3) u27 27),Z2039,(R (R Z3092 u64 64) u188 188),(R Z4132 u126 126)⟩,⟨Z1182,Z2236,Z3632,Z1182⟩⟩,⟨⟨Z401,Z1516,(R Z2483 u111 111),(R Z3957 u120 120)⟩,⟨Z728,Z1875,(R u63 Z2808 63),(R Z4069 u96 96)⟩,⟨(R u82 Z998 82),Z2096,(R u63 Z3135 63),Z4149⟩,⟨(R u91 Z1265 91),Z2267,Z3756,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R u91 Z1388 91) u95 95),(R (R Z2328 u111 111) u125 125),(R Z3903 u96 96)⟩,⟨(R (R Z536 u3 3) u27 27),(R u34 (R u1 Z1668 1) 34),(R Z2617 u179 179),Z3981⟩,⟨Z789,(R u98 Z1948 98),Z2947,Z4103⟩,⟨Z1076,Z2174,(R u63 Z3245 63),Z1076⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1429 91),Z2370,Z3924⟩,⟨Z618,Z1777,(R Z2695 u120 120),Z4023⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),(R Z3016 u126 126),(R Z4120 u120 120)⟩,⟨(R Z1151 u151 151),(R (R Z2219 u111 111) u123 123),Z3488,(R Z1151 u151 151)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1496 u95 95) u125 125),Z2435,Z3941⟩,⟨Z700,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z4056⟩,⟨(R u91 (R u67 Z951 67) 91),Z2046,(R u128 Z3108 128),Z4136⟩,⟨Z1191,Z2247,Z3641,Z1191⟩⟩,⟨⟨Z405,(R (R Z1552 u96 96) u126 126),Z2512,(R Z3963 u79 79)⟩,⟨(R Z747 u143 143),Z1886,(R u63 Z2817 63),(R Z4073 u96 96)⟩,⟨(R u82 Z1009 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3139 63),Z4153⟩,⟨(R u18 Z1290 18),Z2271,Z3774,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2332,Z3909⟩,⟨(R u91 (R u67 Z558 67) 91),(R u98 Z1735 98),Z2624,Z3995⟩,⟨Z794,Z1958,(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨(R u82 Z1107 82),Z2185,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R u82 Z1107 82)⟩⟩,⟨⟨Z293,(R Z1446 u96 96),(R Z2380 u126 126),Z3929⟩,⟨Z630,(R u67 Z1781 67),Z2712,Z4027⟩,⟨(R u82 Z909 82),Z2016,(R u63 Z3024 63),Z4124⟩,⟨Z1156,Z2224,Z3498,Z1156⟩⟩,⟨⟨(R Z377 u136 136),Z1501,(R (R Z2459 u64 64) u176 176),Z3949⟩,⟨Z715,(R u98 Z1839 98),Z2755,Z4060⟩,⟨(R u67 Z962 67),Z2064,(R u128 Z3115 128),(R Z4140 u126 126)⟩,⟨Z1202,Z2254,Z3663,Z1202⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1568 63),(R (R Z2538 u81 81) u97 97),(R Z3969 u79 79)⟩,⟨Z777,(R (R Z1903 u69 69) u97 97),(R u63 Z2824 63),(R Z4077 u96 96)⟩,⟨Z1023,(R u34 Z2128 34),(R (R Z3198 u64 64) u190 190),(R Z4157 u126 126)⟩,⟨(R u82 Z1319 82),Z2285,Z3848,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u82 Z1329 82),(R Z2302 u173 173),Z3866⟩,⟨Z498,(R (R Z1628 u64 64) u160 160),(R u98 (R u82 Z2577 82) 98),(R Z3974 u79 79)⟩,⟨Z782,(R u98 Z1932 98),Z2914,Z4085⟩,⟨Z1051,(R u98 Z2154 98),(R u63 Z3238 63),(R Z4162 u120 120)⟩⟩,⟨⟨(R u67 Z175 67),Z1411,Z2345,Z3915⟩,⟨Z606,(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123),Z4011⟩,⟨Z816,(R Z1983 u167 167),Z2971,(R Z4113 u126 126)⟩,⟨(R u82 Z1115 82),(R Z2193 u171 171),Z3327,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,(R Z1469 u157 157),(R u63 Z2392 63),Z3934⟩,⟨Z643,(R u67 Z1792 67),(R Z2726 u181 181),Z4032⟩,⟨Z917,Z2025,Z3071,(R Z4129 u120 120)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2231,Z3561,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z398,Z1510,(R u128 Z2478 128),Z3954⟩,⟨Z722,Z1854,(R (R Z2800 u120 120) u126 126),(R Z4065 u96 96)⟩,⟨(R u18 Z973 18),Z2089,(R u63 Z3126 63),(R Z4146 u120 120)⟩,⟨Z1235,Z2259,Z3706,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u91 Z1370 91),(R (R Z2323 u111 111) u125 125),(R Z3897 u79 79)⟩,⟨Z513,(R (R Z1632 u64 64) u160 160),Z2594,(R Z3978 u79 79)⟩,⟨Z786,(R u98 Z1942 98),(R Z2935 u185 185),Z4097⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2163 98),(R u63 Z3242 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1423 91),Z2362,(R Z3919 u79 79)⟩,⟨Z615,Z1752,Z2653,(R Z4019 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z2994,Z4117⟩,⟨Z1126,Z2200,Z3388,Z1126⟩⟩,⟨⟨Z320,Z1481,(R u63 Z2399 63),Z3938⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 Z1814 34),Z2745,Z4053⟩,⟨(R u91 Z948 91),Z2041,(R (R Z3093 u64 64) u188 188),Z4133⟩,⟨Z1184,Z2240,Z3635,Z1184⟩⟩,⟨⟨Z402,Z1532,Z2488,Z3958⟩,⟨Z733,Z1877,(R u63 Z2811 63),(R Z4070 u96 96)⟩,⟨(R u82 Z1000 82),Z2102,(R u63 Z3136 63),Z4150⟩,⟨Z1268,Z2268,Z3765,Z1268⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2329,Z3906⟩,⟨(R u91 (R u67 Z546 67) 91),(R u34 (R u1 Z1669 1) 34),(R Z2619 u179 179),Z3985⟩,⟨Z791,(R u98 Z1949 98),Z2948,Z4104⟩,⟨(R u18 Z1081 18),Z2175,(R u63 Z3246 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1430 91),(R Z2376 u126 126),(R Z3925 u96 96)⟩,⟨Z621,Z1778,(R Z2696 u120 120),Z4024⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2010 u111 111) u119 119),(R Z3017 u126 126),Z4121⟩,⟨(R Z1153 u151 151),(R (R Z2221 u111 111) u123 123),Z3489,(R Z1153 u151 151)⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),Z2446,Z3943⟩,⟨Z704,(R u98 Z1829 98),(R Z2751 u125 125),Z4057⟩,⟨(R u91 Z952 91),Z2052,(R u128 Z3110 128),(R Z4137 u120 120)⟩,⟨Z1192,Z2250,Z3642,Z1192⟩⟩,⟨⟨(R u1 Z411 1),(R u63 Z1557 63),Z2513,(R Z3965 u79 79)⟩,⟨(R Z748 u143 143),Z1892,(R u63 Z2820 63),(R Z4074 u96 96)⟩,⟨(R u82 Z1010 82),(R (R Z2116 u73 73) u97 97),(R u63 Z3140 63),(R Z4154 u120 120)⟩,⟨(R u18 Z1299 18),Z2275,Z3816,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2333,Z3911⟩,⟨Z565,(R u98 Z1736 98),Z2630,Z3997⟩,⟨Z795,Z1965,(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨(R u82 Z1108 82),Z2186,Z3317,(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1447,(R Z2381 u126 126),Z3930⟩,⟨Z631,(R u67 Z1782 67),Z2719,Z4028⟩,⟨(R u82 Z910 82),Z2017,(R u63 Z3029 63),Z4125⟩,⟨Z1158,Z2226,Z3505,Z1158⟩⟩,⟨⟨(R Z378 u136 136),Z1502,(R (R Z2460 u64 64) u176 176),Z3950⟩,⟨Z718,(R u98 Z1840 98),Z2767,(R Z4061 u120 120)⟩,⟨(R u91 (R u67 Z963 67) 91),Z2070,(R u128 Z3116 128),Z4141⟩,⟨Z1211,Z2255,Z3665,Z1211⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1569 63),(R (R Z2539 u81 81) u97 97),(R Z3970 u79 79)⟩,⟨Z778,(R (R Z1904 u69 69) u97 97),(R u63 Z2826 63),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1025,(R u98 Z2145 98),(R (R Z3199 u64 64) u190 190),(R Z4158 u120 120)⟩,⟨(R u82 Z1322 82),Z2287,Z3849,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1331 82),Z2307,Z3868⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1629 u64 64) u160 160),(R u98 (R u82 Z2583 82) 98),(R Z3975 u79 79)⟩,⟨Z783,(R u98 Z1936 98),Z2927,Z4091⟩,⟨Z1053,(R u98 Z2157 98),(R u63 Z3239 63),(R Z4163 u120 120)⟩⟩,⟨⟨(R u67 Z176 67),Z1412,Z2356,Z3916⟩,⟨Z612,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z4013⟩,⟨Z818,(R Z1984 u167 167),Z2977,Z4114⟩,⟨(R u82 Z1119 82),(R Z2195 u171 171),Z3328,(R u82 Z1119 82)⟩⟩,⟨⟨Z310,(R Z1470 u157 157),(R u63 Z2394 63),Z3935⟩,⟨Z654,Z1799,Z2732,(R Z4033 u126 126)⟩,⟨Z924,Z2028,Z3075,Z4130⟩,⟨(R (R Z1180 u95 95) u119 119),Z2233,Z3582,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z399,Z1513,(R u128 Z2480 128),Z3955⟩,⟨Z723,Z1866,(R (R Z2801 u120 120) u126 126),(R Z4067 u96 96)⟩,⟨(R u18 Z981 18),Z2091,(R u63 Z3127 63),Z4147⟩,⟨(R Z1259 u27 27),Z2262,Z3725,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u91 Z1375 91),(R (R Z2325 u111 111) u125 125),Z3900⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),(R Z2615 u179 179),(R Z3979 u79 79)⟩,⟨Z787,(R u98 Z1943 98),(R Z2938 u185 185),Z4099⟩,⟨(R (R Z1072 u69 69) u81 81),Z2166,(R u63 Z3243 63),(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R u91 Z1424 91),Z2364,Z3920⟩,⟨Z616,Z1763,Z2681,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2006 u111 111),Z2995,Z4118⟩,⟨Z1129,Z2211,Z3422,Z1129⟩⟩,⟨⟨(R Z321 u3 3),Z1490,(R u63 Z2401 63),(R Z3939 u126 126)⟩,⟨Z680,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R u67 Z949 67),Z2042,(R (R Z3094 u64 64) u188 188),Z4134⟩,⟨Z1187,Z2241,Z3637,Z1187⟩⟩,⟨⟨Z403,Z1534,Z2499,Z3959⟩,⟨Z735,Z1880,(R u63 Z2814 63),(R Z4071 u96 96)⟩,⟨(R u82 Z1007 82),(R (R Z2112 u73 73) u97 97),(R u63 Z3137 63),(R Z4151 u126 126)⟩,⟨(R u91 Z1274 91),Z2269,Z3769,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2330,Z3907⟩,⟨(R u67 Z547 67),(R u34 Z1719 34),(R Z2620 u179 179),(R Z3987 u96 96)⟩,⟨Z792,(R u98 Z1950 98),Z2958,Z4105⟩,⟨(R u18 Z1094 18),Z2179,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u18 Z1094 18)⟩⟩,⟨⟨Z287,Z1436,(R Z2378 u126 126),Z3926⟩,⟨Z622,(R u67 Z1779 67),(R Z2699 u120 120),Z4025⟩,⟨(R u82 Z906 82),Z2011,(R u63 Z3019 63),Z4122⟩,⟨(R Z1154 u151 151),(R (R Z2222 u111 111) u123 123),Z3495,(R Z1154 u151 151)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1499 u95 95) u125 125),(R (R Z2456 u64 64) u176 176),Z3945⟩,⟨Z705,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z4058⟩,⟨(R u91 (R u67 Z960 67) 91),Z2055,Z3113,Z4138⟩,⟨Z1197,Z2252,Z3651,Z1197⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1562 63),Z2525,(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z749 u143 143),(R (R Z1900 u69 69) u97 97),(R u63 Z2821 63),(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3183,Z4155⟩,⟨(R u18 Z1303 18),Z2276,Z3820,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1394,Z2339,Z3912⟩,⟨Z574,(R u98 Z1737 98),Z2636,Z3999⟩,⟨Z796,Z1973,(R (R Z2964 u123 123) u125 125),(R Z4110 u120 120)⟩,⟨(R u82 Z1109 82),Z2190,Z3318,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1455,(R u63 Z2385 63),Z3931⟩,⟨Z632,Z1789,(R Z2721 u181 181),Z4029⟩,⟨(R u82 Z912 82),Z2019,(R u63 Z3030 63),Z4126⟩,⟨Z1161,Z2228,Z3525,Z1161⟩⟩,⟨⟨Z386,Z1503,(R u128 Z2473 128),Z3951⟩,⟨Z719,(R u98 Z1841 98),Z2768,Z4062⟩,⟨Z970,Z2076,Z3117,Z4142⟩,⟨Z1214,Z2256,Z3668,Z1214⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1573 63),(R u34 (R u18 Z2551 18) 34),(R Z3971 u79 79)⟩,⟨Z779,Z1905,Z2829,Z4079⟩,⟨Z1038,(R u98 Z2148 98),(R (R Z3200 u64 64) u190 190),Z4159⟩,⟨(R u82 Z1323 82),(R Z2297 u173 173),Z3850,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u82 Z1332 82),Z2309,Z3895⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1630 u64 64) u160 160),(R u98 (R u82 Z2586 82) 98),(R Z3976 u79 79)⟩,⟨Z784,(R u98 Z1937 98),(R Z2933 u185 185),Z4093⟩,⟨Z1058,(R u98 Z2160 98),(R u63 Z3240 63),(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z184,Z1413,Z2357,(R Z3917 u126 126)⟩,⟨Z613,Z1746,Z2647,(R Z4015 u126 126)⟩,⟨Z821,Z1985,Z2978,Z4115⟩,⟨(R u82 Z1120 82),(R Z2196 u171 171),Z3351,(R u82 Z1120 82)⟩⟩,⟨⟨Z314,(R Z1471 u157 157),(R u63 Z2396 63),(R Z3936 u120 120)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u34 Z1800 34),Z2733,(R Z4050 u96 96)⟩,⟨(R (R Z938 u3 3) u27 27),Z2031,Z3081,Z4131⟩,⟨(R (R Z1181 u95 95) u119 119),Z2235,Z3613,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z400,Z1515,(R u128 Z2481 128),Z3956⟩,⟨Z726,Z1867,(R (R Z2805 u120 120) u126 126),(R Z4068 u96 96)⟩,⟨(R u82 Z997 82),Z2093,(R u63 Z3128 63),Z4148⟩,⟨(R u91 Z1262 91),Z2265,Z3729,(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u91 Z1381 91),(R (R Z2326 u111 111) u125 125),Z3902⟩,⟨Z525,(R u34 (R u1 Z1666 1) 34),(R Z2616 u179 179),(R (R Z3980 u79 79) u126 126)⟩,⟨Z788,(R u98 Z1944 98),Z2946,(R Z4101 u126 126)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2170,(R u63 Z3244 63),(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1428 91),Z2368,Z3922⟩,⟨Z617,(R Z1769 u3 3),Z2682,Z4022⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2008 u111 111) u119 119),Z3001,Z4119⟩,⟨Z1132,(R (R Z2217 u111 111) u123 123),Z3445,Z1132⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1495 u95 95) u125 125),(R u63 Z2402 63),(R Z3940 u79 79)⟩,⟨Z698,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨Z950,Z2044,(R (R Z3096 u64 64) u188 188),Z4135⟩,⟨Z1190,Z2242,Z3639,Z1190⟩⟩,⟨⟨Z404,(R (R Z1548 u96 96) u126 126),Z2511,(R Z3960 u126 126)⟩,⟨Z736,Z1881,(R u63 Z2815 63),(R Z4072 u96 96)⟩,⟨(R u82 Z1008 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3138 63),(R Z4152 u126 126)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2270,Z3773,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R u91 Z1391 91) u123 123),Z2331,Z3908⟩,⟨(R u91 Z548 91),(R u34 (R Z1729 u2 2) 34),Z2623,Z3993⟩,⟨Z793,Z1955,(R (R Z2959 u123 123) u125 125),Z4107⟩,⟨(R u82 Z1103 82),Z2180,(R u128 (R u127 Z3296 127) 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z288,Z1440,(R Z2379 u126 126),Z3928⟩,⟨Z628,Z1780,Z2700,Z4026⟩,⟨(R u82 Z907 82),Z2013,(R u63 Z3023 63),(R Z4123 u126 126)⟩,⟨(R Z1155 u151 151),Z2223,Z3496,(R Z1155 u151 151)⟩⟩,⟨⟨Z353,Z1500,(R (R Z2458 u64 64) u176 176),(R Z3946 u96 96)⟩,⟨Z710,(R u98 Z1837 98),Z2753,Z4059⟩,⟨(R u91 Z961 91),(R Z2063 u120 120),(R u128 Z3114 128),Z4139⟩,⟨Z1200,Z2253,Z3661,Z1200⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1563 63),(R (R Z2537 u81 81) u97 97),(R Z3967 u79 79)⟩,⟨(R Z750 u143 143),(R (R Z1901 u69 69) u97 97),(R u63 Z2823 63),(R Z4076 u96 96)⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3187,Z4156⟩,⟨(R u82 Z1316 82),Z2283,Z3823,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1406,Z2341,Z3913⟩,⟨Z575,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z4005⟩,⟨Z797,(R Z1979 u167 167),Z2965,Z4111⟩,⟨(R u82 Z1113 82),(R Z2191 u171 171),Z3321,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1456,(R u63 Z2388 63),Z3932⟩,⟨Z633,(R u67 Z1790 67),(R Z2722 u181 181),(R Z4030 u120 120)⟩,⟨(R u82 Z914 82),Z2020,(R u63 Z3035 63),Z4127⟩,⟨(R Z1176 u95 95),Z2229,Z3553,(R Z1176 u95 95)⟩⟩,⟨⟨Z392,Z1504,(R u128 Z2475 128),Z3952⟩,⟨Z720,Z1850,Z2776,Z4063⟩,⟨(R u18 Z971 18),Z2080,(R Z3121 u123 123),Z4144⟩,⟨(R (R Z1230 u96 96) u120 120),Z2257,Z3670,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z463,Z1614,(R u34 (R u18 Z2560 18) 34),(R Z3972 u79 79)⟩,⟨Z780,(R u34 Z1906 34),Z2869,Z4081⟩,⟨Z1046,(R u98 Z2151 98),(R (R Z3201 u64 64) u190 190),Z4160⟩,⟨(R u82 Z1325 82),(R Z2299 u173 173),Z3854,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
