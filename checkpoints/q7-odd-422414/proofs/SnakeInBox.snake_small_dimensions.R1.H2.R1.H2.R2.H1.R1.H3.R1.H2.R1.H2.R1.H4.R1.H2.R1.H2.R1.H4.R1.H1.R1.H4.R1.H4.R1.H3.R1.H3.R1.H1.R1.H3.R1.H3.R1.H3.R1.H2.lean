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
private def s2561603 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 292768064666468384) (lf 2007157) (lf 1161964990027153418)) (node (lf 50031738724379) (lf 4058707078566841499718) (lf 3162443) (lf 50031738724379)) (node (lf 1433767) (lf 66526963769417) (lf 548894) (lf 1433767)) (node (lf 11289920812058490978322) (lf 61029942616163) (lf 16241279043) (lf 11289920812058490978322))) (node (node (lf 2885902347) (lf 118211393167559) (lf 545000433883349048) (lf 2885902347)) (node (lf 8117414155484147122316) (lf 14027448521) (lf 83572547584016) (lf 8117414155484147122316)) (node (lf 1400875) (lf 120410617757850) (lf 786467) (lf 1400875)) (node (lf 12416606375) (lf 15638012073) (lf 15369683030) (lf 12416606375))) (node (node (lf 6493974569610265067656) (lf 14564270279) (lf 563017031415988284) (lf 6493974569610265067656)) (node (lf 35736342749209) (lf 133055269994707) (lf 85772107743256) (lf 35736342749209)) (node (lf 12685025453) (lf 6510338135) (lf 11677958190) (lf 12685025453)) (node (lf 1531963) (lf 1941613) (lf 15704342624) (lf 1531963))) (node (node (lf 1253527) (lf 128656686547147) (lf 3350935) (lf 1253527)) (node (lf 811043) (lf 4353854988144777773078) (lf 10469228572) (lf 811043)) (node (lf 96218677297294) (lf 106993846205060452603936802) (lf 14362001472) (lf 96218677297294)) (node (lf 68723839311917) (lf 15906513073) (lf 15704457322) (lf 68723839311917)))) (node (node (node (lf 1237135) (lf 680003) (lf 68727597867061) (lf 1237135)) (node (lf 50029859659787) (lf 114363102478534) (lf 3318163) (lf 50029859659787)) (node (lf 3825541159) (lf 119311374647496) (lf 786462) (lf 3825541159)) (node (lf 16308986035) (lf 128108608643239) (lf 119860592590926) (lf 16308986035))) (node (node (lf 1171471) (lf 14430052551) (lf 8389615723) (lf 1171471)) (node (lf 34636696870935) (lf 14027399313) (lf 102264245534736) (lf 34636696870935)) (node (lf 129205167038635) (lf 68725987057755) (lf 11677466670) (lf 129205167038635)) (node (lf 12349489318) (lf 59930565173291) (lf 14362280022) (lf 12349489318))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 1007711) (lf 7674638256168252850312)) (node (lf 53330676293663) (lf 14564368595) (lf 10201071640) (lf 53330676293663)) (node (lf 8707709976289488486540) (lf 6376087631) (lf 117660227125306) (lf 8707709976289488486540)) (node (lf 4501284810151336165402) (lf 15906726061) (lf 15436914790) (lf 4501284810151336165402))) (node (node (lf 1253401) (lf 6241787981) (lf 3326245) (lf 1253401)) (node (lf 1482925) (lf 119311441748119) (lf 10469531676) (lf 1482925)) (node (lf 35737416622097) (lf 128658297356515) (lf 1876032) (lf 35737416622097)) (node (lf 103916399599773) (lf 129757943038128) (lf 1015928) (lf 103916399599773)))) (node (node (node (lf 1630359) (lf 1745097) (lf 8121147495) (lf 1630359)) (node (lf 14631010459) (lf 113813011087502) (lf 3211625) (lf 14631010459)) (node (lf 11879653543) (lf 4501428942933745877066) (lf 15704342558) (lf 11879653543)) (node (lf 4094107701) (lf 127558852591782) (lf 126457662455886) (lf 4094107701))) (node (node (lf 43433863667727) (lf 15503843527) (lf 8255332443) (lf 43433863667727)) (node (lf 3468267126628559273998) (lf 50033618214931) (lf 117657408552976) (lf 3468267126628559273998)) (node (lf 128655344107691) (lf 68725987057693) (lf 119858445107246) (lf 128655344107691)) (node (lf 1515577) (lf 130307900334283) (lf 15369715802) (lf 1515577))) (node (node (lf 3422773267) (lf 58829979639883) (lf 974911) (lf 3422773267)) (node (lf 35736342700049) (lf 14832836821) (lf 119856968712216) (lf 35736342700049)) (node (lf 4058562945784431853606) (lf 6375989279) (lf 15369453626) (lf 4058562945784431853606)) (node (lf 103366643826858) (lf 7449960495) (lf 983141) (lf 103366643826858))) (node (node (lf 6789122479188201341064) (lf 13758980237) (lf 3277117) (lf 6789122479188201341064)) (node (lf 1368103) (lf 118211594469526) (lf 10469769244) (lf 1368103)) (node (lf 97318524493969) (lf 860261) (lf 983104) (lf 97318524493969)) (node (lf 4362592287) (lf 4501537042520552914994) (lf 4362592287) (lf 4362592287)))) (node (node (node (lf 11342651529) (lf 1630279) (lf 7986798679) (lf 11342651529)) (node (lf 103914386186381) (lf 53331750412305) (lf 3342703) (lf 103914386186381)) (node (lf 15637815465) (lf 120410684874907) (lf 12482723875) (lf 15637815465)) (node (lf 12685090997) (lf 66527500754985) (lf 13825441870) (lf 12685090997))) (node (node (lf 13892968591) (lf 5436416071) (lf 8255135803) (lf 13892968591)) (node (lf 18144022470673) (lf 133605092925651) (lf 128652524994576) (lf 18144022470673)) (node (lf 11879686315) (lf 121510666338460) (lf 126455514972206) (lf 11879686315)) (node (lf 66524816023577) (lf 129758144512202) (lf 14630715482) (lf 66524816023577))) (node (node (lf 116560313417877) (lf 129206509478091) (lf 3162371) (lf 116560313417877)) (node (lf 10805772432) (lf 1761367) (lf 128653061865496) (lf 10805772432)) (node (lf 792729753094504590) (lf 436900847076114464) (lf 12483231802) (lf 792729753094504590)) (node (lf 1548349) (lf 13503516619794991923246) (lf 133056342933606) (lf 1548349))) (node (node (lf 1269787) (lf 14832738445) (lf 3227973) (lf 1269787)) (node (lf 11745435815) (lf 66526963769431) (lf 10469998620) (lf 11745435815)) (node (lf 11879653521) (lf 1908965) (lf 14630469699) (lf 11879653521)) (node (lf 35738222010401) (lf 134156727894226) (lf 35738222010401) (lf 35738222010401))))) (node (node (node (node (lf 1237129) (lf 292768064398032928) (lf 68727597867123) (lf 1237129)) (node (lf 32437673615379) (lf 4058707078566841499662) (lf 3244369) (lf 32437673615379)) (node (lf 15503581351) (lf 66526963769369) (lf 13825064990) (lf 15503581351)) (node (lf 12550840499) (lf 4353927054535982366758) (lf 983107) (lf 12550840499))) (node (node (lf 95118293082253) (lf 127007486189767) (lf 545000433883217976) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 114912858284177) (lf 85771570872336) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 1810525) (lf 16241279011) (lf 58827831894059)) (node (lf 12416606359) (lf 1049465172316979368) (lf 126458199326806) (lf 12416606359))) (node (node (lf 7674566190327676371080) (lf 15638012103) (lf 563017030879117372) (lf 7674566190327676371080)) (node (lf 53328528793625) (lf 133055538430163) (lf 10200793112) (lf 53328528793625)) (node (lf 15906250925) (lf 6510338127) (lf 12482773050) (lf 15906250925)) (node (lf 33539064422427) (lf 68726792478797) (lf 16241279072) (lf 33539064422427))) (node (node (lf 14429659287) (lf 128657491853515) (lf 3178789) (lf 14429659287)) (node (lf 10773348927599370633250) (lf 4353854988144777674774) (lf 95667980976156) (lf 10773348927599370633250)) (node (lf 1450033) (lf 106994141352965631956762658) (lf 14630469696) (lf 1450033)) (node (lf 68723839311901) (lf 1908945) (lf 15704490090) (lf 68723839311901)))) (node (node (node (lf 1368207) (lf 811075) (lf 134706483601589) (lf 1368207)) (node (lf 50031738740763) (lf 936862535504150670) (lf 3162467) (lf 50031738740763)) (node (lf 2751782921) (lf 119311240331416) (lf 827422) (lf 2751782921)) (node (lf 133053390684339) (lf 128108608413863) (lf 13825212494) (lf 133053390684339))) (node (node (lf 25840603766799) (lf 15503794375) (lf 8389615707) (lf 25840603766799)) (node (lf 3468132018089646800910) (lf 941365585509941392) (lf 9664200720) (lf 3468132018089646800910)) (node (lf 129205167055019) (lf 53332555816989) (lf 11677491246) (lf 129205167055019)) (node (lf 12349489302) (lf 4501501009324950700106) (lf 14362312790) (lf 12349489302))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 1007679) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 14832804051) (lf 10201096216) (lf 35736342732825)) (node (lf 1433647) (lf 6376087583) (lf 119859250413626) (lf 1433647)) (node (lf 4501284809600976371738) (lf 130307900154029) (lf 15705350250) (lf 4501284809600976371738))) (node (node (lf 119307817394327) (lf 14027432139) (lf 3162407) (lf 119307817394327)) (node (lf 1876141) (lf 118761685926086) (lf 113260167282716) (lf 1876141)) (node (lf 35737416605713) (lf 133056343867619) (lf 15435874368) (lf 35737416605713)) (node (lf 103915929829532) (lf 1990771) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 1630375) (lf 1876169) (lf 8121147479) (lf 1630375)) (node (lf 14631256219) (lf 1712209) (lf 3244397) (lf 14631256219)) (node (lf 12416524455) (lf 4501428942933745877018) (lf 16241279006) (lf 12416524455)) (node (lf 12416622771) (lf 127008761233574) (lf 128656685744206) (lf 12416622771))) (node (node (lf 11745239183) (lf 15503909063) (lf 8255332411) (lf 11745239183)) (node (lf 3468267126078467915790) (lf 102157552558725185994768402) (lf 119856431841296) (lf 3468267126078467915790)) (node (lf 4094009387) (lf 121510733455517) (lf 11677728814) (lf 4094009387)) (node (lf 66524816023605) (lf 130307900334251) (lf 126458467762266) (lf 66524816023605))) (node (node (lf 5570453523) (lf 50033081278475) (lf 909407) (lf 5570453523)) (node (lf 53330676293657) (lf 16443449557) (lf 10201333784) (lf 53330676293657)) (node (lf 4058562945784431853582) (lf 53332555800609) (lf 126456320278586) (lf 4058562945784431853582)) (node (lf 103366643826842) (lf 7449927759) (lf 1876088) (lf 103366643826842))) (node (node (lf 7969714099905612644488) (lf 14832771277) (lf 3350935) (lf 7969714099905612644488)) (node (lf 1324083581899038754) (lf 1777753) (lf 128653330300956) (lf 1324083581899038754)) (node (lf 11879702697) (lf 893029) (lf 1015872) (lf 11879702697)) (node (lf 4228341807) (lf 4501537041969656250418) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 92919001391241) (lf 47834058006599) (lf 66528440393785) (lf 92919001391241)) (node (lf 121508719763613) (lf 12396576851988690042896) (lf 3252619) (lf 121508719763613)) (node (lf 12416524425) (lf 120960977617098) (lf 13825064995) (lf 12416524425)) (node (lf 12416622741) (lf 13282128667113555558440) (lf 119861129461846) (lf 12416622741))) (node (node (lf 1187857) (lf 5973286983) (lf 68727732084797) (lf 1187857)) (node (lf 35736342749213) (lf 133605361361107) (lf 133050571571216) (lf 35736342749213)) (node (lf 12684992683) (lf 121510666272924) (lf 128654538260526) (lf 12684992683)) (node (lf 12416622745) (lf 129758144512170) (lf 14630748250) (lf 12416622745))) (node (node (lf 1237015) (lf 129207314784459) (lf 3187075) (lf 1237015)) (node (lf 319523) (lf 48934106587159) (lf 133051108442136) (lf 319523)) (node (lf 96768768688294) (lf 436900846807679008) (lf 12483264570) (lf 96768768688294)) (node (lf 35738222026781) (lf 15906709681) (lf 15436021862) (lf 35738222026781))) (node (node (lf 17044376608779) (lf 1695823) (lf 3260741) (lf 17044376608779)) (node (lf 127005338443943) (lf 53332287348761) (lf 11677319198) (lf 127005338443943)) (node (lf 797232803100295312) (lf 1941733) (lf 786499) (lf 797232803100295312)) (node (lf 35737953509409) (lf 134156727894194) (lf 35737953509409) (lf 35737953509409))))) (node (node (node (node (lf 1368201) (lf 581699) (lf 68727329415253) (lf 1368201)) (node (lf 50029859659795) (lf 4058707078566841466894) (lf 3162451) (lf 50029859659795)) (node (lf 15503581351) (lf 119311441764505) (lf 14362001438) (lf 15503581351)) (node (lf 16308936883) (lf 4353927053985891008550) (lf 1015875) (lf 16308936883))) (node (node (lf 112710479126669) (lf 13893181639) (lf 545000433077911608) (lf 112710479126669)) (node (lf 18144022454295) (lf 14027448465) (lf 9663922192) (lf 18144022454295)) (node (lf 102816082665643) (lf 53332555817045) (lf 983075) (lf 102816082665643)) (node (lf 12416508055) (lf 1925227) (lf 128657222615126) (lf 12416508055))) (node (node (lf 7674638247921714299016) (lf 14564335817) (lf 1007735) (lf 7674638247921714299016)) (node (lf 35736342749201) (lf 6241820755) (lf 95667712540696) (lf 35736342749201)) (node (lf 12684992653) (lf 6510338079) (lf 12482797626) (lf 12684992653)) (node (lf 4501284810151336230954) (lf 13429720636300764741676) (lf 983136) (lf 4501284810151336230954))) (node (node (lf 14429659287) (lf 1679437) (lf 3260709) (lf 14429659287)) (node (lf 1417385) (lf 4353854987594686316566) (lf 102265050841116) (lf 1417385)) (node (lf 35737416622125) (lf 106994141370980030466244642) (lf 786496) (lf 35737416622125)) (node (lf 95509714816837451367415836) (lf 1908913) (lf 16241328242) (lf 95509714816837451367415836)))) (node (node (node (lf 1630351) (lf 11953940565911115726914) (lf 134705476960436) (lf 1630351)) (node (lf 120409073885339) (lf 114363102478478) (lf 3309923) (lf 120409073885339)) (node (lf 3825606697) (lf 1794139) (lf 1875998) (lf 3825606697)) (node (lf 1482805) (lf 127558852821190) (lf 13825253454) (lf 1482805))) (node (node (lf 43432789811215) (lf 127008023109831) (lf 8389615675) (lf 43432789811215)) (node (lf 3468267126628559306774) (lf 1728595) (lf 9664225296) (lf 3468267126628559306774)) (node (lf 102266259734699) (lf 68725987057749) (lf 113261375242286) (lf 102266259734699)) (node (lf 12349390998) (lf 4501501009324950700074) (lf 14630518874) (lf 12349390998))) (node (node (lf 1812127763) (lf 1663051) (lf 974959) (lf 1812127763)) (node (lf 35736342732817) (lf 16443416787) (lf 113259898847256) (lf 35736342732817)) (node (lf 26941189349391) (lf 6376054863) (lf 12483035194) (lf 26941189349391)) (node (lf 103916399583387) (lf 7449960551) (lf 16241279077) (lf 103916399583387))) (node (node (lf 119309428072601) (lf 14832738507) (lf 3260711) (lf 119309428072601)) (node (lf 1876149) (lf 118761685926038) (lf 117658213859356) (lf 1876149)) (node (lf 97318524526737) (lf 133056612303075) (lf 15704342592) (lf 97318524526737)) (node (lf 4362592315) (lf 4501537042520553046098) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 891803995751956616) (lf 1745101) (lf 7986896999) (lf 891803995751956616)) (node (lf 103914654638235) (lf 53331750412365) (lf 3309933) (lf 103914654638235)) (node (lf 15637749927) (lf 4501428942933745811482) (lf 983070) (lf 15637749927)) (node (lf 12685058227) (lf 1908841) (lf 133054732320846) (lf 12685058227))) (node (node (lf 13892722831) (lf 1035945575865450695) (lf 8255266907) (lf 13892722831)) (node (lf 1318945) (lf 102158438020455122562727954) (lf 9664462864) (lf 1318945)) (node (lf 7315267629) (lf 121510733389981) (lf 11677769774) (lf 7315267629)) (node (lf 35737953443865) (lf 130307900137643) (lf 128657491050586) (lf 35737953443865))) (node (node (lf 99516339658901) (lf 99740291233316286277107722) (lf 909375) (lf 99516339658901)) (node (lf 53330676293649) (lf 16443482325) (lf 10201374744) (lf 53330676293649)) (node (lf 4058562945784431820814) (lf 436900847076180048) (lf 128655343566906) (lf 4058562945784431820814)) (node (lf 103366643761306) (lf 7449927727) (lf 1876092) (lf 103366643761306))) (node (node (lf 7969822190145161576584) (lf 15906513101) (lf 3178821) (lf 7969822190145161576584)) (node (lf 1324114368224616482) (lf 53332287348821) (lf 133051376877596) (lf 1324114368224616482)) (node (lf 11879702673) (lf 958565) (lf 13825065027) (lf 11879702673)) (node (lf 4228341791) (lf 134706483716275) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 110512261177481) (lf 56630687899719) (lf 66528305946681) (lf 110512261177481)) (node (lf 6936696433977169445004) (lf 14027448525) (lf 3187075) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 120960977617050) (lf 14362001443) (lf 15637881001)) (node (lf 16443187381) (lf 15638257865) (lf 14362083414) (lf 16443187381))) (node (node (lf 114910844559501) (lf 3837319128084159971336) (lf 563017031416119388) (lf 114910844559501)) (node (lf 53328528793629) (lf 133605361377491) (lf 9664659472) (lf 53328528793629)) (node (lf 11611234445) (lf 121510263619740) (lf 133052584837166) (lf 11611234445)) (node (lf 12416524441) (lf 129758144315562) (lf 1876064) (lf 12416524441))) (node (node (lf 47830836387863) (lf 129207314800843) (lf 3293443) (lf 47830836387863)) (node (lf 352291) (lf 65426915254295) (lf 10201530392) (lf 352291)) (node (lf 96768768688270) (lf 1859683) (lf 548928) (lf 96768768688270)) (node (lf 68723839311931) (lf 1941713) (lf 15436054630) (lf 68723839311931))) (node (node (lf 32437673631771) (lf 44535523139599) (lf 3293509) (lf 32437673631771)) (node (lf 1384615) (lf 66526426882073) (lf 12482723870) (lf 1384615)) (node (lf 1466419) (lf 2007269) (lf 15435874371) (lf 1466419)) (node (lf 292768064666533936) (lf 134156727763122) (lf 292768064666533936) (lf 292768064666533936))))) (node (node (node (node (lf 1630345) (lf 614467) (lf 68727329415221) (lf 1630345)) (node (lf 32437673615371) (lf 4058707078016750108686) (lf 3277139) (lf 32437673615371)) (node (lf 1892519) (lf 119311441666201) (lf 14630469662) (lf 1892519)) (node (lf 133603213615283) (lf 128108608643271) (lf 117661569302606) (lf 133603213615283))) (node (node (lf 112161729937549) (lf 127008023060679) (lf 8389615731) (lf 112161729937549)) (node (lf 17044242358287) (lf 14027432081) (lf 95667175669776) (lf 17044242358287)) (node (lf 129204361732267) (lf 53332555817037) (lf 102266258800686) (lf 129204361732267)) (node (lf 101167016493206) (lf 61030211084387) (lf 133055269191766) (lf 101167016493206))) (node (node (lf 7674638256168252850316) (lf 15638077641) (lf 1007727) (lf 7674638256168252850316)) (node (lf 53328528793617) (lf 6241853525) (lf 102264782405656) (lf 53328528793617)) (node (lf 15906349229) (lf 6376087639) (lf 113262180548666) (lf 15906349229)) (node (lf 4501284810151336230938) (lf 15906726093) (lf 1015904) (lf 4501284810151336230938))) (node (node (lf 1761431) (lf 6241755211) (lf 3309861) (lf 1761431)) (node (lf 1876137) (lf 119311441748167) (lf 10469507100) (lf 1876137)) (node (lf 35737416622121) (lf 133606435250403) (lf 827456) (lf 35737416622121)) (node (lf 103916399665309) (lf 1712305) (lf 16241361010) (lf 103916399665309)))) (node (node (node (lf 1368215) (lf 1679561) (lf 8121147507) (lf 1368215)) (node (lf 12483526811) (lf 114363102445710) (lf 3342691) (lf 12483526811)) (node (lf 7046897705) (lf 51133398278171) (lf 15435874334) (lf 7046897705)) (node (lf 3825639475) (lf 127558852821158) (lf 15369617486) (lf 3825639475))) (node (node (lf 43433863553039) (lf 14430101703) (lf 8255332459) (lf 43433863553039)) (node (lf 3468267126628559306766) (lf 63228026216531) (lf 113259361976336) (lf 3468267126628559306766)) (node (lf 128654538801323) (lf 68725987057741) (lf 117659421818926) (lf 128654538801323)) (node (lf 11946737814) (lf 4501501008774590709802) (lf 14630559834) (lf 11946737814))) (node (node (lf 5570224147) (lf 50033081294923) (lf 974943) (lf 5570224147)) (node (lf 53330676293661) (lf 14295916693) (lf 117657945423896) (lf 53330676293661)) (node (lf 61026184060943) (lf 6376054815) (lf 12483076154) (lf 61026184060943)) (node (lf 102816351084699) (lf 7449960527) (lf 16242221170) (lf 102816351084699))) (node (node (lf 119309428007049) (lf 15906480331) (lf 3162419) (lf 119309428007049)) (node (lf 125356406571176) (lf 118761685827734) (lf 119857237147676) (lf 125356406571176)) (node (lf 11879702701) (lf 827491) (lf 16241279040) (lf 11879702701)) (node (lf 4362592303) (lf 4501537042520553046066) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 10268844169) (lf 125358554317000) (lf 7986896983) (lf 10268844169)) (node (lf 121506840682651) (lf 53331750412361) (lf 3285391) (lf 121506840682651)) (node (lf 12416589993) (lf 4501428942383386017818) (lf 1015838) (lf 12416589993)) (node (lf 16443154611) (lf 66527500755017) (lf 13825409102) (lf 16443154611))) (node (node (lf 113811198713999) (lf 1646665) (lf 8255266875) (lf 113811198713999)) (node (lf 18144022470681) (lf 120410953392339) (lf 126453501706256) (lf 18144022470681)) (node (lf 7315365933) (lf 121510666338508) (lf 15369355310) (lf 7315365933)) (node (lf 66524816023593) (lf 129207851638955) (lf 133055537627226) (lf 66524816023593))) (node (node (lf 117108525703317) (lf 120410416455883) (lf 549504033107984446) (lf 117108525703317)) (node (lf 88521223381137) (lf 14832803989) (lf 126454038577176) (lf 88521223381137)) (node (lf 4058562945234340462606) (lf 436900847076180000) (lf 133053390143546) (lf 4058562945234340462606)) (node (lf 102816283967642) (lf 7449731119) (lf 128658296356966) (lf 102816283967642))) (node (node (lf 7969822190145161560200) (lf 15906611405) (lf 3195205) (lf 7969822190145161560200)) (node (lf 11745435815) (lf 53332287348809) (lf 10469965852) (lf 11745435815)) (node (lf 11879686289) (lf 1876195) (lf 14362001475) (lf 11879686289)) (node (lf 4228243487) (lf 133605898215603) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 5033287691) (lf 56630687948871) (lf 545000433883349080) (lf 5033287691)) (node (lf 8117414157133615939724) (lf 114912858316945) (lf 3219847) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 120960977551514) (lf 14630469667) (lf 8560118009301034123400)) (node (lf 16443220149) (lf 15638257833) (lf 14362124374) (lf 16443220149))) (node (node (lf 114910844690577) (lf 14027399367) (lf 563017031416119356) (lf 114910844690577)) (node (lf 18144022437905) (lf 119861130461395) (lf 9664692240) (lf 18144022437905)) (node (lf 15906218155) (lf 6510338139) (lf 11677925422) (lf 15906218155)) (node (lf 101716906541208) (lf 129207784521898) (lf 15435874400) (lf 101716906541208))) (node (node (lf 47830836371475) (lf 119860593524939) (lf 3326211) (lf 47830836371475)) (node (lf 417827) (lf 4353854988144777773126) (lf 10201563160) (lf 417827)) (node (lf 96768768655502) (lf 63229100089443) (lf 13825065024) (lf 96768768655502)) (node (lf 68723839311925) (lf 1941681) (lf 133056611369066) (lf 68723839311925))) (node (node (lf 50029859676187) (lf 43435743043599) (lf 3342661) (lf 50029859676187)) (node (lf 15503532199) (lf 66526963769429) (lf 524318) (lf 15503532199)) (node (lf 63225878454323) (lf 1892455) (lf 15704342595) (lf 63225878454323)) (node (lf 292768064666533920) (lf 133605831098546) (lf 292768064666533920) (lf 292768064666533920))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x85a2f5c2bd05d5 0x18c17745ed848a 0x17c60b482028bdf 0x15322f9c29f0519) (w 0x91418545f58116 0x17e61b3838c8bef 0xa3c2fdc00905dd 0x17fe18382168bfb)) (q (w 0x2c2300c1b90405 0x2c147460383e2 0x181e00482908c0b 0xc6a304c25d0635) (w 0x9ac2f6460b857a 0x85a306c28f0bdb 0x58214fc29f0546 0x1846080860f8256))) (q (q (w 0xd6a309c1010359 0x6240e846158526 0x186617c84228c2f 0x6ba30dc05b0355) (w 0x107a30ec38501e2 0x104c2d1461f872a 0x10642d446218822 0x2ba310c6210bb6)) (q (w 0x104c29746238116 0x183414846258a7e 0xcfc1a285068c1b 0x16b41a585088c4f) (w 0x31425a46278c4e 0x7b429346298192 0x4141c8462b83de 0x118c24e846e8c5b)))) (q (q (q (w 0xe8a0c0c0e30302 0x1032237c2430716 0x914177462f833a 0xa7410b4631847e) (w 0x18d616485ec8c67 0x80231bc103071d 0x6f4038463983e2 0x18f60f682008c77)) (q (w 0x18fe2a5842b0ab5 0x11a4106846108fd 0x190e11682888c83 0x161a2ffc3050bfd) (w 0x1412322c503069e 0x19163228351069a 0x17a2323c17d038d 0x13fa324c5ab0826))) (q (q (w 0x6ba325c1ed03ea 0x104c2e2464d8206 0x109c220464f8b3a 0x194e2d080ee8ca3) (w 0x3ba32ac4750419 0x104c2ac46578baa 0x104c28a46598a92 0x1184234465b8a0a)) (q (w 0xd04284446181c6 0xdf41fd4469869e 0x197e095815a8cbb 0x19862b8840f0add) (w 0x198e2b084170add 0xa3a332c3670775 0xe7c1c84667845a 0x7d4293466981f6))))) (q (q (q (q (w 0x7cc27e466b89f6 0x582336c66b03ee 0xf4c281466f8206 0xf3c28846718a1e) (w 0x62427e46738a06 0x145c213842d0a26 0x7740ed84f88ceb 0x19e621384568cef)) (q (w 0x19ee27181e30a81 0x19f629483d70abd 0x19fe27f81ef09f5 0x19fc0f881f70a51) (w 0x161c1e985a28cff 0x16741a285048d03 0xd14287446988d2 0xd7c28846838b7e))) (q (q (w 0xd7c2e046858a26 0x1a1e34283450b86 0x1a2628683450b79 0x1a2e278807f0b59) (w 0x1a361bb837d07f1 0x1a3e20c84150b4d 0x1a4629782f90a7d 0x1a4e29983d10b81)) (q (w 0xa3a34ac4030845 0xab419046978462 0xbf42114699849a 0x5ee08b817a8d37) (w 0x74a34ec11d0495 0x55a34fc1930332 0x127422c46a18246 0x38c00084630d47)))) (q (q (q (w 0x145c20185148d4b 0x116c22c80008d4f 0x116e008828e88b3 0x4c21f8c40307e1) (w 0xb2c19e41318272 0x1aae0ec81fe8d53 0x14fa356c35f075d 0x4b2357c5590246)) (q (w 0x85a358c08d0072 0xddc1b546b38542 0x1ad612e829086d7 0x1ade1a183450a05) (w 0x1adc2c583510a11 0x1ae6313825d0d6f 0x13ea35dc01302bd 0x144235ec533068a))) (q (q (w 0x57235fc5c1068a 0xa3a360c13b0282 0x127424246c38542 0x1202362c475090b) (w 0x9741904481893a 0x1b261ca84248d8f 0xc82365c2fd0849 0x8b414846cd857a)) (q (w 0x3c00982f08d9f 0x1b4e16882168da3 0xbba36ac2210511 0x90417646d78026) (w 0x18d631a82ee8db3 0xbc236dc1b10359 0xe4c2b546dd845e 0x1b860be81ae8dbf)))))) (q (q (q (q (q (w 0x6fa371c6ad0ad5 0x1a542b946e581ca 0x1b9e136831c8d2b 0x11d2374c00d0519) (w 0x1a8e10680010d46 0x6ba375c19f0819 0x6240eb46ed8312 0x190632080e28ddf)) (q (w 0x1bc6296834d0a5d 0x85a1b4c37706d1 0x14ca00ec0e7003a 0xcea379c52d0686) (w 0xbb219cc339042a 0x17fc2f7433b857a 0x1bde16a83f88deb 0x7fa37cc2bb063a))) (q (q (w 0x97414446fb8896 0x1b6636c82f08dfb 0x2b2373c6e70641 0xffa37fc34f00ba) (w 0x7740e347018312 0x103c22b470383ea 0x1c1e19f84568e0b 0x93e12782530d45)) (q (w 0x91e123823f0721 0x1c2604581f50159 0x108a385c08b0629 0x7420fcc35703f2) (w 0x2ba386c197033e 0xadc12f470f805a 0x8b41784711842e 0x10ac19483148e27)))) (q (q (q (w 0x1ba637482888e2b 0x115a38bc3d708ad 0x6241fd47198822 0x102c1e480ee8e37) (w 0x1c7e14c82828e3b 0xb40584721805a 0x1c9621585408e47 0x1c9e07f839f071d)) (q (w 0xd5a394c29706b5 0xca41ab472b8606 0x1cbe19183568e5b 0x10f2398c0c30989) (w 0xcc41ab47338652 0x1cde19485408e6b 0x1ce607e81bd0359 0x115a23fc47f0419))) (q (q (w 0x1c9c077473b885a 0xe34009838e8e4f 0x1c9c072871c8e7b 0x1c761b383f90816) (w 0x1cb239fc0650989 0xf0439947418192 0x1d0e2a0842b0802 0xd623a2c0d303fd)) (q (w 0x10ac22b47478526 0x1bee05d86fa8e93 0x13ea3a5c06705d9 0x131419483570186) (w 0x1d0e3a185328e9b 0x1c0a3a7c0d306ad 0x10ac29484fb0116 0xff40be81890a4e))))) (q (q (q (q (w 0xd52381c5310e86 0x8bc30347438526 0x1c0c2a046078dba 0x10ac20087328e07) (w 0x1d4606783568e67 0x14cc1a084e30a52 0x14cc3a5852f0d22 0xc6c191833305a2)) (q (w 0x1cec29347538e06 0x1d5e06481fe8eab 0x624293862b0e75 0x18842a086f10a52) (w 0x14b416983d30e96 0xec412e83f907fe 0x1c0e29c87030ea6 0x1c0a3a9c1d10a4d))) (q (q (w 0x85a381c5370e3a 0x1c0e29b8703078e 0x6a438ec00f0355 0x10323adc62f0eb3) (w 0x1d761fc83ff032e 0x7740e2475f86ce 0x149c090852903da 0x5f41fb8189077e)) (q (w 0x22c18941ed8e06 0x1d8e06484fa8ec3 0x110c0ec81dd0ea5 0x14a439983fb0766) (w 0x1504215832903da 0xb7a0f6c5330782 0xcfc3a14733843e 0x1ccc29647438652)))) (q (q (q (w 0x62431547538dd2 0x1d9e19f83108ecb 0x150421583290621 0xab419f81ed049a) (w 0x1d4a0f6c5330e06 0xd0413782750d22 0xaec29782170832 0x14cc0f68531057a)) (q (w 0x14e438182ad0a6e 0x122c24e847483db 0x45c0d64475841a 0x1da634883568ea7) (w 0xefa3b5c011035d 0x3fc1c7476d825a 0x11e623c820c8edf 0xe4a3b8c2310719))) (q (q (w 0x18141c947738462 0x1db23bac3670462 0xe7c077818704be 0x1d0a3b6c3670e7a) (w 0x15043ba85330d22 0xb3429883fb0eda 0xf1c10b82bb0572 0xd9c38185370792)) (q (w 0xca43b341ed83da 0x1cc639884fa8e07 0x10a3a1c33f0e91 0x11f41064767802e) (w 0x6243ad83fc88fb 0x96414e86e88eb7 0x1c1a3b6c537042e 0x1d6c315470787a6))))))) (q (q (q (q (q (q (w 0x1db429685290e0e 0x14fc208842b0a66 0x18ae2a085370a72 0xc8c3a582f306ad) (w 0x14cc19a84e3019e 0x14c412d85290636 0x1bcc29b82170c56 0x14dc10b825b0c0e)) (q (w 0x832383c62b0a62 0x1bc43b446c58d8a 0x14a406787070dd2 0xcd413984e30a66) (w 0x14c412d831b0646 0x18ae29b82170c56 0xef419081cf0ea9 0x1c1e21c870a8de3))) (q (q (w 0x712013c0270141 0x13ea050c3bd0242 0x14cc34885290e82 0x1d0612f83b88e17) (w 0x1d32385c70b0a81 0x14dc3a582f30bfe 0x1c2c299862b042a 0x1d36169874a8e17)) (q (w 0x149a385c70b0a81 0xf4c22b842d0312 0x28429347558822 0xc8433d8447039e) (w 0x97419983bd0de2 0x1d943aa852d0c12 0xff40be85410a52 0x14fc208862b03da)))) (q (q (q (w 0x28638585310a72 0x3241d1861507d1 0x7ac27d80e50282 0xedc29381d1011a) (w 0x1d5422b83ff085a 0x14fc20881ed0a6e 0x19fc29c83d30a82 0x1a4438585310a52)) (q (w 0xc74304852d0a66 0x28420582d50636 0x39638585310c56 0x1d2a33dc25d0c0d) (w 0x1d3405046f185a2 0x14ca050c62b01ca 0x14c2072c52f0682 0x394299833f0cf6))) (q (q (w 0x712050c0a10de6 0x1a4430f40e582fa 0x1d2c29f86250e7a 0x14cc1fc82d30802) (w 0xbae11682ea8c57 0x1d7405083670c55 0x28605083670a6e 0x7fa315c4190e65)) (q (w 0xde4237467b8372 0x18be1be862e88df 0xe8a206c37d0819 0xb5437543a386f2) (w 0xe6e1b8839a85ab 0x3ca12ac20704a9 0xdcc1e240f381b6 0xad610482b486e7))))) (q (q (q (q (w 0x3d2159c2090565 0x3841b140f581b6 0xd86070836086c7 0x1c22070c0e106c9) (w 0x18439c43658696 0x1bae19f8714878b 0xb8a06fc0df0301 0x81c12741818682)) (q (w 0xd061a1835a849f 0x1cb2379c3510e1d 0xd140564709867e 0x1c3e19f83128e17) (w 0x222ec45d0001 0x118c071400188be 0x118e23280e288bf 0x832071c46701c5))) (q (q (w 0x11ec106446588ee 0xf6624c83d8841b 0x11aa233c49d0915 0x127c232446b893a) (w 0x11de24d847888cb 0x118a236c49708d9 0x125c1064463892e 0x1176244845c841b)) (q (w 0x223cc48908f9 0x82c1b1400188e6 0xd86105836086c7 0xd8a070c20b01c1) (w 0xdbc1b0436386de 0x3861b780e086c3 0x11ba1b6c37706d9 0xdf416a4115822a)))) (q (q (q (w 0x11be1a5870685ab 0x1c9a239c0c70de5 0xd34315447b86f6 0x122610c828888fb) (w 0x115a245c233057d 0x2c0d74497879a 0x126e21a84568933 0x190224ec2510621)) (q (w 0x4ba24fc3970732 0x18ae0eb81d30276 0xc5a320c1dd0c79 0x10a422b470784a2) (w 0x1bde16586f68e2b 0xb361fd82cd07fd 0x115a24dc3cf0935 0x2bc27d4727879e))) (q (q (w 0x1cce13182888e5b 0x239cc62508ad 0x1182000c0b100be 0x86c351474d83c2) (w 0x1d5608381ac8d47 0x1bfa3adc2ad07f9 0x30437f4765816e 0x1db611982f08ed3)) (q (w 0xb823bac35d07d9 0x2b23bbc2fd00ba 0x5f430d477980b6 0x1dee10d824e8c37) (w 0x4dc1b984790929 0x1df612e831e892b 0x2aa3bfc2ad05bd 0x109c38240ab805a)))))) (q (q (q (q (q (w 0x1e0e18c86e88f03 0xfb23c2c0bf0dfd 0x1740584787855e 0x1e2e03c831e8f13) (w 0xbc23c6c7270a75 0xab424e478f801a 0x43c1cd449d8a76 0xe6e1568310821f)) (q (w 0x10f4328813706e5 0x194414a8494826f 0x1d8c2018359087a 0x14ac29a85290a82) (w 0xa5629f82ff0602 0xdce113839d0719 0x14fc20787270529 0x100c0fc8650852b))) (q (q (w 0xa5420785290a82 0x124c09b41f98a7e 0x1d8c1ab413788ee 0x1cdc0fc42958a52) (w 0x124e1b3837283f3 0xe4a24ac1bb0355 0x1e4e1198791820e 0x8cc2f7479586ce)) (q (w 0x1e5e1e985390bdf 0xbcc18184c50e86 0xbb43ca849c8f33 0x1e64208853900ca) (w 0x1a4418184c50a82 0x7e429e853f05e6 0x12763b1852883f3 0xee20fcc1f90529)))) (q (q (q (w 0x1cdc0fc479586ce 0xe0c08580f283f3 0x83414b8397047a 0xf4c295853508da) (w 0x121c38282b481e7 0x99c14040f381e6 0xb1402780f304d2 0xf4c10f82df05c6)) (q (w 0x189429781f90a7e 0x13c15a40f38d22 0x17e2027c2df05c6 0x982085c1ed073a) (w 0x1dfc3ae420d84de 0x7b408582110432 0x1a44312852f0a6e 0x8f61e7853b06ce))) (q (q (w 0x14dc10b82bb0141 0xe7411585f884cf 0x8f43ca825b04ce 0x108a11ec3cf0a76) (w 0x1194248841f021e 0xb8c02d8754821f 0xad410d810e856b 0x14ac29a84230362)) (q (w 0x1a44312852f0a72 0x14fc29e8403065e 0x1ce4298823d0a82 0x3ce0fc80f30a72) (w 0x3ce079832d0a81 0xfbc1f680530565 0x43e201810e80a7 0x86e15e84930141))))) (q (q (q (q (w 0x8f61e3825b0771 0xace11986d10721 0x4e425382a707d1 0x23427d812d08e6) (w 0x96c1de831f00f2 0xacc15b8217078e 0x43c11b841f072a 0xcc4197840309c6)) (q (w 0xc8c29585350a6e 0xf3c29d821b0a7a 0xcb429883d30a72 0x3cc0fc853f0a82) (w 0xa0400f8254821f 0x9c4021401f850a 0x43e08784568437 0x1db211bc0630e61))) (q (q (w 0x14f415e825580ce 0x43c208840f0a72 0x7e429880f30a7e 0x96c29b86f4821f) (w 0xbcc3cb84568567 0xbba15ac303098a 0xad407942c58432 0x1d2a15ac53f021e)) (q (w 0x103c15a4383857a 0x43c17983830a7a 0x7e4298853f01e6 0x1e5412d826681e7) (w 0x42e2fc810b073a 0x1d2a087c0f30529 0x1dd41b942b585e6 0xadc09b8265042e)))) (q (q (q (w 0x14dc1d282b5055a 0xbfc180852b0a6a 0x14f43c684030a62 0x1c4411482b2826f) (w 0xc0c2628537056a 0xf0413d83b904b6 0x14a132c403087a 0xd7c1e182b38d8a)) (q (w 0xdac21e82650a76 0x14f420181370a72 0xc04298852b0a6a 0x3cc1c182ff05f2) (w 0x7e4298869105e6 0x3ce2a0853f021e 0x103c29e80650675 0x1a4418184c501e6))) (q (q (w 0x7e4298810f05e6 0x109c2a040f38a7e 0x47a087c0f30a7a 0x8ac0f641378036) (w 0x8ac13341ed8f2a 0x42e08581ed04b6 0x43a0f6c22b0f21 0x10a42a0410b8216)) (q (w 0x3cc08581f98a76 0x149c21685408217 0x284108840c84cb 0xff41b483b70e1a) (w 0x99418d81890e02 0x996079810f0216 0x74a133c62f0eb1 0xff419e82d5011a)))))))) (q (q (q (q (q (q (q (w 0x2840c4820f0422 0x10a4216853b0a4e 0x99408782b58a82 0x67c206426581e6) (w 0xb560b18048833f 0x14e410f877f04c9 0x14bc07984450216 0x1c94298410b8d22)) (q (w 0x42e079810b04cb 0xd9c3ca826d0e81 0xcf611982ee8677 0x13ea1e1c22905dd) (w 0xbc402d82370e16 0x10dc29d80a10482 0x1de4178423780f2 0x1e41c180a10482))) (q (q (w 0x13ec04684e3017a 0x149c0fc82bd063a 0xaf41c1831d046e 0x28608580f3021e) (w 0x28408782bd0569 0x3cc132810b01e6 0x3ce20e84408143 0x14ca085c06705dd)) (q (w 0xd841f640a18142 0x7e6130831e821f 0x7fa11bc1890351 0xccc10b42658362) (w 0x120432a42b5866a 0x64c0c5401f803e 0xee20c5c1af035a 0x19c19e4465878e)))) (q (q (q (w 0xc6e160831a88db 0x1cf200dc01b00e9 0x16c385448186ce 0x12460308754890f) (w 0x85a249c1070351 0xc8c3c544a784e6 0x138e0c481d2898b 0x102293c47501c1)) (q (w 0x6243ac45f98046 0x384233845e8c4b 0xc4412684888cab 0x8b41c6448985be) (w 0x1c0615782de8d8b 0x1cb2382c2c90c11 0xbcc14a470d8052 0x4fc09647258a66))) (q (q (w 0x17f611785fc8e5b 0x14b43b185330e8e 0x14a439285330142 0x1cc615a831e8e4b) (w 0x1c12244c2af0911 0x1cfc177470585a2 0x119239bc2f30606 0x974374446584b2)) (q (w 0x122621884888e73 0x9743048783063d 0x1c9434882948e7f 0x100c32842958a66) (w 0x1c9615682f08ca3 0x37a3a0c4970a71 0xd414740df831e 0xbba3a3c231031f))))) (q (q (q (q (w 0x9b43694755845e 0x1db603387128ec7 0x17ca3bac2310f21 0x96414445f384b2) (w 0x1ace14e86b28eff 0x125a36ac2a10da9 0xfca24bc53b0852 0x103c29f478382fa)) (q (w 0x1cde11687368f17 0x1cfc149835b0a65 0x28429682950646 0x85c15b86910f1b) (w 0x1cfc304829d0542 0xca429883230a6e 0x2842968533052a 0x14fc201841e8e7f))) (q (q (w 0x1d043c586c5072a 0x1e2c29d8541084e 0x1e5e050852d0a5e 0xaca39bc7370a7d) (w 0xd7c29f84030602 0x1e2c3cb87370a72 0xcb429585350a5e 0x14cc14a8329065e)) (q (w 0x150421380a10a5a 0xe543b842b38a76 0x2842968417083e 0xdb4159853f0806) (w 0x1d0429e85410e7e 0xacc20b853b084e 0x14f42a0873f06da 0xdb415982d90d22)))) (q (q (q (w 0x150429e85330e7e 0x13ec24386dc8567 0xc8c15e831d00f2 0x14c415980a10a5a) (w 0x14cc14a85410652 0x41c118839086bf 0xe743028390890f 0xaec10b82310542)) (q (w 0x14dc18f831d04ae 0x1e4386828e873b 0x14c4159839d0462 0xc8c29985410652) (w 0x1854050852d052a 0x1e3424b40a18a66 0x14bc05085390832 0x1504194853106be))) (q (q (w 0xd7c34882950a66 0x286299849d0a66 0x6a214ac2af05c1 0x4141b442b382fa) (w 0xc7a1afc12b02be 0x4840a9439d8e5e 0x127609581d6892f 0x57a296c3030e11)) (q (w 0xb243064535801e 0x14de36e822f05de 0x14e60d981df03fd 0x14ee0b2816708bd) (w 0x14fe042808908b9 0x38a195c32b0ea1 0x75a2a0c16502ce 0x1a460ea8615832a)))))) (q (q (q (q (q (w 0xfe2386c3e1051d 0x57a169c2d30592 0x4ac0ea472f8066 0x1cfe0b486408e6f) (w 0x582169c36705a5 0x57a098c15f0262 0x340af474182ea 0x1dc613582628ea3)) (q (w 0x97a1a0c2990681 0x1e2e1df83bb04de 0xb4c39e8249042d 0x114421142d386ce) (w 0x3ee07d815a8f1b 0x1e5e0ae800b02b5 0x170a14ac4170529 0x10b4213854d0312))) (q (q (w 0x11a411786b68f33 0x1ba431886328f37 0x1adc31386dd056e 0xeb23cec68908d2) (w 0xd414543ad8246 0x8bc0c7428b845e 0x85c168831c831f 0x1e8603384688f3f)) (q (w 0x11a4117846905e2 0x1a9c1f647a38d6e 0x1e96150828887db 0xab4224844f07d9) (w 0x1e8c15e86870a26 0x1e721f6c4690c4e 0x1e7635b82910012 0x1bf413a86d5042d)))) (q (q (q (w 0xadc1b583b90f36 0x1adc2348689057a 0x1ae430386b90c4e 0xdfc35b846907da) (w 0x1adc117879c84eb 0x181e00782ee87db 0xbcc28a86a7083d 0xe341c983950c0e)) (q (w 0x8b4227851306da 0x1ae423482750a1e 0x1e84389444f8d6e 0x143c313844f057a) (w 0xfb423486b704ea 0xe4306427588d2 0x189c15b86b70d12 0x113e3d1846905ce))) (q (q (w 0x7540d6814102f5 0x48409183e90a9a 0x114c1d583af0782 0x2c34186870892) (w 0x85c0c783730492 0xc642f686bf06da 0xaf412686b904ae 0x183422786bd05d2)) (q (w 0x1adc3448627056e 0x11a41738275068a 0x1b54319417b8f46 0x1a24173817b0512) (w 0x11a43d182b70d6e 0xfb4234417b8c4e 0x8843d082ee84eb 0x1e8c15b8257042e))))) (q (q (q (q (w 0x9d40bd84690d12 0x7aa0bdc6b70c4e 0xb2c2534195832a 0x8fc110c321063e) (w 0xb9e3b8828e84eb 0xffa1a2c635051d 0x65e15e83f9032e 0x1e7a099c1330d49)) (q (w 0x40c0d643738dce 0x7740e985488757 0xb2417743ed83b2 0x12d2224c22f0dba) (w 0xee2227c169054a 0xe42229c3bf0e5a 0x8b41c944698492 0x17b610c8384894f))) (q (q (w 0x9d614882750519 0xddc1bc86c50b91 0x1b3c1a287128c1b 0x90c1774345845a) (w 0x48c0e246278492 0x2c00683928c67 0xbb411383728c6b 0xbcc30f422785e2)) (q (w 0x187e008839286e7 0x5440e280f10565 0x1a0e16582c08567 0x16ea343c2250d85) (w 0x3c437046898806 0x1ade0e781ae8d4b 0x9be1dd826f077d 0x1ae601780310949)))) (q (q (q (w 0x1ae4281802b095d 0x1af601880b08d73 0x159427f80c70955 0x1b0e1e483ba8d7f) (w 0x1b3e2af803109fd 0x3ba370c5cf01dd 0x4943cb472d8aa2 0x6ec33f850d01de)) (q (w 0x5bc32584fd037a 0x143407747718cfe 0x6f40dd87710f37 0x1e7609280ee8ee3) (w 0x15a4077479f8ad2 0x1e7c0b787968f43 0x1e8433f864b0a86 0x1dc40f881bb037a))) (q (q (w 0x40403081ae8ee3 0xfec166862e8f3f 0x1e8e0a087968c5f 0xd623d3c2ad08f9) (w 0x8c400a47a98532 0x1eb61b383928f57 0x1ebe2b5821f0ac1 0x7423d8c367071d)) (q (w 0x44c0ad47b38332 0x64c3d947b5822e 0x45c08981588f67 0x1ee608081608f6f) (w 0x13421cbc3970a4d 0xe8a293c5b90606 0x1b9c13047bb8c4e 0x4040d747bd8642))))))) (q (q (q (q (q (q (w 0x1f06194870e8f7f 0xefa3c5c12b0f15 0x10043ad47c38256 0x1f161fe856e8eb7) (w 0x57a3c6c6a70f19 0x1f2631a87c7820a 0x14d23e5c0f90e5d 0x5bc3cd45358012)) (q (w 0x49c36147cd82e6 0x5dc0bc879a8f9f 0x1d3e0bd874e8fa3 0xc723e9c2a9042d) (w 0xca428347d5811a 0x1dfe14e877e8faf 0x1d723ecc11d0359 0x122e12f82150916))) (q (q (w 0x1f6e1b382310a1a 0x49c27d866d0e2d 0x102c33a87d90f36 0x96c10b82bb07f2) (w 0x1cf4322865b0fb6 0x8cc11580130022 0x8c428183670a1a 0x96c37c821689f7)) (q (w 0x8ac24583670a1a 0xd9c28684fb039e 0x96c15f448b8462 0xb34119822b042e) (w 0xd9c286848b07fe 0x102c361847a8917 0x85c1dd82bb07f2 0x1434245826f0456)))) (q (q (q (w 0x122c137825f06ce 0x6aa12fc23106ce 0xafc3ae426f8c5e 0x57c096448b86ce) (w 0x4fc23d83db030e 0xb3431a83bf0f2a 0x1cf41c5848b06ce 0x97c1b3850d0466)) (q (w 0xfe4205847a830f 0x8f410b438b8576 0x1e5409f850d0716 0x61c1b3825f077e) (w 0xd9c3c841878456 0x9741464187830e 0x13f421685168457 0xbe417e84d284bf))) (q (q (w 0x137417d85c48717 0xc0c267438b8716 0xe2e1c585a90b3a 0x14221edc1870a25) (w 0x11ee31484a501aa 0x1afa245c05500ed 0xd1c14a44fb88f6 0x18a603387be852b)) (q (w 0x1c021a5c34b0c45 0x10dc1d64623882e 0x1916346875c875b 0x1e3a33ac0cf0e69) (w 0xd3c3bb46bf8012 0x1c5e1a383168e03 0x54a39ac33f06b1 0xdc424f473d83de))))) (q (q (q (q (w 0x127e1a7878886e3 0x2aa000c34f0001 0xd4422b40ab869a 0x7ce0f982b2869f) (w 0x188a0fac1f50695 0xf441d642b3868e 0xcae19f832a8697 0x1c021a4c3490935)) (q (w 0x34c33d43ad8826 0xd1e1a384888937 0x1036166840d07f5 0x9d2244c1010315) (w 0xa6425f427584ba 0x4040af46238b32 0x166410f85dc8e03 0xa3412687168ebb))) (q (q (w 0x1e2600481ac8eef 0x1942096c12d0775 0xabc38b478f8646 0x1e4601c845a8e2f) (w 0x16aa3cac5d301dd 0x57a3ecc5a70806 0x49c0ad47db8012 0x57c08a828e8fbb)) (q (w 0x1f7e03281aa822b 0x17523f0c1890c5d 0x1f8e2e985cf0806 0x3ba3f2c37701dd) (w 0x118c23847e78306 0x11c6095879688c7 0x75c0ea81e90fcd 0x1fae00881ac8fd3)))) (q (q (q (w 0x6aa38ec71d046d 0x1fb600780fd0fce 0x19fa3f7c03902c1 0x14d437647cd8f9a) (w 0x1fc632584fd0cfe 0x5f4006872507e5 0x14d4080862902be 0x1c9633f84510896)) (q (w 0x1e3628a81b10f19 0x1e6c1b4819d07f5 0x6243f880f70206 0x13f433f81250256) (w 0x17b417747f18c96 0x143c342878d05e6 0x11440788103034a 0x192c27e812b08aa))) (q (q (w 0x1c922f6c3eb0cfe 0x57c31a850f0d0a 0x13f409585ed06da 0x17b61f5867f0c96) (w 0x130c28a82fd0f19 0x17b62f685050ee2 0xbb417882410da5 0x1a6e34d85048d0b)) (q (w 0x6643cd81250f45 0x1b4e33f864b09fa 0x1c963b880e9037d 0x144c35386290d35) (w 0x6c422883690fc2 0x4ac28a87710986 0x1a6e33f864b09fa 0x141431682fd0d91)))))) (q (q (q (q (q (w 0x40c0d786290022 0x13f422881d10d36 0x1dc426181b10c96 0x1c943f385150cfe) (w 0x192c27e850d0da6 0x1fc42f685128d37 0x19fc08b811302b6 0x2c3c445ed8d36)) (q (w 0x57c0c187cc8d37 0x17b4080869b0352 0x17b632584fd0cfe 0x1102364c1030351) (w 0x1442369c3130eb6 0x10a4392c513030e 0x1ed43f2475b884e 0x172c07747898f66))) (q (q (w 0x1e8e2c780ee8f1b 0x175a3dac0f902b5 0x2823e6c3d507a2 0x1f4277466b8cd6) (w 0x18ce325863289df 0x11ba277c08b09dd 0x1cac26347f184a2 0x136a3f9c17b0a9a)) (q (w 0x1cae0bd85c30e56 0x206040808b09c1 0x131c27e805d0a91 0x1fde32581528feb) (w 0x3ba3fcc5bd01dd 0xac3fb47fb8b92 0xac06381f48fef 0xf4409187f68ffb)))) (q (q (q (w 0x1b9c342831c8fef 0x9242f546e7857a 0x9142f542438486 0x1d8c1c1423f847e) (w 0xaf418e86cd0486 0x9261a882868487 0xa1a2f5c64b0e75 0x1cee1ea821f0062)) (q (w 0x171a0e3c64b038d 0x3042b24763885a 0x14cc2c58031093e 0x1424269860f0d6a) (w 0x2400780110b3a 0x1704225806700c2 0x171c21585ad0852 0x185a3ffc7630a9a))) (q (q (w 0x1bfc2ce48018252 0x13c428482bd0176 0x1e404684d307fa 0x200e34f81bb033a) (w 0x1674018821f0491 0x93412d86f50a12 0x1fe41e48129077a 0x112c2de8803037e)) (q (w 0x40429980fd088e 0x4c00586b50b16 0x18942b287ff035e 0x17043cc842b0b5a) (w 0x171c21385c30852 0xfa2299c7630a9a 0x3040ff4763854a 0xf7e1ef83ba8f33))))) (q (q (q (q (w 0x180a3ffc7ed0359 0x7c42f648038056 0x201632584568bdb 0x201e1eb83d10b25) (w 0x1b92404c18907f9 0x10e418a40e981d2 0x3e607c815e8dcb 0x1d62405c02903e9)) (q (w 0x15243acc1890c5e 0x109c21685a7101b 0x324282480f8b56 0x382409c59d1023) (w 0xdc4233841f0806 0x203c22b437188be 0x18841ae83d503de 0x20562b0817b06fe))) (q (q (w 0xa3408a83b50ec5 0x456152803702ba 0x10043ec871b0a91 0x16ac0ff842103ba) (w 0x167428280c90ac2 0x18841cc81b70ac2 0x205e2b085a906fe 0x195620184090ca9)) (q (w 0x77440cc4710a91 0x195240dc5610b56 0x110e2208443026a 0x38c20e8135087d) (w 0xd4c23c853903fe 0xc0417f8443065e 0x16ac216881881c7 0x15dc40b80e2883b)))) (q (q (q (w 0x16742d4851d0b3e 0x107440d85610b56 0x16940b188150a5e 0x38e2b085ed06ba) (w 0x18841cc81b70849 0xe662b085a906fe 0x107a23cc32d08f1 0x454258816b0caa)) (q (w 0x14742cf86810702 0x16ac2d4837f0c42 0x14bc1cc81630ac2 0xe5a1c0c5a5102a) (w 0x11d21cbc4250f02 0x100c2c380e1052e 0x4d4258843f022a 0x7ec1b8835b02d6))) (q (q (w 0xcbc19683970366 0x15dc1cc83810886 0xdfc310851d0b3e 0x16ac2ce817b0b52) (w 0x14bc20e881b0ac2 0x17b42d28163102a 0x1902070c56101c6 0x4ac258854901aa)) (q (w 0x8aa071c3df02ea 0x204410041158d62 0x38c2b0859d1036 0x16ac2ce85a506ba) (w 0x115a070c0e10ac2 0x77c3a640e382f6 0x115c1ae880e826b 0x1884070852f07aa))))))))) (q (q (q (q (q (q (q (q (w 0x15842f6817b06fe 0x4ac1ef879681c3 0x1f620b5c1dd0a92 0x80a0fdc4010e36) (w 0x6c431243719022 0x188438a85aa8703 0xdfc07083cd02f6 0xe5e2f6856081c3)) (q (w 0x1a3c33c40e181c2 0x204432043998b4e 0xcbc196847e87bf 0x1076194859a8803) (w 0x11e2221c3010e51 0x12442674475865e 0x77c0f08461036a 0x167c1b881b10402))) (q (q (w 0x168c2ce88110a3a 0x6d60708361091e 0x11e6081861f0755 0x167440881ff0362) (w 0x7742d1835d0a5e 0x204c29c448f81c2 0x167c2d4848f0a76 0x3841b084670a3a)) (q (w 0x40c0ad448f836a 0x14e429d852f0256 0x15242ce85a91022 0x168c28e859f091e) (w 0x3841b084670b4a 0xe4a0dac1b502c6 0xd743e443618ea2 0x1dca247c0e10b46)))) (q (q (q (w 0x123c297461f820a 0x10241b184670a76 0x38428e859f0806 0x115a204c1630b52) (w 0x6d4214843f074e 0x16741ef840902f6 0xeaa1d3c54903ba 0xf4422b43df8a6a)) (q (w 0x6c41ef84098a5e 0x204410081ff02c6 0x3842d1817b0b3a 0x11e221fc1b50852) (w 0x11e607085a306ba 0x10720a8c0f502a1 0xea40ea843d011a 0x14bc1e881510242))) (q (q (w 0x7ec22f846b08f2 0x16741b881b1036e 0x10a41ae851d0b3e 0x7840f184ed0b52) (w 0xe9c21f81d903be 0x10220a8c0e1036a 0x5440b1817b091e 0x123a0a8c1b50852)) (q (w 0x168c1ae863707ca 0x6c40f941e181c2 0x774226842903fa 0x39420641f38246) (w 0x48c0f9853b031a 0xd7428e859f03ba 0xd8c23381b50852 0x169c0f0852f01c2))))) (q (q (q (q (w 0x20340a885a9081e 0x5442d4840f0b4e 0x161a070c5ab06ba 0x1582072c52f0c3e) (w 0xd82070c39701c2 0x54631b810307ca 0x16aa0b5c16b0401 0x2343be418d8c82)) (q (w 0xca4198859b09da 0xdc11541b58646 0x7ce04684ec83c3 0xfb20fdc1b10925) (w 0x12420f9c1e303e6 0xe0410141fd8362 0x636409818c86c3 0x1cba1b0c3610ac1))) (q (q (w 0x40c11b43638206 0x22c28243978362 0x15821d3c59b0dca 0x20441b0418d831a) (w 0x6342a485610b3a 0x183c006839086c3 0xdac081815b07ca 0xd840c685490256)) (q (w 0x16ac2ce881102d6 0xf541cc416b8ac2 0x5ac297817b0b46 0x15820b5c5ab06c2) (w 0x5f40fd859d06e2 0x16a43ec80e107de 0x16ac1b085a7084e 0xe4098416b82d6)))) (q (q (q (w 0x5ec1e68398831b 0xd842d5816b0b4a 0x7ec30f85a283f7 0x7ee0b5836106da) (w 0x5ec0fd87270b0d 0x16ac0b585a50852 0x5ac2d284290812 0x1ba20b5c5ab02f6)) (q (w 0x97430482bb0d66 0x168419183290b36 0x1c020fdc5ab0b3a 0x1a6c38043618072) (w 0xf7c340437182c6 0x7fc0d883708733 0x20442d581dd02d6 0xdc62a485610b3a))) (q (q (w 0x7ec126825d074d 0x168c2c3836708a6 0xf441ea83d70b4a 0x115c297854902f6) (w 0x16ac2a4842d02f6 0x121429d41fb86e2 0xcb41f7805302fe 0x169c3ec86510652)) (q (w 0x7741b8852f03f6 0x14742cf8549085a 0x15842d5859d01c2 0x1692029c16b0b52) (w 0x14c0b5816308e2 0x168c1cb81fe81c3 0x14c40880e1079a 0x1d1a070c59d0ac2)))))) (q (q (q (q (q (w 0x168c2c3817f854a 0x5a41ea83d70962 0xdc62b081fb8a5e 0x161c30f803906bd) (w 0x16941e683cf0b46 0xdc4070881b0f2e 0x386029816b02c6 0x14c408838103fd)) (q (w 0x38a1afc5610b3a 0x6240f940e181c2 0x14c070842b0b36 0x3862d5856106be) (w 0x167402981b50881 0x169c21385a90fb2 0xe642d285ab01c2 0x7fc0d8816b02c6))) (q (q (w 0x14e2b0859d1022 0x14bc1ea84910b45 0x133c0ff81b100a6 0x15842ce88110936) (w 0x109c0bd84570b52 0x14e2d580e10b4e 0x58c029881b03f5 0x115c2b0816b0b4a)) (q (w 0x3842d3842702f6 0x3942d140538b56 0x115c1e683cf07a2 0x109c02983a506da) (w 0x16ac0bd80e10b4e 0x38620d81fe80a7 0x133a072c4450881 0x188424d81ff03fa)))) (q (q (q (w 0x14c2b0859d1022 0x384072416b8b52 0x41c3bc86ec81c3 0x6240e980790a0a) (w 0x5ac0ec81dd0a92 0x188420788110b4e 0x16ac2b085a900a6 0x15842f6817b0b3a)) (q (w 0x396043845880a7 0x5ae0ee864b03fd 0x6d61e3825b0779 0x7ce1ff82cd057d) (w 0x9920fdc02902bd 0x324166c1dd0c96 0x39604180e486bf 0x1b4a1b8c03102ad))) (q (q (w 0xe0621683290116 0xe021cbc2510dc9 0x10b4325808b0c8e 0xe6609383bc8703) (w 0x37a1d3c2a70fa5 0x192c0e481c500a2 0x37e011804680a3 0x1dba0e2c40f0b4d)) (q (w 0xc40fa43a9823a 0xbe017873c878f 0x16521f6c1bb0915 0x16d21ffc5df079e) (w 0x16da204c4290856 0x105c2f2441b884e 0xca42dc441d8826 0x1c242dc443d8bd2))))) (q (q (q (q (w 0x4ec0f5443f8bd2 0x18e222cc1d303ae 0xe43e3445f82d2 0x79623181e488cf) (w 0x106a1e5c3cb0779 0x109c2ef441b8856 0x61c33844638852 0x840ab41878ce6)) (q (w 0x4a41e5447981e2 0x122e17c84bc8797 0x106c2dd84310bcd 0xf5c1ea85908837) (w 0x7540a38194891f 0x6560b6815c828f 0xc4a07cc17101f1 0x5e4077417185b6))) (q (q (w 0x5c405642db82ee 0xc3c170417186ae 0xba187c357015a 0xed4106402f82d2) (w 0xc4e1948734841b 0xed625f83290965 0x5c2249c7d70a2d 0x11fa0b8c08b0872)) (q (w 0x190428b40018002 0x12c621685ba88ff 0x19040e4814d03e9 0x53621c808b03ba) (w 0x55410180f10db5 0x13b6090873c8393 0x1eaa06fc17701bd 0x5c0308035020e)))) (q (q (q (w 0x14be17c87088a3b 0x1c22cec1d90291 0x10e425845a180aa 0x11dc241829a8963) (w 0x11de35785e08537 0x11e60d6847908b9 0x6a241c40f0b29 0x6143ef401b837a)) (q (w 0x7c40a646398376 0x71e30d81c6829b 0x8c09483c90291 0x186e0f784568293) (w 0x71620e81c50b51 0x178a323c10706d1 0x102620485bb086a 0x19560f481e70f35))) (q (q (w 0x1a3c2d184170bb1 0x1454208850e8ce7 0x2f605e84e68d03 0x3ba347c4330a85) (w 0x10bc2f146af8272 0x87c17c81808d63 0x156421b85e08da7 0x144421b84fc8db7)) (q (w 0x1c5621685548e03 0x1c9e21b84290ab5 0x145a394c2c90611 0x145a397c55b03ea) (w 0x13f239ac5110852 0x144a3a6c5470062 0x12c431f47518866 0x13f421c85068963))))))) (q (q (q (q (q (q (w 0x1cb421686568c7f 0x10cc21685e68edf 0x156c21385568ee7 0x10ac25947738ee6) (w 0x104c2cb4779897e 0x32406184c88efb 0x32406984c28f37 0xbec02e830e8f57)) (q (w 0x1334181859685f7 0x1f1e1818558861f 0x1f4e26f83030bd1 0x13da263c7c7098d) (w 0xcc42cc47c78662 0x1f1c2f4433189d6 0x1df63be85868f8f 0x166e2dc84130b35))) (q (q (w 0x114a38ac7270e29 0x24376445384ba 0x118c35885e68faf 0x1ac6149874688c7) (w 0x178a3a3c7090bb9 0x16ea393c7270e2a 0x22c2dd472f8e5e 0x10442ac47d98ab6)) (q (w 0x85418547df8aa6 0x19c08386ec901b 0x103c20885d8901f 0x204e20a85e49023) (w 0x176a40ac40f0979 0x165a408c8111026 0x8b417744838906 0x20041b487e09027)))) (q (q (q (w 0x6b407f80ee902f 0xe3a40cc0650c72 0x195a40dc0ff0232 0x109c2d5481d884e) (w 0x1fce3f98558903f 0x90a410c2bd0d7d 0x192c0e5424386f2 0xd361a6873a8397)) (q (w 0x17c21a1c3430885 0x5dc0a4444383de 0x17c621b86328293 0x117a017c3d7005d) (w 0x314401445f818a 0xd461a886bc8c67 0xd1a350c3d10d41 0xf343564347882e))) (q (q (w 0xcfe19f83808d5b 0x5221c0c36707f1 0x7c43ab414983d2 0x1af60fb835087f3) (w 0x1ab2070c45101c1 0x8540fc46ad885e 0x7e63de82c10596 0x151a09fc13f01dd)) (q (w 0x197a10ac553043e 0x10fc2e242c181ee 0x152417c854c887f 0x177c1e685d88a93) (w 0x16fc1e9858a8cbf 0x1d5e1e985988e77 0x1ef62e382f90b55 0x1bca401c4270bd1))))) (q (q (q (q (w 0x16c35e482380f2 0x209e1e78590904b 0x1fe23abc7570bb9 0x20a6329879505f2) (w 0x13f207cc0f90e59 0x15242ac47518ea2 0x20ae15683ac8a93 0x20b62a684370b81)) (q (w 0x13fa1c2c6a50709 0x126a352c79b0f56 0x10d42b1482f83ba 0x13b627681d6886b) (w 0x13fa418c06500a5 0x10e42b140bd817a 0x32427048338a86 0x2f605e80cf819e))) (q (q (w 0x20d62af80c90a05 0x20de2b580c90a1d 0x15b42b187070abd 0x20e606488328e0f) (w 0x20ee2b583cd0ad9 0x38241ec2f90b4d 0x2106194883f83ba 0x151a3dac1730f69)) (q (w 0x157a421c55307a6 0x209c2eb47af8f5e 0xe8400e824a8baf 0x92e3598288803b) (w 0x8563ae842d0429 0xe8632585ed0a85 0x175c1e683d30b25 0x115e1d084568b27)))) (q (q (q (w 0xc42ebc42d0b31 0x18fa3aec25f0e9a 0x1bdc19b463f9072 0x14340648568904f) (w 0x21160ee833e9073 0x1d8a423c24d0491 0x88437e476382c6 0x4040c6484984ba)) (q (w 0x58408b879c831b 0xb0c36e479d82be 0x110c25942c38892 0x213616780729097) (w 0xee2427c5350891 0x162428c37706f6 0x16603980750336 0x128a2fdc00d0bf5))) (q (q (w 0x1d82251c0c50176 0xb425f476182f6 0x165c208859090a7 0x215615687608b23) (w 0x158c26885270e9d 0x1ea425945278b5a 0x145441784c290af 0x20be325850909fe)) (q (w 0x15b241ac8350b15 0x158a42cc5c10192 0x144242dc5070192 0x2dc27f485d90b2) (w 0x130205bc4e70992 0x5ec2f544c18182 0x217e0bd83568bd7 0x21860bd864b0e91)))))) (q (q (q (q (q (w 0xcda017c123005d 0x1ea2431c20f0422 0xf3c2b6486582f6 0xf3c2c448678abe) (w 0x3842cb45b58b6a 0x15943d484aa90d3 0x162a3d4c17b0abe 0x21142e0486b908a)) (q (w 0x61c433886b079e 0xd5c07983f890d7 0x1fc42b640f382f6 0x21be2af886d89fe) (w 0xe5e42c808b072d 0x209a438c85b0b59 0xcee19d836704ee 0x11ba413c68110c1))) (q (q (w 0x1044430446f84fa 0x215e191885690e7 0x21d62af83d30ad5 0x21de2c483d30b65) (w 0x142428a88410e85 0x1fc42e048418c96 0x2184434884510f3 0xbb2420c1dd1082)) (q (w 0x944032839b8736 0x210441a8511105e 0x5ec19181c10962 0xc8c4208835072e) (w 0xe5e191886f02f6 0x1d2c1568761104d 0x12c419183970676 0x21543a543978382)))) (q (q (q (w 0x12c41918397030e 0x77407941878382 0x141c2b1885b0b72 0xc8c0c383978b5a) (w 0x16fa0c3c1c10962 0x11bc397476190e6 0x145c2dd81c106b2 0xc8c2b980c902f6)) (q (w 0x61c28b85990b8e 0x15c4208856a830f 0x1cbe0bd880488df 0x17142b888450a29) (w 0x3b41bb840c900b 0x20be0bd8358904f 0x13023b3c5fb0ecd 0x20d407944c18176))) (q (q (w 0x157c0ee858b0a06 0x21060e084b10b2e 0x18d400583f7035d 0x21e428448558d7e) (w 0x3c4350866a90df 0xa403781ad0756 0x14443e880470096 0x19431c886f0192)) (q (w 0x192c41f80b509f6 0x2014436817b0382 0xc8c420886b10c2 0xcec19b827904e6) (w 0x61c43182d10616 0x7042588323072e 0x16b442d835680df 0x1c244398836872f))))) (q (q (q (q (w 0x19c2350c8050ec2 0x1a8443a873b108a 0xbcc191839705e6 0x1be0bd806f030e) (w 0xc8c1ab80c90a2d 0x15cc0c385c705e6 0x19aa037c17b00de 0x61e0bd81c1078e)) (q (w 0x14221cbc2290de9 0x2f42b284f10176 0x162c1e785c0878f 0x99613283aa89e3) (w 0xf0a056c17b0159 0x1d3c26643c380ce 0x1c6c0c482668d43 0x130c06584e084cf))) (q (q (w 0x115a05bc0b70982 0x1bb2065c4b102f6 0x6e426844c18dae 0x12a4432854c8daf) (w 0xb44185474f8a8e 0x17bc06c476190c6 0x35c27187f281b3 0x2d4037832301b2)) (q (w 0x36619c80970136 0x1d84035806d0755 0xd5c2d6406b81b2 0x5a438484b480db) (w 0x1ea40ea812102a6 0x201c17983230e9e 0x1ae4036817b0142 0x35c035867f0142)))) (q (q (q (w 0xc8c06c82f30ec2 0x25c04d80b500de 0x156a035c17b0672 0x26c04b806b09c6) (w 0x1c82035c33900de 0x5d41b1406d82f6 0x1b404dc4a9012f 0x9441e7854d09fa)) (q (w 0x32427e40d98aaa 0x1bc06c854686af 0x17be43284a481b3 0x36606c81890c51) (w 0x16b2390c09709f5 0x25c0bd858910ae 0x36606c85ad10b6 0x13b23a7c3230e9d))) (q (q (w 0x14240b481891046 0x201c2c58565096a 0x125c30b47618d72 0x12bc434816903b2) (w 0x5ec05744978d72 0x5a407084bc815f 0x1e427184ed03b2 0x201c24b85ef015e)) (q (w 0x12aa24bc1890d72 0x12fa276c55f10ca 0x13b424b859910ca 0x284403876101c6) (w 0xc8c3a7817b0cfe 0x125e06c840900de 0x154439681bd1031 0x215406f44ed8c72)))))))) (q (q (q (q (q (q (q (w 0x27416b833704e6 0x1e403284ed0046 0x1fcc07981d9015e 0xc8c2ac84fd0e9a) (w 0x19ac24b806b0812 0x150c2ad80d90cda 0x5ec03783390a9a 0x2760bd839a80d7)) (q (w 0x1532035c80f00d5 0x203c06cc54306ae 0xd22035c06f00d6 0x151c2aa87df0742) (w 0x1ac1b4806f0eb2 0xb5e22184b481bf 0x11a188c17b0621 0x12cc06b81750066))) (q (q (w 0x9e442d83590532 0xcdc2d6852704e6 0x14c2023c17b0646 0x16e420880470c36) (w 0x5ec2d985630dee 0x164c1b480df0b12 0x11e204833900d6 0xe4a035c2330c59)) (q (w 0x41611980df820a 0x115a13cc079015d 0x11c19d88430fbe 0x1be0bd806f0962) (w 0x1bc219cc1630f2d 0x18e43f2433b8596 0x1304376830b01fa 0x99c13683cb00ce)))) (q (q (q (w 0x11c431833b066e 0x110c25e404780de 0x99e01880ae80df 0x33627080cd0949) (w 0x1452136c3390405 0x332185c5c50192 0xf3c2f040cd8946 0xf3c2f143378b2e)) (q (w 0x5ec05843398b32 0xb7e0bd82de8163 0x2ca1a4c17b06b5 0x5ec18a40b382f6) (w 0xd560bd8354862b 0xb92171c17b05c5 0x5ec17042e582f6 0xc5e0bd831685c3))) (q (q (w 0xa12141c17b0505 0x5ec140428582f6 0xa1e0bd82868503 0x19e21abc17b0c05) (w 0x5ec3c0435982f6 0x13e0bd804e86b7 0x28200fc17b003d 0x5ec33a40a182f6)) (q (w 0xe860bd86e48737 0x5c222bc17b0e91 0x5ec319417182f6 0x128e0bd8722892f) (w 0x1c6217dc17b05f5 0x5ec38f44b382f6 0x13860bd87068983 0x1ee20bdc17b0739))))) (q (q (q (q (w 0x1e418b439d8012 0x149e1e680e289db 0x2ba298c1170dc1 0x4c3f545ef80fa) (w 0x186e10f82868c07 0xa0a319c05b0161 0x87c1714639849a 0x19b601580b08cd7)) (q (w 0x19d617782190509 0x2c233cc323105d 0x5b41b146e58052 0x1bde32085e68de3) (w 0x45c1d482c106d9 0xeac0d780e90fce 0x199c2ca40e98206 0x1d52160c0290062))) (q (q (w 0x16c1ab43a980ce 0x1c1e0ec87448ccf 0xd5a38cc08d0fd1 0x16c03285130d4a) (w 0x15bc2e183ab0e3f 0x20443378029038a 0x15bc38f85c28e47 0x12ec06a82028e3f)) (q (w 0x45c0c986e102da 0x1c8c0d8871f035e 0x19bc0ad802902c6 0x7142b785c308a2) (w 0x14c206ac8110206 0x3a40c5416d8272 0x40c0d685cf037a 0x4940c545319022)))) (q (q (q (w 0x64c06a85310dc2 0x204408181ad035e 0xd2206ac1c500ce 0x32428945318526) (w 0x1c8e2b785c30e3f 0x14f401882a50b29 0x2042396c51301aa 0x35429e872d0582)) (q (w 0x114405881c50a26 0xb06289872300b6 0x144c160866d0975 0x14f4228805b0e46) (w 0x42409942c181aa 0x5540a9804d0042 0x4260c880b1015e 0x173c40883450389))) (q (q (w 0xd242e141338582 0x15bc0ef85e682ab 0x794200885e8323 0x134072845d00f6) (w 0x14ec230845106a2 0x17340ff81910a82 0x55414b85230b02 0x15bc0b281670b86)) (q (w 0x11442ca80d50a7a 0x173423c854080f7 0x113422885230b02 0x13406a853d0582) (w 0x1792072c56f0362 0xd4403d80e50366 0x14f4018856f08a2 0x1144057859501aa)))))) (q (q (q (q (q (w 0x165406a853d0062 0x80c084820080f7 0x148c2c085cd01cb 0xc42b7844d08a2) (w 0x1ec2ca80d50a7a 0x42642f85c280f7 0x16dc0c8c3290bcd 0xbbc26d85ff04ae)) (q (w 0x1794321822d0372 0xb042e185cf038a 0x42403d81550526 0x15bc22882030a26) (w 0xd425d41099022 0x1ec08481690266 0x144c06a853d0ade 0xbcc160833c80f7))) (q (q (w 0x1ec20e85a71022 0xe7c0de813680f7 0x1c7c03d40d581fe 0x38c03dc5c30ade) (w 0x4ce17c83548213 0x92201ec03d0145 0x197c07140a38062 0x91412086fc826f)) (q (w 0x79606b807282ab 0x9ec22580a909c1 0xc3427f845105ca 0xa3a054c21f074a) (w 0x157c171821907ce 0x2fc34f80790156 0x11440af81750956 0x17432585430cfe)))) (q (q (q (w 0x1e7427f87710992 0x19fc32585430ad2 0x2ac17e85708157 0x1322055c7710992) (w 0xbf417140bf817e 0x9261738290848b 0x2a212bc1cf03f1 0x40433f40a9855e)) (q (w 0xdb405486de852f 0x24008860f0ada 0x15bc33f864b0a86 0x189414b80670ac2) (w 0x6b2054c64b0a86 0x2a60548297852e 0x2430782570739 0x150c33f827b0202))) (q (q (w 0x9142b842578c96 0x40412b81a8848b 0x158c14b862500ce 0x19fc32585430152) (w 0xe4c12686e28153 0xe400881210522 0x115422581010fde 0x15b42b780a90abe)) (q (w 0x150c33f862506da 0x4ac1ce40a98c96 0x192c2a180a904af 0x2a633f86130cfe) (w 0x91214bc7bf0cfd 0x1dc4264805d08a2 0xe43d784ff0152 0x2a40d0867f0156))))) (q (q (q (q (w 0xa5c0c480e905b2 0x150c33f80a90ee2 0x1a52074c5690c96 0x15c405481b108a2) (w 0x60c0d0879c848b 0x150c33f80a9052e 0x912160c5690c96 0x158416085fb05e6)) (q (w 0xa5c0c4856f01d2 0x24074c64b0a86 0x19fc31485610156 0x2a407481a3034a) (w 0x2ae0a383bc8153 0x282074c43101c5 0x1fdc284414784ce 0x2ba0d1c4b50b82))) (q (q (w 0x1f3407142458056 0x38a160c0a1052f 0x17b405442e3885e 0xcf61e685c085cf) (w 0xe76325843301c5 0x9b2200c41901c5 0x49c0ca426d8256 0x65617380e2824f)) (q (w 0xb921a7c42b069d 0x9fe18b80b304fe 0x1076221826d0141 0x10be01980170091) (w 0x6600c80610c75 0x1b612883cf00d9 0x10c601282a70095 0x114605780290c1d)))) (q (q (q (w 0x10a4230c3d101c5 0x13861ea80e288f3 0x8da2e0c6350cdd 0x1e6c2b24237801e) (w 0x3ee0b980fa8bdb 0x12ea2fdc2f910bd 0xf44397463b8886 0x86e135821a8c87)) (q (w 0x183a336c01700e5 0x576095815d0222 0xd3201ec03f0079 0xbe41a4403f849a) (w 0x131612684c48cff 0x1a560dd81830355 0x1aa618f86a90641 0x56c36fc16f01dd))) (q (q (w 0x135a371c1830f6a 0x1bf628785bf0186 0x14242f6c0c10bd9 0x135a38fc6a509a6) (w 0x143c2d185bf05f6 0x109c26d472d8b66 0x1384050474589be 0x1d3e41c85bc8e93)) (q (w 0x15ac287845f096d 0x1d8609583ba8eab 0x16b23b8c40f01c5 0xca40b847818872) (w 0x7ce0c481f282e3 0x1e6e089869f01dd 0xa3a3d4c7090a99 0x18123d7c29104d6))))))) (q (q (q (q (q (q (w 0x71c05646058026 0x13ac0f48816838f 0x6bc1cd87e5020e 0xf1431280610376) (w 0x16642af81890eb2 0x162c2c382f90f73 0xedc0bd47bf8b2e 0xbec2c4808d0dde)) (q (w 0x441c8850306d2 0xb9c07e811d0dda 0x5ee312855f01a6 0xab42c4842b0f81) (w 0x1a7c4048079011a 0x1d640bd81bf033a 0x13341cd84eb0c4a 0x1df42c382f90f7e))) (q (q (w 0x165c2cc855f0b16 0x1ee419486a082f7 0x181c15e82f30b12 0x19c0d780130da2) (w 0x16642af858b0312 0x6c4383417b82f6 0x12f2275c6250ae2 0xedc37482a5083a)) (q (w 0x6c43ac84eb0c2e 0x16e220ec5710c4a 0x14dc35a862108ae 0x6bc24c83d50026) (w 0x13743cf80610142 0x209c2ed8369083a 0x10762f487590312 0xe4400483e30d2d)))) (q (q (q (w 0x115e08382310dda 0x10762b8830b0839 0xedc1e286550c2d 0xa9437487ab019e) (w 0x1e82067c4fb0192 0x2f41e281bb0292 0x189406784fb0d4a 0x4c00886ec817b)) (q (w 0xe2c298828e819f 0x33c03080670012 0x161e33f805289d7 0x2c30285370526) (w 0x107405e84eb035e 0x115c1b48189104e 0x4043a440bd8eb2 0xb5c050441d8b7e))) (q (q (w 0xa3c30780c1054a 0x18400484d30a12 0x1044299841d0dda 0x2f42df85650b8a) (w 0x6c422b8369019e 0xb9c0bd86250eb2 0x5ee00587d6817b 0x1e6c20ec7e50cb9)) (q (w 0x44c0c486ef0276 0x2bc27f44578332 0x115c27144eb83fe 0x115e0c481ab035e) (w 0x181603382b70db9 0x18407e81bd034d 0x14c3b485108c0f 0x1c6c1b4880f0cab))))) (q (q (q (q (w 0x6ec0ce856d09b2 0x112c27180790e3a 0x664312465d88c6 0x18aa0ccc4630cba) (w 0x1bec2b6465d839a 0x13cc28886250362 0x197437781d9011a 0x118a279c40908c6)) (q (w 0x5043c6465d8c4a 0x5ec08087b702b2 0x66423181cd0cba 0x1e6426c415989e6) (w 0x6c40de85110ada 0x1bbc09282370f1a 0x764279815908ae 0x5660cc84630896))) (q (q (w 0x15b4314865509b1 0x49438e878d037a 0x1e430b81990896 0x666231815909c6) (w 0x1e422587690ad9 0x19c03085a509b2 0x73623184e30a22 0x2f211bc08d0811)) (q (w 0x3c4090844706e2 0x28430b81cd0dda 0x118c0ac844b0332 0x1d9426f40f18a22) (w 0x112c39a84f90b56 0x18411b80f10852 0x1bbc078c07900ce 0x10743ce415988c6)))) (q (q (q (w 0x4fa0ccc15f022e 0x4ec0cc413f86f6 0x3c4271869f0c56 0x19740d2846302f6) (w 0xda413740f182b2 0x118c07886ed020e 0x10dc2b640f18e4e 0x2e425541598a86)) (q (w 0x2e606684e709fe 0x1b0a034c0690bd9 0x5e406a41998252 0x28e1eb80a281ab) (w 0xfc20d2c64b0bdd 0x83c1cb41cd881e 0x7de0fb8152846f 0x19aa074c41701d1))) (q (q (w 0x30c17d426f8832 0x76108801c8187 0x1cb217dc3cf069d 0x192c132434f8dfa) (w 0x3960f880e484cb 0x7320e4c1ef0391 0x84c11b41cd884e 0x76154801c83df)) (q (w 0x15b20f8c41705f5 0xe0c0294213886a 0x7ee0b181fa846f 0xbee0b4802b03ed) (w 0x15321b8c8530a2d 0x15921cbc5c7085a 0x14b428a43f18692 0x130c28385090a2e)))))) (q (q (q (q (q (w 0x162404585468833 0x10ac2b9441d8a06 0x4443a944298ac6 0x10d606388648223) (w 0x1c22185c30b0ae1 0x1662263c54b098e 0xbcc38444f38652 0x13940f1855a8a5b)) (q (w 0x10ac28b41e38cee 0x13cc2c445a58a0e 0x16ae0b986de89e7 0x16ac08086bf02bd) (w 0xfd434683fd030a 0x165c1e985da87eb 0x35c012809e87fb 0xc7c3418320813f))) (q (q (w 0xee409f83be8bdb 0x17be1898562827f 0x15ca315c38b05c1 0x175c2a3464b885a) (w 0x39c075876e8baf 0x10b425f465581da 0x14cc2df465d8952 0x130c0dc85148cd7)) (q (w 0x4be09786168cef 0x8de17982f9046d 0x17e2341c46301c5 0x1ca346c033002e) (w 0x13920cdc0750336 0x13bc2a5807f0102 0x1396209872e8103 0xbf628a82fd0985)))) (q (q (q (w 0x4f60a2813d0c2d 0x5163828155042d 0x158405484010ad5 0x21d401c80a082ab) (w 0x10062b580a907aa 0x13be054846f01c5 0x1eb4200817b1066 0x552350c00b001a)) (q (w 0x15cc3768543085a 0x1eb420086a11042 0x556004800b001a 0xf1a350c2750ac5) (w 0x38a352c31d011a 0xca409946bf9076 0x1b0e33f85708267 0x1b7e2b2829309f6))) (q (q (w 0x1bee2b282930d85 0x674164835b0f89 0x5403980ef0342 0x1a3443a823500e2) (w 0x5c3e585350066 0x15c4054856906c6 0x2d41e3871f00ae 0xa9416c857307ce)) (q (w 0x15a436f83a70552 0x1c614985650d86 0x1bd211ac29307e1 0x1324154c0330d76) (w 0x15a415382350606 0x15842b8856507ce 0xb4142423580e2 0x18c177821909fe))))) (q (q (q (q (w 0xd2417983030992 0xb1216cc55f10ce 0xcbc264801f00c6 0xbcc18082ff0606) (w 0x15742b38349105e 0x7c0358874803f 0xb641d2855f061a 0x15942b885730956)) (q (w 0x15942b985ef0526 0x15841f182350526 0x213c359401f80e2 0x1c42b0801f0ad2) (w 0xaa438f401f87ce 0x158400f84fb054e 0x7e1f3856900e2 0x15c18280630cd9))) (q (q (w 0x15bc15d86a480d7 0x38c21684270a86 0x104c09985630666 0xf1c38f806b0ac2) (w 0x2d42b282930152 0x15a415283a70cfa 0x13ec00f85730ae2 0x158a038c6fb00d7)) (q (w 0xbcc19482ed056e 0x15941498349105e 0x19d2099c06b0ae6 0x1af402d834905e6) (w 0x19f411ac67f0ac2 0x15c42b282930abe 0x284255802b00d6 0x4ca153c0a9003e)))) (q (q (q (w 0x1acc03885610c66 0x2842b4802b054e 0x12ac03580a9003e 0x1b3c11a407189fe) (w 0xa942af867d09fe 0x7c050806b00e2 0xa4c05485650ae2 0x15842098570803f)) (q (w 0xd4152828e80d7 0xf543a080a080e3 0x15c0f241338ad6 0x17403f84c909ce) (w 0xacc172831705e6 0x85c2b1841b055e 0xb8c2b685f30456 0x15a415286e9049a))) (q (q (w 0xd4099856f0ac2 0x29c000407f85ce 0xd4c17b8089064e 0xacc18b831105ca) (w 0x4403f4001855e 0x8c41128013000e 0x13fc03580710432 0x4c432180a080e3)) (q (w 0x4ce15a860880ff 0x13fc04586eb0ae5 0x2f42a187390ac6 0xa9413d86e9049a) (w 0x1fa0f2c0710aca 0xb9c0f2856d02b2 0x4c13d80bd0a86 0x1ac03882a5051e)))))))))) (q (q (q (q (w 0x4cc0474071806a 0x1fe10882750576 0x1182099c08b062d 0x2fc05841e585ce) (w 0x15b205fc05b00c2 0x282118c15903ca 0x8c61738231031a 0x1aba11ac08b09fd)) (q (w 0x18430381a70376 0x1e140e584c902fa 0xb9c27f81210ad2 0x57c3f785430956) (w 0x1a820e5c0390202 0x8d62b48079046a 0xe411a864b0395 0x1ba20e5c2310a86))) (q (q (w 0x1a5a11ac25d003e 0x1ff427f42a7803e 0x2842a184ab0aca 0x72c11a856305ce) (w 0x100407141cb8462 0xd743c1423185ce 0x2c1188635035e 0x2f42b782af0012)) (q (w 0x15aa005c27b0396 0x106c00582a709c2 0x9ec17380a1017a 0x158403580710396) (w 0xe4308400b8ac6 0x2e412284fe8463 0x2f42f68079011a 0x8c4050800b04ba)))) (w 0x72c255827b05ce 0x2e2b0806b00e2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,91302018131241813272711291183114604916037648602382367),(5,129206979256384),(12,92919471218836),(13,7969754636150751019153),(14,7969912284680717410449),(15,1712192),(19,544755279439118144216222564496),(23,3947959051882494025745),(30,66498631664601462463430801),(31,7489842012521754910751),(35,1094496220117393614),(39,836883134074858718549053702214),(40,2474736252199820223822533220450344),(41,1753174),(44,65289816399338940839149704),(52,2214846489),(53,14362271808),(54,3948040130970779901969),(55,5313202760921521709088),(56,117661636894784),(61,16241320050),(63,601709891897298876106819453070),(64,981886983817388059),(75,15503581329),(77,1040433780248494096),(78,65289927034748691030958154),(79,66498484090637877469454481),(80,11677450286),(81,355825057190502431),(84,524351),(85,71031845229236790691594394),(86,279240771163602966),(87,279240771163602958),(88,279240771163570190),(89,279240221072211982),(91,10470228001),(92,10470162465),(94,16308985934),(95,5571204974723377274894),(97,35666890756857259314372633),(101,119859250643054),(102,85771571175457),(103,16309084347),(106,127004935659665),(108,12482723873),(111,127008761233583),(112,37783396511001936975593504),(113,67078129041470),(114,18278913346430690420807794767205490702),(116,517974436394754110),(120,15704932475),(121,2535603294399629561840217857720351),(122,161635054714919),(124,56221692228171294584193082),(125,127005338452137),(130,127008761372847),(132,1089938187684266046),(133,14497276102),(135,876498424405501562999670620242),(136,11879653526),(138,581898014827530504505419604123),(147,1058442131310518414),(150,8707921672960638042284),(151,8966171565502290575532),(152,1053944579131490446),(153,4501415426636164587551),(154,123617277192009961460531234),(155,73148646198806553564168254),(158,133603213549709),(159,1058470170803470504),(162,8670996655769617293516),(163,6419822756108494430234),(164,1058448728380383377),(166,37782289463144991374442527),(168,15503999151),(170,133606434529344),(172,128655343706176),(174,1058448728514699406),(181,562985691509096480),(182,8929057396574412693618),(184,309514329630169992153807454239),(189,16308985999),(191,15503843473),(192,4353868498943659786262),(195,6419876808651683659807),(197,133053390569622),(198,128656753508527),(199,118211460325521),(200,1089933788496765019),(202,8188248174),(203,1094498968963571893),(204,129207784399021),(205,7969808679346279465096),(207,16443408573),(209,8633724797622929457199),(210,265729972281516046),(218,129207314784426),(226,16242098295),(227,455598808982184700908073639962),(228,45338776812005177365364750),(229,7637789795219202039872),(230,563016481592983602),(240,8670956117324985655441),(241,102265050898493),(242,67078129016879),(246,15503999177),(247,14430052505),(248,309519770386672096487546535967),(249,1094498968896454843),(250,409860003831472142),(251,4058499894839557218318),(252,8929278094399113904282),(253,96218407903247),(254,15503401017),(262,130305953980587),(265,128657491189824),(266,8486430117692468551751),(269,7564079388915934544008),(272,8412701700842472407194),(275,69823878784448976383066262),(277,1058466322915647630),(280,129206509330607),(283,1094495114095239257),(286,129207784661197),(287,1094495120404390089),(289,1094502817254269082),(290,2287607951916737445905),(291,127007620407462),(292,1053962173465280654),(293,1026937277166207174),(295,247615514018881117783834509330),(298,15503909074),(299,129205167054999),(303,12483256350),(306,69821923118746315442839584),(307,2914864812663677116442),(310,71031291772808704465240096),(311,463919145969901590),(314,8670996655768945770638),(316,698092029250625550),(319,20273120485384582271030758206987255830),(320,495439944778072134),(321,495439944778072078),(322,495439944778039310),(323,495439394686681102),(325,968388282987135121),(330,517963990832963606),(331,8634112121488494018607),(333,247613398288011824690650169360),(335,1026937277300465809),(345,517963990832963654),(346,1026942225773822109),(352,8634112150076065235006),(353,1089990971021189270),(358,833234654902837280),(361,8966176092744169758924),(362,7674566190327676338225),(363,5313094674530464817184),(365,125356406612113),(367,531473140380483654),(368,531473140380483606),(370,531472590289027094),(371,63),(373,1040450275608510671),(381,4058576456033222516753),(382,83568857112606),(389,983073),(391,927825092632322126),(392,549489738181656650),(393,563003285842821152),(394,549489738181591066),(395,549489187821797402),(397,8929215044004330766538),(405,436899197540114461),(408,927827291655610446),(411,128656685858927),(412,128656685891695),(413,14832820437),(414,128650310377568),(415,73446855664506345412321311),(416,436897547668422673),(417,544988886527975456),(418,8523422700980246069390),(419,62871780089971773629202519),(420,53332220182560),(421,486447590205251631),(422,3800421135787424604191),(423,69521278372111205970788414),(424,2914864812663677116438),(426,53332488683600),(427,292751570045681678),(428,563014832325771326),(429,563016481593212990),(431,6825858310556631916575),(432,13892976815),(434,409860003831472150),(436,15705358563),(437,16242229475),(438,16242262243),(440,79173159346191),(441,1049458018310078580),(448,1099011915513651410),(449,133605361385687),(450,45339072162602579942490163),(453,14362542169),(459,12483256416),(460,1062978718233125037),(461,563003285641371677),(462,64878904459323),(464,414381198463688730),(465,128108541313192),(467,125358554357905),(468,14497276111),(469,127005942472854),(470,544983389170819097),(474,981863890114289680),(481,14497276105),(482,1384601),(483,1277985),(485,1058458625931436205),(492,15053043121986594258990),(493,129208119345182),(495,127005942481071),(502,7969808679346547925128),(506,8966140055149849501871),(508,436884902009831455),(510,126457662603375),(511,1089999766509469807),(516,15705260155),(518,133605830852786),(524,119856968237086),(525,16242131067),(526,981897980947316763),(532,14630740032),(535,7674638264415596781713),(536,7563957791726800871560),(538,436899746691670033),(542,119854821285981),(543,119854821212192),(545,292764765259038737),(548,118211795869846),(551,7711671320714378879023),(552,581888342203303770540000665626),(553,8670987648569691291822),(555,133603213394070),(556,842272098311438490),(557,114363102060686),(558,1823994135250616330),(559,292766964282286097),(560,549504032906395695),(561,16242262139),(562,129207784562893),(563,127007485984943),(564,1040450824424702118),(565,3186983),(566,15503917271),(567,15436013632),(568,129205167063215),(569,3579024168757156331537),(570,122408351372412926619615298),(571,1053944579064004651),(572,563014831788507183),(573,9664208929),(574,463919145969926223),(575,292766414593589278),(576,133606435258599),(577,133054732361806),(578,3187027),(579,15571149007),(580,133053390643350),(581,648571678628700176),(583,126457662529583),(584,15503655065),(585,119853277749278),(586,99517748945046),(587,292759816382890001),(588,11946606735),(589,4464548950739855573017),(590,1058448728716075162),(591,3210012709596625575950),(593,2914864804417272725521),(595,1040455773166624934),(600,14631256187),(601,549505682375499838),(608,4058720588815631785998),(610,120402764980251),(611,65893320042408579321774112),(624,549504032637960239),(625,133603280773274),(626,549505682375368763),(629,2287666511906099904526),(630,698125018559299658),(631,126452025376832),(632,128656685785184),(633,981897974974750798),(637,1179681),(654,127007485796497),(659,549504032906731582),(662,977349845126438944),(663,4612231007314721300512),(664,114905475383328),(665,8255234144),(666,11812593815),(667,1026938926433222798),(668,4612230989720588820512),(669,117269494144196338226946082),(671,14942272563556993196059),(672,122105197422654854925770786),(676,117660227149882),(707,963836847220981792),(712,126457662595150),(713,128658297176175),(717,119861129699418),(718,8707655931444491026493),(720,55617266144289887205113992),(722,14630739998),(725,125356406612143),(730,1053962173397459034),(736,127008761045162),(747,113262180917326),(757,68727396483131),(758,1089991520709853338),(760,481918149437308975),(762,837722313356206107),(763,119311240405144),(764,53199119357155448965939336),(765,544988887400505376),(766,118761685909711),(767,1026940026482163865),(768,4464404833901572522009),(769,1630392),(770,120410953392335),(772,1058466873409683663),(773,1094495670428688586),(774,125908511481958),(775,1058448728514674830),(777,12349464726),(778,851283146058317978),(779,133603280773290),(780,4464643554371925893176),(781,4058747614811778531342),(782,53802733527558347222171718),(783,127008761307311),(784,15436791927),(785,927820696397815889),(786,16308986040),(787,128107534688406),(788,14429864111),(789,7895891075568073588758),(790,127558852591791),(791,133605830893746),(792,118211527385238),(794,15503999119),(795,127558852821167),(796,914291202865094670),(797,73145325262424388827209760),(798,292766965087731744),(799,981886981603336225),(800,562985691509030944),(801,549504032906371119),(802,133605831114962),(803,15705333927),(804,14362312823),(805,8254914619),(806,127005539819670),(807,14362271840),(808,563016481593065532),(809,963869287847886934),(810,15369453691),(811,98967590600828),(812,117660227395642),(813,14362271774),(814,102264246067216),(815,1089999768120082543),(816,16241320000),(817,133055269232704),(818,1094504467595583658),(819,680079280008585230),(820,127006881996969),(821,15436046432),(823,127005338452110),(824,126457662529566),(825,133056343752823),(827,83567246254110),(828,121502545084448),(829,4464404833902377828377),(830,113261375512640),(831,544988887064903712),(832,15436013598),(833,1089999760603856958),(834,8412710711340798935190),(835,13893181582),(836,981851247072927834),(837,981870487116439579),(839,102262836715584),(840,102816485294234),(841,128654538301536),(842,102816485154966),(843,127007553347726),(844,120406858686539),(845,1507471),(846,65289669010057027776749704),(847,102816753819802),(849,16617114724944771795730637837180223498),(851,7852679198),(852,986400482137440410),(853,851216067862134816),(854,517972787932512298),(855,1026919682966642856),(856,127007485730897),(857,125358554357967),(858,1058466322848465038),(859,842267149703798934),(860,113259361722383),(862,355810211233259542),(863,8634112121488494035006),(864,103915594293390),(866,1044962122311327951),(867,1058466323049865370),(868,127005942497455),(869,4464643547774184783897),(870,1094495120404332698),(871,113253993013263),(872,14430126247),(873,36574359938868021761269782),(874,118211393175753),(875,8043465029807218630713),(876,118211594494102),(877,128655343706232),(878,118211594543254),(880,1089970077414260850),(881,8412557569159909949606),(882,644048833722179606),(883,8966144560948835467414),(884,13960339658),(886,133603213492374),(887,133603213525146),(888,127005338476689),(889,2914864804417272758289),(890,1026938926232289433),(891,8928737577771030937632),(892,1094498968963555482),(895,3210012709596625584153),(896,128655343706142),(897,4612235510914348630090),(898,1058466323519676623),(900,563003285842886688),(901,3578947591070816616470),(902,1067466924429287566),(903,4501442453732627988506),(904,68916704768358342830153928),(905,1040449725517127830),(906,128655343722619),(907,4501523517975896342554),(908,8412701688745696755869),(909,134156727894203),(911,1245217),(912,15503581217),(913,16241279009),(914,127001244287006),(915,15704998011),(916,119311374639304),(917,8928908745346887942176),(920,8412701696994047139994),(921,8634058125577939419334),(923,1058449279075868826),(924,129207314809039),(925,126457662529632),(926,4058576456583313965070),(927,4611978784841914384401),(928,96218408689806),(929,4612217503663067455550),(930,133051108515864),(931,8485961694400807108640),(933,14497276114),(934,927843781712404495),(935,1876001),(936,133053390217246),(938,1035907085978009647),(939,126457662636143),(940,16309305531),(941,127001982623774),(942,927843786074480655),(943,8966176092744169717970),(944,1062978719843836079),(945,1062977069300981809),(947,65289927295978364233457804),(949,13356122278),(950,127008023134415),(952,549505682711101502),(953,16241868923),(954,15503999183),(955,515045623493308057539496787994),(956,119856432111632),(957,2028466291749552967052931537059858),(958,117661569572942),(959,129206509478086),(960,119855022604347),(962,3210012709046534217745),(963,36876591452328370553708631),(964,8375664084311025746090),(965,8670987648019868377263),(967,995364245246730300),(968,114363102257303),(969,15503999191),(970,98967590600824),(971,11812593834),(973,8412557572458243481754),(974,68915671633582329186009230),(976,98967590600768),(977,927840490828922958),(978,113813011112134),(979,950316152130297935),(980,6862751795407059632160),(982,1094503917571063974),(983,113813212414094),(984,1094503917638443174),(985,102816753819818),(986,11745444009),(989,1049465171444301974),(990,117656066662489),(992,4612235510914348630042),(993,1058470170803527855),(995,85769960824925),(996,127008761053359),(998,128658296397871),(999,129207784300717),(1001,83571206004825),(1002,990912328639144093),(1004,981886981669904411),(1005,96768768655511),(1006,1058442681200779430),(1007,126456320417850),(1008,133605830910137),(1009,16242221173),(1010,124806650757288),(1011,1026923531391565992),(1014,1026923531727110311),(1015,113811198918822),(1016,3948017612972643278879),(1018,963872585039691799),(1020,98967590600800),(1021,1035926881885814886),(1022,3579078210304491118609),(1023,1026923531727110294),(1024,1094503914685292717),(1025,8255373427),(1027,128656685785135),(1028,134156727763131),(1029,644064778452729887),(1030,119310770569368),(1031,133606166683835),(1032,16242229367),(1033,1040450275608486038),(1034,79172824096784),(1037,127008761061545),(1038,810742502201974899),(1039,117655999504470),(1040,133605361377423),(1042,680086977596620831),(1044,963869287847886937),(1045,950326047667380249),(1046,128655343706208),(1047,53332488618016),(1048,10268893270),(1049,119859250683968),(1050,13825064993),(1051,126450683093025),(1053,128658296397888),(1054,8929187968523784953945),(1055,37783396511001936975585312),(1057,1035941176476033082),(1059,7489873533320495882254),(1060,71032804604059206840533146),(1061,65891770236650222722080800),(1062,65289853522512868277403784),(1064,15772459210),(1068,128649974259743),(1070,15704342561),(1071,53332488683552),(1075,128656685785152),(1080,14630469665),(1082,126457662529600),(1083,1035947774887977050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2841e880bd0d05 0x1c40e5827b05ce 0x2c2b6856100d6 0xdb43ba86be846b) (w 0x9ec05e821305ce 0xa9e13d80bc8427 0x69c26481bb0f39 0x1e40e780110f0a)) (q (w 0x1ab412685ed0522 0x15bc1b687750ad6 0x48410980bd09fe 0x8d401c81010fde) (w 0x12ac0e5800b0ada 0x15a42b0806b00e2 0x80a035c27b05ce 0x1e7434f808d019a))) (q (q (w 0x72e0af81630362 0x84e26b86010bb5 0x1ab42f0860109b1 0xa44126847b0426) (w 0x60c0d380610022 0x58c3f7812105ce 0xdb43ba803902be 0x40413d80bd0462)) (q (w 0x84c0b980ee8427 0xe40af87ef024a 0xb9c0e581370202 0x1dd423180390202) (w 0x9ec05e823106da 0x172429385ca826f 0xdb43ba846305ce 0x4dc13d80bd0462)))) (q (q (q (w 0x72e01580e4826f 0x2841b68775052d 0x118c173806b026e 0x72a109c27b017a) (w 0x109c25f41cb82d2 0xefc09082fb0976 0x121a11ac0a106d6 0xa5e12e86e907c6)) (q (w 0x97417382350329 0xf5412284b6846b 0x1e417380a1046a 0x9742f6808d019a) (w 0xf541ac8516819b 0xa5c06685130a1e 0xb9c09b80a10426 0x33613d80bd00d6))) (q (q (w 0x4c00886b7077d 0xa5c35a85ed06d6 0xd413d80bd04ba 0x84e1648072826f) (w 0xa3c00987410581 0xdb43ba803505ce 0xa9413d80bd08c6 0x4dc1b687750ce6)) (q (w 0x33209bc27b017a 0x9ec05e8137038a 0x9ec05e81c4819b 0xfbc1578688826f) (w 0x18ec037841b07e6 0x6bc0d8817d08f6 0xf8c34b80090d36 0xdb411880a100a6))))) (q (q (q (q (w 0x41c243877506ba 0x9ec05e806b05ce 0x1f9a037c137019a 0x2424c87330332) (w 0xf8c1078687044a 0x9ec05e836b0746 0x1bc066811d06f2 0x17343c3859e846b)) (q (w 0x106c1ba836f0b5e 0xaa617c82de852f 0x1a6c30183e3051d 0x47c3f34235846a) (w 0x1ffc3f680030352 0x17541ea87428007 0xc2e485b10b7a 0x8c405083e70332))) (q (q (w 0x1ebc147829104c6 0x334173869b0c06 0x2f4037836b026e 0x1862001c23504f6) (w 0x1be2de85d30fc6 0x1e7412481830ed5 0x47e01c81010462 0x6a638484430915)) (q (w 0x212a118c443097d 0x13ec16b82310352 0xb9c037811f0142 0xc0d8827b017a) (w 0x4dc066806b00a6 0x176c33f85be8007 0x4743f3406f8b46 0x4761bc81ad035e)))) (q (q (q (w 0xa6a061c0c30a29 0x217c10e8269064a 0xe2c26982b30692 0x135c26584db0e3e) (w 0x9ec26884cf09aa 0xee06680030076 0xb9c1d684e10a1d 0x13842ec411f855e)) (q (w 0x16ca08fc2e7023e 0x168a09bc41b09c2 0xb9c09b811f09c2 0xec066841b0c42) (w 0x16e406185c4823f 0x28401d811f0b52 0xa9c066862105ce 0xacc17a80008077))) (q (q (w 0x16e429285c50a2a 0x16a42e885830bca 0xb52000c41b0c42 0x1a2c05280e501ae) (w 0xabc38b82e5014e 0x15ec29085c30a12 0x1c242f340a58836 0x29417c82b30e46)) (q (w 0x9340008621052e 0xb9c152828f0432 0xbe441b8746814b 0x5c05283d50b7e) (w 0x864374824d0002 0xc01a82a5051e 0x4dc173806b019a 0x14c17380cd0c42)))))) (q (q (q (q (q (w 0xec15382e70142 0x1a5c15280028003 0x600180350002 0x401dc1010e81) (w 0xaca000c003006a 0xac25f40039052 0x30e004845a814b 0x336287814d0b65)) (q (w 0x80c0ff81630b39 0xa7c10d828a81cb 0x5c01a822f0dea 0x18422480b50e9e) (w 0x4de0dd85a0823f 0x15c03982d10079 0x8c0a08043053e 0x894184403d8bf2))) (q (q (w 0x6400d801500ae 0x4dc01e80ef01fa 0x5c08f83c70e9e 0x18405a84fb006a) (w 0x661678212802b 0x9ec23180bd0e4d 0xaec33c86088037 0x181400083970ee6)) (q (w 0xa9427d88510d66 0xd612e86e90526 0xd420d80bd0961 0x1c9a00dc01b04f6) (w 0xd623180f10312 0x153201ec0670db9 0x5438f40438f02 0x9cc13b83e8802b)))) (q (q (q (w 0x47e209819481e3 0x78a0d4c3c90779 0xe3a0f1c1d903aa 0x184244421387ca) (w 0x876405828e8437 0x93c2468405021d 0x43e129825108ba 0x422112c2010add)) (q (w 0x11842ef410985ce 0x1ec152801b0e72 0x179a117c53d05ce 0x424211849b0876) (w 0xc0c117859507ae 0x14f4173807b0372 0x1ee2f2856f09b6 0x15bc069872b0bc9))) (q (q (w 0x1ec26d85b70322 0x15bc0dc85e480f7 0x15bc26d80d30886 0x170c29e807b0976) (w 0x8c00e86e080f7 0x1240258217001a 0x35c2e780170862 0x1c2439c85b6801b)) (q (w 0x169c2e182f90e46 0x17640bf8594803b 0x34e29e83d507ae 0x42423187390835) (w 0x5b4006419181a6 0x35c2ff80750336 0x1aa418f85ed0596 0x1ec00b85cf0642))))) (q (q (q (q (w 0x1c8c17383bf04f2 0x14f40c885950062 0x106c231836b047a 0x1bd2006c0d30212) (w 0x1d2a06bc07b0b9e 0x17fc06b82290e22 0xd342d3807b0b9e 0x6442ca800d049a)) (q (w 0xdac11e85d90a7a 0x34c084841b08c6 0x6442ca8723104a 0x1af429e400d8a7a) (w 0x16c39181910b2a 0xe6c37a883c81af 0xfa427a81b5070e 0x5dc0a481990252))) (q (q (w 0x1dcc34a86e10792 0x15bc2e780d50bce 0x118c20d807b0b86 0x34069810901ae) (w 0xadc33f85a6801b 0x42420d87230b86 0x173c1d3829301a6 0x18e419040d7801a)) (q (w 0xc406b816d84f2 0x3414982a50b2a 0x106c391853d05ce 0x362f280d30212) (w 0xa8411080790489 0x72c1eb859504ba 0x173c2e685810a46 0x15bc391853d05ce)))) (q (q (q (w 0x72a069c00d0976 0x160429185df07a2 0x15bc391853d0b9a 0x34c06bc00d0976) (w 0x160429181ca81a7 0x15bc391853d0b9a 0x16520c8c00d0976 0x34c0c883d70e72)) (q (w 0x1652069c0d70a7a 0x12ec0e583d70dd2 0x17342b78723001a 0x64629e85230b02) (w 0x35c2f3801d0bc9 0x12ec0e583d70b2a 0x17342b78723001a 0x7629e85230b02))) (q (q (w 0x96400e85ff0bf9 0x35c03d85cf0322 0x12ec0e583d70b2a 0x17342b78723001a) (w 0x3629e85230b02 0x3414983130bcd 0x1c8c2e180d30b6e 0x58c112400d8a26)) (q (w 0x17c13f401d85ce 0xb9c239405f8562 0x34e0c9864c80f7 0x118c3b984710019) (w 0xb9c11240d78212 0x76406b81630e46 0x35c2e785aa8323 0x4ac0e88183001a))))))) (q (q (q (q (q (q (w 0x42400684630322 0x60e03c807a81af 0x35e08480d70ee5 0x58c2b787230ded) (w 0xffc233865e8213 0x62a0c8c00d01ae 0xa4095835700b6 0x40c2b7815f02b6)) (q (w 0x6442898723001a 0xf4c1b085948323 0x3406b81910bb2 0x80c0db85e48323) (w 0x58c17387230ade 0xb9c05741b58322 0x8962898723036f 0xdac1dd80130e19))) (q (q (w 0xf64095860f06fe 0x179c32081350aae 0x52c2e68523003a 0xe940b180d70e46) (w 0x16540c8800d0ade 0x144c112802d0052 0x64400681750976 0x185439b4013836a)) (q (w 0x1e9200ec5570256 0x4240c841358446 0x5cc0b786e1003a 0x644006801300f2) (w 0xdb40a8800c8027 0x3606b80130cbe 0x1e82009c1410f11 0x3ec0b786c90f66)))) (q (q (q (w 0x40c0ad85690dc6 0x1b2400981d0803b 0x72009c10302b6 0x1b2c2b8401d8256) (w 0x13242b08663072a 0x18431487ad0722 0x193436481b10022 0xb405f40d78206)) (q (w 0x157c05481750956 0x40c0c5800b0a6a 0x2e29484ff003a 0x1abc3d081430cc9) (w 0xd9c0c287c90232 0x35c08185690f62 0x40c033818a817f 0x2fc00580bf003a))) (q (q (w 0xdb431a400b8a52 0x2c08181310016 0x206c29a401d8a52 0x7409287e7023a) (w 0xdb431b81030ad2 0x193200ec5290016 0xdb406f801d0022 0x170200ec5290016)) (q (w 0x14a400e800b06da 0x2fe01c8528803b 0xfdc1fa84e50ac1 0x5640c985ab0f92) (w 0x24376864d0a86 0x2fc00588670ad2 0x15c42948103003a 0xf7c0c285aa817f))))) (q (q (q (q (w 0x15a405f80d78d92 0x158205fc01d0a52 0x18a440484ff1056 0x6ec2b884c90262) (w 0x5cc3d08185033a 0x19bc0af813901ae 0x14a40818569017e 0x2c2005c01d0016)) (q (w 0x132402d80a900d2 0x19c038406989fe 0x1a4367802b0956 0x32034c00b09fe) (w 0x8f41694071901e 0x1eb400640a986ce 0x3ee19483a0817f 0x32084c2d30705))) (q (q (w 0xb42cb4119867e 0x5342a34131897a 0x99c09cc5990b12 0x129406084a08287) (w 0x34406284c28323 0x202c0af40c58322 0x224129831681a3 0x17e042805e8113)) (q (w 0xe02042c77b0505 0x2820c8c75f0816 0x6d622a83d70202 0x1ba112c16f0fb9) (w 0x5d4037c4b70532 0x1cec22a83d70142 0x1ba117c3d304f6 0x284117815f0066)))) (q (q (q (w 0x9ec39d845507ae 0x32037c1b507a6 0x61400641b5857a 0x8be1fd800c830b) (w 0xdb2118c3670019 0xfdc006423587d6 0x93e15c800c8493 0x32129c2bb0019)) (q (w 0xfac33041898312 0x98e366800c84b3 0x32139c3eb06d5 0x191400642778df2) (w 0x9fe376800c84f3 0xc6a145c75f0019 0x65c006428f87d6 0x62e1f5818a832f))) (q (q (w 0x32148c62f0019 0x1034006429b8fc2 0xa9e240800c853f 0x32158c3830019) (w 0x1c6c00642b38c4a 0xaee30b800c8573 0x3215ec8090019 0x90c00642c19002)) (q (w 0x8fe11f800c8487 0x712162c6e70019 0xfac40841c587d6 0xb3e1f584828597) (w 0xb0a168c3eb0ee5 0xfac3a842c387d6 0xb563ac800c85a7 0x32023c0470019)))))) (q (q (q (q (q (w 0x1bbc00642d78c16 0x7e61f581f885b3 0x3216fc4e30019 0x115c00640bd817a) (w 0xbd61f5841a85c7 0x1d1217bc3eb08c5 0x5ec00642fb87d6 0x33e067800c82f7)) (q (w 0x3217fc3eb0bd9 0x8dc006412f825e 0x4f609e800c846f 0xa5a0aac1550019) (w 0xfac244429787d6 0x86e1f5821a8603 0x320f9c1f30019 0x2084006407f80fe))) (q (q (w 0x761f5801c8607 0x3206bc0d70019 0x42400640a98152 0x360c8800c8213) (w 0x171a071c41501c5 0xf3c2aa41918fa6 0xf4405043098a8e 0x83c406431388aa)) (q (w 0x5dc011804a841f 0x1de00b807682ef 0x8ba120c24108d1 0x17120e7c1cf0766) (w 0x1d840504317887a 0xddc1e683d50b96 0xb9c100431b86f6 0x207415c86548403)))) (q (q (q (w 0x3b4073837d06ee 0x9741dc432181d6 0xae2192c37b06ee 0xd6a193c37706fa) (w 0xb9c1ad432f87aa 0x172c192858e867f 0x174a192c31307ae 0x2841928349867e)) (q (w 0x39c32b832705ce 0xd6a192c0ed01d6 0xc9431b87fb0636 0xb9c1bc83770ba6) (w 0x3ac0738657064e 0xd2432b432581da 0xc6c07680e701d6 0xde41bb86370ff6))) (q (q (w 0x3b407580e705ce 0x183400186528637 0x8641a483d70b1e 0xddc07685c9071a) (w 0x2841bc80eb01ce 0x16c42e9832f05ce 0x3ac0738657064a 0xb9c18d80a101da)) (q (w 0xe1be83770572 0x16c407d808b0a19 0x163c09f824d04ba 0xddc1e683d30b96) (w 0x3ee07680e70b7a 0x3ec17383210965 0x39c32b80030aa2 0x3ee2e980ed01d6))))) (q (q (q (q (w 0x17c40be833f045d 0x1e840ee837d06ee 0xc4c07580ed01ce 0xdec050812d0b96) (w 0x195c001855105ce 0x174c07680eb01ce 0x3ec2e4863706ee 0xc02001c37906ee)) (q (w 0x19c16140e780ce 0x3b603082fc81d7 0x16c076865b05c1 0xea2076c505055a) (w 0x3b607680fb85d2 0x14a096c33d0b7d 0x16c310813f8c56 0x8be03080fb055a))) (q (q (w 0x85a09fc2ad027d 0x1ebc11a824704a6 0x241c986b50186 0xd9432c40098006) (w 0x184004813f0b36 0x3b402d822f0002 0x1c7a004c00f01f6 0xb92004c00900c2)) (q (w 0x44004400f882e 0x30e3de85e88013 0x3b621084250806 0x17fa07dc003042d) (w 0xc37a413f8006 0x8be001828a842f 0xad2077c00301dd 0xc29b42478006)))) (q (q (q (w 0xa2e001834484a7 0x89a110c0030441 0xc35942278006 0xae600187e6856b) (w 0x1a12170c0030fd9 0xc3ff42e98006 0xb1600182c48637 0x92a190c0030e61)) (q (w 0xc424424b8006 0xb6e00182da864b 0x1c62193c003074d 0xc357432f8006) (w 0xcfe00186e2867b 0x9d21a2c0030f35 0xc03f42758006 0x516001814480ff))) (q (q (w 0x32084c0030211 0xc06b400d8006 0xe00180a881af 0xa12054c1930521) (w 0x244094085810a 0x28c280419385d6 0x1a5a142c207040a 0xa4601c846707ce)) (q (w 0x1512175c0a30a55 0x92a1a4c26d02d6 0x81c099434d8e0a 0x8f408441338412) (w 0x81405141098462 0x8b41a640a3840e 0x15d21a6c25d0326 0x81c38140a38146)))))))) (q (q (q (q (q (q (q (w 0xd2429543538412 0xd262c2855d07aa 0xd243a182b10af1 0x157417985010192) (w 0x12b21a4c5850af6 0xfa41aa82db0532 0xedc1d885750d22 0x98c363823f04f2)) (q (w 0xc8c12383330486 0x8fe0da87d5011a 0x15140ee83f90a01 0x13a43a18579047e) (w 0x91a11fc5850736 0x6d412e86090daa 0x217c06485008487 0x15d412185790652))) (q (q (w 0xe6c274823f07a6 0x16142bd855d0692 0x82410282a8847f 0x140421c813284f3) (w 0xaa621385848267 0xd26104820b07e5 0x8fa1a9c3530b09 0x160c26584110372)) (q (w 0xac412d857d027e 0xb5c2ae82e70212 0x12b416d8044847f 0x11cc003826b04e2) (w 0xbc42ba8261032e 0x954033803d06d2 0xb9c280857b0606 0x6d418e807905ae)))) (q (q (q (w 0xcd40474007847e 0x19c162827f05d2 0x1e00381b50da2 0x160a022c4130b05) (w 0x15ec022819784f2 0xe62003c0070aee 0x1e2414d40458792 0x98627682e2847f)) (q (w 0x81420982e500b6 0x10ac2c18209040e 0x982135c0070af2 0x16142158209040e) (w 0x15dc03380070af2 0x15ea130c58504d6 0x4cc2bc426b86a6 0x1e1308545000e))) (q (q (w 0xaa400342618692 0x11340cb857684e3 0x9743e18300832f 0x1c139826b0af2) (w 0x15d41e6857f088e 0x15f41ea852b07a6 0xf7408a808e84f3 0x1f0c1dc83bf0f9e)) (q (w 0x9ac2bc825d0d8e 0x15fc223800704e6 0x241ea852b079a 0x15f41e9857504f2) (w 0x1c20a8195022b 0x95c295426b8afa 0xbdc2ba854506a2 0x16c135801b0866))))) (q (q (q (q (w 0x157428080c905ce 0x982135c0070af6 0x4541358271070a 0x82c102857d082a) (w 0xa942564115800e 0x1404014802b0456 0xccc111824a8057 0x13a403c831f0642)) (q (w 0xb9c01581a5015e 0x15ec2ae85010192 0x4cc2bc825d022a 0x2be20785828057) (w 0x1404051802b0a89 0x15d41a680008057 0x4ce0158115050a 0x15d400082c3000d))) (q (q (w 0xae0158133050a 0x814033800f0aed 0x3e02d80070412 0x1dd408a402b8056) (w 0x28c003802b046a 0x2bc003402b8a02 0x19bc02d86e48147 0xebc0be81210c9a)) (q (w 0x82c10380a304c2 0x157428080c905ce 0xac29581150af6 0x15d425381968147) (w 0xe9411a80a3079e 0x14ac081857b000e 0x2c2051c1150056 0x12b2057c20303f6)))) (q (q (q (w 0xa1c14c80290e82 0x15ec10382050502 0x9b40c541338206 0xb9c00383ab0362) (w 0x15ec2ae85010192 0x454015852b0206 0x1e00780a30afe 0x6c2ba84470265)) (q (w 0x15d41758007022a 0x81428080070036 0xafc1174007840e 0x42c1c5400f8422) (w 0x1872015c2f3019e 0x14c10f818100b6 0xd74118834f0a66 0x111422382e703e6))) (q (q (w 0xbd405e84090312 0xc40b181f68147 0x6740e785a507d2 0xb2407787bb0bee) (w 0x6bc17782f101fa 0xac051806700e2 0x4840c48447017a 0x4a417a80cf0566)) (q (w 0xb9c204812b0142 0x28e0dd80ee8057 0x4a4159802b078a 0x10a2015c2f50812) (w 0x2843bc805b092e 0x45c08d804104fe 0x5ec15980fd02ba 0x79c0f485a501de)))))) (q (q (q (q (q (w 0xac15d80950132 0xb9c04682f50812 0x140c17e826e8057 0x435c80b300a6) (w 0x10402d80670eaa 0x46c050823104fe 0xa6c07e81bd022e 0x5ec15980ef047e)) (q (w 0x2ce15d81d905ce 0x10403480c503fd 0x45c08d836904fe 0x6c414d80fd037a) (w 0x5ec15980ef0166 0x25404c81e703d2 0xb9c03c82bb03b2 0xbdc08084508083))) (q (q (w 0x1940c5406985a2 0xc6c12d83ca812b 0x137c0338603042e 0x64204cc1b10372) (w 0x96c1e580ef037a 0xadc30180fb0d3e 0x19c1e1874b05de 0xbcc168842705ee)) (q (w 0x1a40a340b385ea 0xac27c85170176 0x1664059802b80f2 0xb44225801b0ae6) (w 0x112c0154069884e 0x6c2cc857305a2 0x4a4170402b884e 0xbd404c88028167)))) (q (q (q (w 0xb4417b84270ae6 0x2ee07e832e8133 0xadc190825b01f5 0x11b412a81070482) (w 0x83435581d4818b 0x189c0df811107d2 0x96c07d81ef0c62 0x26400d80670ae6)) (q (w 0x109c17a82f70896 0x3f601582d10d3e 0x1a4191885f0b8d 0x2cc05d4069884e) (w 0xcec18e40bb835a 0x1a418f410b856e 0x19c05d810b01fa 0xac16882f705ea))) (q (q (w 0xb4405582f680d3 0x44407886a88157 0x2ac09480ef023a 0xbdc34f84590342) (w 0x2ee17a831f05a2 0x6ac0d680b30155 0x2ae16882f70176 0x42c19386310555)) (q (w 0x3bc08e811107d2 0x83418d869f068a 0x2ac12d82d10252 0xac00d806900ce) (w 0x7fa055c2f705ea 0x15cc22580ab03c6 0x109c03480990056 0xac06485c68057))))) (q (q (q (q (w 0x109c28b84270ae6 0x1a6047831e8057 0x63a04cc25d04c5 0x1dc428a40ab854a) (w 0x8cc08380be8167 0x15943e085628177 0x9fc1188646817f 0x652078c06103e6)) (q (w 0x1c35140fd8b26 0x42e1ea8194820f 0x18f40ff810d00a1 0xc8c2fd405185ce) (w 0x2b617380ac821b 0x55a088c2e702a5 0xb9c101411585ce 0x2c617380b08237))) (q (q (w 0xd62090c2e703fd 0xb9c37f413385ce 0x54e173870a828f 0x1bca0abc00708b9) (w 0xb9c24d415d85ce 0x28617380a082f7 0x14e20c0c0070a7d 0xb9c24f418f85ce)) (q (w 0x65e00384748323 0x3a20cec2e70945 0xb9c12240e985ce 0x69617381f08343) (w 0x5c20dfc2e708f1 0xb9c0e3417185ce 0x73e17384ea838f 0x3920e5c0070395)))) (q (q (q (w 0x1c08740e585ce 0x43e173867a800f 0x50a0b6c2e702d9 0xb9c133414385ce) (w 0x17e173805e83ab 0x2ba071c2e701c5 0xb9c05940af85ce 0x7be03c80ac8167)) (q (w 0x672020c04105b1 0x104c30c40c7818e 0x7de20886d283e3 0x442076c1c501d9) (w 0x4460db82010386 0x70e25a81a10a11 0x6520fdc2cb0329 0x114c3e641ff85ee))) (q (q (w 0x16c05842018142 0x8161eb81948407 0x952103c0c90ae5 0x6da104c3690492) (w 0xb8c018820b80f2 0x8362ad80bd104a 0xb7c046807101e1 0x195c094813b06d2)) (q (w 0xacc0dd81bd053e 0x3041e384df0082 0x482060c5730312 0x83405040f183b2) (w 0x3c6078812e8277 0x62409d81250025 0x156c28b829b06d2 0x193402d80ae8027))))))) (q (q (q (q (q (q (w 0xda40c485730206 0x15cc28b801301e2 0x4e2ad829b0362 0x1e43608029039d) (w 0x74424e823f03b2 0x62410680a10256 0x145c00981b10ab6 0x2be01880a08027)) (q (w 0x4e0e080130565 0x4e00980c10a2d 0x6da060c1a10141 0x18840ca40f18052) (w 0x4ee3388194825f 0x32a019c0330e81 0x19c12941c18c42 0x83610280a0839f))) (q (q (w 0xf5c10bc0970141 0x87e27d8015106a 0x652103c2070a2d 0xf4c30d422f8036) (w 0x64c10781448467 0x34e06983aa841f 0x28208dc11b0abd 0x8fe0b1854107be)) (q (w 0x150a120c62d0141 0x66a122c5630116 0xbb20cdc063002e 0x12d202cc059109a) (w 0x8a434e4249876a 0x9401180fb01de 0x13ec05a87668047 0x15c01142298e3e)))) (q (q (q (w 0x5c0cd807500e6 0x8a438f806309f6 0x5c02c4023816a 0x8c05b80b900c6) (w 0x20dc2df4023816a 0x5e409b80ee80b3 0x5c025806302ee 0xf1c09f8025016a)) (q (w 0x8e38f802309f6 0x9627d80170e3d 0x57c0b081170679 0x1cc02b83268097) (w 0xf1c0128023016a 0x9638f806309f6 0x9427d8305064d 0x10a011c0230e3e))) (q (q (w 0x81c2e340258c7e 0x15e34081948087 0x282031c2590329 0x494050407382de) (w 0x2de0b5851680eb 0x6e40bd843b03e1 0x65205cc413032a 0xf5c09c41178c9e)) (q (w 0x642092c0a10cfa 0x17d42d641378052 0x57e014820a8273 0x17820b0c1bd0f29) (w 0x15020b7c5db079a 0x36c08a417782ae 0x67425e40db81ba 0x5e602583aa81bb))))) (q (q (q (q (w 0x5ee41684f10329 0xd0206ec0dd0b2d 0x594028419185ba 0x40c069817880a3) (w 0x20bc13e831482cb 0x6dc014816482f3 0x2b4050819b80b6 0x2041e3819d83aa)) (q (w 0xa43a081308103 0x9ec08181f5037b 0x16e41858559030e 0x66c0564187881e) (w 0xbd40c3819483ab 0x1554036809a830f 0x4e404586590176 0x6dc01487408137))) (q (q (w 0x1534081807b0952 0x546118815080f7 0x1d0425c82490fe1 0x5440db8029005a) (w 0x61c04d807b0206 0x12a404f813e80f7 0x1554128806d013a 0x11c0ec80650176)) (q (w 0x196419480e1098e 0x91404587d90ab2 0x111413d80790272 0x1ec0508031036e) (w 0x11e06581870102 0x8c036c11f00a5 0x11e02380250616 0x8fa03dc0510e79)))) (q (q (q (w 0xd0c0c781b1032e 0x19040ee83f901e6 0x158c2dc84b10b76 0x16bc2d688710a96) (w 0x199a023c0470a3e 0x2060818265037a 0x99204dc1cb0951 0x1b5c0b5409d80b6)) (q (w 0x31c02d818a813f 0x25c05dc1030952 0x2841b280c78a9a 0x31c045819b07ae) (w 0x31e02383d70142 0x3541ef86f10145 0x1c8406340a382ea 0x31e02383d70142))) (q (q (w 0x2760ee809d06c9 0x2c0a883090672 0x11c1eb80c70142 0x1ca403b40cb84f6) (w 0x3bc00680550152 0x1f3c00782a7073e 0x2d438f885d0462 0x32c27d83c70046)) (q (w 0xf5c05083cf018e 0x43c268400d808e 0x86c04f400f8b72 0x5442dc854b0b76) (w 0x342b185b510e2 0x9ec02383d70142 0x7540a180a0801b 0x11e006855f083a)))))) (q (q (q (q (q (w 0x17142f4852d0325 0xbd40ca840f038a 0x15243844047808e 0x25604a830e80ef) (w 0x151c2cc809d0249 0xbcc3d4409f8abe 0x1dc2a640a98326 0x11c04f855b0152)) (q (w 0x27405040a9801a 0x15c42f480c7829a 0xa9405281b68197 0x19c0698656814b) (w 0x40c334809d044a 0x29410e409d845a 0x22c04e80a1029a 0xab43b6409d845a))) (q (q (w 0xbd404e8573017e 0x294050409d8116 0xa402d877702ca 0xbe40fa852f052a) (w 0x171a052c2af0116 0x14c0528565018e 0x178a04ec2f5013a 0x342052c56d018e)) (q (w 0xc4c081863707ca 0x32c04e8235014a 0x34023809f0152 0x157c0638598808f) (w 0x1dd204ec00d0a8e 0x2ac04d409f8462 0x153c0c680a10626 0x27c2aa85430a32)))) (q (q (q (w 0x28204dc047013a 0x26c32c818d037e 0x27404f855b0aaa 0x8b410e409b808e) (w 0x54c22781a28153 0xad4127871300b6 0x2ae04580a9054a 0xa9425587fd0ac9)) (q (w 0x63405080a90156 0x26c023809d013e 0x31c32486428153 0x15cc0b885648157) (w 0x63405080a50156 0x12c404d80a900a6 0x11e023809d013e 0x3c0ee81fd0241))) (q (q (w 0x158c2dd854b03ba 0x5fc27d4047808e 0x36023800d106a 0xa2a023c1030315) (w 0x64c029409b80ce 0x28204ec2f305f2 0x204060409f8436 0x312040c07d03b6)) (q (w 0x171404084f70306 0x71416788150ab2 0x13142604081881e 0x12a40ce802d086a) (w 0x652016c5470a9a 0x17a2040c00d0102 0x2960ba83df06be 0x1e403e80c509ed))))) (q (q (q (q (w 0xc40db840f038a 0x15642e280a50142 0x204006840f059e 0x2ec2a3407d832a) (w 0xf5c05081030066 0xb4403e85470a9a 0xf94008862c8103 0x29608180470fb6)) (q (w 0xf5c257873f0b31 0xb4403e80a50142 0x5da052c0970102 0x146c2c680a1031e) (w 0x53c0db80870106 0xf5c2cb85990c82 0x1f404080a50142 0x10cc102407d85a2))) (q (q (w 0x29603c819c8103 0x2a60dc821b0999 0x165c17c809500a5 0x3d40108114812b) (w 0x9dc0f680fa8043 0x2960528231047a 0x32055c4130409 0x282052c07d014a)) (q (w 0x8e402740bb82a2 0x14ec2a08485032e 0x190407981b3065a 0xbe40ee867f07f2) (w 0x146c2cb804f8b32 0x1df405d830d0b1a 0x3408485d700a6 0x1f4052858b0a8e)))) (q (q (q (w 0x68403c82fe80fb 0x296050825d097a 0x1474115813709b9 0x14c14880a5054a) (w 0x14c439c40a5869a 0xd3402982f90177 0x7743c78068817f 0xa940e140698a9a)) (q (w 0x1a4190873900f2 0x2fc2e382910142 0x3412e80a5026a 0x57c192406980fa) (w 0x64c116809b060e 0x187c229409b841e 0x3403e80690462 0x157c040854280d3))) (q (q (w 0x76034801d04b2 0x2c21682050abd 0x4242b980530826 0x15c42a1800d003a) (w 0x26c035401d80d2 0x76034800d003a 0x1a605180810141 0x193c27d80d90e3e)) (q (w 0x7441a80c90046 0x1f6152873880d7 0x20611182a30511 0xa3c00480170031) (w 0x97404082470c12 0x8c05a800d00d6 0x7427d83c70e3e 0x1fe416d85f88033))))))))) (q (q (q (q (q (q (q (w 0x18d400b80d507da 0x2d400680030462 0x32427d83c70e3e 0xe7200cc019003a) (w 0x8c029821f0826 0x7400c85430ae2 0xb6c2fc87a080d7 0x2d400180d507da)) (q (w 0x641e3801702aa 0x1c7c27d800d00d6 0x37c0504003803a 0x8d43c981c4802f) (w 0x6600182f7032a 0xbe41d5883109b1 0x108420f81b10372 0x18dc1ca844d079e))) (q (q (w 0x107a00ec403046a 0xce4201801d012a 0x8d431b8103072a 0x201c0508337089a) (w 0x66001801909e2 0xbdc00c886700c5 0x8d43ba40198006 0x6600c8003003b)) (q (w 0x12f4098829902d9 0xc403d40638b2e 0x25c035c0a108ee 0x6d42f481dd00c6) (w 0x1b6c2ac85d100a6 0x18e19b85970b8a 0x25c25e819101b9 0x17a40ee806b0b2e)))) (q (q (q (w 0x171436d85590ba2 0x65403183370b2e 0x6418583370db6 0x952031c00d0006) (w 0x6d43b6406b836a 0xe1c3b1811080f7 0xd2c14480290782 0x12f412682a5051a)) (q (w 0x11dc18981cb075e 0x17441ae818d0142 0x178436d85590a4a 0xc2c03187750006) (w 0xb404b820c80c7 0x6403586590e4e 0xc1848547001a 0x64035800c805b))) (q (q (w 0x19fc0ee862280d7 0x35c04b81b107f2 0x163428d804e8103 0x20405087270156) (w 0x64001800d061a 0x1ac0298413005a 0x14c209817b00c6 0xb6031800300d6)) (q (w 0xf3c21b8023022d 0x36442e88350192 0x8ba016c003005a 0x1ec029804f8826) (w 0x2040c683128103 0x1ac425c40958aaa 0xc4c050845f0cfe 0x63418985e303ba))))) (q (q (q (q (w 0x14c0018095009e 0x32027c00d00f6 0x64031802d0102 0x340c68692801b) (w 0x18c00c8003009e 0x360168015005a 0x5642b8806b00d9 0x2c001856d07a2)) (q (w 0x5640ca4003801a 0x19040ee80508017 0xb4400181fa801b 0x1bc05481208033) (w 0x77424780a101ce 0x641fe88430eae 0x58c1b0402d8006 0xf54027c0a10c82))) (q (q (w 0x176c2ac85e900a3 0x39c03b40638006 0x1ae2a983d50142 0xee439c83e106c1) (w 0x1ac2a5806d84ba 0x156c2a983d50142 0xb400c800304e6 0xa740ec802680d7)) (q (w 0x13e431e80550646 0x3bc387877709be 0x5cc15781470656 0x30c019822502c6) (w 0x24c1b0803900a6 0x16ec16880e70202 0x17741ea80a10fb2 0x1ac01680190006)))) (q (q (q (w 0x3c1ea809e804f 0x3ac029852f0b66 0x18c001802703ba 0x3e035802d0032) (w 0x9cc007806d0401 0x3e00c802d0006 0x15342df80510b8d 0xc0168019001e)) (q (w 0x1f340c680a0801f 0xb2c0ca80198b26 0x3e001800f05a2 0xb2c007868f0329) (w 0x3c2b940278006 0x14bc0738052805b 0x1462b583d50142 0x9cc028806d0ac5))) (q (q (w 0x20ec43a8571005a 0x15ac01383d50142 0x3c2b28003001e 0xc3ef8194801f) (w 0x65420885dc804f 0x12c4016c0030bd2 0x15603382c480a3 0x14c08687a70639)) (q (w 0x177403c8055046e 0x17a42e3801b0bae 0x184c03084cc80c7 0x18a035c1b10372) (w 0x144016800f0006 0x6b40c2804a805b 0x18e03381010c52 0x3c4031406d8142)))))) (q (q (q (q (q (w 0x1de2c880310142 0x12e30981010095 0x6ba040c1b1038d 0x12e080804b030a) (w 0xf2049c1850929 0x1dc0db4095836a 0x18840da803d0c42 0xb40078003032a)) (q (w 0xc0c031405180a2 0x86442382d680ef 0x23c36c82f1048e 0x25e0da805500ce) (w 0xdc43ae803b0141 0x6c2eb81b70052 0x482016c051005a 0xd84050403b8102))) (q (q (w 0x206258802680a3 0x19430981770141 0x6c40d981b909a2 0x147c2d786410242) (w 0x22c04380830b72 0x2040ee803b03ba 0xc0e0802d0962 0x2543a6806c8077)) (q (w 0x1a6423e406d8052 0x15240fb80a7050e 0x151c2a98559072e 0x1e402a8053042a) (w 0x1b404b40558036 0xec013801b0a8e 0x49c07c406d801e 0x1d7432e80a10126)))) (q (q (q (w 0x1fd40db815d0052 0x15403680ad00b6 0x9c38a801b0a8e 0xec007802d0006) (w 0x25c03180ae804f 0x6d4181803d0b22 0x10b4097842d032a 0xb40078003004e)) (q (w 0x1e4402540278076 0xa61b0803907ce 0x282016c03904e9 0x210c014c3d50052) (w 0x9c00780030aa6 0x1d5c01485dc8077 0xf6001800f004e 0x12e121808f0131))) (q (q (w 0x21dc00781dd0231 0x9c01e80030076 0x15601380030e76 0xf402783d50199) (w 0x15400180270076 0x61407b80ee809f 0x58202ac1ab035a 0x17426e80550126)) (q (w 0x12c02981ef00b6 0x284016825d008a 0x176c0b783fd07aa 0x1bc0358120805b) (w 0x13c01681dd00ee 0x3c013803b007a 0x7bc363402d8006 0x152004c05b0012))))) (q (q (q (q (w 0x9740228009059a 0xec01e804f005a 0x1e40d04009801e 0xa9415084b70442) (w 0x123c1ea825d0e72 0x9c02780090142 0x9c00180190006 0x7d200cc5730013)) (q (w 0x652013c55f02f2 0x150c19480270052 0x20cc12285630ad6 0xc23780190aca) (w 0x13ba00cc00f0012 0x150c32580090006 0x55403f40278012 0xa60aa822b056a))) (q (q (w 0x3c0148875004d 0x3e00c80030012 0x11bc007883b0015 0x10ba004c0030012) (w 0x1cec0508175054a 0x8c097400b87aa 0x240128003001f 0x16438f84fb0016)) (q (w 0x2406480b50006 0xc00780088017 0xc00480c90cd6 0xa940f080a0801f) (w 0x13ec096873b07aa 0x324005800f00b2 0x15ca005c0090006 0x150c01186210bd6)))) (q (q (q (w 0x3e001800b0012 0x5d43a080050091 0x13ec15280a1006e 0x15ac007887507aa) (w 0xc00480b50016 0x1611a87928007 0x282004c31310b9 0x404050400b8256)) (q (w 0x6601c80a0801f 0x282012c15b0141 0x1e5c05040278206 0xb63c580a08053) (w 0x28201bc6290141 0x1e2405040398a6a 0xf63da80a08077 0x282022c1050141))) (q (q (w 0x1b2405040498c9a 0x13e19f80a08097 0x28202ac2570141 0x52c00440338066) (w 0x11e02380a08013 0x3ba031c02300a5 0x58c23f406b8226 0xc27e84ff00a2)) (q (w 0xf541174051802a 0xc34080510a1e 0x1be085850e80db 0x77432880bb0925) (w 0xf6c284809d0a2e 0x13fc27e851500da 0xf4411740778006 0xc02880770a22))))))) (q (q (q (q (q (q (w 0x145c249883e80ef 0x1dc207865b00f6 0x1b427e84ff0a2a 0x1de00185090006) (w 0x2742838493068d 0x13ec28482a500fa 0xf6c03b80630a2a 0x1442036c00300da)) (q (w 0x196c028806d03ca 0xc00d80770046 0x1b6071850e80a3 0x1c0203bc0030d01) (w 0xca03dc2d307b6 0x1dc09d4033801e 0xc12f80510006 0x1454207806880ef))) (q (q (w 0x1dc028850309fa 0x3428b40698006 0xc27f850b09fa 0x1a439282170246) (w 0x1ec001807709fa 0x13f2006c00300ee 0x13fc034c677016e 0x112006c00d0006)) (q (w 0x12402383db0412 0x142414c858700ca 0x129402885030a2a 0x1a403b8003001a) (w 0x1c92022c00309fe 0x14540ca840f005e 0xf5c03b807b09fa 0x13fc02280510a06)))) (q (q (q (w 0x36001800d094a 0x13ea017c2050a05 0x652019c00d0066 0xf5c011865b00f6) (w 0x3400180510a06 0x79c001c0770066 0xce0948002801b 0xa005c00b0005)) (q (w 0x7440014045811a 0x1260e98002808f 0xa028c1d70005 0x1d400140658312) (w 0x1d60f4800280d3 0xa03bc27f0005 0x1a7c001402d805a 0x1f63d9800280f7))) (q (q (w 0xa03fc2b90005 0xb040014081857a 0xee01d80028107 0xa043c1490005) (w 0x1c4001408b85aa 0x23616c800280e3 0xa047c32f0005 0x13c0014095817a)) (q (w 0x25e1718002809f 0xa04cc1990005 0x33c001409d8d2a 0x2861598002813f) (w 0xa051c13d0005 0x7cc00140a5823a 0x60008002814f 0xa02ac0550005))))) (q (q (q (q (w 0x4c00140418082 0x400c81ce8007 0x15400781a68027 0x1fc02381eb00fa) (w 0xf4047802900e6 0x4c07e400f8016 0xb2c00780350033 0x3e00783690116)) (q (w 0x3c13980130059 0x23402080908027 0x4e007800b0026 0x4c20482cb0031) (w 0xdc0534019801e 0x4c1b4801900ca 0x1d4077400f801e 0xf94120400d801a))) (q (q (w 0x5c00880a48027 0x2c0348235071e 0x84a005c00f004e 0x13c039804b0076) (w 0x3c013800b004a 0x27c00980388017 0x3c013800b00ee 0x3e09985728017)) (q (w 0x6c40dc84910999 0xcc07740118abe 0x6bc028807b01fe 0x80c0e440138356) (w 0x7341568226802f 0x3a009c01302fa 0xac102400f87ae 0x6b40d880ec8033)))) (q (q (q (w 0xa4c1f483950712 0xf240d4824d0506 0x27432b80330132 0x16c02e82fb01aa) (w 0x58c0b484bf0d7a 0x14c007803107ae 0x200c0058019084e 0x3c01883d7002e)) (q (w 0x11ac010400f8016 0x59c2a0853b02ae 0x3c0ca401981b6 0xf5c0ff800b07ae) (w 0x13400c400f8016 0x1f1c06283168033 0x77c22040218b8a 0xf5c00c4025880e))) (q (q (w 0x1e40108025002e 0xf5c1bf86bd036e 0x714222800b0062 0x103c2f485d104b2) (w 0x1600781c5000a 0x2c4007c14f0329 0x4408d4017884e 0x166400b80118b2e)) (q (w 0x5e002800b059e 0x4e2cc80130b2d 0x21c0f183310ca1 0x35404e87a30066) (w 0x16642af805d099a 0x6042a0401980b6 0x4c2798589004a 0x163403c801900a6)))))) (q (q (q (q (q (w 0x166421385970a36 0x2c0b484af00b6 0x3c0db40138abe 0x109c167800b0026) (w 0x1400b80110b32 0x3c4038132801f 0x142cc82cf0016 0xbfa002c0050b16)) (q (w 0xc401f82f50416 0x2c2ee802b103e 0x2c24782cb032a 0xb2c09980050b32) (w 0x160058005091e 0xf5c28b875b0165 0x3e00580050a06 0x14008c4270a2d))) (q (q (w 0x2c28183d7032a 0x14007850f082a 0xd34179843e800b 0x8bc20781c50326) (w 0x3aa007c005003a 0x7ea009c3a9028a 0x3e002801b001e 0x5e002809b01d5)) (q (w 0x5c13984650025 0x100c1b94013800a 0x17842f186c50326 0x1400982350f9a) (w 0x2c00783d1089a 0x108a007c0050002 0x1dfc179813f0cee 0x428a822d0326)))) (q (q (q (w 0x13fc28a86a7081e 0x38a000c005001e 0x2c000850f07aa 0x600780050036) (w 0xf440368005003a 0x6c00780010a22 0xc42000c00b000a 0x41c3bd808504d2)) (q (w 0x1c1638310800b 0xa54172823b000a 0x7e2002c2af082e 0x23c024807f0066) (w 0x1c7c02280d5001a 0x3ba003c023078e 0x216402d8087013a 0x10c06a81a5000a))) (q (q (w 0x2241bf83c70e3e 0x21c441a805f055e 0x18c20b82f5052e 0x36c01184fb000e) (w 0x2c41a83d70062 0x93417f40058002 0x8c1e380450466 0x164005803100c6)) (q (w 0x1e0008835000a 0x123c00380e910e1 0x4031800b000a 0x1400a8000800b) (w 0xba003c011000b 0x2c0bf8063082e 0x427d8005000e 0x18c20b800b00de))))) (q (q (q (q (w 0x600380050002 0x6dc02d8079012d 0x404a800b0d7a 0x404a800b0062) (w 0x4118808a800b 0x3604f82f0800f 0x3e38f800509fd 0x10640da80670019)) (q (w 0x2e428a400d8002 0x2c000809507ae 0x4400685048023 0x142426180010006) (w 0xe38f800f000a 0xe8c1f480e5003d 0xc64040819f0422 0xf2404183bd0282))) (q (q (w 0x25c3f280a30066 0xf1404581b10376 0x400380a100c2 0x169402b400d8006) (w 0x2541eb8007000a 0x1e000800b001a 0x1aa006c0610005 0x3403b81ab0126)) (q (w 0x403280410066 0xe00383c70006 0xd400582050129 0x1c432d40078002) (w 0x400280070d02 0x104c18540018006 0xd40ca800100c6 0xc00580010012)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1630 u64 64) u160 160),Z2965,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z628,(R Z1979 u167 167),Z3661,Z628⟩,⟨(R u91 (R u67 Z960 67) 91),Z2240,(R Z3967 u79 79),(R u91 (R u67 Z960 67) 91)⟩,⟨(R Z1259 u27 27),Z2595,Z4097,(R Z1259 u27 27)⟩⟩,⟨⟨(R u1 Z211 1),Z1777,(R (R Z3093 u64 64) u188 188),(R u1 Z211 1)⟩,⟨Z722,(R u120 Z2043 120),Z3895,Z722⟩,⟨Z1023,(R (R Z2328 u111 111) u125 125),(R Z3999 u112 112),Z1023⟩,⟨(R u91 Z1369 91),(R u120 Z2692 120),Z4117,(R u91 Z1369 91)⟩⟩,⟨⟨Z400,(R u98 Z1827 98),(R (R Z3200 u64 64) u190 190),Z400⟩,⟨Z783,(R (R Z2114 u73 73) u97 97),Z3918,Z783⟩,⟨(R u82 Z1113 82),(R u63 Z2388 63),(R Z4033 u126 126),(R u82 Z1113 82)⟩,⟨Z1447,Z2753,(R Z4136 u112 112),Z1447⟩⟩,⟨⟨(R u91 (R u67 Z546 67) 91),(R (R Z1901 u69 69) u97 97),Z3328,(R u91 (R u67 Z546 67) 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2193 u171 171),(R Z3940 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2511,(R Z4068 u96 96),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1515,(R u120 Z2901 120),(R Z4160 u124 124),Z1515⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u34 (R u1 Z1668 1) 34),Z2978,(R u67 (R u65 Z125 65) 67)⟩,⟨Z633,(R (R Z2005 u111 111) u119 119),Z3756,Z633⟩,⟨(R u18 Z972 18),(R (R Z2270 u112 112) u124 124),(R (R Z3972 u79 79) u112 112),(R u18 Z972 18)⟩,⟨(R u91 Z1274 91),Z2624,Z4104,(R u91 Z1274 91)⟩⟩,⟨⟨Z300,(R u67 Z1781 67),(R u63 Z3126 63),Z300⟩,⟨Z736,(R u120 Z2056 120),Z3902,Z736⟩,⟨Z1058,Z2332,(R Z4019 u96 96),Z1058⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2707,(R Z4122 u124 124),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),(R u63 Z3239 63),Z404⟩,⟨Z787,(R u98 Z2145 98),(R Z3925 u96 96),Z787⟩,⟨Z1126,(R u63 Z2396 63),Z4054,Z1126⟩,⟨(R Z1471 u157 157),(R u120 Z2783 120),Z4142,(R Z1471 u157 157)⟩⟩,⟨⟨Z565,(R u34 Z1916 34),Z3496,Z565⟩,⟨(R u82 Z910 82),Z2200,Z3947,(R u82 Z910 82)⟩,⟨Z1190,(R (R Z2537 u81 81) u97 97),(R Z4072 u96 96),Z1190⟩,⟨Z1534,(R u120 (R Z2908 u119 119) 120),(R (R Z4167 u124 124) u126 126),Z1534⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z1736 98),(R u63 Z3023 63),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2010 u111 111) u119 119),Z3794,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z997 82),(R Z2297 u173 173),(R Z3976 u79 79),(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R (R Z2645 u119 119) u123 123),Z4108,(R u18 Z1299 18)⟩⟩,⟨⟨Z320,(R u67 Z1791 67),(R u63 Z3136 63),Z320⟩,⟨(R Z749 u143 143),Z2077,Z3907,(R Z749 u143 143)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2345,Z4024,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1394,Z2732,Z4126,Z1394⟩⟩,⟨⟨(R u1 Z423 1),Z1866,(R u63 Z3243 63),(R u1 Z423 1)⟩,⟨Z794,(R u98 Z2154 98),Z3930,Z794⟩,⟨(R Z1151 u151 151),(R u63 Z2402 63),Z4058,(R Z1151 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z2821 63),(R Z4149 u124 124),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z612,(R u98 Z1938 98),Z3602,Z612⟩,⟨Z917,(R (R Z2222 u111 111) u123 123),(R Z3952 u112 112),Z917⟩,⟨Z1214,(R u34 (R u18 Z2557 18) 34),(R (R Z4077 u96 96) u124 124),Z1214⟩,⟨(R u63 Z1563 63),(R Z2935 u185 185),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1746,(R u63 Z3035 63),(R u67 Z175 67)⟩,⟨Z705,Z2020,Z3825,Z705⟩,⟨(R u82 Z1009 82),Z2320,Z3985,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z2656,(R Z4113 u126 126),(R u82 Z1325 82)⟩⟩,⟨⟨(R u67 Z345 67),(R u34 Z1800 34),(R u63 Z3140 63),(R u67 Z345 67)⟩,⟨Z779,Z2093,Z3913,Z779⟩,⟨(R u82 Z1103 82),(R (R Z2378 u112 112) u126 126),Z4028,(R u82 Z1103 82)⟩,⟨Z1413,(R (R Z2747 u119 119) u125 125),(R Z4131 u124 124),Z1413⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1881,Z3317,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2170,Z3935,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R Z1176 u95 95),(R (R Z2459 u64 64) u176 176),(R Z4063 u124 124),(R Z1176 u95 95)⟩,⟨Z1500,(R Z2829 u56 56),Z4155,Z1500⟩⟩,⟨⟨Z618,(R u98 Z1949 98),Z3635,Z618⟩,⟨(R u67 Z949 67),Z2229,(R Z3960 u126 126),(R u67 Z949 67)⟩,⟨(R u120 Z1227 120),(R u98 (R u82 Z2583 82) 98),Z4083,(R u120 Z1227 120)⟩,⟨Z1618,(R (R Z2959 u123 123) u125 125),Z1618,Z1618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1631 u64 64) u160 160),Z2966,(R u67 (R u65 Z116 65) 67)⟩,⟨Z630,(R Z1982 u167 167),Z3691,Z630⟩,⟨(R u91 Z961 91),Z2242,(R Z3969 u79 79),(R u91 Z961 91)⟩,⟨(R u91 Z1262 91),(R Z2619 u179 179),(R Z4099 u124 124),(R u91 Z1262 91)⟩⟩,⟨⟨Z287,Z1778,(R (R Z3094 u64 64) u188 188),Z287⟩,⟨Z723,Z2044,Z3896,Z723⟩,⟨Z1038,Z2329,Z4011,Z1038⟩,⟨(R u91 Z1370 91),(R Z2697 u124 124),Z4118,(R u91 Z1370 91)⟩⟩,⟨⟨Z401,(R u98 Z1828 98),(R (R Z3201 u64 64) u190 190),Z401⟩,⟨Z784,(R (R Z2115 u73 73) u97 97),(R Z3919 u79 79),Z784⟩,⟨(R u82 Z1115 82),(R u63 Z2390 63),(R Z4050 u96 96),(R u82 Z1115 82)⟩,⟨Z1455,Z2761,(R Z4138 u112 112),Z1455⟩⟩,⟨⟨(R u67 Z547 67),(R (R Z1903 u69 69) u97 97),Z3488,(R u67 Z547 67)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2195 u171 171),Z3943,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2512,(R Z4069 u96 96),Z1182⟩,⟨Z1516,(R u128 (R u120 Z2902 120) 128),(R Z4161 u126 126),Z1516⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u34 (R u1 Z1669 1) 34),Z3001,(R u67 (R u65 Z126 65) 67)⟩,⟨Z634,(R Z2006 u111 111),Z3765,Z634⟩,⟨(R u18 Z973 18),(R (R Z2275 u112 112) u124 124),(R Z3973 u79 79),(R u18 Z973 18)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2630,(R Z4105 u112 112),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z308,(R u67 Z1782 67),(R u63 Z3127 63),Z308⟩,⟨(R Z746 u143 143),(R Z2059 u112 112),(R Z3903 u96 96),(R Z746 u143 143)⟩,⟨Z1064,Z2333,Z4020,Z1064⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z2721 u181 181),(R Z4123 u126 126),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨Z405,Z1850,(R u63 Z3240 63),Z405⟩,⟨Z789,(R u98 Z2148 98),Z3926,Z789⟩,⟨Z1129,(R u63 Z2398 63),Z4055,Z1129⟩,⟨(R Z1473 u157 157),Z2789,Z4144,(R Z1473 u157 157)⟩⟩,⟨⟨Z598,(R u98 Z1932 98),Z3498,Z598⟩,⟨(R u82 Z912 82),(R (R Z2217 u111 111) u123 123),Z3949,(R u82 Z912 82)⟩,⟨Z1196,(R (R Z2538 u81 81) u97 97),(R Z4073 u96 96),Z1196⟩,⟨(R (R Z1552 u96 96) u126 126),Z2912,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z1737 98),(R u63 Z3024 63),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z2011,Z3813,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z998 82),(R Z2299 u173 173),(R Z3978 u79 79),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),Z4109,(R u82 Z1316 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u67 Z1792 67),(R u63 Z3137 63),(R u67 Z332 67)⟩,⟨(R Z750 u143 143),Z2086,Z3908,(R Z750 u143 143)⟩,⟨(R u18 Z1081 18),Z2362,(R Z4025 u112 112),(R u18 Z1081 18)⟩,⟨Z1407,Z2733,Z4127,Z1407⟩⟩,⟨⟨(R u1 Z426 1),Z1867,(R u63 Z3244 63),(R u1 Z426 1)⟩,⟨Z796,(R u98 Z2157 98),(R Z3931 u112 112),Z796⟩,⟨(R Z1153 u151 151),Z2448,Z4059,(R Z1153 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z2823 63),(R Z4150 u124 124),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z613,(R u98 Z1942 98),Z3613,Z613⟩,⟨(R (R Z938 u3 3) u27 27),Z2223,Z3956,(R (R Z938 u3 3) u27 27)⟩,⟨(R u120 Z1215 120),(R u34 (R u18 Z2560 18) 34),(R (R Z4078 u96 96) u126 126),(R u120 Z1215 120)⟩,⟨(R u63 Z1568 63),(R Z2938 u185 185),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨Z184,Z1751,Z3075,Z184⟩,⟨Z713,(R Z2034 u56 56),Z3854,Z713⟩,⟨(R u82 Z1010 82),(R (R Z2323 u111 111) u125 125),Z3993,(R u82 Z1010 82)⟩,⟨(R u82 Z1328 82),(R Z2670 u56 56),Z4114,(R u82 Z1328 82)⟩⟩,⟨⟨Z353,(R u34 Z1801 34),Z3184,Z353⟩,⟨Z780,Z2096,Z3915,Z780⟩,⟨(R u82 Z1107 82),(R (R Z2379 u112 112) u126 126),Z4029,(R u82 Z1107 82)⟩,⟨(R u91 Z1423 91),(R (R Z2748 u119 119) u125 125),(R Z4132 u126 126),(R u91 Z1423 91)⟩⟩,⟨⟨Z512,Z1886,Z3318,Z512⟩,⟨(R u18 (R u1 Z833 1) 18),Z2174,Z3937,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2460 u64 64) u176 176),(R Z4064 u126 126),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,(R u120 Z2898 120),(R Z4156 u124 124),Z1503⟩⟩,⟨⟨Z620,Z1958,Z3637,Z620⟩,⟨Z950,Z2230,(R Z3963 u79 79),Z950⟩,⟨(R Z1229 u96 96),(R u98 (R u82 Z2586 82) 98),(R Z4085 u112 112),(R Z1229 u96 96)⟩,⟨Z1623,(R (R Z2960 u123 123) u125 125),Z1623,Z1623⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u34 (R u1 Z1663 1) 34),Z2971,(R u67 (R u65 Z117 65) 67)⟩,⟨Z631,(R Z1983 u167 167),Z3697,Z631⟩,⟨(R u67 Z962 67),Z2253,(R Z3970 u79 79),(R u67 Z962 67)⟩,⟨(R u91 Z1265 91),(R Z2620 u179 179),(R Z4101 u126 126),(R u91 Z1265 91)⟩⟩,⟨⟨Z288,(R u67 Z1779 67),(R (R Z3096 u64 64) u188 188),Z288⟩,⟨Z725,(R u120 Z2047 120),(R Z3897 u79 79),Z725⟩,⟨Z1051,Z2330,(R Z4013 u124 124),Z1051⟩,⟨(R u91 Z1375 91),Z2700,Z4119,(R u91 Z1375 91)⟩⟩,⟨⟨Z402,(R u98 Z1836 98),(R u63 Z3237 63),Z402⟩,⟨Z785,(R u34 Z2122 34),Z3922,Z785⟩,⟨(R u82 Z1119 82),(R u63 Z2392 63),Z4051,(R u82 Z1119 82)⟩,⟨(R Z1469 u157 157),(R Z2776 u56 56),(R (R Z4139 u112 112) u124 124),(R Z1469 u157 157)⟩⟩,⟨⟨(R u91 Z548 91),Z1905,Z3493,(R u91 Z548 91)⟩,⟨(R u82 Z906 82),(R Z2196 u171 171),Z3945,(R u82 Z906 82)⟩,⟨Z1184,Z2513,(R (R Z4070 u96 96) u112 112),Z1184⟩,⟨Z1525,(R u128 (R u120 Z2903 120) 128),(R Z4165 u124 124),Z1525⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u34 (R Z1729 u2 2) 34),(R (R Z3017 u124 124) u126 126),(R u67 (R u65 Z127 65) 67)⟩,⟨Z654,(R (R Z2008 u111 111) u119 119),Z3773,Z654⟩,⟨(R u18 Z981 18),Z2276,(R Z3974 u79 79),(R u18 Z981 18)⟩,⟨Z1288,(R (R Z2641 u119 119) u123 123),Z4106,Z1288⟩⟩,⟨⟨Z309,Z1789,(R u63 Z3128 63),Z309⟩,⟨(R Z747 u143 143),Z2064,Z3904,(R Z747 u143 143)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2341,Z4022,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2722 u181 181),(R Z4124 u112 112),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),Z1852,(R u63 Z3241 63),(R u1 Z417 1)⟩,⟨Z791,(R u98 Z2151 98),Z3928,Z791⟩,⟨Z1132,(R u63 Z2399 63),(R Z4056 u112 112),Z1132⟩,⟨Z1481,(R u63 Z2817 63),Z4147,Z1481⟩⟩,⟨⟨Z610,(R u98 Z1936 98),Z3503,Z610⟩,⟨(R u82 Z914 82),(R (R Z2219 u111 111) u123 123),Z3950,(R u82 Z914 82)⟩,⟨Z1211,(R (R Z2539 u81 81) u97 97),(R Z4074 u96 96),Z1211⟩,⟨(R u63 Z1557 63),(R Z2933 u185 185),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 Z1739 98),(R u63 Z3029 63),(R u67 Z139 67)⟩,⟨Z700,Z2013,Z3816,Z700⟩,⟨(R u82 Z1000 82),(R Z2300 u173 173),(R (R Z3979 u79 79) u124 124),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2647,Z4111,(R u82 Z1319 82)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1793 u97 97),(R u63 Z3138 63),(R u67 Z333 67)⟩,⟨Z777,Z2089,(R Z3909 u112 112),Z777⟩,⟨(R u18 Z1089 18),Z2364,Z4026,(R u18 Z1089 18)⟩,⟨Z1411,Z2736,Z4128,Z1411⟩⟩,⟨⟨Z497,Z1877,(R u63 Z3245 63),Z497⟩,⟨Z797,(R u98 Z2160 98),Z3932,Z797⟩,⟨(R Z1154 u151 151),(R (R Z2456 u64 64) u176 176),Z4060,(R Z1154 u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z2824 63),(R Z4152 u126 126),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z616,(R u98 Z1943 98),Z3632,Z616⟩,⟨(R (R Z941 u3 3) u27 27),Z2224,Z3958,(R (R Z941 u3 3) u27 27)⟩,⟨(R u120 Z1218 120),(R u34 (R u18 Z2561 18) 34),Z4079,(R u120 Z1218 120)⟩,⟨(R u63 Z1569 63),Z2947,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨Z186,Z1754,Z3087,Z186⟩,⟨Z718,(R u120 Z2040 120),Z3866,Z718⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),Z3995,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R u120 Z2679 120),(R Z4115 u112 112),(R u82 Z1329 82)⟩⟩,⟨⟨Z395,(R Z1824 u164 164),(R (R Z3198 u64 64) u190 190),Z395⟩,⟨Z781,Z2102,(R Z3916 u124 124),Z781⟩,⟨(R u82 Z1108 82),(R (R Z2381 u112 112) u126 126),Z4031,(R u82 Z1108 82)⟩,⟨(R u91 Z1428 91),(R (R Z2750 u119 119) u125 125),(R Z4134 u112 112),(R u91 Z1428 91)⟩⟩,⟨⟨Z519,Z1892,Z3325,Z519⟩,⟨(R u18 (R u1 Z836 1) 18),Z2180,(R Z3938 u124 124),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2488,(R Z4065 u96 96),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1504,(R u128 (R u120 Z2899 120) 128),(R Z4157 u126 126),Z1504⟩⟩,⟨⟨Z621,Z1962,Z3639,Z621⟩,⟨(R u91 (R u67 Z951 67) 91),Z2233,(R Z3965 u79 79),(R u91 (R u67 Z951 67) 91)⟩,⟨Z1235,(R u98 (R u82 Z2587 82) 98),Z4091,Z1235⟩,⟨(R (R Z1628 u64 64) u160 160),(R (R Z2961 u123 123) u125 125),(R (R Z1628 u64 64) u160 160),(R (R Z1628 u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u34 (R u1 Z1666 1) 34),Z2972,(R u67 (R u65 Z118 65) 67)⟩,⟨Z632,(R Z1984 u167 167),Z3703,Z632⟩,⟨(R u91 (R u67 Z963 67) 91),Z2258,(R Z3971 u79 79),(R u91 (R u67 Z963 67) 91)⟩,⟨Z1268,Z2623,Z4103,Z1268⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1780,(R u63 Z3125 63),(R (R Z296 u66 66) u69 69)⟩,⟨Z735,(R u120 Z2053 120),Z3900,Z735⟩,⟨Z1053,Z2331,Z4018,Z1053⟩,⟨(R (R u91 Z1388 91) u95 95),Z2701,Z4121,(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z403,(R u98 Z1837 98),(R u63 Z3238 63),Z403⟩,⟨Z786,(R u34 Z2128 34),Z3924,Z786⟩,⟨(R u82 Z1120 82),(R u63 Z2394 63),Z4053,(R u82 Z1120 82)⟩,⟨(R Z1470 u157 157),(R u120 Z2782 120),(R (R Z4140 u112 112) u126 126),(R Z1470 u157 157)⟩⟩,⟨⟨(R u91 (R u67 Z558 67) 91),(R u34 Z1910 34),Z3495,(R u91 (R u67 Z558 67) 91)⟩,⟨(R u82 Z909 82),Z2198,(R Z3946 u96 96),(R u82 Z909 82)⟩,⟨Z1187,Z2525,(R Z4071 u96 96),Z1187⟩,⟨Z1532,(R u128 (R u120 Z2905 120) 128),(R Z4166 u126 126),Z1532⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z1735 98),(R u63 Z3019 63),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z2009 u111 111) u119 119),Z3774,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z985 18),Z2283,(R Z3975 u79 79),(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),(R (R Z2642 u119 119) u123 123),Z4107,(R u18 Z1290 18)⟩⟩,⟨⟨Z310,(R u67 Z1790 67),(R u63 Z3135 63),Z310⟩,⟨(R Z748 u143 143),Z2076,Z3906,(R Z748 u143 143)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2343,Z4023,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2726 u181 181),Z4125,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1854,(R u63 Z3242 63),(R u1 Z421 1)⟩,⟨Z793,(R u98 Z2152 98),Z3929,Z793⟩,⟨Z1139,(R u63 Z2401 63),Z4057,Z1139⟩,⟨Z1490,(R u63 Z2820 63),Z4148,Z1490⟩⟩,⟨⟨Z611,(R u98 Z1937 98),Z3553,Z611⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2221 u111 111) u123 123),Z3951,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u120 Z1212 120),(R u34 (R u18 Z2551 18) 34),(R Z4076 u96 96),(R u120 Z1212 120)⟩,⟨(R u63 Z1562 63),(R Z2934 u185 185),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3030 63),(R u67 Z172 67)⟩,⟨Z701,Z2016,Z3823,Z701⟩,⟨(R u82 Z1007 82),(R Z2302 u173 173),(R (R Z3980 u79 79) u126 126),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z2655,(R Z4112 u124 124),(R u82 Z1323 82)⟩⟩,⟨⟨Z336,Z1799,(R u63 Z3139 63),Z336⟩,⟨Z778,Z2091,Z3912,Z778⟩,⟨(R u18 Z1094 18),(R (R Z2376 u112 112) u126 126),Z4027,(R u18 Z1094 18)⟩,⟨Z1412,Z2745,Z4130,Z1412⟩⟩,⟨⟨Z498,Z1880,(R (R (R u63 Z3247 63) u64 64) u191 191),Z498⟩,⟨Z814,(R u98 Z2161 98),Z3934,Z814⟩,⟨(R Z1155 u151 151),(R (R Z2458 u64 64) u176 176),Z4062,(R Z1155 u151 151)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z2826 63),Z4153,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z617,(R u98 Z1948 98),Z3633,Z617⟩,⟨(R u91 Z948 91),Z2228,(R Z3959 u124 124),(R u91 Z948 91)⟩,⟨(R u120 Z1224 120),(R u98 (R u82 Z2577 82) 98),Z4081,(R u120 Z1224 120)⟩,⟨(R u63 Z1573 63),Z2958,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1763,(R (R Z3092 u64 64) u188 188),(R u1 Z207 1)⟩,⟨Z721,Z2041,Z3868,Z721⟩,⟨Z1021,(R (R Z2326 u111 111) u125 125),Z3997,Z1021⟩,⟨(R u82 Z1332 82),(R u120 Z2680 120),Z4116,(R u82 Z1332 82)⟩⟩,⟨⟨Z399,(R u98 Z1826 98),(R (R Z3199 u64 64) u190 190),Z399⟩,⟨Z782,(R (R Z2112 u73 73) u97 97),(R Z3917 u126 126),Z782⟩,⟨(R u82 Z1109 82),(R u63 Z2385 63),(R Z4032 u124 124),(R u82 Z1109 82)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z2752 u119 119) u125 125),(R Z4135 u112 112),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z525,(R (R Z1900 u69 69) u97 97),Z3327,Z525⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2191 u171 171),(R Z3939 u126 126),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2499,(R Z4067 u96 96),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1513,(R u128 (R u120 Z2900 120) 128),Z4159,Z1513⟩⟩,⟨⟨Z622,Z1971,Z3641,Z622⟩,⟨(R u91 Z952 91),Z2235,(R (R Z3966 u79 79) u96 96),(R u91 Z952 91)⟩,⟨Z1242,Z2594,Z4093,Z1242⟩,⟨(R (R Z1629 u64 64) u160 160),(R (R Z2964 u123 123) u125 125),(R (R Z1629 u64 64) u160 160),(R (R Z1629 u64 64) u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
