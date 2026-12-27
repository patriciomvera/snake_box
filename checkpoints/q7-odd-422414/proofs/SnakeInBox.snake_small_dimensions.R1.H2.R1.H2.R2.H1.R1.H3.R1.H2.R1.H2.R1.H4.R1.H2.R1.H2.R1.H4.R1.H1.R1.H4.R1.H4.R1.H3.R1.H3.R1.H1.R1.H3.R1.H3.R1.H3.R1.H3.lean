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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 292768064666533920) (lf 136905372803303) (lf 14630469696)) (node (lf 12550643867) (lf 52232104534031) (lf 134706483716275) (lf 16107143280)) (node (lf 2751782921) (lf 119311441748167) (lf 909375) (lf 2751782921)) (node (lf 16308936883) (lf 1008927827197329564) (lf 95667712540696) (lf 16308936883))) (node (node (lf 2885902347) (lf 47834058006599) (lf 4501501009324950700074) (lf 131955220676686)) (node (lf 1318945) (lf 62127843434513) (lf 1117027413064843444) (lf 1318945)) (node (lf 129204361732267) (lf 123709622509781) (lf 3326251) (lf 129204361732267)) (node (lf 12349489318) (lf 436900846807679008) (lf 102265050841116) (lf 12349489318))) (node (node (lf 1695887) (lf 14564270279) (lf 110016382146554406048989228) (lf 126458467762266)) (node (lf 15100813457) (lf 132505178546321) (lf 16712114361) (lf 15100813457)) (node (lf 15906349229) (lf 9150593986187708924056) (lf 3162467) (lf 15906349229)) (node (lf 136901614182553) (lf 133606435250403) (lf 14362001443) (lf 136901614182553))) (node (node (lf 117108525703317) (lf 129207314800843) (lf 110620845065368920025317422) (lf 16108003440)) (node (lf 1876149) (lf 5973385299) (lf 8255135803) (lf 1876149)) (node (lf 62126769446959) (lf 1810525) (lf 85771570872336) (lf 62126769446959)) (node (lf 1548349) (lf 4353927054535982596134) (lf 12482773050) (lf 1548349)))) (node (node (node (lf 1368207) (lf 614467) (lf 136904835915945) (lf 15704342592)) (node (lf 119859250954395) (lf 4058707078566841466894) (lf 134156727894194) (lf 119859250954395)) (node (lf 15637749927) (lf 14430126278) (lf 2040033) (lf 15637749927)) (node (lf 1482805) (lf 6510338139) (lf 117657945423896) (lf 1482805))) (node (node (lf 112161729937549) (lf 13893181639) (lf 130307900334251) (lf 119861129461846)) (node (lf 35736342732817) (lf 123709085573325) (lf 7986896999) (lf 35736342732817)) (node (lf 128654538801323) (lf 136904298930391) (lf 3195205) (lf 128654538801323)) (node (lf 1515577) (lf 123709890896033) (lf 119857237147676) (lf 1515577))) (node (node (lf 114910844559497) (lf 15638143177) (lf 132507057627309) (lf 136354072559706)) (node (lf 123705863905425) (lf 63228026216531) (lf 16711884985) (lf 123705863905425)) (node (lf 4058562945784431820814) (lf 4501428942933745877066) (lf 3211625) (lf 4058562945784431820814)) (node (lf 67624059232299) (lf 827491) (lf 113261375242286) (lf 67624059232299))) (node (node (lf 119309428007061) (lf 1679437) (lf 132507057660081) (lf 1876092)) (node (lf 1324114368224616482) (lf 14832804051) (lf 563017031416119388) (lf 1324114368224616482)) (node (lf 62126769446953) (lf 68725718605853) (lf 113259361976336) (lf 62126769446953)) (node (lf 68723839311925) (lf 128108608413863) (lf 119859250413626) (lf 68723839311925)))) (node (node (node (lf 10268844169) (lf 1679561) (lf 9150634525732254580904) (lf 1015872)) (node (lf 8117414157133615939732) (lf 114363102478478) (lf 68727597867123) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 53332287348809) (lf 3326211) (lf 15637881001)) (node (lf 12685058227) (lf 6376087631) (lf 126454038577176) (lf 12685058227))) (node (node (lf 1215997189231337482) (lf 127008023109831) (lf 129758144512170) (lf 126458199326806)) (node (lf 53328528744465) (lf 132505178595529) (lf 2039929) (lf 53328528744465)) (node (lf 7315267629) (lf 136903762043033) (lf 3342661) (lf 7315267629)) (node (lf 66524816023593) (lf 15101272225) (lf 126454307012636) (lf 66524816023593))) (node (node (lf 7674638256168252850312) (lf 1663051) (lf 7584211023) (lf 126458870415456)) (node (lf 417827) (lf 120410953392339) (lf 8389615723) (lf 417827)) (node (lf 96768768688294) (lf 121510733439179) (lf 3285391) (lf 96768768688294)) (node (lf 4501284809600976371738) (lf 1876195) (lf 11677769774) (lf 4501284809600976371738))) (node (node (lf 972865490711117960) (lf 14027432139) (lf 1990771) (lf 136354877866086)) (node (lf 1384615) (lf 16443449557) (lf 1007735) (lf 1384615)) (node (lf 97318524493969) (lf 123709890978005) (lf 15369109520) (lf 97318524493969)) (node (lf 103916399599773) (lf 1044962122311188646) (lf 126456320278586) (lf 103916399599773)))) (node (node (node (lf 900812294652559497) (lf 1876173) (lf 59930565173291) (lf 123159127523406)) (node (lf 1310874) (lf 53331750412365) (lf 136905641320661) (lf 1310874)) (node (lf 58827831894059) (lf 66526426882073) (lf 3309861) (lf 58827831894059)) (node (lf 16443187381) (lf 53332555800609) (lf 136349643374616) (lf 16443187381))) (node (node (lf 11745239183) (lf 1035945575865450695) (lf 1941613) (lf 136353804124246)) (node (lf 10805813393) (lf 132505178595473) (lf 545000433883349048) (lf 10805813393)) (node (lf 11611234445) (lf 136903761928345) (lf 3162451) (lf 11611234445)) (node (lf 12416524441) (lf 63229100089443) (lf 136349911810076) (lf 12416524441))) (node (node (lf 3422773267) (lf 99740291233316286277107722) (lf 7449960495) (lf 136354475212896)) (node (lf 1482921) (lf 119861130461395) (lf 8255332443) (lf 1482921)) (node (lf 1450033) (lf 120960977617050) (lf 3342711) (lf 1450033)) (node (lf 103366643826858) (lf 1892455) (lf 131953073193006) (lf 103366643826858))) (node (node (lf 1269787) (lf 15906513101) (lf 4501537042520553046066) (lf 136355146301546)) (node (lf 15503581351) (lf 1761367) (lf 974959) (lf 15503581351)) (node (lf 1466419) (lf 121510733389981) (lf 133050571571216) (lf 1466419)) (node (lf 4228341807) (lf 66528037642343) (lf 136351925076026) (lf 4228341807))))) (node (node (node (node (lf 1171593) (lf 292768064666468384) (lf 132506789404873) (lf 15033172032)) (node (lf 14698127515) (lf 52232104501263) (lf 134706483585203) (lf 136355683172466)) (node (lf 7046897705) (lf 118761685926086) (lf 778303) (lf 7046897705)) (node (lf 133603213615283) (lf 1008927827197264028) (lf 102264782405656) (lf 133603213615283))) (node (node (lf 5033385995) (lf 56630687948871) (lf 4501501009324950503466) (lf 133054732320846)) (node (lf 18143888220177) (lf 62128917192781) (lf 8121147507) (lf 18143888220177)) (node (lf 129205167038635) (lf 136903762043093) (lf 3162419) (lf 129205167038635)) (node (lf 1507506) (lf 15101305049) (lf 10469507100) (lf 1507506))) (node (node (lf 13892968591) (lf 15638012103) (lf 132507057873101) (lf 128657491050586)) (node (lf 88521223381137) (lf 132506252353681) (lf 136905641107641) (lf 88521223381137)) (node (lf 1433647) (lf 1794139) (lf 3228003) (lf 1433647)) (node (lf 1116994424494424216) (lf 128658297356515) (lf 102266258800686) (lf 1116994424494424216))) (node (node (lf 116560313385109) (lf 119860593524939) (lf 1974385) (lf 16242221170)) (node (lf 125356406571176) (lf 6241820755) (lf 68727732084829) (lf 125356406571176)) (node (lf 62125695688721) (lf 53332555817037) (lf 95667175669776) (lf 62125695688721)) (node (lf 35738222026781) (lf 4353927054535982366758) (lf 12482797626) (lf 35738222026781)))) (node (node (node (lf 1630351) (lf 680003) (lf 132506789159081) (lf 16107044928)) (node (lf 3394471143134332141588) (lf 4058707078016750108686) (lf 134156727763122) (lf 3394471143134332141588)) (node (lf 12416589993) (lf 1777753) (lf 1974497) (lf 12416589993)) (node (lf 3825639475) (lf 6510338135) (lf 119856968712216) (lf 3825639475))) (node (node (lf 112161730035853) (lf 127008023060679) (lf 130307900137643) (lf 123159664394326)) (node (lf 53328528777233) (lf 132505178595533) (lf 7986896983) (lf 53328528777233)) (node (lf 128655344107691) (lf 123709622509721) (lf 3227973) (lf 128655344107691)) (node (lf 35737953542169) (lf 15101304993) (lf 123155772080156) (lf 35737953542169))) (node (node (lf 114910844690577) (lf 14564270217) (lf 1080994217999302828) (lf 14630748250)) (node (lf 1008894837687255184) (lf 102157552558725185994768402) (lf 136904835801273) (lf 1008894837687255184)) (node (lf 4058562945234340462606) (lf 4501428942933745877018) (lf 3244397) (lf 4058562945234340462606)) (node (lf 4501284810151336230954) (lf 860261) (lf 117659421818926) (lf 4501284810151336230954))) (node (node (lf 119309428072601) (lf 5436448843) (lf 16175145169) (lf 128658296356966)) (node (lf 11745435815) (lf 16443416787) (lf 563017031416119356) (lf 11745435815)) (node (lf 62126769446929) (lf 68725987057749) (lf 117657408552976) (lf 62126769446929)) (node (lf 68723839311917) (lf 127008828350631) (lf 123157785346106) (lf 68723839311917)))) (node (node (node (lf 11342651529) (lf 1745097) (lf 9150666052578913616040) (lf 14362001475)) (node (lf 8117414155484147122316) (lf 114363102445710) (lf 68727329415253) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 66526963769431) (lf 3350935) (lf 15637749897)) (node (lf 12148170901) (lf 6376054863) (lf 128653061865496) (lf 12148170901))) (node (node (lf 1187983) (lf 14430101703) (lf 129758144315562) (lf 128657222615126)) (node (lf 53330676293657) (lf 114912858284177) (lf 66528440393785) (lf 53330676293657)) (node (lf 7315365933) (lf 123709622493337) (lf 3162443) (lf 7315365933)) (node (lf 66524816023577) (lf 15101206689) (lf 128653330300956) (lf 66524816023577))) (node (node (lf 7674638256168252833928) (lf 58829979639883) (lf 7584210991) (lf 128657893703776)) (node (lf 811043) (lf 133605092925651) (lf 8389615707) (lf 811043)) (node (lf 96768768688270) (lf 121510733439131) (lf 3309941) (lf 96768768688270)) (node (lf 103916399648939) (lf 1908965) (lf 15369355310) (lf 103916399648939))) (node (node (lf 972878685320454292) (lf 14832738507) (lf 65428794531939) (lf 15436054630)) (node (lf 15503532199) (lf 16443482325) (lf 1007727) (lf 15503532199)) (node (lf 132503030849705) (lf 123709890977997) (lf 126453501706256) (lf 132503030849705)) (node (lf 103915929829532) (lf 127558852591782) (lf 128655343566906) (lf 103915929829532)))) (node (node (node (lf 1812062219) (lf 1876181) (lf 61030076801099) (lf 15369617486)) (node (lf 10738679950) (lf 53331750412361) (lf 136905641320629) (lf 10738679950)) (node (lf 90068884478223274941366282) (lf 66526963769429) (lf 3326245) (lf 90068884478223274941366282)) (node (lf 16443220149) (lf 436900847076180048) (lf 10201563160) (lf 16443220149))) (node (node (lf 13892722831) (lf 1646665) (lf 68727060930667) (lf 14362312790)) (node (lf 15100813469) (lf 132506252353741) (lf 545000433883217976) (lf 15100813469)) (node (lf 15906218155) (lf 9150593986187843240136) (lf 3277139) (lf 15906218155)) (node (lf 16711622825) (lf 106993846205060452603936802) (lf 10469998620) (lf 16711622825))) (node (node (lf 5570453523) (lf 120410416455883) (lf 7449927759) (lf 15033401440)) (node (lf 1876137) (lf 133055269994707) (lf 8255332411) (lf 1876137)) (node (lf 35737416622125) (lf 120960977551514) (lf 3187075) (lf 35737416622125)) (node (lf 103366643826842) (lf 61029942616163) (lf 133052584837166) (lf 103366643826842))) (node (node (lf 50029725442067) (lf 14027432077) (lf 4501537042520552914994) (lf 15704490090)) (node (lf 1892519) (lf 65426915254355) (lf 974943) (lf 1892519)) (node (lf 63225878454323) (lf 123709890928797) (lf 136349106503696) (lf 63225878454323)) (node (lf 35738222010401) (lf 66527500755017) (lf 12483264570) (lf 35738222010401))))) (node (node (node (node (lf 1368201) (lf 292768064398032928) (lf 132506789404841) (lf 1876032)) (node (lf 120409073885339) (lf 4058707078566841499718) (lf 133605898215603) (lf 16241361010)) (node (lf 11879653543) (lf 14497276114) (lf 549504033107984446) (lf 11879653543)) (node (lf 16308986035) (lf 995415378645057692) (lf 10201071640) (lf 16308986035))) (node (node (lf 112710479126669) (lf 118211393167559) (lf 4501501008774590709802) (lf 136353267253326)) (node (lf 35736342732825) (lf 62128917192777) (lf 8121147495) (lf 35736342732825)) (node (lf 129205167055019) (lf 119311441764505) (lf 3350935) (lf 129205167055019)) (node (lf 1507494) (lf 123709890961569) (lf 113260167282716) (lf 1507494))) (node (node (lf 13892968591) (lf 14564335817) (lf 132507057873069) (lf 131956025983066)) (node (lf 123705863938201) (lf 8855446076609772716176) (lf 16712016089) (lf 123705863938201)) (node (lf 4058562945784431853606) (lf 51133398278171) (lf 3309923) (lf 4058562945784431853606)) (node (lf 1531963) (lf 133056343867619) (lf 11677466670) (lf 1531963))) (node (node (lf 116560313417877) (lf 128656686547147) (lf 16175177961) (lf 16643981413)) (node (lf 1368103) (lf 6241853525) (lf 68727732084797) (lf 1368103)) (node (lf 35737416605713) (lf 68725987057755) (lf 102264245534736) (lf 35737416605713)) (node (lf 68723839311931) (lf 4353927053985891008550) (lf 113262180548666) (lf 68723839311931)))) (node (node (node (lf 1630375) (lf 811075) (lf 136904835670185) (lf 16241279040)) (node (lf 88521223397525) (lf 114363102478534) (lf 133605831098546) (lf 88521223397525)) (node (lf 15637815465) (lf 53332287348821) (lf 16644964576) (lf 15637815465)) (node (lf 7852204085) (lf 6510338127) (lf 123155503644696) (lf 7852204085))) (node (node (lf 1171471) (lf 14430052551) (lf 129207851638955) (lf 14362124374)) (node (lf 53330676293661) (lf 114912858316945) (lf 7986798679) (lf 53330676293661)) (node (lf 128655344124075) (lf 136903762043081) (lf 3260741) (lf 128655344124075)) (node (lf 66524816023605) (lf 15101272273) (lf 10469810204) (lf 66524816023605))) (node (node (lf 6493974569610265067656) (lf 15638012041) (lf 7584211051) (lf 15033213024)) (node (lf 319523) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 319523)) (node (lf 97318524510375) (lf 4501428942933745811482) (lf 3309933) (lf 97318524510375)) (node (lf 4501284810151336230938) (lf 893029) (lf 119858445107246) (lf 4501284810151336230938))) (node (node (lf 119309428007049) (lf 6241755211) (lf 16175145137) (lf 131956831289446)) (node (lf 11745435815) (lf 14295916693) (lf 563017031415988284) (lf 11745435815)) (node (lf 97318524526737) (lf 68725987057741) (lf 119856431841296) (lf 97318524526737)) (node (lf 68723839311901) (lf 127558852821190) (lf 12483076154) (lf 68723839311901)))) (node (node (node (lf 13490135177) (lf 1876169) (lf 1925227) (lf 117661569302606)) (node (lf 8117414157133615890572) (lf 113813011087502) (lf 68727597867061) (lf 8117414157133615890572)) (node (lf 1400875) (lf 53332287348761) (lf 3293455) (lf 1400875)) (node (lf 16443154611) (lf 1843297) (lf 131951596797976) (lf 16443154611))) (node (node (lf 11745239183) (lf 15503843527) (lf 1062978719843958954) (lf 131955757547606)) (node (lf 53330676293649) (lf 132506252353743) (lf 66528305946681) (lf 53330676293649)) (node (lf 11879686315) (lf 136903762026649) (lf 3195211) (lf 11879686315)) (node (lf 12416622745) (lf 1013430876934635680) (lf 131951865233436) (lf 12416622745))) (node (node (lf 5570207763) (lf 50033081278475) (lf 7449960551) (lf 131956428636256)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 8389615675) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 120410684874907) (lf 3342709) (lf 96768768655502)) (node (lf 103916399648923) (lf 1941733) (lf 126455514972206) (lf 103916399648923))) (node (node (lf 972878684850651272) (lf 15906480331) (lf 65428660183091) (lf 131957099724906)) (node (lf 1433767) (lf 16443416725) (lf 1007711) (lf 1433767)) (node (lf 132503030849681) (lf 123709890977949) (lf 128652524994576) (lf 132503030849681)) (node (lf 4362592315) (lf 127008761233574) (lf 131953878499386) (lf 4362592315)))) (node (node (node (lf 2885804043) (lf 125358554317000) (lf 58830516477995) (lf 126457662455886)) (node (lf 1310862) (lf 62128917192783) (lf 134706483601589) (lf 1310862)) (node (lf 90068884532266470469812234) (lf 66526963769417) (lf 3162407) (lf 90068884532266470469812234)) (node (lf 12416606375) (lf 436900847076180000) (lf 10469269532) (lf 12416606375))) (node (node (lf 113811198713999) (lf 3837319128084159971336) (lf 68726792478797) (lf 123159932829786)) (node (lf 10805780625) (lf 132505178579089) (lf 545000433077911608) (lf 10805780625)) (node (lf 12685025453) (lf 8265118743802991411352) (lf 3342675) (lf 12685025453)) (node (lf 16711622809) (lf 106994141352965631956762658) (lf 11677319203) (lf 16711622809))) (node (node (lf 15944596496403) (lf 129206509478091) (lf 7449927727) (lf 15436914790)) (node (lf 1482925) (lf 133055538430163) (lf 8255266907) (lf 1482925)) (node (lf 35737416622121) (lf 990912328639266970) (lf 3219847) (lf 35737416622121)) (node (lf 103366643761306) (lf 65427854647335) (lf 136351119769646) (lf 103366643761306))) (node (node (lf 50029725442059) (lf 15906611405) (lf 4501537041969656250418) (lf 133057014022256)) (node (lf 1384489) (lf 4353854988144777773126) (lf 974911) (lf 1384489)) (node (lf 11289920812058490978322) (lf 123709890863261) (lf 9664692240) (lf 11289920812058490978322)) (node (lf 35737953509409) (lf 66527500754985) (lf 13825065024) (lf 35737953509409))))) (node (node (node (node (lf 1630345) (lf 292766964886405152) (lf 136904835915977) (lf 15435874368)) (node (lf 14698373275) (lf 4058707078566841499662) (lf 134156727894226) (lf 16644014200)) (node (lf 12416524455) (lf 14497276102) (lf 2040049) (lf 12416524455)) (node (lf 133053390684339) (lf 1008927826794610844) (lf 113259898847256) (lf 133053390684339))) (node (node (lf 112711552966797) (lf 127007486189767) (lf 130307900334283) (lf 13825441870)) (node (lf 53328528777241) (lf 62128917192721) (lf 8121147479) (lf 53328528777241)) (node (lf 102266259734699) (lf 123709622509769) (lf 3178821) (lf 102266259734699)) (node (lf 1458342) (lf 15101305041) (lf 117658213859356) (lf 1458342))) (node (node (lf 2951695242168969052168) (lf 15638077641) (lf 130307900154029) (lf 133055537627226)) (node (lf 123705863938193) (lf 1728595) (lf 16712016057) (lf 123705863938193)) (node (lf 4058562945784431853582) (lf 52232909905995) (lf 3342691) (lf 4058562945784431853582)) (node (lf 33539064422427) (lf 133056612303075) (lf 11677491246) (lf 33539064422427))) (node (node (lf 48932092846089) (lf 128657491853515) (lf 16175177905) (lf 16644874360)) (node (lf 1324083581899038754) (lf 14564368595) (lf 68727731888189) (lf 1324083581899038754)) (node (lf 62126769446957) (lf 53332555816989) (lf 9664200720) (lf 62126769446957)) (node (lf 68723570860061) (lf 128108608643239) (lf 117660227125306) (lf 68723570860061)))) (node (node (node (lf 108862792384648) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 16643981376)) (node (lf 121506840682651) (lf 936862535504150670) (lf 2007157) (lf 121506840682651)) (node (lf 12416524425) (lf 66526426882133) (lf 3293443) (lf 12416524425)) (node (lf 12416622771) (lf 6376087639) (lf 15369175064) (lf 12416622771))) (node (node (lf 43433863553039) (lf 15503794375) (lf 129758144512202) (lf 15369683030)) (node (lf 35736342700049) (lf 123709085573321) (lf 13798705064518622167126) (lf 35736342700049)) (node (lf 1417261) (lf 119311441666201) (lf 3293509) (lf 1417261)) (node (lf 35737953443865) (lf 123709622460577) (lf 15369207836) (lf 35737953443865))) (node (node (lf 7674638256168252850316) (lf 8560262142083443769480) (lf 7584211047) (lf 15369764960)) (node (lf 352291) (lf 102158438020455122562727954) (lf 8389615731) (lf 352291)) (node (lf 792729753094504590) (lf 4501428942383386017818) (lf 3211631) (lf 792729753094504590)) (node (lf 4501284810151336165402) (lf 958565) (lf 123156980039726) (lf 4501284810151336165402))) (node (node (lf 828750302635262088) (lf 6241787981) (lf 1085497268139327664) (lf 133056342933606)) (node (lf 127005338443943) (lf 14832836821) (lf 563017030879117372) (lf 127005338443943)) (node (lf 132503030849709) (lf 68725987057693) (lf 123154966773776) (lf 132503030849709)) (node (lf 103916399665309) (lf 127558852821158) (lf 15369453626) (lf 103916399665309)))) (node (node (node (lf 110511187435657) (lf 1745101) (lf 61030211084387) (lf 119860592590926)) (node (lf 10805797007) (lf 1712209) (lf 112434528969722038816768052) (lf 10805797007)) (node (lf 32438747504683) (lf 66526426882121) (lf 3178789) (lf 32438747504683)) (node (lf 12685090997) (lf 53332555800657) (lf 133051108442136) (lf 12685090997))) (node (node (lf 13892722831) (lf 15503909063) (lf 129207784521898) (lf 133055269191766)) (node (lf 10805813401) (lf 123709085573265) (lf 545000433883349080) (lf 10805813401)) (node (lf 12684992683) (lf 123709622395033) (lf 3244363) (lf 12684992683)) (node (lf 16711622837) (lf 1859683) (lf 133051376877596) (lf 16711622837))) (node (node (lf 5570224147) (lf 99740291179273090748661770) (lf 7449960527) (lf 133055940280416)) (node (lf 1417385) (lf 133605361377491) (lf 8255332459) (lf 1417385)) (node (lf 96218677297294) (lf 120960977617098) (lf 3252619) (lf 96218677297294)) (node (lf 102816351084699) (lf 2007269) (lf 128654538260526) (lf 102816351084699))) (node (node (lf 972878685320454280) (lf 14832771277) (lf 4501537042520553046098) (lf 133056611369066)) (node (lf 15503581351) (lf 9003002018649834406036) (lf 1007679) (lf 15503581351)) (node (lf 1080961228892078224) (lf 121510733455517) (lf 131951059927056) (lf 1080961228892078224)) (node (lf 4362592303) (lf 1908841) (lf 133053390143546) (lf 4362592303)))) (node (node (node (lf 5033287691) (lf 1630279) (lf 4501501009324950700106) (lf 128656685744206)) (node (lf 1261710) (lf 53331750412305) (lf 1103514964915290292) (lf 1261710)) (node (lf 102816082665643) (lf 66526963769369) (lf 3260711) (lf 102816082665643)) (node (lf 12349489318) (lf 436900847076114464) (lf 95667980976156) (lf 12349489318))) (node (node (lf 1433743) (lf 14027399367) (lf 68727060930605) (lf 15369715802)) (node (lf 15100813465) (lf 123709085524113) (lf 16712114409) (lf 15100813465)) (node (lf 15906250925) (lf 9150593986187843141784) (lf 3318163) (lf 15906250925)) (node (lf 136901614280857) (lf 106994141370980030466244642) (lf 12482723875) (lf 136901614280857))) (node (node (lf 99516339658901) (lf 129207314784459) (lf 7449731119) (lf 15705350250)) (node (lf 1876141) (lf 1744981) (lf 8255266875) (lf 1876141)) (node (lf 35737416622097) (lf 120410617757850) (lf 83572547584016) (lf 35737416622097)) (node (lf 102816283967642) (lf 4353927054535982596166) (lf 11677958190) (lf 102816283967642))) (node (node (lf 50031738724379) (lf 1695823) (lf 134706483716307) (lf 136355548954736)) (node (lf 3825541159) (lf 4353854988144777674774) (lf 909407) (lf 3825541159)) (node (lf 12550840499) (lf 1008927827197329612) (lf 85772107743256) (lf 12550840499)) (node (lf 292768064666533936) (lf 108807456308923179341512744) (lf 14362001472) (lf 292768064666533936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1712344c2d70605 0x159a345c16302d6 0x1a2e345856302c2 0xa12346c4510509) (w 0x1a3e14e8451071a 0x1a4622784510c39 0xa42349c2450439 0xf7a34ac295047e)) (q (w 0x114c2ea4697894a 0x11742ec46998cda 0x81234cc699089e 0xab4148469b82be) (w 0x76a34fc03d0d3b 0xf041f646a180f2 0x173c09285ea8d47 0x872352c1f703ea))) (q (q (w 0x129425b432f865e 0x6cc10246a787f2 0x19b415385728d53 0x1ab600482928d57) (w 0xd5a357c44f0a09 0x42420946b184c2 0x1ad616b83568d67 0xa4c35bc2710d25)) (q (w 0xab4159821c8d73 0x1af610f82fc8d77 0x3d435fc12502ad 0x1b0e0c281a28d83) (w 0xe82362c0f50349 0x6140ec46c7852e 0x1b2e0b082048d93 0x12ea366c1e30b69)))) (q (q (q (w 0xc4c35346cf8626 0x1b4e1fb84b68da3 0x1b5615380b10741 0x18c236bc1f90b89) (w 0x19b236cc4a5094e 0x18a236dc44d08aa 0x18e236ec3890716 0x1b7e36c8671095a)) (q (w 0x1b74315838f0c79 0x177425385ca8dbb 0x1ae635c82948dc3 0x170a371c119028d) (w 0xfca372c1f703ea 0xadc14946e781f2 0x1bae060809c8dd3 0x5f428b855b0a45))) (q (q (w 0xbc4243417d81aa 0x1042291c2d3060a 0x7fa1f4c24307d2 0x66425046ed83ca) (w 0x1bc60b081448ddf 0x12f2379c3f907c5 0x1bde25286f587f2 0x16ca350c1e10d41)) (q (w 0x1be62d485a504c2 0xfba37dc2e70d6d 0x11404d46fd81ee 0x1c060fa82028dff) (w 0x1c0e2f484d30bf5 0x146c10785130a61 0x1c16157821c8a63 0x1c12383c2310519))))) (q (q (q (q (w 0xc94197470586e6 0x17340228616864b 0xe441c98628865f 0xe341c9862a8e13) (w 0x180c1c585fe8e17 0x172c1c585ce8e1b 0x1c46154821c8e1f 0x1c4e32783890c7d)) (q (w 0x1c5631d84a70d0d 0x196238bc0f7034d 0x54a38cc62b094e 0x133c276471b808a) (w 0x1c7e31780e28e3b 0x38a390c527041d 0x129c2fc47238cd2 0x144c28d47258bce))) (q (q (w 0xf5c244451381aa 0x1c9e043809e8a37 0x1ca62f5838b0bcd 0x27a395c12502a1) (w 0x128c306472d808a 0x12ac306472f8c1e 0xf0421847318bfe 0x1cd61c5839e8e67)) (q (w 0xd2a39bc2310525 0x10042ec47398592 0x3dc0ab473b8baa 0x7940f185ba8e7b) (w 0x1d0626785048e7f 0x1d0e2f881e30b61 0x142c30783f90c15 0x7b42ef47458a12)))) (q (q (q (w 0x117c2fe47478b3e 0x18c23a5c5c50e93 0x1923a6c61508b6 0xf5c243474f8326) (w 0x113c33a475187a2 0x12a431b475388aa 0x9c41624755895a 0x1d5e1498295048a)) (q (w 0x1d6633a84590bb1 0x1d64229844d0bad 0x172c18985dc8eb3 0x196c1b4863c8eb7) (w 0x504219475d8b56 0x85c162475f826e 0x124425d47618426 0x1d9611a82928ec7))) (q (q (w 0x73a3b3c1ed0401 0x2623b4c1e70232 0x10ec274476b816e 0x63c0cb81da8edb) (w 0x13fc08c814a8edf 0xe4431e414b8a06 0x10ec27747718c32 0x1dd6248847a8ee7)) (q (w 0x17723bbc1350255 0x188a3bcc5f90232 0x18923bdc657071a 0x196a3bec659071a) (w 0x185a3bfc627071a 0x1dc63b88389071a 0x13a23c0c2b10439 0xf441e2478386c2)))))) (q (q (q (q (q (w 0x1e16020809c878b 0x18523c3c2610529 0x8023c4c6190716 0x1e36281878b83c6) (w 0xd5a385c70b0f11 0x13fc0a3478985aa 0xe342f5478f8a06 0x1043b847918bca)) (q (w 0x19441c6861c8f27 0x14e62ad85388f2b 0x156c29947978a4e 0x1e6624886268a67) (w 0x1712382c3710e09 0x57c2bb479b808a 0x50c0b0879d8bb2 0x1e76345879c8f3f))) (q (q (w 0x5223d0c0410529 0x11401d879b0d16 0x17f428184ff005a 0x142c30585ff0726) (w 0xecc149479b8e1a 0x1e6c006809d0f47 0xe4c2fe870d01ca 0x1adc356479b8bfe)) (q (w 0x34183830905ce 0x27a35bc6050f36 0x1e961c8860106aa 0xc243d286b70bf9) (w 0xa543cd8009001a 0x27235bc00d0012 0xe3430187a58762 0x3418386b70bfa)))) (q (q (q (w 0x26235bc79b0012 0xdcc1ad479b8762 0x1ea61b9821c8f4f 0x168a3d5c37306ad) (w 0xfe425c47ad83ce 0x1ec600683088f5f 0xa423d9c2ef0439 0x1042fe47b5808a)) (q (w 0x1ee61d9809c8f6f 0xc123ddc00d060d 0x1bec18347bd8482 0x1efe18485fe8df7) (w 0x1f0619083270439 0xc223e1c1a90349 0x8cc3d147c58466 0xe242ff8603013a))) (q (q (w 0x1f1e0438601071e 0x1f2604e80bb0111 0x1f2e30083890c06 0xc643e186f70c0d) (w 0x182c1498585046a 0x142c1d980bf0c1e 0x1f142ff870d0a12 0x1f2c1aa86b7013a)) (q (w 0xd5418247c78f8e 0x18042ff809d0762 0xe341c883930c06 0x1f1e04f87c70bfa) (w 0x1f1a3e5c179034d 0x35c0e147cd8082 0xc1c1aa879a8f9f 0x18041c686030612))))) (q (q (q (q (w 0x17f41c985ff0722 0x1d8c30847cd8f9a 0x1f4e13983588fa3 0x1f1e3e3800b0f99) (w 0xca430787c30fa1 0xb5c30683070616 0x1f3618486b709f6 0x17f43e8c7b70529)) (q (w 0x1f342ff83930fab 0xe343ea47cd8f8e 0x1f363e387cd0c06 0xe442fe87c70fa1) (w 0xa423e6c7cd0c02 0x1f343e387d18016 0x1f5e3e383568fab 0x184424887c30971))) (q (q (w 0x183428487450c1e 0x1adc27d87d705ae 0x1f3430082370c0e 0x1f542fe83930bfe) (w 0x1ea61b887a88d6f 0xe4c2ff822d0d6e 0x1f3430287d50bfa 0xeac04c46b78c02)) (q (w 0x17f43db82908fab 0x1ade3e386b70722 0x1ee23e3c17702a9 0x1ade3e686b70016) (w 0x180c1c682330bf9 0x1ade35b870d0f9a 0x107a386c5090c05 0xabc38847cd876e)))) (q (q (q (w 0x1c460228294855f 0x1f5e30d83910c7d 0x19223ecc19b0941 0x162a3edc6250722) (w 0x69a3eec5870722 0xe3c30a47df830a 0x5223f0c7090c2e 0x6140ef47e382c6)) (q (w 0x14c629880d48fcb 0x1f9e2b583930ad1 0x1fa62e483930b95 0x1fae31a83930c41) (w 0x1fb6314807f0b4d 0x1fbe2e5838f0b99 0x1fc62c4838f0b15 0xf0a3f9c36909dd))) (q (q (w 0xe3432943c387a2 0xe342e747f58c3e 0x85c1c147f78b92 0xa9c1d043818702) (w 0x1fee16b83048ff3 0x121a3fec325060d 0xb541ac87ff85e6 0x200e0f187009003)) (q (w 0xabc402c2610519 0x175411185c9100f 0x202610f85d30782 0x1e723dec7bd0611) (w 0xd7a405c15902a6 0x61424647d38fa6 0xfae1f583c4901b 0x1412407c4a30a09))))))) (q (q (q (q (q (q (w 0x9941ab48118712 0x205604381da9027 0x21c1af842d03bd 0x114414e8286902f) (w 0x113421d841e9033 0xccc10e481b89a2 0x7ec25d481d866e 0x94c212481f873a)) (q (w 0x6540cd81d89043 0x87416882628337 0x14c001804e9047 0x14e1188308809f) (w 0x209626983650699 0x12f23e8c7d10519 0x129428248278366 0x1712415c5d51053))) (q (q (w 0x2f404e482d904e 0x96c34e482f8076 0x20c60c284888d3b 0x1732419c0830135) (w 0x134c2ed883585ae 0x11142094837899e 0x20e624e849901c6 0xf7a41dc29f050d)) (q (w 0x20f629f8545077e 0x177a41fc3670739 0x10141f7484189a6 0xc7c1ce484381e6) (w 0x211e1b2839c908b 0x13a2424c29f0741 0xdbc1ce484b86ca 0x213e1b285de909b)))) (q (q (q (w 0x2146247884b0bbd 0x214e07881b90349 0x1412428c84110a1 0x210c225485589aa) (w 0x341f7485781c6 0x20e442dc3ed10b3 0x121c24e885701ae 0x103a24ec2170782)) (q (w 0x176241cc44b01ae 0x217628588578d4e 0x1a6442fc3f90d2d 0x10e442548618bb2) (w 0x218e2ef84d3091e 0x802430c8610ba9 0xe7a432c1e50166 0x142c4304867852e))) (q (q (w 0x21ae1b2839a90d3 0x1412436c4d30a09 0x173a437c5c50dca 0x61443748718a12) (w 0xf7a43ac4d310e7 0x4ec21b8877876e 0x174c2ec844b07f2 0x116c2858879842e)) (q (w 0xedc430487b8b92 0x217642e85d490fb 0x173a43fc6e50b89 0x215c2ea488190ba) (w 0x220e191830490af 0xd941ce80a10139 0xc1400587c10b9e 0xe2410b85d30612))))) (q (q (q (q (w 0xc143e085cf0616 0x2172442c2170ba6 0x173c24c85dd091e 0x2cc1ce485d90c6) (w 0x22262c085c5110f 0x1114286488b866a 0xcfc446c85301c6 0x222e2e785d31116)) (q (w 0x1604447c1bd0999 0x171406b8887081e 0x22462e985070896 0x222c448888d1111) (w 0x173c1b282170ba6 0x122c0c085cd0fde 0x22262e6888510ba 0x1774430821f0f41))) (q (q (w 0x1722445c5090a16 0x222c2ee88610446 0xedc44485090a16 0x22142e5885d090e) (w 0xe6a42ec5d50b9a 0x222e3e88889852e 0x6f426684651071 0xc5424c858108cb)) (q (w 0x172c10b85d30eb6 0x21ea41cc30b110a 0x12e243dc5c90446 0xa5400180750352) (w 0x176443c83f9043e 0x177417a848f0a16 0xc642c0887b0932 0xc2c25684990bba)))) (q (q (q (w 0x21e4439848a90f3 0x12b442e88390b9e 0x175444285cb0fde 0x1d6a41cc5cd09a6) (w 0x1f14435885d8a0e 0x1f4414b82b50b9e 0x13fc34c845b0b92 0x177c2e685d51072)) (q (w 0x134c247884a9073 0x123c42888809097 0x21ca43cc4990bba 0x173c43dc50b0d32) (w 0x1fbc26988790eb6 0x126418286df0bbe 0x109c243848d05e2 0x20e621c85cd1072))) (q (q (w 0x167c2e280ad0739 0x119243cc5cf0716 0x1d6c18a85810ba6 0x173c18285cb10f2) (w 0xddc1b882ef05e6 0x20e410b835706c2 0x21e642a85c288cb 0x6142e186e510a9)) (q (w 0x1b7c2ef87e90b8a 0xbc424c845b060a 0x984243848d0b92 0x175441c8465084e) (w 0xad615a87d0884f 0x170a232c1d7024d 0x1274213483983b2 0x123c27444278ba6)))))) (q (q (q (q (q (w 0x215601d8562893b 0x2206182830b0735 0x22162e4829d0712 0x22142e584ad10dd) (w 0x17542ec81850fa2 0xd941c484d30d32 0x21bc24e848a90df 0x110c13c82750872)) (q (w 0x8742ef836509a6 0x21ca24ec5d3084e 0x175428485dd094a 0xe442ef84d30d32) (w 0x12742e787d10b92 0x87413a844304f2 0x68a437c4270ba6 0x122c28488858dde))) (q (q (w 0x173c2e9842710de 0xd5c2e6449d893a 0x87413e8275093a 0xe6a24ec5d3084e) (w 0x22363ad886f853a 0x1284448c40910b5 0x121c246819501c6 0x874223849d0782)) (q (w 0x72a213c5d3084e 0x17140fa849d83ca 0x61421b85c3022a 0x224e2138179090a) (w 0x20e60f081e51071 0x212c244842909de 0x134c1b288930b8a 0x692214c4390bbe)))) (q (q (q (w 0x224e183884b801a 0xbf2214c4290b9d 0xe2444448958446 0x22542e4489786ca) (w 0x61437248998fa2 0x134c1b283489137 0xe2421482510bbe 0x10a62e78427058e)) (q (w 0x1d244ec38b05f9 0x49c009808500ca 0x126c21b80e30382 0xc2c13e835b08fe) (w 0x88c44e83150b02 0x9d422387d10b92 0x174c16a821d04f2 0x172c16385d5095a))) (q (q (w 0x109c21485cd05ae 0x1604185888f0b9e 0xefc1ef83f7062a 0x83c297853f0a8a) (w 0xb1c44e8311061a 0x16f423884150b8e 0x1f442e482230ba2 0x173c13a827904d2)) (q (w 0xb5410e84430d32 0xb5c2e584ad0ba6 0x175421384290b9a 0x223c3ad8898911f) (w 0x12b41c5827504f2 0xb5c16a85cb043a 0x174c2e784290b9a 0x10a62ea8427058e))))) (q (q (q (q (w 0x10a2447c2fd0b95 0x20b42c048998a12 0x1602416c30b0656 0x1eec0d340c98192) (w 0x141443f889d830a 0x17241c8882d0d32 0xb5c41b85cd0fa2 0x17542ec83f9094a)) (q (w 0x15042ad8526905b 0x129417e4527841e 0x20f429748378446 0x20dc18b830f041e) (w 0x1f442e487e90446 0x9e42ef882d0b96 0x16f42e3826904ea 0xb1c20a84710ba2))) (q (q (w 0x1a642528429084e 0x22642ee85d907f2 0x9441a4430f8baa 0x171436486e4862f) (w 0x112c282813b0282 0x12942ef85d309a6 0xb5416985cd0fde 0x174c34c830f043a)) (q (w 0x175444c85dd084e 0xa12187c4290a16 0x42c0d2442984a2 0x20de3ad839c905b) (w 0x1c1c1b2886f0b91 0x173413a82790bbe 0x174c16982d7043a 0x20f627d830f084e)))) (q (q (q (w 0x10da44cc2eb05b1 0x227e1a4813b04a2 0xb64450c2170896 0xb1c2e9834306ca) (w 0x1f7a451c4fb09e2 0x10dc09388a581f6 0xb5410e8275088e 0x228c2ef48a78782)) (q (w 0x174c41e88a70b9a 0x176418783c1084e 0x228e27d839e907b 0x158c454c0330139) (w 0x228c455c0a1016a 0x1c1c2e4829d0b8a 0xb4c10e827504f2 0xc3c21385d30b96))) (q (q (w 0x111c07148a386ca 0x22b6175849b043a 0x604204889f01c5 0x6f444c8489099a) (w 0x228c17c83150b02 0xb1c2e9834306ca 0x13c418783c1084e 0x229a44cc30b09f6)) (q (w 0x227e18784270ba6 0x176441e88990bbd 0x10da41ec89f0b9a 0x20f44384899824e) (w 0x227e07983ee907b 0x111c21b846506b5 0xb5410e827504fa 0x14ac10744658782)))))))) (q (q (q (q (q (q (q (w 0x228e44d85048a57 0x1c1c2e4845110e5 0x87416c827504f2 0xe242698343061e) (w 0x228421385d30bbe 0xe241b288630912 0x176418783c1058e 0x109c2ef84d3107a)) (q (w 0x22b241ec8710ba6 0x173423284891122 0xf0421385d3107a 0x104c42d483d861e) (w 0x8d41f6486381ae 0x229e11a83f49143 0x1ace1f686b307e9 0x8dc1a182d9084d))) (q (q (w 0xc3c2e983c10d66 0x218c22548ad907a 0x174c1e088ad042e 0x2162456c83d061e) (w 0x122425080d90826 0x22b42e682d508ca 0x109c2e9883d0d66 0xfd2232c30f0782)) (q (w 0xf0411a883d8d5a 0x60c131889890b3 0xf0442d840501c6 0x173c3ad88968307) (w 0x60c2ef850b10b2 0xbac2e684890a0e 0x110c10e82d505a6 0x109c2e98465088a)))) (q (q (q (w 0xd2a0c1c30f0782 0xa74440430f80f2 0x109e1c4886a880b 0x109a232c0b30741) (w 0x2d42e24427853a 0x21ae1c4886c90b3 0xc2c2ec84270b91 0x109e3e285df060a)) (q (w 0x1f142e487f70809 0x173412f835706c2 0x174c10e8395084e 0x68a202c8710bb2) (w 0x2d42b144278986 0xe2c1cd48818b8a 0x9743e84897853a 0x22b610e82af1133))) (q (q (w 0x1eaa457c6990a09 0x2d439a47ab84be 0xa5c15685630b8a 0x1cd62e5825d0fa2) (w 0x21fa458c109081d 0x6f40d188b3830a 0x141444b83150b02 0x176434c87350b92)) (q (w 0x172c1c585d5095a 0x21fa39ac4d306ca 0x174c10e87d3010e 0x135404385c2916b) (w 0x12b434c88b50a0a 0x1f4c2e5838b0baa 0x1cd42e685d3043a 0x21c420285d3043a))))) (q (q (q (q (w 0x14bc10744058bbe 0x21c612f83568e6b 0x128245ac1b30b01 0x22de243848d032a) (w 0xedc45cc8610bb9 0xc2245dc5d3116e 0x22ee20288bb043e 0x21bc2e4825d1115)) (q (w 0x172c1c7875b06ca 0x172411186969117 0x87444585cf115a 0x17642ee83f90d32) (w 0x101445b83b70baa 0x1a5e45d85cb0ba6 0x173c2e487e91119 0xd8413b83730fa2))) (q (q (w 0x1a5c2e6825f06ae 0x17642e9821d1176 0x2941004405880a 0x10142ef46978366) (w 0x614442848a880b 0x222e2838404910b 0x1f4242ac0b510a9 0x174c10e825d0556)) (q (w 0x116c408488d880a 0x204444286e49023 0x173c44685c90b8a 0x17542ee84a509a6) (w 0x101428585d31116 0xc2c1ce48858bbe 0x167c0568361060a 0xd5c1b985cf06f2)))) (q (q (q (w 0x22142e6825f0b8a 0x1f143fb85d3043a 0x87412f835706e6 0x222e44285cd0ba6) (w 0x20da3cbc797041d 0x2b444587d10fd2 0xdcc2cf85cf0b8a 0xd5c1b0837904ee)) (q (w 0x22142e6850704be 0x10162e9821d080a 0x21d242cc859073d 0x1fbc28385df0d32) (w 0x17542e584ad0686 0x101424c848b1106 0xd7c0eb887890eb 0x88c34748798866))) (q (q (w 0x94413085c9110b 0x226c2ef88791117 0xe2c25684990916 0x1a642e288830b96) (w 0x142428385cf0bb2 0x17540c188750b9a 0x1fc1a64875880a 0xd9444b488389c2)) (q (w 0x225e18c84b6911b 0x1fa445dc3210609 0x226c40848bd8fee 0x88c43485cf0b8a) (w 0x172c2ea85dd094a 0x129443d481189a6 0x262434c4d30baa 0x4540e5487b8102)))))) (q (q (q (q (q (w 0x23c04f48bf8866 0x17241c18041013a 0x167c05688468707 0x2cc42348c18b8a) (w 0x230403085811187 0x1d6c2e2838305ee 0x85c40888690b9e 0xd0c43a85dd080a)) (q (w 0x177c24383b70916 0xe0e131842e85ef 0x2fc0d380090139 0x230444b85809183) (w 0x142c2ec83f910d2 0x175443a85dd094a 0x13b244bc5df091e 0x14fc2a684410266))) (q (q (w 0xa6c14c820f0a5e 0x171c2e4888d0736 0xd9426984150ba2 0x27c05b80888a5f) (w 0x20342c0804100e6 0x12ec0d485c50366 0x123c1a184a50902 0x22360d481a28903)) (q (w 0x214429784810976 0x177c44b85cf0eb6 0xb7c17b848f05ea 0x21d42ee84a5080a) (w 0x1d5a16fc5cb0baa 0x2d442342f78082 0xcfc2e2882f0ac6 0x20442e488690b9e)))) (q (q (q (w 0xedc2ef830b0bba 0xb7c17884870916 0x101216fc875080a 0x230c2e2433f9176) (w 0xc1418583250b02 0x173c20282170ba6 0xb7e2ef82df067e 0x141426a81850b85)) (q (w 0x170a19fc4a508b6 0x1d1c27981d7117e 0xddc219887906be 0xcfc2e486b104c2) (w 0x5e42ef85c51136 0x129420281830916 0x17342ea88750bba 0x3042b1448185be))) (q (q (w 0x204604386e48a5f 0x123426a88170b85 0x1774252833f0a0a 0x175422d85df10ea) (w 0xb7c2e685c51022 0xbcc1ac86b10b92 0xb7c2e684050902 0xcfe177830485bf)) (q (w 0xe2c35883710b9d 0x1f14240c5cb0fde 0xb7e20282df117a 0x72a202c361073d) (w 0xdc4358485182f2 0x21d6445835e90d3 0xd640eb8863024d 0x1264359823504c6))))) (q (q (q (q (w 0x1234243821705e6 0x22da431c5d30a16 0x10bc2e988630a12 0x60c16f87330782) (w 0x216c3ad86d290c7 0x123c18285dd0dc2 0x173c243849905e2 0x21e611883028da7)) (q (w 0x218c16f83c10da5 0x1acc10f868e8da7 0x222e2e485d90ba6 0x121c44584bf10b5) (w 0x222c28388b69117 0x173c369821d04ba 0x10bc12885d310c6 0xb7e0c182df0782))) (q (q (w 0x69a369c1b30401 0x87c1444863801a 0x160418c88269117 0x17642e283f91182) (w 0x12b4284850b0bba 0x225e2ea88b3104f 0x172c256850b115d 0x173426987ef0baa)) (q (w 0x225e2e588970bbe 0xfa224fc3d7093d 0xf5c37743e987a6 0x12861eb84a08ddf) (w 0x104a207c3d3081d 0xf54225441387a6 0x10461e984108897 0x46a3ecc2f30fb1)))) (q (q (q (w 0xf2c1ff411b819e 0x966104825887ff 0x472104c20904ad 0xf3c24b40cf819e) (w 0x39e06680e6823b 0xb3a12bc3cd0881 0x82c16542cf8416 0xb3610582cc8597)) (q (w 0xef2066c0cd01d1 0x34c1dd40e981a6 0x34e06983be8777 0x1bb21dec3891049) (w 0x3440be43bf83ea 0x5f626a876881a3 0xe821e6c4d30691 0xe244234441871a))) (q (q (w 0x1bb622783de892f 0x21923b4c3890695 0x143c000482583ea 0x628880008a1f) (w 0x352288c51701a9 0x14a410740d58a32 0x83e296820e8a2f 0x12ba230c54f08c1)) (q (w 0x156c2a044af8ab2 0x14762ad851c8a33 0x145a294c55d0a69 0x155c2a145178aba) (w 0x14ae2ab852a8a5b 0x83a28fc5510a3d 0x14fc28a420f8aa2 0x143e29f850e8a2b))))))) (q (q (q (q (q (q (w 0x148229ac53f0e69 0x149400045218a4a 0x3a610680e88003 0x34a1ddc20d0775) (w 0xf2407440d3841a 0x8361e483ba81d3 0xf1a069c3c901a5 0x4241f443bb87a2)) (q (w 0xf1e1eb87d88213 0x20620bec1f902f9 0xb5444b43c9871a 0x174c16f821d05a6) (w 0x226c41385ca87d3 0x1e9418345258b8a 0x14940d3800d0012 0x14962ea85c51136))) (q (q (w 0x116c15d88990b91 0x226215dc5d50d32 0x14fe1c885c90552 0x20aa2a0c21f0519) (w 0x14fc29282bb09a6 0xfa428485df0bba 0x142445c42bb8b9a 0x97c21783b70a16)) (q (w 0x97c2e5842f1012 0xb7c0c182bb05ae 0x1aca15dc3e9042e 0x98c28582350a12) (w 0xb621f4c21d05aa 0x1424359853f846e 0xfa410b825f0a16 0xf0421782df0ba6)))) (q (q (q (w 0x141215dc2bb0306 0x148c3f743e988aa 0x177444d84a50a0a 0xf0c284848d0b8a) (w 0x174c10e85d508aa 0xaec2eb85cd09ba 0x12b443984888a47 0xb4c17585cb0fde)) (q (w 0xf0c2e684dd0a46 0xaec2eb85d508aa 0x732291c5d3043a 0x21c04185c30e7e) (w 0x177c26885c51136 0x2004246807902f2 0x174c10e852305aa 0x148e15d85d70786))) (q (q (w 0x14122a1c009034d 0x94c1a4454f89ba 0xfec1fe85308aa3 0x76406e81288a63) (w 0x4a22abc3c70942 0x15660ef81db026e 0x156e27686a10695 0x1c020e3c1c70845)) (q (w 0x8cc149455d83ca 0x1fbc2e482a90082 0x177429288290722 0x11542e684dd0a12) (w 0x148c15d85d70baa 0x1fa440885048a4b 0xdcc13882a906b6 0x1b92350c4a50b8a))))) (q (q (q (q (w 0x1cd6408889b0ab2 0x14123ecc25b0fa1 0x1a8439a87d90fd2 0x177426882d7094a) (w 0x14242e285df116e 0x174c29182170a4a 0x175c2ea84550786 0x134428245238576)) (q (w 0x1a8617487fe8a4b 0x1ffe24482eb0919 0x153a40cc2531035 0x1d64282454f88ae) (w 0x20ae22b8504904f 0x1412423c2670519 0x206c2ec48658dc2 0x204c2e648738bae))) (q (q (w 0x17243f4839105a6 0xb5416987ee912f 0x22ee3a384ee9173 0x10ec268836106f6) (w 0x206c2ef48bd8bbe 0x1ffa45fc5d90bae 0x22fc1db88c19146 0x13443ac85c50dc2)) (q (w 0xc1445fc5d70bbe 0x142440985cd04a6 0x142c2ec85c9117a 0x175c2e9821d0b8a) (w 0xedc40d48c38576 0x231e2eb85d9118b 0x173437082531182 0x1d6428482d505a6)))) (q (q (q (w 0x142c2e485df09a2 0x230615d85d70b8a 0x17341908253117d 0x22f446088131186) (w 0x87415d85d70b92 0x17642e285090ba6 0x45441c48138a16 0x123c268842109d6)) (q (w 0x226c246848b076e 0x177c21d87590b8a 0x141441cc5d90bae 0x177c26888790dc2) (w 0x142428587590bae 0x1b84451848a917f 0x171445f832105e2 0x177c26885090eb2))) (q (q (w 0xa52451c50b0bae 0x231c12888bf846a 0x142c44d87ff0082 0x80a460c5df0b8a) (w 0x1412461c68b0e8e 0x228c16986e11182 0x174c10e85231026 0x177c26885090eb2)) (q (w 0x204e28582bb0bae 0x225e2eb88bd112d 0xbbc1b888790fdd 0x22f646286b29147) (w 0x1fbc1ab8251046a 0x177c28485230ba6 0x142c2ec82bb0bae 0x230419088789183)))))) (q (q (q (q (q (w 0x204c45c88971146 0xaec28585c50bb2 0x204e2e9821d0a46 0xf3243cc1e70fe5) (w 0xd842ab848b058e 0x155e40982170576 0x107c10f83b70d65 0x81a20fc297050a)) (q (w 0x160434587470366 0x225e05f80c10176 0x107c1da88a38142 0x13742e982530aae) (w 0x14242ee88b30a02 0x176421d85c50dca 0xaec2eb85230a16 0x1cde02087368aaf))) (q (q (w 0x1724154883905b2 0x148c15d850b0aae 0x155e1a18813042e 0x13741b0837d1175) (w 0x160434586a89073 0x1714459c0c5018e 0x1d1c3f948b98142 0xed445c87f38b3e)) (q (w 0x177421d841f1072 0x142c28485c50bb2 0x148c2e9845704a6 0xaec2eb84dd1026) (w 0x1c1c432441f8aae 0x171241cc2a904e6 0x17742e288b30fe6 0x10ec41c83b50142)))) (q (q (q (w 0x142c28485d90eb2 0x155c20f85c90552 0x175c26e88130a46 0xedc246441f8576) (w 0x1fce07d81a48aaf 0x69a41cc1110825 0x1f442e448b381f6 0x1af245dc25104a6)) (q (w 0xedc45b86b3058e 0x172c37088bb1036 0x172245dc5d90ba6 0x230612882530e0e) (w 0x17642e982371179 0x148c1d688c10a12 0xeb445d82bb0bae 0x204c10b85230a12))) (q (q (w 0xaec2eb841f0616 0x22ee163848a883f 0x12ea20fc50b083d 0xb1c2ab48bd8366) (w 0x107c2ef455782f2 0xf9e1f381a0883f 0x1712460c251050d 0x173443282bb0e6a)) (q (w 0x13442858759083e 0x1cd615d85d70bbe 0x167c0f280850b85 0x167a462c7670402) (w 0x6cc46280a50106 0x22dc12887cc918b 0x10ec39a82d706ae 0x177c2ec875909a2))))) (q (q (q (q (w 0xaec2eb85d30a16 0x107c2e68373042e 0x1cda15dc5091026 0x1fbc1c885c90552) (w 0xb5c3f4441f8b9a 0xdcc13882a906ae 0x1cde3ec87e88e6b 0xb5c3ecc2370611)) (q (w 0x107c39a87370fdf 0xaee29188130576 0x13b220fc3b908ed 0x177c1b085c50e8e) (w 0xdc42e684d906f6 0x8742ef85db0922 0xdc62ee82bb0ba6 0xf32291c3b708ed))) (q (q (w 0x14241b843cd84a6 0x1cd603f834a86e3 0x13641b481ed09d9 0x1774409c4910e6f) (w 0x171443d86e4918f 0x1144463859f0a0a 0x176426c84a30b92 0xaec2ed85df0b8a)) (q (w 0x1cdc2e248c78bba 0x23262ee87378922 0x232e04080410135 0x242466c5c50dca) (w 0x6cc0f0858100c2 0x170a048c2050406 0x80c04881e50102 0xefc0d480728123)))) (q (q (q (w 0x160403088cb0b86 0x177c2e28091015e 0x23341da82b70ac6 0xadc34588c90b3e) (w 0x174c10e83b5118e 0x176c2ef85d906e2 0x171445185dd0576 0x112a030c5d90bba)) (q (w 0x24621b80738276 0x225c2e248a3885e 0x114428248978142 0x232625185c9118f) (w 0x1d8a465c0af0409 0x6cc3b148cd8946 0x177425185c50bbe 0x18419985810616))) (q (q (w 0xaec2ed85d3043a 0x233e0d986f480c3 0x182468c8950ba9 0x14d42a640618a16) (w 0x22522a6c13304ae 0x204404c48958592 0x9841ad48d38b8a 0x176444b88d291ab)) (q (w 0x225e03085cd0bba 0x225a469c2c705f9 0x135c28248978a16 0x133c46485d891af) (w 0x203a464c5dd0bbe 0x6a410248d9899e 0x237602087b891b7 0x232246fc44d0a09))))))))) (q (q (q (q (q (q (q (q (w 0xaec2ed889711ba 0xc12464c371076a 0x128c46348e185a2 0x133c2ec88e38bba) (w 0x209a472c2bb0bb6 0x239e26784a30d62 0x209a474c3550fa1 0x239c474835b04c2)) (q (w 0x23241d988e50b92 0x128c1b885df099e 0x173415d85db0bba 0x2326285889700c2) (w 0x177a472c4db0a09 0x16041ac85c5118a 0x225c46482e70666 0x174c10e80610b9a))) (q (q (w 0x167a030c5dd06e2 0x177c3c280bb0e6e 0xcce2e683910b92 0x175c3a3843b09d5) (w 0x13d41ac84810106 0x12063f485df0b8a 0x27a39bc8dd0769 0x1cdc1d9889791d2)) (q (w 0x1fa424884810082 0x142c47085df0bb2 0x1e92199c5db0666 0xccc19087e90082) (w 0x174c10e82bb00c2 0x1772030c5dd06e2 0x6cc4654333901e 0x120646385d886e3)))) (q (q (q (w 0x141239bc2c90b95 0x23262ea88c58952 0x228a465c07906b5 0x20ac2eb48a384c2) (w 0x23860f1820291bb 0xc22030c50900c1 0x174c07148e78016 0xb363cb82cc91d7)) (q (w 0x1542476c3c3090d 0xcca477c5d7058e 0x40c1ff48f189b2 0xffe1db847c8207) (w 0xc0a479c2c70691 0x1a3c1a4821f058e 0x23de16e830291eb 0x13a438e813304ad))) (q (q (w 0x1c7414c854c8267 0x22ac248839f09d2 0x171c2e885c50bbe 0x95e2ee831b063a) (w 0x1536115840307d9 0x238c251882b04ad 0x207c38e42578bba 0x128c2e285df0922)) (q (w 0xe7a12bc5dd04ae 0x152c099481f8142 0x22ac1ce41338a56 0x213c12b454b8b8a) (w 0x238e1e0854c84af 0xfd247cc1b50345 0xf0411b88fb81f6 0x23fe11b830691fb))))) (q (q (q (q (w 0x240e22d89018baa 0x23ba482c30b10d6 0x12942ea830511fa 0xc2c3ad85df120a) (w 0x95e12b85db0bba 0x152a477c8ab0b89 0xf0445b425784ae 0x24161e0842e91fb)) (q (w 0xfca12bc84f04ad 0x40407349078456 0xa6c1fd823d07c6 0x171c2e8851f041e) (w 0x203c16740e788b6 0xa12073c0e70a76 0x2080c26f04da 0x8f61448285003e))) (q (q (w 0xb8c02b810101cd 0x116c11182fd05fe 0x1b842e582570bba 0x15c16740e78eb6) (w 0x14f2080c2fd05fe 0xbfc02b82cf047a 0x100c351405785fa 0x234c45b423d8306)) (q (w 0x60c11e8213043e 0x1d6c37085cb0ba6 0x9be22b85d70782 0x14ec16f823b041d) (w 0x174417e8101058e 0xb7a080c5db0b8e 0x83e2e9821d05aa 0x100c167c22f0d45)))) (q (q (q (w 0x9bc482825f041e 0x12ea137c4570bae 0x145c2a484b70206 0xb8e3ad83a08207) (w 0x12ec17fc1a90fe5 0xcc04d45178baa 0x1d6c37085168a3f 0x177c2ee85db0922)) (q (w 0x175443285cd04de 0x1b84240825701ce 0x11dc02d82ca81cf 0x1244081405b88f2) (w 0xb5c47182de8207 0x110c12f842e84df 0x8dc3d883f28597 0x97c041835a8887))) (q (q (w 0xfdc22182d1043a 0x167c081823b096e 0x174c1b7836d0922 0x176c1b085c70ba2) (w 0x176422b85d704de 0x173422d85d508a2 0x95c2ee85df06d6 0x7c12c410381ce)) (q (w 0x141211dc289050a 0x1fbc2ed41038206 0x40c25284a30baa 0x95c2e680e70bba) (w 0x97c2e987fc8207 0xc2c481850484b3 0x176c251810301ce 0x39c081830b0ff6)))))) (q (q (q (q (q (w 0x39e12b85cd0bba 0x2414081c25f041d 0x8f6351823d0806 0x174c47e821305bd) (w 0xa16073854a84df 0x1532221c30b0609 0x4cc134821d0a46 0x105422182c705a2)) (q (w 0xc742e385d10ba6 0x124423185cd0636 0x962099c5db11ba 0x174c2218823045a) (w 0x10bc12f831f0b02 0x1244274843904fe 0x110e3cb805a84b3 0x9642eb83b9087a))) (q (q (w 0x4cc2ea83c509d2 0x171c2e885db0922 0xc6c189831d0b9a 0x1d6c18580e70ff6) (w 0x177414282570b9a 0x12443b640e78bbe 0x39e07384808267 0x39c25187fb0bb5)) (q (w 0x1734142830b0eb6 0x177a073c5dd04ae 0x39c2ed8257899e 0xd6c01688c084b3) (w 0x8bc0c14285813e 0x8bc107443d920a 0x8f611e843d04be 0x60c09d82110895)))) (q (q (q (w 0x10f61e08905086e 0x83c28bc22f11f5 0x8f41e0843d04be 0x8bc1fa423d84b2) (w 0x69411788388a47 0x216a117c3f507de 0xa741d0453b87ee 0x175c26885de8a7b)) (q (w 0x177a11ec0e7047a 0x12822a4c5c309aa 0x10b40cd82df0426 0x614406848b0786) (w 0x96411e854906ae 0x1bbc0d1454981ce 0xf1c04281da8a97 0x844109848b070e))) (q (q (w 0x175c2e182df030a 0xe542ef84d109aa 0x39c2a48259078f 0x8f42ea822311a6) (w 0x1d6c2e580e709e2 0x152642085cc847b 0xe0a11ec0e7047a 0x15361e0890504e6)) (q (w 0x8723b6c22d060d 0x904184422d845a 0x1e5e26f85d705be 0x170c16b808706b1) (w 0x96416b87fb0f2e 0xf1a3cbc23d01ce 0x39c3cb825905ae 0x39e0738549047a))))) (q (q (q (q (w 0x8f60b481b1077d 0x10f4137825111e5 0x39c28585ce84b3 0xf1e46185c484df) (w 0x15262cf87470d2d 0x167c2e280a9078d 0x152406443c78ac6 0x1752064c5c5078e)) (q (w 0x22e406446978d46 0x1e5e13784808193 0xd4447e47ef8dc2 0x12f2406c5d3087a) (w 0xafc1e3480f8616 0xcdc45a880e857f 0x92412383b4901f 0x214214835a9073))) (q (q (w 0x203c1da8297057e 0xb3c2ea822307f2 0x13cc2e585dd1072 0x176415d84d50b86) (w 0x13442eb826f0b8a 0x134c2e684cf0bb6 0x173c37087ef0bbe 0x6a403b42bf81ce)) (q (w 0x5640198050859f 0x160400b82cf03fe 0xe8c15d8549078e 0x17141ba8747074e) (w 0x17342ee82bf002f 0x1fbc26785db09a6 0x176407385cf0bbe 0x3242ee42bf84de)))) (q (q (q (w 0x9bc2ec80e70b9e 0x128c3cb426f857e 0x17742ef85db099e 0x32606483b4857f) (w 0x22dc10f822b10f9 0x17742e982d70d12 0xaec193850b0426 0xb3c43685cc859f)) (q (w 0xafc28585d908a2 0x177c07385cf04de 0xe9e1158306859f 0x177416784a50baa) (w 0x9bc15f82bb064e 0xd6a073c0e70b9e 0x6140d0426f84ca 0xb3e1938864857f))) (q (q (w 0x167c1e3c36f073d 0x1e5e28380e68853 0x176c25584818902 0x203e0d482008fdf) (w 0xdde1bc83770439 0x167c41cc0830131 0x210605085c5015a 0x10bc21b827d00e5)) (q (w 0x97c3b6882280e7 0x167c041835906b6 0xe7c1d0836f0616 0x174c3cb85d9053a) (w 0x262432c5df04fe 0x2104432487d8142 0xd4e1a987d890cb 0x176445ac29d073d))))))) (q (q (q (q (q (q (w 0x172c43283610f2e 0x173c42085cf0fde 0x8ec29987208f2f 0x2214188822304da) (w 0x9b6172829d08b6 0xa12172c7970b99 0x176414e84290106 0x175c22b80e70a0e)) (q (w 0x2e428f42858bbe 0x1732299c0830853 0x23bc17285cf050a 0x63c0c342858b9e) (w 0x3ec3cbc1a7034a 0x210628385d88fdf 0xd4c43e4865853a 0x237425585cb080a))) (q (q (w 0x115c46480e710ca 0x176c17282850bae 0x222a142c5cd0b9e 0xb9604f8307005a) (w 0x95e2ed82570509 0xa1619683230439 0x10bc21b8447024d 0xdac186839a86a7)) (q (w 0xce419a821c880b 0xbbc13b86928673 0x222e16d83568d27 0x39a432c8650735) (w 0xe7a12bc2570a12 0x17642e2829d1156 0x177c1b280e70a0e 0x95e2e782571183)))) (q (q (q (w 0x182461c0b5073d 0x1cea464c213042e 0x95a39dc45b08a2 0x225212bc0e70a12) (w 0xf0442d48958952 0x109e213848891bb 0x39c185836510c9 0x172c19682df106a)) (q (w 0x131446e85d5095a 0xc0a41ac0e704ae 0xc0e16b82df0486 0x40e20381030879) (w 0x172c25685d50802 0x23742ea48e38606 0x238c3fd85cb095a 0x177c41a88c10b9a))) (q (q (w 0x20d612b85cf01ce 0x2192460c8c10b9d 0x21962e780e70616 0x238e16b808306b1) (w 0x206c110852701d1 0x131407342218d1a 0x240e128881a91df 0xd6a484c5d706ae)) (q (w 0x3ec0d049039206 0xedc48484851217 0x175447784c910b6 0x167c47185cb095a) (w 0x1734432836106de 0x95c2e788351182 0x39c2ef884101ce 0x23be13b821c90cb))))) (q (q (q (q (w 0x7941ab836109dd 0x61440d85c304a2 0x1714243848b076e 0x176421d8257097e) (w 0x24262ea80e70802 0x16042e2831508c9 0xf9c2444465837a 0x7341b088ca87cf)) (q (w 0x6142e181e509de 0x12fc2e283e702f2 0x9a4110825108ca 0x101448482d5043a) (w 0x10042ec829d0876 0x171c2e885d3080e 0x175412b80e708e2 0x9a60c281da8443))) (q (q (w 0xfca1f3c46501cd 0x1a3c10f846581f6 0x13c43c1835704a2 0x10ec2e584ad0baa) (w 0x216a3c1c48f0bae 0xf9c266878308fe 0x12b411085d5053a 0x39c12b87fb0b96)) (q (w 0x210427885d70bbe 0x23042e6886501ce 0x1202110c5cf106a 0x20aa1f3c22109a6) (w 0x1e0e2eb848189a2 0x39c16b832d05be 0x95c1f385cd0442 0x97c48288d0906b)))) (q (q (q (w 0xb7c0c1820f058e 0x14942eb41838b9a 0x92439d818310cb 0xf9c185822101ce) (w 0x60e41a85cb04ae 0x170c469808710e9 0x8842e788c709aa 0x88c1f385cd0616)) (q (w 0x95c0c188dd0baa 0x39c42088350b96 0x15e20280568307 0x8842ef81830f05) (w 0xf9e11085048307 0x1a5a202c4511081 0xf9a34bc21f0446 0x14aa1f3c0e7080a))) (q (q (w 0x8ec08085370622 0x171c2e884150d2e 0xe5c080423b88e2 0x40623886970476) (w 0xe7c28a80b50061 0x7c37680d30a8a 0x88c14e88850512 0xc629380d2803f)) (q (w 0x40c2ea801f0b89 0xfdc202847108c6 0x175c2e683030b96 0x88c1368056803f) (w 0x40c14e801f0baa 0xc0c2e585070bb2 0x11c42de85c70ba2 0x13442eb85cd080a)))))) (q (q (q (q (q (w 0x21404d401f8bbe 0xe7c05080ad0b3e 0x171414e8289005a 0x1fec2e584050d2e) (w 0x13442eb84d50b86 0xf9c00f85cd0bbe 0x60c2e782211182 0x39c42080e704ae)) (q (w 0xdac202810080af 0x15c3fd85cb06da 0x177c26885d70b9a 0x60c46083e7003e) (w 0x95c07385cf0442 0x34c28c8510803f 0x39c284801e80af 0x39e1288540803f))) (q (q (w 0x40601d80b90135 0x39e17e80e70691 0x228c03982171115 0x60e11883ec8207) (w 0x2c42b1803b0139 0xb2417e42218142 0x95e17386b08477 0x8862c082210739)) (q (w 0x171418588ab092d 0x167c299856284db 0x17341ce80ad016a 0xc2c2ef85c504da) (w 0x4ec093426d8b9e 0xe5e11983068607 0x11da1f3c231060d 0x834152852b0926)))) (q (q (q (w 0x14dc294852d08c2 0xd2c13580230412 0x13642e385d10692 0x12a448085ca8047) (w 0xdc14842098956 0x7c1cb85c884d7 0x1d02230c26d080b 0x21543b244938956)) (q (w 0x2154011839e8a2b 0x12ac00f85c90522 0x177c20a84930592 0x177c26785c5062e) (w 0x141c41383d90592 0x8e25585df099e 0xe7c249c855117d 0x177c26783170b92))) (q (q (w 0x7c01182970592 0x1a643a040238b8a 0x11842e584ab0046 0x177c28385cf0b9a) (w 0x98408140238bb6 0xa9c13585628207 0x17241308493073e 0x171428385d9003e)) (q (w 0x40c1e2849310ce 0x824202882704c2 0x177c2e284cf0046 0x173c00f85c90a0e) (w 0x1d2011c26d0bb6 0xc941104209800e 0x39e16480e68443 0x89447b426d8b96))))) (q (q (q (q (w 0xbbc12b44938426 0x14a6185830684af 0x1f42295c30b072d 0x1364073452d84c2) (w 0x39e00f85c90946 0x98435888e906b5 0x171442a839c8a67 0x39c2e682610522)) (q (w 0x172c00f85c90bb6 0x173c230875b1112 0x1ab2073c0230bba 0x124438e44618462) (w 0x1506118883c8a6f 0x150423582470d65 0x15062e982310306 0x17242e285150739))) (q (q (w 0x15043ad8889003e 0x8c2e7801f0b92 0xc222a0c0e70776 0xa341288349058e) (w 0x1a5e1f485d48b7b 0x39c2eb84d70a82 0x176c01185dd0946 0x59c0b485128047)) (q (w 0x3460c580d081cf 0xa4a28ac5150b89 0x1bb611a8541806e 0x47238ec041013d) (w 0x16022a9c5350aa6 0x1cee2e280b3105e 0xa9c2b1801f0b92 0x17642e7839d0736)))) (q (q (q (w 0x20be13987b28f07 0x23ea21ec2610879 0x20f61e08835846a 0xe7c39dc73b1101) (w 0x206c128826a9083 0x158c29a854501d2 0x210414b82a70546 0xf6423885c70ba2)) (q (w 0xe5c2e5830d0622 0x177c00f85c90616 0x17242ec883d0bae 0x1264243426b803e) (w 0x12b41cb85ca8547 0xa4a186c5d50616 0xdc15984998452 0xa44156820e8567))) (q (q (w 0x83e13080370566 0x7c2e4830d115d 0x158c1538858855b 0xab426985cd041e) (w 0x1e0c2ef826b0bb2 0x7c2e485cf0046 0x9ac34c830d10ca 0x173c00f85c90bbe)) (q (w 0x173a107c7830046 0xc04146426b873a 0xb7a156c25d05be 0x97414642b385ce) (w 0xc36155878085bf 0xfa62eb84d107d1 0x83e10785070bb9 0x96c2e688f300a5)))))))) (q (q (q (q (q (q (q (w 0x1732029c70704a2 0x22dc18082d70b7a 0x175c26880530786 0x174c1088217055a) (w 0x12c400f85c90046 0x174c11085df041e 0xc2c00f85c90b9e 0x14e18585cf1112)) (q (w 0x173a110c30b04d5 0xacc19d426b8a2a 0xace42a85c4855b 0x23b228ac2410526) (w 0xcec15682f105ce 0x1724110826b0a2a 0x12c401185cf003e 0xc2c4448053041e))) (q (q (w 0x1cec1ce40238b9e 0x12c43ad801f0b92 0x83c2e78023080a 0x141412c86988047) (w 0x11f2029c5df09a6 0x5e4244420f82f2 0xfd436384608443 0x133c46242598462)) (q (w 0x10040c1426b8eb2 0x12a42ee85d5055b 0x8c429442f18946 0xd8436385328677) (w 0x173c01183650b9a 0x1752202c01f0b92 0x10141dd826b04b2 0x176c2e7801f0b92)))) (q (q (q (w 0xf141a988a284b3 0x9841ad808511fe 0x9ac1f385d4880b 0xd8412c830b080a) (w 0xd942e6836f0b3e 0x17242e780230bbe 0x22fa12cc5db003e 0x222c1e28761006e)) (q (w 0x209c29982610206 0x172412c85cb0956 0xd942e68361003e 0x176c26785cf0046) (w 0xe842e741038bbe 0x8c1b08533052e 0x217412cc01f0b92 0xaac158821d05a2))) (q (q (w 0xd842e985330d62 0x173c01183650b9a 0x12da135c01f0b92 0xab41fb85dd0922) (w 0x133c34b82f10306 0x172c17885d70bbe 0x110a155c01f0b92 0x141c2ee8491063a)) (q (w 0xaac19d85d50772 0x171c2e885cb05e2 0x8c1b2836d06d6 0x133c00f85c90b9e) (w 0x2282155c5d70bbe 0x172425584b707ee 0x141c2ee8491003e 0x177c13583bb0556))))) (q (q (q (q (w 0x133c34b85db0206 0xeec15584ab0bae 0x176c08185df04d6 0xeec15582f910ba) (w 0x176c2e7810304d6 0xd8447141038bbe 0x1734081836f0b3e 0x173c01185df06ca)) (q (w 0x101c114846484d7 0xd6412d82d5043a 0xfca155c5d306b6 0xfca156c0fb046a) (w 0x8d415884030d5a 0xd6412d82d5043a 0xa4a158c5d306b6 0x1724178c2350082))) (q (q (w 0xcee2e786c7003e 0x1754256825907d1 0x173413585cb0676 0x8c2e785df06ca) (w 0x175404182aa84b3 0xaae00f85c9095a 0xac4128826110e5 0x7c2e485df06b6)) (q (w 0x172421e88268563 0x170c26a8507003e 0xf6407482b1010a 0x17341b7859f08e2) (w 0xd842e785df06ca 0x9841f442b18046 0x7c2e485df06b6 0xaac15885d50106)))) (q (q (q (w 0x1d6c18887210a32 0x40c13585cb04b2 0xdac1b685cd0b3e 0x17442ef836506de) (w 0x8c1b085cf0b8e 0x96617382dc8207 0x9ae1f682490d65 0x20ca155c2790439)) (q (w 0x40c15982b18142 0xd942e6836f0b3e 0x17242e780230bbe 0x1cdc1a74023803e) (w 0xa4414982510462 0xb2435e410389b2 0x8c41a2888e8567 0x40e1498103043e))) (q (q (w 0xabc374823104d9 0x134c18585d31192 0xdc28485dd0946 0x1774285849110ae) (w 0xabc1da830b0a12 0x172406385d31192 0x211a118c023003e 0x904370805380a6)) (q (w 0x176c15d8211064e 0x142428585df0462 0x174c46482af076a 0x8c00f85c9018e) (w 0x40c42b42318b9a 0xaec2ed84910946 0x232415786e90482 0x142c2e9801f0b92)))))) (q (q (q (q (q (w 0xc2c01185090bba 0x177c2e68231006e 0x174c46482af076a 0x8c00f85c9018e) (w 0x1a7412080608207 0xed408180370dd2 0x31c2e988c9055e 0x31e011801f0b92)) (q (w 0x89434c86df0a09 0x7c2e486e9044e 0x134c01185090a16 0x18400f85c9006e) (w 0x31c1ba85cd06fa 0xa32063c5df0046 0x9743ac4103862e 0xabc3e088d90e0e))) (q (q (w 0x174c00f85c91192 0x8c28485dd0a16 0xa3412e83ba8463 0x11c415982110d66) (w 0x22f42c0426d8946 0x8c42e5826d103a 0x2324157830b10ae 0x17142e9801f0b92)) (q (w 0x177424884a30a16 0x40a118c0230a12 0x172401188c9055e 0x173426985d3003e) (w 0x8c28488f08207 0x1a64113810284db 0x124c2e582c904da 0xed41b0837d00c2)))) (q (q (q (w 0x232415784710462 0x142c2e9801f0b92 0x1602081c5cd0046 0xaec2ee833706e2) (w 0x84402942318046 0xe5c37083b506c2 0x17143ce85cd0462 0x176c15d85630a16)) (q (w 0xabc06385df0206 0x7c2e485d31192 0x22ba029c0230a12 0xe5c3708053044e) (w 0x40c2ed82bb0462 0x1e742b1801f0b92 0x14242e280c70a16 0x177c2e684d30046))) (q (q (w 0x177428585d91172 0xcca029c0230a12 0x175c26887590a12 0x8a063c0230a16) (w 0x22e41da4103859e 0x31c2ed82bb0206 0x14cc2eb875909a2 0x17642ee805306ea)) (q (w 0x2324157850b0a12 0x174c00f85c90046 0xda427640538bbe 0x1d1c267859f0b9a) (w 0x177424880530b8a 0x31e2ef80230a12 0x1cc03082270789 0x14cc1308373051a))))) (q (q (q (q (w 0x177425180c7104e 0x11c4267850b0a12 0x172401188c9055e 0x1862ef85d3003e) (w 0x228c1db880910c1 0x15242c040c7901a 0x176c15d8053066e 0x14242ee85c500c2)) (q (w 0xe1406441038046 0x7c2e488c9055e 0x176c15d82110ba6 0x177428585d900c2) (w 0x40c02980230a12 0x326112868880a7 0x232415780c70a65 0x177428582110ba6))) (q (q (w 0x14c06485cb0a12 0x176c01182bb0206 0x209c00f85c900c2 0x40c02980c90dc2) (w 0x176c15d801f0b92 0x8c284850b00c2 0x14cc1d5801680a7 0x134426985d70b9a)) (q (w 0x14242ec85dd00a6 0xabc03085db0a16 0x7c2e480231192 0x68200bc5df0ba6) (w 0x9441a6401f82f2 0x14e1b3834c8047 0x13b2030c2a7078d 0xedc1f040c786de)))) (q (q (q (w 0x40e27e84bc8193 0x1aca112c3150b95 0x3e41e142278782 0xe72118c12502aa) (w 0xcac183426d8716 0x2c3cd8306851b 0xb3e09281de8567 0xa52188c3c1086d)) (q (w 0xc5e3e2823306aa 0x8cc18382e70d71 0xc5413643338f8a 0xc541c583a084db) (w 0xcee2688772866f 0x8021a2c1610405 0x14421a7c1ad03d2 0x8720adc15b02ba))) (q (q (w 0x23920aec37d06f6 0x11a414943718952 0xdd61b3876886e7 0x7721bdc03502a9) (w 0x57c2ae4385824a 0x55a1f3c0b5076b 0x5521f4c1550eee 0x2c0aa440382ea)) (q (w 0x20405d809a880b 0x10f613882668137 0x98a221c29f0881 0x118621b843104ea) (w 0x2421cdc4f50735 0xc1a048c9050782 0x124e04e84658016 0x14560a9800902a1))))))) (q (q (q (q (q (w 0x195a294c2530699 0x135426785eb030a 0x69426483068a67 0x1b408780188a8b) (w 0x1b63e5847c8033 0xa3a2a4c1190841 0x15022dec233006e 0xbbc1ac45c78466)) (q (w 0x13ec23e45d1843a 0x1ada34bc2c709ea 0x2840aa81591006 0x16ac04e869d81ea) (w 0x1dc404380830bd6 0x1ace01f809f007e 0x1c9a0c8c19103e5 0x1af62f586b9807e))) (q (q (w 0x193c35e83330db9 0xc1a35ec6b3007e 0xba447746c784b2 0x8fe11f835f06b6) (w 0x274041869d0b55 0x1af635e803f013e 0xa4a21ec43d0525 0x8cc3e287110df6)) (q (w 0x1acc01f864f0dc3 0x272359c6bd0dba 0x65424646bd807e 0x1742374c2d7090e) (w 0x1a742d245d18fa6 0x21c04180970bca 0x1af43b886b3071a 0x1c8601f809e8df7)))) (q (q (q (w 0x3dc0d246fb8df6 0x1cee39686fa8e6f 0x7840f281db0bcd 0x1ca434e85a68eb3) (w 0x27404186b30716 0x1bec022873b010e 0x1f141aa87108d3b 0x1bec39d869d0466)) (q (w 0x18a402286e08d3b 0xe2437d869d0c7e 0x27234ec6b30716 0x2a440146b38f26) (w 0xc1a37dc15f0dc3 0x1c4611987c505ce 0x15ba39dc5030405 0x17ac2d580330df6))) (q (q (w 0x1a742e780870106 0x1bee359809d0132 0xc0e21b8303085d 0x10da37dc6fb0c05) (w 0x45408c87f507fe 0x1a742e484f509f6 0x1ada1ffc77b071a 0x1f2c1ff878f02be)) (q (w 0xc24163835505ae 0xcc004800b0ad2 0xb435980870bca 0x1a742e4838b0c2a) (w 0xfca1ffc6fb071a 0x9f41e2821d0492 0x1ace1ad8433086e 0x27402083ff0131))))) (q (q (w 0x21c3c5872887ff 0x8fc14846fb8a06 0x584301423f852a 0xf923adc69d0b9e) (w 0x1c4c1994773876e 0x197218bc09f062e 0x1c4e1e883d30306 0x1dde30d838d0c9d)) (q (w 0x1e061248243060d 0x23823c1c1590ab9 0x1e4e1ff80a10a06 0x6cc2b780bd0b19) (w 0x79b82be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098314),(11,95663820357678),(12,977391082718494857),(15,12349390899),(17,7489927584763838423066),(24,282282369181081207639739269186),(39,936845490254913676),(41,36875816589984887199735834),(43,282282369181081190045405478946),(45,6855756539071442077305746848661588),(48,37783101264018663117398033),(54,6124868536505014698066),(57,1080993118353596618),(72,8966198612941531087050),(77,123707608768654),(99,4612235521360111566877),(100,8375353294700285845542),(102,161635054714919),(103,10994736881380184383498),(104,34458075464564892649193490),(105,194621209395299),(106,14905419600110310195234),(115,123616834470152191827386402),(116,194621209362531),(128,113809990828177),(129,544992735422570552),(132,136355079839911),(141,10994736874783114616842),(142,13724918087124272185396),(153,37783433413509931254767708),(165,3948031106177191690254),(173,117269494144196338226946082),(174,1026944424931295389),(190,4612167936026263920666),(193,1044962122311327951),(200,103915862720668),(205,134702725243050),(227,302090619030650835145106874395),(260,972886933268275348),(262,194620672491619),(263,6604483882421463040082),(272,134156727894067),(274,7895990143215137570841),(275,614091710584585833374241325254),(278,1026938926769209543),(279,1117024664487215270),(280,8375664079363223412878),(285,35667554853156912508887110),(286,4612231016109069262889),(287,8412701699742960402574),(299,1058466323519676623),(300,133055538471123),(308,133603280773274),(309,74962256293719262833090758),(310,436899747228549145),(311,8634067138824441004186),(322,1121521666105204940),(326,123709488152729),(337,1121529913046376658),(341,1067478470241165512),(342,15571149007),(343,1026944424327389391),(344,120407060496417),(345,123709487792271),(346,132506252337354),(349,1094498417932353582),(351,133603213639846),(357,1085496717980950733),(358,2312442308819152052944432278290450),(359,1058448728716075162),(367,1058460275534569670),(369,614082943436801837508006887456),(370,65289927052756492604801103),(376,15503851727),(379,8855446081008020537488),(383,1892409),(385,1058470170803519662),(390,1085492868750647503),(391,5719040153687721467986),(392,1094503917571096746),(395,1008924527923675231),(402,1026940026482163865),(407,981863339888590894),(409,125358755668110),(411,436896997979717657),(412,1121521666105114777),(413,563012083009683516),(415,121510465020114),(418,4169256928723025125408),(423,4612230989720588820512),(425,8670987640872774353070),(440,4243246589543365197883),(441,8892398110452433166478),(442,4501442453182267760666),(443,1026942225773822109),(445,96768768655505),(448,123160135155868),(449,8707921672962785788108),(450,1058449279075868826),(459,14497276111),(461,553996086655254608),(467,127008090284233),(474,4611978784841914384401),(477,16242262243),(478,563003285842771994),(479,562985691509096496),(481,15705358563),(482,16242229475),(483,4612122919273658318877),(484,508960089509019662),(486,37782879889577884168896591),(499,4612122903329330552849),(500,1053944579131490446),(501,133056142303399),(511,15033696351),(513,1085463728604979342),(514,109413219557542),(519,1080992019110232232),(520,1117020816129196200),(521,1117024664621220008),(527,36876591452328371157786706),(531,1121529913046409394),(532,10537353361),(542,8634058125027915120782),(544,436897547735916576),(545,436897547668422673),(549,131957301805228),(560,1058470171877425322),(562,14497276047),(576,4612217502013598588990),(585,14497276064),(587,563003285842886688),(588,114363102470286),(590,37783433161279211439538218),(591,134706416484532),(592,136355885252788),(599,15053083661530871677014),(647,1823994135250616330),(648,14315123789751604543522),(649,15089887040847405711394),(650,11812593834),(651,15503999177),(652,3187043),(653,133606032556210),(654,3186983),(655,10738679953),(656,3350827),(657,127008761258150),(658,4612217503663738568766),(659,13097638698481107927106),(660,36876185524866912287842330),(661,14430101593),(662,129207314809039),(663,1013405584474882064),(664,20106703344301110340738612848971055138),(665,1008904731211292768),(666,14942313105852063088706),(667,563016481593065532),(668,3187027),(669,15503999081),(670,4169401061505166336032),(671,1040451374918820039),(672,114363102445713),(673,1458319),(674,136903627686054),(676,36876296268389996135145519),(677,136355885252786),(678,73450951463264434129682638),(679,4353913538238736883774),(680,36876185524866912287866959),(681,2434178864865468816033824912195636),(683,133597307232307),(684,1053945129088696474),(685,3793251340320281355636386915115090),(686,562985691509030944),(734,968388282987135121),(739,118211460325521),(744,8412701705241055789210),(836,1094495120471548102),(837,95667176218673),(838,4169387543009098809414),(839,508960089509019718),(840,126457662546031),(841,125359158403281),(842,113813011112078),(843,950322749871218738),(844,131956831797359),(845,2398355983548618637329),(846,15033819231),(847,932357836364963985),(848,133605831188693),(849,1094503917638443206),(850,8670978614974707408959),(851,544999334170386520),(852,4464404833901572522009),(853,8855473062466563088465),(854,114363102445735),(855,4501537040870480265278),(856,1058466873409683663),(857,329432381876776287498149065963599840985242),(858,1094495670428688586),(859,778304),(860,14698373295),(861,1026937277300465809),(862,1433760),(863,1058448728514674830),(864,129205167054990),(865,16308986040),(866,1507503),(867,1089990971021222086),(868,133603280773290),(869,4169256928722756689952),(870,8855139778499468304443),(871,4464643554371925893176),(872,4464634545523806445655),(873,4464404833902377828377),(874,4169401061505165893649),(875,95661807099963),(876,126458199482487),(877,131956831281259),(878,123159933796447),(879,136354878636151),(880,292766414593564689),(881,33249407921889691860066318),(882,102266258858047),(883,127558852591791),(884,1094498968963571893),(885,15100682382),(886,127007553347729),(887,136355885252793),(888,34156212980577554080808998),(889,36574359983911165934223398),(890,4464643552723061112888),(891,544997684231733304),(892,7490080713748104462364),(893,4543802033638431439447803398717469),(894,127558852821167),(895,113811198836890),(896,292766965087731744),(897,119859250683962),(898,8412728729038447321295),(899,1040449725382910154),(900,119861129502799),(901,123159665295455),(902,16710893632),(903,1008923975952883758),(904,14430150863),(905,125908511481958),(906,136353804157047),(907,15503605935),(908,1117015867252465760),(909,113811266068650),(910,1695898),(911,963869287847886934),(912,1433754),(913,98967590600828),(914,1117010367815278650),(915,14698373262),(916,1008923976758190138),(917,1058448728581857446),(918,13892968602),(919,136355683164224),(920,133055269232704),(921,1094504467595583658),(922,36875705900513246224801821),(923,15503655087),(924,36876480672772091640733722),(925,427877702755024928),(926,127005338452110),(927,85766269542459),(928,4612217506412718964798),(929,8486340029205837258813),(930,123702105399360),(931,783712101432008750),(932,113257147269167),(933,113261375512640),(934,1035945575864721494),(935,116560246309013),(936,16309330130),(937,131957099716711),(938,133055269232743),(939,72543814295617704243101838),(940,64684099083895969310842941),(941,1008868445381189681),(942,1008926173768187997),(943,129206173802669),(944,1080987070167130256),(945,4612231018861204013112),(946,127007553347726),(947,4611978786491785805853),(948,4501442453732627988506),(949,10537353369),(950,14497276105),(951,102816753819802),(952,123159933730911),(953,8375353294700218466342),(954,37783433413511580656222258),(955,125909115453535),(956,9150422825756194070571),(957,1089994268951330911),(958,1117015866715603039),(959,123159127752799),(960,15638126793),(961,797205857883873312),(962,1695904),(963,1058466322848465038),(964,1094495670428672202),(965,2398355985198490058781),(966,3505174140419945267229),(967,427868356033724430),(968,1008919578711679034),(969,8264569222724567040029),(970,1035951073422786655),(971,16241868966),(972,927808051544481870),(973,554645801328634299118982144047),(974,1080959577744744497),(975,1080943079768596527),(976,13893189830),(977,1013423728900710542),(978,15101272206),(979,1013430326440575130),(980,1026944424931451080),(981,1058469622188753101),(982,702630265642000443),(983,4464643554372999766072),(984,14430126247),(985,1026942225639637192),(986,114363102478511),(987,9597206592),(988,15101206670),(989,14497276071),(990,14430126281),(991,115462009176128),(992,1026944424662982860),(993,1359929),(994,14430126287),(995,72542006312015054851145870),(996,1013429775409307790),(997,1359923),(998,8375371309099063795786),(999,1116994424494465176),(1000,13960339658),(1001,120410617782426),(1002,15101304986),(1003,125908712800351),(1004,15503909074),(1005,1117012568180719711),(1006,981897978665754648),(1007,16308986022),(1008,119861130412127),(1009,34156212967058508257304590),(1010,133603213525146),(1011,963883579619401744),(1012,963883581632667694),(1013,1080981572138434655),(1014,8043744272225300602907),(1015,16242237626),(1016,981902376712265752),(1017,1892536),(1018,1053965471932301407),(1019,1008919577906372654),(1020,4169401061505165950993),(1021,133605361385687),(1022,1026938926232289433),(1023,133605831123122),(1024,1094498968963555482),(1025,292766414593589277),(1026,1058466322915647686),(1027,71032804631087402479902918),(1029,8855202846491604951089),(1031,833201669352685600),(1032,986383986308161599),(1033,4612231017210325770269),(1034,120409141239986),(1035,8670992152169519997106),(1036,4612194984015730270287),(1037,563012083009732682),(1038,1026944424662892697),(1039,725132872629583952),(1040,36876296263881448235851818),(1041,68916704768358342830153928),(1042,4612122903329330626585),(1044,4501550550020094935102),(1045,4501537037571341279294),(1046,11879653542),(1047,1026942225639629000),(1048,134156727894203),(1050,15503999183),(1051,614082943436801837508812193824),(1052,14698152093),(1053,33249039131134402605752334),(1055,3579091738698310746141),(1057,132506655146153),(1058,4464548966684787212313),(1060,3579091737048439324689),(1061,1630392),(1062,4612122919274195189789),(1063,783679667718283310),(1064,6604483851631446155306),(1065,1384601),(1069,15571149026),(1071,4464621033075656900678),(1073,1630386),(1075,941305654743367712),(1076,8670983144970466771151),(1077,4612217503663067455550),(1078,4612217503662866128958),(1079,4169401061505434845263),(1080,1058466873409683661),(1083,8375353294700285845574),(1084,4612235516961662394397),(1085,12550668445),(1086,1261601),(1087,102266258841646),(1089,3468402267055859392541),(1090,4169428084752130891850),(1091,3579091739248066830361),(1094,1458233),(1096,136904701657257),(1097,14497276088),(1098,34760417766588171598618703),(1099,986404330831208590),(1100,129206576603341),(1101,1094473127419191359),(1102,133605160050875),(1103,127558852821161),(1105,8855495625552529318092),(1106,16309346491),(1107,127008761307302),(1108,1310865),(1110,8670996659067816632520),(1112,8855486620552901755047),(1113,1892530),(1114,4169401061505434771488),(1115,9150679560628882538706),(1117,134156727500883),(1121,3579091739247529959441),(1124,123709353738286),(1126,563016481593032760),(1127,36574359983907316636852249),(1130,1058466873409659034),(1131,4353949575832922734654),(1132,4612231017211601076286),(1133,833201669352587296),(1134,133606435258599),(1135,4501537040870748700734),(1139,14430126223),(1141,810743601982406702),(1145,7785075489943191248970),(1146,35893516906349038996672578884435828810),(1148,12148162713),(1150,74962366992199753001500882),(1151,15503917271),(1153,66499000446331959068418146),(1154,1094504467595583690),(1155,1044962121573015718),(1157,15503655090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c1dc828307c9 0x3943d882d70ef6 0x1fdc3b884fb09fe 0x1e3435b414b8d3a) (w 0xffc05081a50352 0x202601781488507 0xb5c1e2869d0605 0x17ac14180fb0f62)) (q (w 0x52c3fa480d8ee2 0x1ec43ca8355101a 0x18642d5828301f6 0x27c04180870bd6) (w 0x189a0a5c3170ee2 0x1a743fb87f502fa 0xf1434e8303071a 0xa0c07d87b105ae))) (q (q (w 0xd543b8838d0bca 0x179403c82830f62 0x52c1c685a5010e 0xc5c3b8809f0106) (w 0x5f608c81ca8297 0xa0e32a838d0c41 0x72a18bc1e50d6d 0x1fdc08c84f50a06)) (q (w 0x1f2a18bc3170d3a 0x52c18b87cb8012 0x52c34b88e6862f 0x1a5e3bd87950772) (w 0x1e4434b81790ab1 0x52c04b869d062e 0xc5e20a877f07fe 0x52a34bc7cb0295)))) (q (q (q (w 0x1d8c3be47958a86 0x5fc0d480e30376 0xc1c1858795034a 0x13ec09180090016) (w 0x1fd43bf877b0eee 0x52c47382d7062e 0x13ec3ba47958ee2 0x1dfc3bd82c709ea)) (q (w 0x1a5e47382d70d2e 0x10d23bdc14b0ee2 0x10d612f835b04fa 0x10c43bfc1410895) (w 0x1dec3be8507086a 0xf1404b879503ba 0x239c16b83170fea 0xc5e3b8814b07fe))) (q (q (w 0xc5c21ac0090f2d 0x1dc40a588e705ae 0x1dee00583f4862f 0xe342b447958012) (w 0x8ac2e847cb8ade 0x1df2115c309060a 0x52c3b885070d2e 0x1a5e0b081468ba3)) (q (w 0x1acc3c0825f1045 0x45408c87f507e6 0xb5c168802d0f1e 0x58c47f800b0012) (w 0xc5c11580330f96 0x1dc41ff80970eee 0x1fdc2e882830296 0x80c35b422b8d3a))))) (q (q (q (q (w 0x51c08a81dd03c2 0x13fc281822b0f22 0x1f2c0b1802d0142 0x52c1ff80970066) (w 0x1a743fb85d10506 0x1c3a0a5c14b0082 0xed2115c14b0d3a 0x1adc11583ff0142)) (q (w 0xe2c0a587290c76 0x1040a586dd0e4e 0x1e4a141c14b0e16 0x179a18bc22b02c2) (w 0x1adc2d383170e4e 0xa0c2b5803b0172 0x52c36e870b07fe 0x79432d803b8716))) (q (q (w 0x94421142838d6e 0xec3ad8700862f 0x1adc14183ff0142 0x72c072801e8077) (w 0xba416d401f828a 0xed638e870a8507 0x1ca40a586dd010e 0x195201dc14b0076)) (q (w 0xec0a586350716 0xed60a583b48077 0x28437d879b0ab9 0x21c394822b07fe) (w 0x52c36e80830b56 0xe2c32d8659076a 0xed601d85070d6e 0x28405e86d30b11)))) (q (q (q (w 0x169a2e8c5070c72 0x18ec05c85d103da 0x2dc35485888ba3 0x18ec05081ed0b4e) (w 0x15ac0af85070c72 0xed428183ff0ba2 0x8ac0a5803b0d6e 0x17442b5815f0406)) (q (w 0x28428186b7076a 0x52c01d822b07fe 0x52e0af82028077 0x3404e87a30075) (w 0x8ae3f081a50082 0x1f821dac69b0ad9 0xed435b43ff8f0a 0x6a41ff80a10182))) (q (q (w 0xe3c01d85030456 0x13d427d841e8457 0xffe284803a876b 0x27220fc50b0075) (w 0x8ac384838f065e 0x140c3b3864a8457 0x75c0d3432f871e 0x19222e8c15709eb)) (q (w 0xec284832f0366 0x2ec2d480a1071e 0x2fc3f886b7071e 0x1aa2115c03b0456) (w 0x174045432f8a06 0xee423c405d80f6 0x10c413a843680f7 0x1a7624b860084eb)))))) (q (q (q (q (q (w 0xd2a359c1ed0b55 0x97c3d346dd86ca 0x111622284308df7 0x9d421b835504c5) (w 0x1dfc0ee426383ae 0x1272384c2750862 0x13dc029449d89aa 0x198c07140538a06)) (q (w 0x1c3e2f780e28e17 0x14a394c2c90ed1 0x47c28a405384a6 0x1dc608f80e28eb7) (w 0x38a3bbc4fd0f5d 0x3d40d3477d8c0a 0x12243ff86ee8eff 0x5523c7c60d0ddf))) (q (q (w 0xd9419d4791807e 0x1e6e28586028f27 0x1ee306849100f5 0x1ea3d3c16f0f21) (w 0x17140fc85e10fbe 0x13f427b872100f7 0x1f7c23d860c8f97 0x18023f8c4fd09ee)) (q (w 0x1fc43cb82d70dba 0xc4c2ff8305058e 0x1e428184f70616 0x1b763e584fd0976) (w 0x2f42d180610acd 0x182c04e80a1016e 0x7e42e287a7007e 0x124430687df0bc2)))) (q (q (q (w 0x1ea030c5030dba 0x1ee27e84f7007e 0xc1436ec06b0139 0xb1c16485ff0f97) (w 0x21c3f8860d0c02 0x2fc30147f58fbe 0x5e403d8061013a 0x6e43be860f034e)) (q (w 0x181c0d481b5037a 0x12c40ce86ee80c3 0x10541e184910c1a 0x88c1f2407b80c2) (w 0x11da1f2c50109fa 0x1ec23fbc4fd09ee 0xf942ff87f7058e 0x1e3c07286070772))) (q (q (w 0x1ec030819d0962 0x17fa1f2c4150786 0x1ac30183050d9e 0x1e3e0d484fd017e) (w 0xda4004830f013d 0x2dc3c785a3058e 0x13dc1f285fd0f0a 0x1ee03d80610a06)) (q (w 0x17840fc80f50b89 0x1804004809f010e 0x183a030c06100f6 0xe7a030c061037a) (w 0x3ec030407b853e 0x1e3e36b85e087cb 0x140c2fe886705e1 0x180c1b7807b06de))))) (q (q (q (q (w 0x2f405f85a30ace 0x18428180a1016e 0x1f7c1dd877a8fef 0x178403083e5082a) (w 0x7e401f85c480c3 0x1863fb809d00c2 0x27c0d381790fe9 0x17843ef860d0922)) (q (w 0x6f430785c503f2 0x13dc011875e87cb 0x18042d183690a06 0x76403c80870102) (w 0x48c1f2819d03be 0x17840dc81b50efa 0x18430485c503f2 0xb1c16487be8047))) (q (q (w 0x21c3f886010016 0x69c0bc87df0c1a 0x2fc063860287cb 0x168c0f084f70132) (w 0x12441f281dd03e2 0x6f430787df0c1a 0x182409180230012 0x6e40da877d00c2)) (q (w 0x8e2e281f90bc2 0x17fa063c3c107e9 0xfba1f2c6070446 0x6d43be475f8782) (w 0x554090810b0ef7 0xfe406447bf82ae 0x5bc09f860b0862 0x140427e81b50efa)))) (q (q (q (w 0x41c07280610c12 0x8c0a680fb0c0e 0x4843bd40c98c1e 0x54c0de80c88ef7) (w 0x18243df81070ef6 0x8c01f802300c2 0x1860cb81d88047 0x326085810702a1)) (q (w 0xfa20ecc0bd1151 0x13dc394477b807e 0x8e01186108e53 0x1efe0ab812107d1) (w 0x1404172850305c5 0x173c14f80a10a06 0x158c02085c9017e 0x2640358099017a))) (q (q (w 0x1c8401181f7037a 0x63c03042e3813e 0xb96163876880c3 0x53e0858107029d) (w 0xa9e14f82a70c41 0x1fc61b283670b75 0x2723fac0f502ad 0xfec01847f7817e)) (q (w 0xfee01f87f48063 0x1c418588cd0bbd 0x17740d488c900ca 0xb9447347f58bb6) (w 0x173c1b387290b96 0x243ef85db0fea 0x1e427b80970006 0x20442e681bd036a))))))) (q (q (q (q (q (q (w 0xb8c37280810b3e 0xb961fd802303ee 0x140c16387cb106d 0x20442e68367037a) (w 0x167c3fb85cf015a 0x7dc17186e50102 0x173c1b387690046 0x167c172880d8fee)) (q (w 0x204437285cd0102 0x8c0fb84f707f6 0x1ca2172c2e300f2 0x18fc331872986ce) (w 0x1f7c3fb85af0c9e 0x23ac07a803f01c6 0x1c3c043808103ee 0x204603c81f50e3e))) (q (q (w 0x173403c84f71019 0x7dc040859f010e 0x6e41728811023e 0x203601182e3036a) (w 0x1f7c02987f50b9d 0x10400180090b92 0x167c2eb880d012e 0x204091811f0b9a)) (q (w 0x204403c81f7010e 0x6d40de81b905ca 0x1e42029c02305c6 0x14c37287f581ea) (w 0x6d40dc8811026a 0x14e172802305c6 0x3400486dd060d 0x22236ec1d7034e)))) (q (q (q (w 0x61c05b87cb05ae 0x6d43bf86bd007e 0xb9402986dd0dca 0x70a011c02305c6) (w 0xdd2029c0cb0652 0x1d141f142e389ee 0x1734171859e85cb 0x140c27b834a85c7)) (q (w 0x16e418f857e87c7 0xa84129868c8dbb 0x1d16372878e8d1b 0x2122208c7810821) (w 0x63c0d3478f8a06 0x1d140e180f50f97 0x1e443a2480d8046 0x2034408c10b020e))) (q (q (w 0x1c3c0fa877c9047 0xc142618486904f 0xfc3df88269067 0x208c0db874501ea) (w 0xd9c1a548239022 0x144c2a380e8904f 0x20f601c809c906f 0x21063d8800d0d8d)) (q (w 0x27c2e8c0f50ba1 0x21564118847807e 0x99242bc503107d 0x182a132c35f0fa6) (w 0x1a3628186010d1a 0xc1c007824b0031 0x92e1b287688033 0x23aa42cc09703b9))))) (q (q (q (q (w 0x1da242ec77d03ee 0x13dc2e685cf109e 0x180c1ba85a28ed3 0x1da40fb83758c02) (w 0x3416383070652 0x1e404380810f62 0x67403081df0386 0x8c41184f7020e)) (q (w 0x35c0f9476990aa 0x63c05d85090386 0x1eda427c023034e 0x140c2b386031092) (w 0x172442485ce90c3 0xc2c43081f70ac6 0x213c020800b060e 0xcc04c80a10a06))) (q (q (w 0x208c0d381d5013e 0x1b1c47341d590aa 0x75442c46c78016 0x1b1a424c8230ed2) (w 0x212404c884f810e 0x212641187690fbe 0x98c285868d0c11 0x23240fb85670bfa)) (q (w 0x8cc0d3808705ba 0x1f7c11b83c5043e 0x98c1d8830484c7 0x27404f80c10032) (w 0x1da442a88231092 0x180c41f85a28033 0x20fc2e742638c02 0x1a3628185cd0b3e)))) (q (q (q (w 0xc2c34681f704c5 0x168a131c503060a 0x13dc3008603104e 0x209c2e7468d8a06) (w 0x1a340fb85cd0b3e 0x21c0408263058e 0x27404f80a100f2 0x2154411850309ee)) (q (w 0x21c0ee40198032 0x75400c86c704c7 0x6641187690fbe 0x27c0eb87b1034d) (w 0x24a346c3090016 0xcb406f813906ee 0x8c0e1885d00a6 0x140c1ce86028ed3))) (q (q (w 0x209c1ce86a4904f 0x844014809306c2 0x28428180bb0682 0x1f02014c1290616) (w 0x4a401480cb0df6 0x1da406b80db0376 0x75416e818f00c6 0x2417387df034e)) (q (w 0x27c019800b060e 0x215400c868d0132 0x1a92014c0231046 0xec41ba81f705c6) (w 0x13dc0e180dd0252 0x48c1e141d58046 0x7540db842710ba 0xc1c04e82e705ba)))))) (q (q (q (q (q (w 0x3ec083800d0012 0x21c04081d7034e 0x1a34163802900f2 0x6642a88230032) (w 0x1fc42d4836f0c95 0x7563cc86228053 0xa22171c2c907c5 0x9ec0154375805e)) (q (w 0x1182015c04d00a2 0xda43084051824a 0xf8e24788ba84f7 0x1d72230c0c901c5) (w 0xcec32240298052 0x1a9607c81548d1b 0x484222475d8f2a 0x35c09580c88ed3))) (q (q (w 0x1cd627087348f33 0x1fc61ca803b110d 0xd62160c2c10439 0x9242094827810a) (w 0x73a265c4cb0222 0x116426f81470036 0x10241f7401b8232 0x20fe37781a28813)) (q (w 0x692424c5070895 0x216642d8855898e 0xa42384c5070e11 0xc642c1485b84c2) (w 0x91c20948618bf2 0xfc07a800e90cb 0xc4c18c858c90cf 0x166418a865890e7)))) (q (q (q (w 0xc7c2c4487390e6 0x120c0c348758c56 0x21d431c4187832a 0xd9c39a448390e6) (w 0x161c18a86148e6b 0xc140c381a290e7 0x133412188b0830f 0xc1c0d2818701ee)) (q (w 0x183c2ff80190a0e 0x1614301831f062a 0x181a0c3c30b0c0a 0x87c07280f705ca) (w 0x17fc4118307034a 0x14242c2860f0632 0x13f40e2830b030e 0x7143a281f50a02))) (q (q (w 0xb9600481a4830f 0x8c3624823813a 0x7140c3874510eb 0xd841ac8028830f) (w 0x1b8e22c86e29103 0x22c2115c2f90455 0xe4444a488987a6 0x8ee255823a9117)) (q (w 0x152229ec38d0a79 0x1d4445b454989be 0x82e10582cc911f 0x4ca166c4d510f1) (w 0xf3c2a9413389ae 0x154e0fb8696879f 0x51a34bc0ad1099 0x7d424e487983ee))))) (q (q (q (q (w 0xf2e1e58530893b 0x14a298c39305f9 0x7dc365405380d6 0x7e0fc801e912b) (w 0x8ea0fcc3890739 0xe3445a423b871e 0xe3e22c8548871b 0x20822a4c4530aa5)) (q (w 0xe442a7482188ae 0x1b4e05986d28a9f 0x237a450c4a5119d 0x12ac46b48ab89a2) (w 0x88c14f8374915f 0x128424443758716 0x3d43cb438b8ffe 0x217e227885e9163))) (q (q (w 0x15f211fc261047d 0x14da45ac627053e 0x3d40aa41e783ce 0x7143fa8744916f) (w 0x14c611185308feb 0x22e631382230ce5 0x104a053c0a70b45 0x40a291c3ef0a46)) (q (w 0x13f43794103830e 0x49c21846f38a02 0x1b5e0fa86d69177 0x20360db81c51019) (w 0x22f62b782a10c31 0x112a375c0390dd5 0x67a45fc43104ea 0x199c071419f81ea)))) (q (q (q (w 0x140c36a870c9183 0x159c0118585030e 0x6dc3be86d702da 0x183c0fa87f50216) (w 0x1b1436b418783ea 0x181a0c3c1870dab 0x63c1fc81a701ee 0x8c08581c30206)) (q (w 0x1fd40fa86d50352 0x40e0c384b10dae 0x61e31b84910c75 0x5bc3be880d0349) (w 0x1b5c081860b02e6 0x1b12081c1f50fea 0x640d141f58032 0x1b5c07a81028dab))) (q (q (w 0x55408482928207 0x1b5e0c286ee8213 0x19a21bec37d0f81 0x1bbe33386630922) (w 0xf44071470d81c6 0x20360bf80e28feb 0xc5a175c2eb093d 0x49428a4317822a)) (q (w 0x231616b8486893f 0x77c0ee81f11019 0x232601a8156918f 0x232e078880d0345) (w 0x1eca467c04302ad 0x1ece18283090482 0x10c2114c229051d 0x233209fc8bf027e)))))))) (q (q (q (q (q (q (q (w 0x3cc40648cd8632 0x13b2468c1a3034a 0x11e21f1c34b07c6 0x3243fa48d3899e) (w 0x6ec3fa48d780c2 0x44446848e1836e 0x239607983ef11c7 0x38a474c50b0b29)) (q (w 0x186c07148eb8b1e 0x23be076815091db 0x19aa478c103039d 0x5a47bc45d08b2) (w 0x40c371487f90fe 0x5f6081817c8dc7 0x165a47dc4df039d 0x211601d8657108a))) (q (q (w 0xa1a480c64f01c5 0x19740714909805e 0x1f4c3d98358921b 0x92434447b385ae) (w 0x40c0e642498486 0x243e26a865a8fa7 0x244636b84c11061 0x1dba489c1230d91)) (q (w 0x21c0ef4915810e 0x3c448a89010246 0x134c31e86c3034e 0x195c26886530a66) (w 0x243c2f5865b099e 0x151c06983e08a67 0xae4237490f8a26 0x10c4233813e922b)))) (q (q (q (w 0x245e46581a488cf 0x72c0e680210235 0x40c28240218206 0x246601d85048237) (w 0x1a2e3cf868b0c15 0x1e7e22f84590c3d 0x122a1c7c43b071d 0x116c144491b830a)) (q (w 0x3743e7491d8446 0x247e270834c8f9f 0x51406b80e50a45 0x552490c115024e) (w 0x1ee4148492381da 0x14141408615124b 0x17fc2a481f7005a 0x1b64128850b0c6a))) (q (q (w 0x2444361428187b2 0x40c493c5e70a93 0x1b6414089189253 0x18ec268892907b2) (w 0x18dc20e841b076e 0x125425c42818772 0x11c406985470a26 0x106c0c384b88837)) (q (w 0x20fa20dc5c10c5a 0x1b662f3841d830a 0x24a626784d50c6e 0x1244069492b8c76) (w 0x14441e58519096e 0x7dc49585048797 0xf6436f83b708ba 0x2452496c5ff083e))))) (q (q (q (q (w 0x54c14881090856 0x179a084c2b9007a 0x245624781871062 0x3f407181b50d89) (w 0x15a497c7690c5e 0x179a02bc491092a 0x18ec0f28931893e 0x4c402b49338bfe)) (q (w 0x13aa49ac4ed09de 0x80406a84b50262 0xdb41cc8535069e 0xc6e18e831b126a) (w 0xc7631d84d51261 0x18b4309892f0635 0x18ec31586390b82 0x172c18e89330bfe))) (q (q (w 0xedc3198159125a 0x21d431a850b0906 0x24b42e5850b0906 0x6c425e431b8c6a) (w 0x18e41ec86df07fa 0x15c25b43998bfe 0xf6c084856b02ca 0x1b7c2e0862d0e9a)) (q (w 0x17fc31d863907b2 0x24b42e5839902b2 0x236401840578c66 0xa6c2934031897a) (w 0x424248861501a6 0x594098856b09d6 0x6b40fe83cb0742 0x24d41b6836b0062)))) (q (q (q (w 0x18b4309839900ae 0x18e41ec86df0b82 0x18ec285862b083e 0x172c18e89330bfe) (w 0xc63198159125a 0x494362806108c1 0xc6c01881030bce 0x18bc49685cb0ed2)) (q (w 0xc631a8633076e 0x15ac2f380b50ab9 0x15e2338175024a 0x7fc084c1a90d89) (w 0x15c2ff89330263 0x142c3158633076e 0xc431a85ff0c76 0x15e20f85048063))) (q (q (w 0x15aa0b2c3b71255 0x2d42c481fd83b2 0x18e410186d30637 0xe662ff850b0c56) (w 0x172c22e81650a09 0x107c1ec86df0062 0x8c0e140318c6a 0x54436280eb00c2)) (q (w 0x179c2e5812508ce 0x17fc018810303ee 0x1452018c633076e 0x179c0b2c12508ce) (w 0x49423343cb83ca 0xc7626a831d0bce 0x1fda1edc0a10d79 0x1624231850d05ca)))))) (q (q (q (q (q (w 0x18e40ff81a90366 0x2d40fe43fd8062 0x814050887a83fb 0x7b42d381e50bce) (w 0x1dc13a881c88c3 0x69448b80050246 0x6a40d98589018a 0x14342f385a708c2)) (q (w 0xff431d81e503da 0x118c31983b70c5e 0xc6a1fec6390062 0x1b7c20d431b8166) (w 0x172c084863b0c72 0xfe40b3816902c2 0xff4018863907b2 0xc7431d40318bfe))) (q (q (w 0x123c4188186863b 0x172c0fb85fe87fb 0x40c2f381650837 0xc61db86330062) (w 0x18ec1df89150971 0x73403c809888c3 0x284247848902f2 0x7360f2855d09d6)) (q (w 0x6a40e686c30bcd 0x118631d863908c2 0x72c08a803902a5 0x12240bc891503ca) (w 0x13441fc84b9091e 0x5ac2b581090c76 0xf6436f846102b2 0x10ec268863907f2)))) (q (q (q (w 0x46436c44678c76 0x119c2e582810846 0xee431b8455076e 0x18ec21d84d10c72) (w 0x1552140c5ff0062 0x21ec2d3442381ce 0x81425ac0a1015a 0x14d60d486c28a4f)) (q (w 0x149e1df85270bcd 0x17fc31d81e50731 0x1b7c292863a8733 0xa0431a8455083e) (w 0x1b62140c3d90062 0x18dc14085258206 0xc61db80310772 0xa0631b87550e81))) (q (q (w 0x157200ec01d019d 0x155631d80cf8636 0x18ec284803b0501 0xc42838635089e) (w 0x18ec29381a90d86 0x18ac2ff85550bce 0x822aac0310a12 0x148407380218316)) (q (w 0x2462069c0d30a8e 0x5942f384d5089e 0x15540b085cb0a12 0x17fc31d85070c6a) (w 0x62e1db86330062 0x8040c584a901a5 0x5941ed85e709aa 0x5840b385cb0796))))) (q (q (q (q (w 0x170431686330aaa 0x18d431d85ff076e 0x1c7a069c0310a0e 0x24620c5c16d02e2) (w 0x6341e747698a12 0x13ac100836d06d6 0xdb621d84d10676 0xdac0c684230239)) (q (w 0xdb208ec39f09d6 0x184c100811d054a 0x10ec26885c10c5a 0x4760b085cb07b6) (w 0x155408e81e5124d 0xedc06983b90c6e 0x1424315803b0962 0x141c31a863b0bfe))) (q (q (w 0x244436240318062 0x59431983b90c6e 0x40c0fb85e70b96 0xc61db85ff0062) (w 0x1cda069c48f0441 0x18c41df811d8352 0x10c2110c5e70062 0xa96284850b1242)) (q (w 0x6b42898117003d 0x114c1df823d0352 0x13540f282210b96 0x151c2e0862d0bce) (w 0x142c31a8031041a 0x234208bc5090c72 0x6c40d68513025e 0x1704317862d0352)))) (q (q (q (w 0xc410685470c62 0x522110c5090c72 0x148c0728145003a 0x7a40f5851301fa) (w 0x172c229822103fe 0x18b408b81c502ca 0x18cc31883b70b82 0xc410685470a42)) (q (w 0x76284850b0c6a 0x18aa07ec3650c51 0xbfc29340cf819e 0x128c20e8636822f) (w 0x45c31542218c72 0xc4318801d022f 0x5940b085ca803b 0x84100423d8c6a))) (q (q (w 0x59c07385cb07b6 0x18b4283863502c2 0x79426a85210b82 0x39e08e82008043) (w 0x79431885cb07b6 0x7642c4411d8062 0x15ac285862b0da6 0x4740b0815f0c6a)) (q (w 0x151c0f280210c72 0x8600e8031041a 0x172c09280f702a1 0x18e425a834f02b6) (w 0x8f428585070c56 0x170431680210bce 0x14643198631076e 0x740ac8031041a))))))) (q (q (q (q (q (q (w 0x8620283f4803b 0xc431883b70eb9 0xec46f8634823b 0x20da106c5090a0e) (w 0x5a42758491092a 0x8f6268843b02ce 0x8321a7c0f9114d 0x7340c3420d89a2)) (q (w 0x13441db81cd89d6 0x83431c843b03ca 0x8f431c436d803a 0x18b431a836d041a) (w 0x79400e80310b82 0x7f42ae423d8bce 0x56c08e85ca83fb 0x124424a80e90a32))) (q (q (w 0x18e401885c10c5a 0x105c282436d82b2 0x107c00e84d109d6 0x1b4c2c481fd06da) (w 0x141c285862b0c72 0x7f62f381e5047a 0x13441db83fd09d5 0x10ec0fe820d0c72)) (q (w 0x35c472423d803a 0x18d21b6c0f70a46 0x1164282423d847a 0x6a439b83cf8b96) (w 0x107c31584b50402 0xc4318823d0a16 0x8f60fe801d09a2 0x12e2202c3b707f9)))) (q (q (q (w 0x10141db81fb0a76 0x7f411e820d0c72 0x7ee0188631003a 0x6cc2c480c51045) (w 0x14340fd82050352 0x7b42d3820d0c72 0x18c2062c23d003a 0x5120fdc0310e6e)) (q (w 0x21407e40cd819a 0x45420c81dd09d2 0x7ec2e58459019a 0x6c41fe85110a3a) (w 0x142c31585270352 0xedc2e0862d018a 0x169c106863909a2 0x7840f481eb03da))) (q (q (w 0xc400e81fd047a 0x26e01c809a818b 0x5840b585cb0ad6 0x169c10686350a1a) (w 0x31400e81fd03da 0x4741e740fd847a 0x3140ac80fd083e 0x20da062c01d09a2)) (q (w 0x8042758473031a 0xf6c098816702d2 0x134401885c10c5a 0x7431a843b018a) (w 0x12ba07ec5e703ca 0x23ec23a80590002 0x184c258801b0396 0x31426880310b82))))) (q (q (q (q (w 0x7408c816103ca 0x6e25984ea8003 0x431c818d83fe 0x79407e85cb02c2) (w 0x10ec06284d10bce 0x18da000c01d0c6a 0xedc24784731062 0xd6c18b81dc81fb)) (q (w 0xd841b28629010a 0x7b42d380fd09d2 0x18ac09880fd83c2 0x31427c84d10a12) (w 0x400e86350876 0x203426381a08263 0x47c44886fd01ee 0xdb409881590a2a))) (q (q (w 0xc431883b70c5e 0x3f410141318002 0x1344284862b096a 0x7421d80c509f2) (w 0x4c42e581610002 0xedc00082210c6a 0x11b408e4001818a 0xc431883b70dfa)) (q (w 0x7fc0d4801e81fb 0x4640f284f909a2 0x624428838a803f 0x79408c801f02b6) (w 0x13441db85c10c5a 0xc40748519003a 0x128c31b80fd0b96 0x406285070c72)))) (q (q (q (w 0x18e425186370db2 0xedc06280010a0e 0x148c08887368003 0x18ea00ec6fd01ee) (w 0xd3c30a40018002 0x42ff401f8b96 0x1bf407b88548003 0x17fc0fb85cb018b)) (q (w 0x40188631076e 0x7dc1b685ca81d3 0x18c41db862f0bfe 0x408185e70062) (w 0x82074c46301d2 0x8637e80f708da 0x18d42ff81f70b96 0xc4318800101d2))) (q (q (w 0xf2c1014001876e 0x3a61ed863b0063 0x179c45585490ea9 0x18cc06286310aba) (w 0xec31d83db01d2 0x3940d340e98a12 0x40e583e102f2 0x113c36f8431022a)) (q (w 0x18e400e863107f2 0x179c074831d0796 0x13aa07ec46302ca 0x3f421c8461030e) (w 0xfe436f83cb063a 0x18e4231801d0c62 0xd5c31440fd81d2 0xb1c1a3825106c2)))))) (q (q (q (q (q (w 0x14141da881b0266 0x13442338637030e 0x1b7c00080fd0c66 0x118c00e8631089e) (w 0x18ec2ff80e90c72 0x3f62ae863a81d3 0x108408a808103b9 0x4760f081ed0b4e)) (q (w 0x4c61df85e703fe 0x33407282bf0501 0x336288851d028a 0x1e404283bd0c51) (w 0x18ac21b870904a2 0x3fc06641338a12 0x18b40998115028a 0x6a4284803b0b82))) (q (q (w 0x7b40f585e70b4e 0x149c101855d03d2 0x114c284862b0636 0x1f0c0ff40cd8b96) (w 0x4540a280ff81ca 0x4ce22984390862 0x4cc31c84d50399 0x11e40bc81a28267)) (q (w 0xff420e8637099e 0x7fc0d481330bce 0x33431c85cb0002 0x51605d80988267) (w 0x7362d381898102 0x4cc0f281ed0bce 0xa9421c818c8267 0x24a431c85cb08a6)))) (q (q (q (w 0x8842f381e50dbe 0x33428680cd0266 0x33607485ff08c6 0x18ca099c08511a9) (w 0x134427540cd819a 0x179c1fe811d0876 0x1da431c8001071e 0x17fc22984d10876)) (q (w 0x47606680e90b96 0x94c1fa82350c29 0x1d54314863101f6 0x77436485a7010a) (w 0x45410181e103da 0x1344000881b0842 0xc6c07e85e70876 0x7a622985090c56))) (q (q (w 0x20c40c2819b0715 0xe3c21085e7022a 0x10ec26884530002 0x7a431c84a30c6e) (w 0x3a42e585ff023a 0x179a066c63b019a 0x10c35f40e98aba 0x3a61ed80e8823b)) (q (w 0x6840cdc1a903fd 0x6860c3847902f2 0x3dc08e80e90c75 0x113c22886310c2a) (w 0x238436140e98c66 0x1b2428a813d03d3 0x135431b85e7024a 0x142401d8505099e))))) (q (q (q (q (w 0x3dc0d0863683d7 0x79426a80010782 0x3fc1f041a18c76 0x68407fc63107f2) (w 0x7ac31c800103ca 0x5e440b41a18c76 0x11dc23c87e1058e 0x3dc31b8187023a)) (q (w 0x1f7a08ec0010782 0xf141fc83e101ca 0x4282811d0c62 0x47631d81eb0c72) (w 0x145409e88d70d85 0x47426786370d92 0x18ec0d085e7024a 0x3a62e5863301d2))) (q (q (w 0xdbc31481330b4d 0x7fa08ec36106ca 0x2142d3413383c2 0x7360f681cc8343) (w 0x3a606680e90bfd 0x11e40bc888d03fd 0x18e40008637030e 0x114c282803b0a12)) (q (w 0x3fa0f5c63b03ca 0x40f281eb0782 0xec28486390c76 0x242a07fc4530a0a) (w 0x73401d41eb8352 0x5e40f581fe839b 0x18dc1e2818708f2 0xec28486390002)))) (q (q (q (w 0x7ee31d85e7039a 0xf84072819b057d 0x7ec1e0863107f2 0x18e407f85e7039a) (w 0x4282803b0a12 0x1d6207fc63b08a6 0x7fa0cdc1ed0342 0x179c0c2819b0a6a)) (q (w 0x134c26a86370c52 0x17fc31d80ff099e 0x6a444a40ff819a 0x18cc07f80e88343) (w 0x33e28480ce81d3 0x128c31c8509022d 0x1b7a07fc637078a 0x18cc07f83c1019e))) (q (q (w 0x45e29a8204819f 0x18ac18d80cf0bce 0x3fc1e086df0a12 0x17fc074863b0c66) (w 0x409840cf819a 0xbfc268843b089a 0x33c20a83c30bfe 0x3f2066c63b019a)) (q (w 0x45c2ff40cf87b6 0x3f607b837a81d3 0x15ac0ac80f506f5 0x3340b085cb02d6) (w 0x3dc15f40cd8bfe 0x4043f640ff8352 0x406314891f00f2 0x17fa08bc127117d))))))))) (q (q (q (q (q (q (q (q (w 0xf6c07440cf819e 0xfca098c0cf0bce 0x11b435f81cd8016 0x18d41e280f702a2) (w 0x33c2f38125019a 0x18ec1ed80310262 0x141c1cc40318bfe 0x3a2067c0cd0c6a)) (q (w 0x18ac06785e7096a 0x33431a85ff0a16 0x18c422e8280819f 0x33c01885cb083e) (w 0xc606686350c76 0x18ac2ff85270c75 0x7ac06686350a16 0x61c000847902f2))) (q (q (w 0x18dc26785070c72 0x33431a863b019e 0x10c1f440318062 0x107c22a828081d3) (w 0x33c31d80310c66 0x18c2098c0cd0c6a 0x33c1dd8131069e 0x20ac30a40cf8062)) (q (w 0x18cc268841f019e 0x33431a863b0062 0xc431984d1079e 0x33431a863b083e) (w 0xb5418687d08063 0xd9431482610d62 0x142c315862f06c2 0x10c45b40cf8c76)))) (q (q (q (w 0x7ae17288b68263 0x1cdc3a641fb82b2 0x8040d481fa83fb 0xf6c31d81e50062) (w 0x4020fdc5e70bfe 0xc0c067825104c2 0x18cc31886150782 0x107c22c845d08be)) (q (w 0x172c0af856b0bce 0x141406686350bfe 0x18ec2f384d5083e 0x33431a803103f6) (w 0x5ec29c815a819f 0xd941b5847900b6 0x33c31b81870a6e 0x13540f281fb0b96))) (q (q (w 0x42e0862d0bce 0x17fc31d850b0c56 0x33431a85070c72 0x127c319405b8062) (w 0x33e02d803102b2 0x115431880ff0401 0x17fc02d84b5019e 0x33431a850b0c56)) (q (w 0x185415c86ec819f 0x117422f856b0c62 0x17fc07fc5cb02be 0xd3c02182308203) (w 0x115422b86310c2a 0x33c49985150c66 0x56406686350202 0x802067c05b0062))))) (q (q (q (q (w 0x18ac02d84b50a6a 0x33431a85ff0a16 0x18d406780568203 0x6140cd4057819a) (w 0x16c02b84d30c52 0x15e31d85ff0202 0x18ac02d811d09d9 0x141c31c81870a16)) (q (w 0x18ec02b8637099e 0x7f431980cd0c6a 0x16c25a82010352 0x18d42ff850b0c56) (w 0x1fcc31840cf819a 0x6a406785cb08ba 0x18ac02d84b50402 0x33431a85ff0a16))) (q (q (w 0x18a441385a680b7 0xd841b2836f058e 0x107c02d8504819f 0x18ec02b8637099e) (w 0x3fa02dc0cd0c6a 0x18cc0ac805b1266 0x33431a85ff0062 0x18dc267841f0a0a)) (q (w 0x33431a863b00ae 0x11dc06785368063 0x116400f863080b7 0xeec282845508ae) (w 0x18dc2678031082a 0x18d431d841f00ae 0x12cc100401f819a 0x15e27884ec8063)))) (q (q (q (w 0xc6c36f82ff0401 0x7c2ff850b0c56 0x33e06686350a0e 0x76a018c03100ad) (w 0x179c2d381850102 0x33c0f081e503da 0x18e400f84a30c6e 0x18d4283863b0bfe)) (q (w 0x3d43ef401f819a 0x7dc2e581030bce 0xfc39e4057803e 0x172c08185e7024a) (w 0x592066c01f03ee 0x179c02b80cd078a 0x7c0fb85cb0206 0xf0c07b87de80af))) (q (q (w 0x172c08185e70a4a 0x16a066c01f03ee 0x18e40668637030e 0x13f427b80010a0e) (w 0x7c08185e700ae 0x15c19d863280b7 0x1f7a067c05b0c6a 0x21448140ff8012)) (q (w 0xd941b786290b4e 0x16c31a80cf06c2 0x7c08185e70002 0x1dda02dc0570c66) (w 0x234c3188179111a 0x18dc1dd8187003a 0x142431a8639019a 0x15c02d862b0a16)))))) (q (q (q (q (q (w 0x13f400081f70b96 0x1f3a000c5ff003e 0x20439040578046 0x179c0f685a700b7) (w 0x18ec000801f0206 0x600f841b0bfe 0x102200fc2610569 0x33e1e080cd81de)) (q (w 0x3be0f281030401 0x40624687ff05b1 0x157208ec4db0c6d 0x40c407415b82c2) (w 0xaf4160416583ca 0x72c02c80d082f7 0xdc202cc103039e 0x128c31b40d18206))) (q (q (w 0x66e088889e830f 0x21e20e5c30b0a79 0x12442dd41cf805e 0x1d4c33541fb8b6e) (w 0x115c31141fd8db6 0x134c321420d8cee 0x1a74308422189a2 0x8f626786468463)) (q (w 0xa0625384ab0d05 0x12ea152c4d307c5 0x10c35241fb83f6 0xaf62238432856b) (w 0x19da11ec4d30479 0x232215fc4d1099e 0x48c15e42c1824a 0xc5e189857a857b)))) (q (q (q (w 0xc6e22b844d0c41 0xa9c2b4829d0aed 0x192c26c8684854f 0x117430e423d847a) (w 0x5b40a9431d88be 0x7dc2c04347823e 0x6bc06a434f8b0a 0x5c60b8892281ab)) (q (w 0x73a0d7c36703f1 0x114c31041cf82be 0xbc2b341f988be 0x7dc2e7436b8bfa) (w 0x222c2ea436d8c06 0xdc62e685c90bb6 0xdee2be83650ad9 0xe3e2da81ed0d01))) (q (q (w 0x1f4a1ccc1150889 0x200c2d243b582f2 0xf2e26a864a877b 0x1f0a1e7c55d0c4d) (w 0xf860a4820501ca 0xe3e10086cb071d 0xf8e34084d50be9 0xf2a02fc05f00dd)) (q (w 0x1de433c406f89c2 0x6d40c081a28797 0x2b405a856087fb 0xa040c38638880b) (w 0xa0607d83c2830f 0x19d2204c3650ce5 0x19ea20bc68109a2 0x886110864b09ba))))) (q (q (q (q (w 0x106630f843b0c41 0x19ba20dc0ad0719 0x10863aa86310956 0x190a211c1f70405) (w 0x38a21cc67b06ca 0x135c33d4135826a 0x17e408c8678888f 0x119e26a85f288c3)) (q (w 0x11b626f84d10bf5 0x11ce2fa81190ce9 0x1c0a1aec25106b9 0xf5445d406f80de) (w 0x1c3c26a872288eb 0x136c26a868488f3 0x17ec26785f6891b 0x129c312448d891a))) (q (q (w 0x1654059860a892b 0x12c626e8528895f 0x38a259c63f01c5 0x1ca430644b58ae2) (w 0xc4409d890489af 0x166c18f868689d7 0x144e1b785b88a23 0x18ea114c2670451)) (q (w 0x1a1a28cc59b062a 0x129c38f45138a26 0x125624a86148a3b 0x169a290c3150b21) (w 0x15b2292c5b9094e 0x19fa293c617005e 0x13ba294c635094e 0x119a20cc6270832)))) (q (q (q (w 0x111c342446788da 0x125c33942bf857e 0x119c33d44478c82 0x1ec40d2446788da) (w 0x17c425285f888db 0x14e601b83328a6b 0x19ba29dc2170681 0x1a0a2a3c4a3094a)) (q (w 0x219414945498952 0x162600687968aab 0x19c2259c4970965 0xfb22a3c5470a92) (w 0x128c33f454987a6 0x184e254866c8b83 0x18a630e84a90c45 0x1b5a316c11911e1))) (q (q (w 0xa22319c9130786 0x1174282814907ba 0x133c391416382c6 0x18de2d780e287bb) (w 0x1e3a31cc4a50cb9 0x12b431a466b862a 0xc542f3469d8cda 0x12141f846a58b06)) (q (w 0x1b6616b88e68d97 0x1a2a36dc4350139 0x40c0e8468b8286 0x1bb61c9891c83a3) (w 0x20821c4c3890e69 0x117c1ba470389ba 0x1a6e0fb869a86eb 0x5f2384c10303fd))))))) (q (q (q (q (q (q (w 0x117c0e7417d89be 0x1c3e22f8146839f 0x12f239ac1f703fd 0xe4414544bd894a) (w 0x12c61c884b08e9b 0x9ba018c4fd0061 0x99416d82e9042e 0x9be043809884cb)) (q (w 0x210216dc2e5013d 0x4ec0714753810e 0x1d66017883a8eab 0x15ae2b584a70af5) (w 0x179228ec51d1181 0x179a3aec5f10446 0xda42d0476990c2 0xa429b47778bd2))) (q (q (w 0x1de632c86570cb6 0x1caa376c2a10dd9 0x3dc291472b81d6 0x179c18985ea8fc3) (w 0x19b422d86208bcf 0x12442cd46918d22 0x19dc22a866e8fdb 0x194422d86188fff)) (q (w 0x205e22d8626901f 0x1a1a40dc4cf0d01 0x19c25b481d899e 0x11e15080470972) (w 0xb5c3d587c10609 0x132c36581a680cf 0x12e6350888e896f 0x17c2365c8170ce5)))) (q (q (q (w 0x240240bc5f5089e 0x208638f88c10626 0x209e2f584db0cad 0x1952415c4db0be9) (w 0x20de33f86350626 0x20ee34184db0bf1 0x20ec189811d0bcd 0x179c2fc411d904e)) (q (w 0x194425286588bcf 0x20ee01786e2904f 0xfca420c0191045 0x6cc44a48518996) (w 0x222e058856690c3 0x22462f080b30b05 0x176244fc1e50da5 0x168a453c60b03ee))) (q (q (w 0x137430047298e52 0x222e4458584917f 0x2460c0bd0131 0x23261858313060a) (w 0x17920e8c17903a1 0x138430043bd877a 0x138432248d38bc2 0x6a43c548d58bea)) (q (w 0x235e0ad86868f17 0x237e30384550c11 0xd94472c1e50061 0x23be0b988ee91f7) (w 0x240e2f8845b0bc9 0x19ca485c3e50bf9 0x14d4252860711ca 0x22e426a875c91cb))))) (q (q (q (q (w 0x18441b785a28ebb 0x239420486409173 0x13543134409894a 0x2d4059855e91cb) (w 0x2466350837e922b 0x10142d180ab0acd 0x247606088a8880b 0x2ec04e49218076)) (q (w 0x1f263e4803a9247 0x5ac2d286e10bc9 0x43f586b70726 0x24843f3803b0a16) (w 0x1e2c2d247eb8106 0x27c05080bb05ca 0xe4c2f287eb0132 0xec28186b70002))) (q (q (w 0x6a434d87e88727 0x28435b82e5007e 0xe4c0438099013e 0x1a6a1c9c9210fce) (w 0xecc42d478b8366 0x1cfc38043b38076 0x16e4197857e8e03 0x160a39dc73b03c6)) (q (w 0x202c39d85f9065e 0x21c35b87f7083e 0xecc096803b013e 0x2ec050892107fe) (w 0x10404f80870f0a 0x5da096c03b0726 0x5543df850b0216 0xec49080f50d8a)))) (q (q (q (w 0x4b4020809f010e 0x794478412d8726 0x231419084a0865f 0xffc01d87fb0dd2) (w 0x3d40744393825a 0xc1c168822c81d3 0xece01d87c1060a 0x5540ab810b0ee1)) (q (w 0xebc1aa828e8943 0x1043c28307013e 0x4b401d82330f8a 0xfc3938796851f) (w 0x10d43d243af81ea 0xacc04f46e98076 0x1eea159c03b010e 0x4b415987970dd2))) (q (q (w 0x16da159c3c30726 0x16ea1c9c5f70f1a 0xe4c3b185fb0f1a 0xeec1fa439389f6) (w 0x3ec3ec823705ae 0xeca159c12d0566 0xec16b87ab0ea2 0xec15787d089f7)) (q (w 0x98c0d481328dd3 0x39408a8797034a 0x186c0178149028e 0x13fc28185d30ae2) (w 0xebc35b879d051e 0x248409682b309f6 0x160c0d983928293 0xc2c05087010bf2)))))) (q (q (q (q (q (w 0x10d41468307013a 0x1bec04380830b12 0x1adc3ce81490766 0xffc01d8921075e) (w 0x107c09682b309f6 0x4b41158000825b 0xc1c169822c8293 0x8ae01d87c1060a)) (q (w 0x1f22116c47310f1 0x104147c09f083a 0x27a159c12d07fe 0x19121c9c12d0f92) (w 0x1bdc31043af8dee 0x18721d7c3af0722 0xeba1d9c6410722 0xc1c18580090f86))) (q (q (w 0xf0c0a4828f0016 0x4b41d983ff0fb6 0x1f12147c3c30566 0xe4a159c71105ba) (w 0x1f0c10243af886a 0x27c04e87530142 0x1adc3ce81490a06 0x38a1d7c3af1242)) (q (w 0x1f3c0bf81d7029e 0xe4c1d786c50efe 0xa3c363809f0fee 0x52409683ff0076) (w 0xacc4188392851f 0xa3c1eb87d70082 0xa3e0a4812d0786 0xebe10b825d0dd1)))) (q (q (q (w 0xe4632283910c41 0x2743ee80a110c1 0xffc3ed803b0fee 0x45a1d9c12d0d6e) (w 0x69c14684850f9e 0x2400588e70fbe 0xec15d83b305ca 0xebc1c883ff0422)) (q (w 0x45e09681490456 0x3d401f87df0725 0xe4a08bc28f022e 0xf5441888bb007e) (w 0x45c1e883d701be 0x1e7446d4117851e 0x1adc0508051034a 0x27449083930ea6))) (q (q (w 0xf1415986c7013e 0x4b4281828f022e 0x1a6c2b641178292 0xf4406f84748457) (w 0xec2858116851f 0x3ec25b87f2822f 0x23fc19082dd046e 0x45c3ec812d0076)) (q (w 0xee01d850b0292 0x9aa08bc3cf0bc9 0xb4c182412d8a92 0x9ae054855e8293) (w 0xaee05280af0ac1 0x1652135c26b0afd 0x1982169c577015e 0x198410e43918a16))))) (q (q (q (q (w 0xebe0f2833a8727 0x10ba0a2c0830289 0x9aa1d9c3d107aa 0x2942d0426b8576) (w 0xec28242bb8b06 0x189c258864a879f 0x114433a43ff8cf6 0x1a34321441f8636)) (q (w 0x12de08c870e88eb 0x13ee31284a50c39 0x182433c889f0b25 0x27a27fc1030ca6) (w 0xec40f450388ca 0x196c46186108a93 0x79420c45718076 0x2d42b444198bfa))) (q (q (w 0x194a2c4c6190bfa 0xebe3018655075e 0x1a362b680b50c01 0x220a35bc0b50ae9) (w 0xec1ce46e98076 0x18040f284748def 0x94c0e384b088eb 0x2d40ec8564838f)) (q (w 0x21b2258c5e11122 0x73a380c03b0206 0x84c1bf470f8232 0x2dc249473b8422) (w 0x141c31286d30b0e 0x40c30c85fd03ca 0xd223a8c50b0702 0x4640be84250aae)))) (q (q (q (w 0x194a1a4c03b04a6 0xec03d45578d6e 0x1d6601d87588d6f 0x1d8e35e808f0e41) (w 0x2dc35e47718702 0x142c3b8478d8702 0x15ec47d85048ee3 0x1e9601d81030ade)) (q (w 0x13fa1a4c1e50691 0x57c3d2834903b2 0x1dc443f879f0aba 0x142c0e2806f06c2) (w 0xd2601d85070ea2 0x192422b80310235 0x1bc1b083490c86 0x7942838751038a))) (q (q (w 0x2bc2b743498076 0x124a27fc9150b1a 0x10221a4c3490142 0x714081854f11fe) (w 0x1026300860f0c06 0x1d642c2878d10fd 0x153e01d86030162 0x153c3acc8a90acd)) (q (w 0x115c12984090142 0x141c1a486010c12 0xd2628581c50ea2 0x9cc217848510c5) (w 0xc1c174837f04fa 0xd261a4850b060a 0x196c45a85710af9 0xb1c1a580790852)))))))) (q (q (q (q (q (q (q (w 0x7140378361060a 0xd24325850b0702 0x24242be43498076 0x102601d8627116a) (w 0x17f4301807b0acd 0x9f448c407b8076 0x181a2a6c54d0782 0xc122a7c5fd08b6)) (q (w 0xedc25c457191e6 0xf3601d83cc8973 0x124a3a8c0890a05 0x13b23a8c7510176) (w 0x181a069c7d301a6 0x1d42276c60f094a 0x107c30f4751838a 0x23c249431b8636))) (q (q (w 0xd243a8850c811f 0x71e21d81c68693 0x140a08dc03b0235 0x107e1c0808f811e) (w 0xe2e07083d10715 0x18221a4c5090691 0x7942fe860b038e 0xd261a4841e838f)) (q (w 0x23d21cfc03b073d 0xe8c1a4441f8076 0x187e24281a68927 0x239c3ca87518012) (w 0xd041c080b7013a 0xd24249873b05de 0x1bdc19d84ae8ee3 0xcec43786748677)))) (q (q (q (w 0x106423a81c7075e 0x1dc419885070636 0x71403783610a9a 0xec24983490616) (w 0xec1878098838f 0x1294336430f816e 0x714037830e8637 0x34c03c851e861f)) (q (w 0x7941ce80a10d1a 0xb1c18786010c7a 0x71403783c3111e 0x34e01d83410616) (w 0x10bc04e875111cd 0xd04069830f816e 0x9f439d838106c2 0xd24177837f04e6))) (q (q (w 0x161a069c1c70926 0xec30c85fd110e 0x28445484fe838f 0xc2c1b0839d0677) (w 0x27220cc03b0662 0x1bdc1e480a1005a 0x1064304860b04a6 0xcc40e38507075e)) (q (w 0xd24185849301a6 0x221c31e41c786c2 0xd840e3858b0c02 0x34c19884930616) (w 0x3ba0e3c03b0692 0x15740b4816700b2 0x11c4219811503ca 0x6a441140598c9a))))) (q (q (q (q (w 0x20f443f81610e12 0x195402c80a109fe 0x71430181e50a0e 0x8c202cc03b0662) (w 0x1d620b3c3490616 0x16140b380a10162 0x1bc19880590832 0x9f413980d3038e)) (q (w 0xd24177849306fe 0x1e41ff4059838a 0xd0418780b70132 0x1cec417838106c2) (w 0xbbc1bf827d0cd2 0x34e24980590692 0x34c19888870b35 0x196c18583610c22))) (q (q (w 0xec1a4849300b2 0x78c25285b880b3 0xec1a540d38e86 0x5a618d867e82cf) (w 0x199a069c1c501a5 0x222c30141c78c72 0x1fc42c3430f89fe 0xd26366860a8637)) (q (w 0xd2e41881850a95 0xebe04e803304d5 0x2621c0c3ab0701 0x2721d5c3810112) (w 0xe041d583c981fe 0xd160fb83448703 0x15941d5c6b70bd5 0x141c1a043ff8bca)))) (q (q (q (w 0x2dc47f873b05de 0x3f2177c3810a16 0x142c1ff40fd82ea 0x1adc2b3417586c2) (w 0x21ec0ba43ff8bfa 0x5d6177838100b2 0x5d60ba82ef1151 0x17a2177c03b0ae1)) (q (w 0x12c42f54419914a 0x142c0ba88a508eb 0xc2c047417580b2 0xec1b085eb073a) (w 0x1642858381083a 0x11d21cec1750786 0x164285839d083a 0x15ba0bac1750786))) (q (q (w 0x614213439d8d36 0x5d2047c08f084f 0x2043b541758a0e 0xb1c25c88188927) (w 0x17cc2fd85f5079a 0x5d445283610bca 0x3e41fa44af80b2 0x2244198841e8963)) (q (w 0x17d42f58253071a 0x229420fc5e50be6 0x1641b084af0a12 0x16420c81750442) (w 0x17cc1e685fa8833 0xb1c20e83610bca 0x10641e186a1111e 0x123c41843cd80b2)))))) (q (q (q (q (q (w 0x190c322843b09d2 0xd841e6864b0bd2 0xf0c0ba822100b2 0xd8420f43cd8832) (w 0x109c44e441f8a12 0x8840ba83cd083e 0x5d620c83c300b2 0x5d402c808f0bd1)) (q (w 0xe0420c83c3079a 0x5d63b18380811f 0xf361be876d02b9 0xe9c20cc5350a09) (w 0x17bc1c0837d02ba 0x179443f845f00de 0xec0ba874500b2 0x21fc22f841882bb))) (q (q (w 0x153401d85e50e8a 0x57402c806f011e 0x56428a415d82ea 0xba6174833e82eb) (w 0xe040c2838b0799 0xff43fa433f82ba 0x22743ef834101e2 0xdfc1a58273057a)) (q (w 0xcfc047873b05d2 0xcfe284815d82ba 0x17d21a0c03b0ab5 0x17942f58475071a) (w 0x574283805906c2 0xaf40f44059867e 0x9f4139842f00b2 0xcfc0ae82e906fe)))) (q (q (q (w 0x1a2c4044059811e 0x5d4102408f8ace 0xec26e855082bb 0x7560ea862482eb) (w 0xe820f4c03b05f9 0xec1a642738076 0xa1e01d828684fb 0xa2a144c03b0511)) (q (w 0xec3a0428b8076 0xbf601d87f885d3 0xf1a19fc03b11b1 0xec068434b8076) (w 0x5e01d801681a3 0x22aa1a6c03b0d2d 0xec457437d8076 0xe0601d891e86ff))) (q (q (w 0x12021d0c03b10d9 0xec15243a78076 0xf1e01d8828854b 0x1ce21e6c03b0d5d) (w 0xec0b143fd8076 0xee01d884c82c7 0x168a20cc153002d 0xb1c0f4441f8176)) (q (w 0x11d61b486e8884f 0x11d2240c84b0525 0x55400b447584a6 0xa1e1288286895f) (w 0x12e6183821f0511 0xe7a26ec5070cf9 0x142432b44e986c2 0x14161c6862289ff))))) (q (q (q (q (w 0x1a1228ac3650d6d 0x22542ed454b8aba 0x1546285867c8a9b 0x15422adc60d02d6) (w 0x15e437585db02c2 0x1fba2a8c60d0ab6 0x151c04e8099109e 0x165a2adc509030e)) (q (w 0x156c05080bf0d52 0x183434184fd0aa2 0x1cac1dd45518a12 0x1f3c406810b0336) (w 0x156e07b8737034e 0x82a2b8c1610c19 0xe7a105c2e105f6 0xbaa14cc29906c6))) (q (q (w 0x6560d18305032a 0x17da170c297073d 0x154432b811f104a 0x6dc38581a90c1a) (w 0x1b140de85970376 0x21446342eb8d0a 0x2cc175815c85f7 0x1b140d481bd0b2e)) (q (w 0x18342a8865709fa 0x57439b854682bb 0x15e405a820485d7 0x42c0c7870b02da) (w 0x56417581a9034e 0x154432b84fd02a2 0x5742a380f70c1a 0x6e42ad879685d7)))) (q (q (q (w 0x151c07b81a50cc6 0x47c3cb436382ba 0x63c17583630e16 0x151c07b81a5034e) (w 0x6ac06a415d82ba 0x6ae283854681ab 0x1a12175c5070d05 0x1fbc0d5436386ca)) (q (w 0x10a604084288357 0x7b41b7803105d5 0x156e30685510cae 0x165c27e86a90d05) (w 0x10a42bc815f0926 0x6ac342855b0b6e 0x141c306815d0bb6 0x13f417f82048357))) (q (q (w 0x5742ed85710c1a 0x23fa2adc1ab0cfa 0x14ac21046398616 0xe5c210452b8ab6) (w 0x96c2de46438ab6 0x2e42db83670c8e 0x1bdc17e82970af2 0x19f42a8865704e6)) (q (w 0x14ac2ad84210356 0x190c142802d013a 0x156c2a384210cc6 0x183427c84fd07c2) (w 0x176c0d5867d0ae2 0x654266425b82ba 0x14ae44481a4832b 0x68418381950486))))))) (q (q (q (q (q (w 0x151c33e85db0c1a 0x5740d5855b0842 0x656185827282bb 0x96c311829d02ba) (w 0x154432b81ab0cfa 0x165c0ec857882bb 0x5740d5c0b3016a 0x5762a886570c1a)) (q (w 0x19f412dc453079d 0x15460ae83ce8843 0x96a0d5c1ab0c19 0x1f413e455b82ba) (w 0x21f404086da80fb 0x7642bc80a90b6e 0x17da2b8c60d0142 0x16f634283bf0312))) (q (q (w 0x7dc2fb809b0bb5 0x1bac00b409b8206 0x19f40d985bd02c2 0x26c284850b0d06) (w 0x2bc2bc80a50b6e 0x195c30685710b2e 0x7dc1e7409b8356 0x15c644a867c8357)) (q (w 0x6aa1a8c35100e5 0x90440241ab88a6 0x2043944241848a 0xb4145424580f2) (w 0x190e043835a8b7b 0xb92322c6ed0c15 0x1e3c18a85850046 0x19363db80330ace)))) (q (q (q (w 0x8c136c26d0b09 0x135a331c3670346 0x168c03c8663030a 0x135e04386010102) (w 0x2ae05080ab0eb1 0x640d286c30ea5 0x2ac26b85ff0cc7 0x402055c0810b46)) (q (w 0xb8c30681850ee6 0x140427e85ff1216 0xa52171c6070c02 0xa84144443d887a) (w 0xa961b482a489af 0xd943018369083d 0x1a3619b8602883f 0x3ce07981110399))) (q (q (w 0x1814468876f0efa 0x40c2f08087013e 0x1f3c26383f28d2f 0x24172800b0046) (w 0x1784043809f0d2e 0x111432246978206 0x1edc13285670246 0xb417c80410066)) (q (w 0x40c2f08087013e 0x191634b83c50c0e 0x193430180bb03e5 0x26405081df02fe) (w 0x1784043809f0c8a 0x74c0d341f38206 0x21c04f800903e6 0xa2a0f9c1030bc2))))) (w 0xb4280864304a2 0x40c2f08087013e 0xc87 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(11,11677450286),(12,14429921343),(13,37783433413512129942093881),(14,1117024664487215279),(15,1085496717913841871),(16,132506655146159),(17,12416393279),(20,123159933321309),(21,53199082463666751791022216),(24,37783396511001936975593504),(29,563003285641101341),(35,164716274055711363732857018005503929884686),(39,936845490254913676),(40,8670987648019868377263),(41,537330963638765373199603695760),(43,136351858401343),(44,1094496220117393614),(45,12550791325),(46,27808651428791457931272211),(47,6789217058629136621704),(48,102816753819818),(51,8966176091094701007063),(54,6124868536505014698066),(55,14631256187),(57,1080993118353596618),(61,8265069165716129185824),(62,4501419935183594037259),(71,594254744245128174377065898022),(72,8966198612941531087050),(77,16241279009),(83,702614872478982169),(85,842258348979519551),(98,136904701657263),(99,1094503917571063974),(100,101716571013289),(102,1121523315976298665),(103,9187573052624927580329),(104,63229301415995),(105,74961887021007882399752251),(106,122105197422657603369189401),(115,8523183927726891827232),(116,128656753508527),(119,562985691509096480),(121,127006009532559),(126,132506654728337),(127,16308985999),(128,1094498968896454834),(129,516155),(132,1433657),(139,7600896270784342130720),(141,67078129041467),(142,74962330049162661013184601),(150,9150666051479267909830),(152,13892976815),(153,851216067862134832),(154,1026919682966642856),(159,1080993118353236138),(162,15101288605),(164,133605160050901),(165,2398355985747641892881),(167,833262149740863630),(173,4612194960923368480800),(174,16241320050),(177,2474733777227173977610645212897294),(178,833234654902837280),(179,549489738181656602),(180,1117024664419229808),(184,96218610016398),(186,481935743771099215),(189,1085492868750647441),(190,481918149437308975),(193,1044962122311327951),(195,136355683942519),(196,15101026461),(197,7896017208799139078230),(198,2535603294400441290637055250366512),(200,103915862720668),(202,119303521828896),(205,127008761127081),(207,12349489327),(208,833228057832972320),(213,549504033309073455),(215,436899197539844125),(227,136354878759031),(229,977343248056573984),(230,127558852329615),(231,355820107844632593),(232,806211407468380186),(234,1117025762320228430),(236,1253521),(243,4612231017210392829981),(244,531473140380483654),(245,12349472943),(249,8929210523903504941119),(250,14429839423),(252,131955220668463),(253,73145768015836494453735452),(254,131957100691567),(260,972886933268275348),(261,294664187425529203101050404882),(262,1089999766509469807),(263,6604483882421463040082),(272,15705260155),(274,7895990143215137570841),(275,614091710584585833374241325254),(276,70730204164734479723208846),(277,65891770236650222722080800),(278,4868357717033969637900457022447630),(279,1117024664487215270),(280,981838050986819616),(285,517963990832963654),(286,16242131067),(287,8670996655768945770638),(288,1058466323519627465),(290,463036424811430325843462193215),(292,1094502817254269129),(293,4612235510914348630042),(299,1058466323519676623),(300,133055538471123),(301,549504033309048879),(305,120409141239978),(306,8929278094399113904282),(308,133603280773274),(309,702645114417717281),(310,5608247098154932502560),(311,14698373280),(313,53332220182560),(314,129207784546474),(317,51133398122525),(318,549489738181591066),(320,15705333927),(321,133055739773139),(322,1121521666105204940),(323,914291202865094670),(324,495439944778039310),(325,495439394686681102),(326,123709488152729),(327,129207985717422),(332,436899196936232992),(337,1121529913046376658),(338,73448811145478948190920730),(339,1080977169931051089),(341,1067478470241165512),(342,15571149007),(343,1026944424327389391),(344,120407060496417),(345,133055538454735),(346,127007485984943),(349,6862891440529069260833),(350,1058458625931436205),(351,16242262139),(352,1058448728514674833),(357,1085496717980950733),(358,563009333156601885),(359,1058448728716075162),(361,8855121781696299016225),(365,1507482),(367,1058460275534569670),(368,114905475416096),(369,38219726974010530803486434464853442586),(370,1507471),(372,563014832325771326),(373,133057081180274),(375,7969961780838795010122),(376,15503851727),(379,8855446081008020537488),(381,8412701688745696755869),(382,508960090112655377),(383,1892409),(385,1058470170803519662),(390,1085492868750647503),(391,123155504037921),(392,1094503917571096746),(395,9150233632238566301712),(397,62265287957251557497094209),(398,126457662529583),(402,1026940026482163865),(407,4612235493320014774298),(409,125358755668110),(411,436896997979717657),(412,1121521666105114777),(413,123155503390753),(415,563016481593212990),(416,463043376503940595170323161170),(418,508942496047685664),(419,842269349196734606),(420,1080949679992578107),(421,563003285104230429),(422,563003285641371677),(423,95667712679960),(424,8855495625552663634131),(425,8670987640872774353070),(430,990912328638873675),(433,1089933788496765019),(437,927820692370874383),(438,123156980039743),(440,599232500292460147552742465582),(441,8892398110452433166478),(442,3800466176182080364561),(443,1026942225773822109),(445,981863890114289680),(446,563014832191529022),(447,517974437468495934),(448,414381198463688730),(449,8707921672962785788108),(450,1058449279075868826),(452,436899197137412125),(453,136355751174322),(454,508960090381475872),(455,72541304853796812260499488),(456,15369773168),(457,1080980472493310064),(459,14497276111),(460,1085496717980573739),(461,553996086655254608),(462,67705158993093764248363040),(463,53332488618016),(464,563014831990071358),(467,563014831788646462),(469,67706708501589254056706065),(471,720661712487325729),(473,15772459210),(474,806211407535628314),(477,16242262243),(478,62266542601553249636319264),(479,562985691509096496),(481,15705358563),(482,16242229475),(483,549505682375499838),(484,16308986016),(485,9150639005139001606187),(486,549504033309384766),(487,67078129041470),(493,1433633),(494,810742502201974899),(496,33247858395381452876546062),(497,131953878589552),(498,1035945567341568064),(499,4612122903329330552849),(500,1053944579131490446),(501,133056142303399),(509,1433770),(510,4501523518525920698394),(511,7600707130047165104160),(513,1085463728604979342),(514,85771571437601),(516,62264992930953464291868719),(519,1080992019110232232),(520,1117020816129319080),(521,1117024664621220008),(523,131957099815024),(524,792727002435534894),(525,4169401060405050613789),(526,136355751149755),(527,725148265725255744),(528,73148867073344479030657071),(529,292766964349526048),(531,950324398467506246),(532,12550643857),(538,16241868943),(540,1053962166686457949),(542,1053962173465280654),(544,436897547735916576),(545,436897547668422673),(546,1085496717980573866),(547,8486484114706763808800),(549,131957301805228),(560,9150639005135377129515),(562,14497276047),(563,15704998011),(566,14430126264),(569,8855491099955487432747),(570,4612167953620597694493),(572,837768498281513083),(576,114363102331022),(577,1117015867252736089),(582,16241868923),(585,12550643865),(586,1117010369157455950),(587,563003285842886688),(588,114363102470286),(590,562985691509047338),(591,129205167063215),(592,68915671633582329186009230),(599,792724803412279342),(600,127008761233583),(601,539796265136745092988350955552),(602,810742502202146832),(603,32341680539510592244146190),(604,7969961774240919838734),(606,544992736429408312),(613,131957033476281),(619,4169459600052776476686),(622,136905438937200),(628,121502545084448),(629,1094503917571096749),(630,136354877857856),(634,102815814172827),(637,1117019165250478158),(639,136905438937184),(641,14497276058),(642,73147612658715919842508832),(647,1823994135250616330),(648,1116976278793887833),(649,1116978477548707933),(650,4612122917624323768337),(651,15503999177),(652,963853891463290969),(653,133606032556210),(654,9150548929847785488503),(655,10738679953),(656,8486186877131357364311),(657,9150666051479267508390),(658,1117010365802012700),(659,8043708236831480209423),(660,1117024663345487984),(661,1080992019110232248),(662,129207314809039),(663,1013405584474882064),(664,4353895520541424107599),(665,15033393248),(666,1117019163908300858),(667,563016481593065532),(668,125358755668113),(669,9150593986187239162008),(670,508960090113040416),(671,1040451374918820039),(672,114363102445713),(673,1458319),(674,136903627686054),(675,136355684073591),(676,88517196349520),(677,8928737577771030937632),(678,73146432067095200283426848),(679,126457662529600),(680,1089938187684266046),(681,4169459592354651783182),(682,74962256302714915336290446),(683,8634085111984552419361),(684,1053945129088696474),(685,8928773633509708775471),(686,562985691509030944),(693,1117010364996706320),(696,73148867037286541061120032),(708,1008919575892967457),(734,644075225155715142),(736,1117024656970113136),(739,118211460325521),(744,102816082518158),(755,9150593984536695742522),(777,1080990362393010288),(783,133605898215590),(788,1089997567486255182),(790,4501487472134567878682),(793,74962366969658112612966573),(795,810742502202245148),(796,15503908953),(801,8117553724186004291647),(802,8929210515107411918911),(806,5276205702077837991968),(817,118210050613311),(821,29319661214942590274838545),(836,1094495120471548102),(837,131951059410991),(838,8264533202174220697625),(839,508960089509019718),(840,131956832059503),(841,125359158403281),(842,113813011112078),(843,127008290373695),(844,131956831797359),(845,292764765259038737),(846,1080990368768385136),(847,932357836364963985),(849,1094503917638443206),(850,7896044216647773003834),(851,544999334170386520),(853,8855473062466563088465),(854,114363102445735),(856,1058466873409683663),(857,8264843975289668640829),(858,1094495670428688586),(859,436899746691678225),(860,14698373295),(861,1026937277300465809),(862,1433760),(863,1058448728514674830),(864,129205167054990),(865,16308986040),(866,1507503),(867,133055538454671),(868,133603280773290),(869,126457662636143),(871,4464643554371925893176),(872,4464634545523806445655),(873,4464548950739855573017),(874,14429863999),(875,1117026313418793145),(876,133605361377423),(878,9150287705671201398812),(879,136354878636151),(880,292766414593564689),(881,481917598943272974),(882,102266258858047),(883,127558852591791),(884,414381198463688733),(885,15100928145),(887,136355684065397),(888,34156212980577554080808998),(889,4464621029225151324198),(890,4464643552723061112888),(891,53332488683552),(892,7490080713748104462364),(893,1058469622188712090),(894,127558852821167),(895,113811198836890),(896,563014831990071355),(897,481939042305957930),(898,8412728729038447321295),(899,1040449725382910154),(901,1089970077414260850),(902,9150675030637351862389),(903,3947959051882494025745),(904,14430150863),(905,125908511481958),(906,136353804157047),(907,15503605935),(908,1117015867252465760),(909,113811266068650),(910,1695898),(911,963869287847886934),(912,1433754),(913,98967590600828),(914,1117010367815278650),(915,14698373262),(918,13892968602),(919,136355683164224),(920,133055269232704),(921,1094504467595583658),(922,292766964886405167),(923,15503655087),(926,127005338452110),(927,85766269542459),(930,12483674175),(931,783712101432008750),(932,113257147269167),(933,113261375512640),(934,4058693567217867997198),(935,116560246309013),(938,1067478468093370536),(939,72543814295617704243101838),(941,102816149790893),(942,8486430117692468551751),(943,1094503917638443174),(944,1080987070167130256),(946,127007553347726),(947,4611978786491785805853),(948,9150548933144977547322),(949,10537353369),(950,14497276105),(951,102816753819802),(954,37783433413511580656222258),(955,8043618171438351753274),(956,74962330049164858022953020),(957,128655344132262),(958,98967590600768),(959,1458351),(960,15638126793),(961,797205857883873312),(962,1695904),(963,1058466322848465038),(964,1094495670428672202),(965,4464404825654161514513),(967,3579064710501799034897),(968,11812593830),(969,4612194984015663161404),(970,15503999119),(971,16241868966),(972,1053944579802652841),(973,16174022720),(974,1080959577744744497),(975,128656685785135),(976,13893189830),(977,1013423728900710542),(979,132502896615590),(980,1026944424931451080),(981,1058469622188753101),(982,702630265642000443),(983,4464643554372999766072),(984,14430126247),(985,1094500068475199642),(986,114363102478511),(987,9597206592),(988,15101206670),(990,14430126281),(991,837765749569536142),(992,1026944424662982860),(994,14430126287),(995,72542006312015054851145870),(997,12416622758),(998,8375371309099063795786),(999,136351858401432),(1000,13960339658),(1001,549472143847866394),(1002,15101304986),(1004,15503909074),(1007,16308986022),(1008,9150666051479267565736),(1009,34156212967058508257304590),(1010,133603213525146),(1014,684613671666475032),(1015,16242237626),(1016,436899747295928345),(1017,1892536),(1018,124806650757288),(1019,15100747918),(1021,133605361385687),(1022,1026938926232289433),(1023,1089999768120082543),(1024,1094498968963555482),(1025,292766414593589277),(1026,1058466322915647686),(1027,71032804631087402479902918),(1030,1026923531391565992),(1031,1035951073422860384),(1032,102266997907519),(1033,4612231017210325770269),(1034,120409141239986),(1035,1080990366889271354),(1037,131949650665584),(1038,136347697217651),(1040,74961665921321318558793817),(1041,1507488),(1042,4612122903329330626585),(1043,1117019166458437728),(1045,1080966173405634672),(1046,11879653542),(1048,134156727894203),(1049,9187573047676051800249),(1050,15503999183),(1051,9150666047630171045977),(1052,14698152093),(1053,3947959048583220944913),(1055,136355751149746),(1056,14429716543),(1057,132506655146153),(1058,73148276912643758413807648),(1059,1532079),(1060,136905104130220),(1061,1630392),(1064,8855477606204808044710),(1065,1384601),(1066,16712016038),(1067,3579078226248483471389),(1068,136904701657254),(1069,1058466322915647630),(1070,810743601982406719),(1071,544997684231815238),(1072,4464621008332886638617),(1074,1117024664621293736),(1075,13288988808),(1076,8670983144970466771151),(1077,4612217503663067455550),(1080,1058466873409683661),(1081,7896134288640320413774),(1082,11745304639),(1083,8375353294700285845574),(1086,1261601),(1088,1008921775722152029),(1090,4169428084752130891850),(1094,1458233),(1095,1117026313418997970),(1096,837753100084658209),(1097,14497276088),(1098,508942495779250208),(1099,986404330831208590),(1100,129206576603341),(1101,1094473127419191359),(1102,133605160050875),(1104,4464621029226359300121),(1105,8855495625552529318092),(1106,16309346491),(1107,131953073193023),(1108,1310865),(1110,8670996659067816632520),(1112,16241868975),(1113,1892530),(1114,927820696397815889),(1115,11812593806),(1116,85768417288256),(1117,8707921672960638042284),(1118,8265069165717538734161),(1119,119855022694464),(1120,10336018577),(1122,1099011914909573335),(1124,115456841883737),(1125,1026923531727110311),(1126,4612231017210057261081),(1127,113811198918822),(1128,1040456870799016108),(1129,119859250683968),(1130,1080983769819603056),(1131,74957828543627195104747552),(1134,133606435258599),(1135,128658296397888),(1136,136904432885932),(1137,8597223195219449970857),(1138,113257952690235),(1139,14430126223),(1140,123705259589656),(1141,810742502202212376),(1142,927840490828922958),(1143,132502896591017),(1144,549472143847800858),(1147,128658296397871),(1148,12148162713),(1149,309521584218150399996185763872),(1150,74962366992199753001500882),(1151,15503917271),(1152,1008905284121591904),(1153,1035941176476033082),(1154,1094504467595583690),(1155,1044962121573015718),(1157,1035945575864393792),(1158,1035926881885814886),(1159,1315899153751657848273188707196727697388912674),(1160,133605830910137),(1161,1094503914685292717),(1163,125356876431532),(1165,134156727763131),(1166,1843345),(1169,15100780686),(1170,123708951314574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c3078491008d 0xfdc205840d0c16 0xe941d487a9049e 0x2fc2c286110c86) (w 0x76c406864d0c06 0x242c2b385c503e6 0xfc00580030f6e 0x13f430280410066)) (q (w 0x28404f802d05f2 0x40c2f080870132 0x3fc322860d0d2e 0x40c2f08087013e) (w 0x5e41a040478c02 0x184420f84910eea 0x11c16484fd09ee 0x168a0edc1030bc2))) (q (q (w 0x1e4040816704f6 0x178427b81db0132 0x59e02382c90206 0x2ac13f87b7013d) (w 0x76e30181030bc2 0x11c08182450bc1 0x159c335858483e7 0x40c2f084290ed6)) (q (w 0x180c04c80a10bfa 0x264050826c848b 0x180c02385a306ce 0x93c05e83fe849f) (w 0x28412285a306ce 0x11c0ed81f30132 0x107c30841db8c06 0x183c28481da83e7)))) (q (q (q (w 0x7cc171416782ce 0x27c04e807901f6 0x394023834305f2 0x11e08185e10fbe) (w 0x76e08180ff0bc1 0x59c306827f008e 0x40c1e485e0808f 0x1e8c055860283e7)) (q (w 0x178404b87df001a 0x11c2fe81f30206 0x27a023c1670c1a 0x59c306804703b6) (w 0x40c33185e0808f 0xb6a055c0470bfe 0x11c2ff80ab0032 0x2ae26c83ce808f))) (q (q (w 0x59e0e081bf01c5 0x180a0dfc6fd002d 0x136c1e741c1873e 0x12b41e741db8206) (w 0x9161b086f683e7 0x93e31a838d0c29 0x1f8a13dc4d1079d 0x11341e742e388a6)) (q (w 0xe9607c88ce8683 0x9f21d4c457079d 0x11641e743c980f2 0x102e22e83ce87ff) (w 0x17843008087047d 0x8fe30284d509a6 0x944130827d0c01 0x1036308823f04fb))))) (q (q (q (q (w 0xda42068079013d 0x184449282610c02 0x152404e440d8b46 0x1e413e8291052e) (w 0x103430188b9013e 0x180a11fc611047e 0x2ec05b841f04da 0xccc04e85ff0142)) (q (w 0x27c30280830c02 0x19d211fc611047e 0xfc250426d8dc6 0x1984362817f01ea) (w 0x10363ca873c84fb 0x9f607a827d034d 0x1bda214c4a902b9 0x116408d44918626))) (q (q (w 0x152600a807489b3 0x12ba31ac31304e5 0x38a257c15902c2 0x5fc477815102de) (w 0x191611e83ce8c87 0x165a326c699079d 0x572335c59b099e 0x102c00b46758956)) (q (w 0x1a860fb80468d2f 0x8961a7836d044a 0x184233ac6750001 0x180a354c68102c2) (w 0x22f432a46af8d66 0x7b42b042a7854e 0x1b36050838e8d67 0x10c236dc2250ded)))) (q (q (q (w 0x128c1e746ed824a 0x1ca625283cc8e13 0x1cae2f884d50ce5 0x40239cc691079d) (w 0x1dbc0714101830a 0x1a9437b473b820e 0x1d0628385f48e7b 0x1d0e07b87950f7d)) (q (w 0x126615784991159 0x1e8c1b6822510ad 0x1b0c36a800d0046 0x27405081850fbe) (w 0xacc1fe85ca844b 0x176c2ef836909ee 0x104040859f044a 0x170c03c80870b9a))) (q (q (w 0x1a842e4871d0206 0x13dc1e4872c844b 0x233a1e4c7b504a2 0x13d639680f509ea) (w 0x11427a80f507d1 0x216c36085e889eb 0x13d6022810309ea 0x1143dc43c98792)) (q (w 0x5dc085819e8b87 0x5541f4811f03ae 0x11439680f5119e 0x8942e183c88b93) (w 0xda43dc84f48793 0xf2611280450792 0x13d6360850b0b91 0xf2404e80bb0b42)))))) (q (q (q (q (q (w 0xf2611280450206 0x40c2fd804509e9 0x38a1e4c2250792 0x1efc0d3810b031e) (w 0x11436280f502aa 0x67a27ac1030bde 0x3d4467802303ae 0x27427a80810196)) (q (w 0xf2411280450e5a 0x4ac1308088833f 0xf240eb877e8793 0x11439680f502ae) (w 0x2e40b6804b0f6a 0x67c45b8045013a 0x17920b6c225008a 0x5b411281030ba2))) (q (q (w 0x5b6112803f013e 0x67e14a82710525 0x18ca0ebc00d0d59 0x1fd407d85a503e2) (w 0x1b0c0da81a7069a 0x17f40c2841d10a6 0x185418982258c4e 0x141c312850b0c32)) (q (w 0xf2607887de84e3 0xb1c30b84d30495 0x1dbc48d8079010a 0x1b0c1e481c30332) (w 0xc4c138834d0b4a 0x17f428586190c2a 0x21628386250c4e 0x185c11283650635)))) (q (q (q (w 0x1ec418382d70616 0x141c0c281a7001a 0x189c2fe850b0c32 0xe843244085810a) (w 0x3419987870dbe 0x5c0d3854308ba 0xe2c33883c30efe 0x896343841d030a)) (q (w 0x1e12125c0a11151 0x343ef42718142 0xa5c31a80008637 0x69c00481d70666) (w 0x6141c5822504e2 0x1a5a112c507114a 0x14cc3ef865101ea 0x8943288659094a))) (q (q (w 0x142c2838085114a 0xf0c488408582da 0x1b3411f42258d86 0x1843fa81f10f0a) (w 0x1b0c0d4842d0d92 0x2407a801701e2 0x8944888185034e 0x69c00480fb052a)) (q (w 0x89618d86c3030a 0x1bc21c5c4d3078d 0x18ca030c061022a 0x5b403088ed0266) (w 0x1862fe81610352 0xd3448981f10b49 0x23b4183862710e6 0x6dc26481bd0c32))))) (q (q (q (q (w 0x1b0c18d80610a12 0x3c407285fd0c42 0x3ec34880f5002e 0x2140b682250fbe) (w 0x189427d87ae80c3 0xf0c244848f0982 0x1f7c07d861d00c2 0x1b0c0d482250c42)) (q (w 0x186042818502da 0x4dc39d87f50a35 0x65c08381850fca 0x6140d181a704d2) (w 0x4ce4308624810b 0x65e0de83390a91 0x1db20f8c2d10f89 0x692112c21d050a))) (q (q (w 0x882134c0f10376 0xf543aa43a1810e 0xafc1d080848793 0x137c30443a188ce) (w 0x137c2ba442d8bc2 0x137c2d9448f8aca 0x48c22244c18b42 0x135e22884d689eb)) (q (w 0x1dd228dc78f02d9 0x2841d745338946 0x12de08184b6875f 0xe3a055c4ab0155) (w 0xa840b1438f83ee 0x23e023808e82c7 0x14ca0fbc1f707c1 0xbc0b143e1899e)))) (q (q (q (w 0x23e22f808e82c7 0x1daa299c8bf0c11 0x10c2aa45498106 0x8d437382b5021a) (w 0x2360468064821b 0xa422aac6bb0b8d 0x692148c6950556 0xbc2bb42ab81ca)) (q (w 0x17ac380863c8b87 0x13542f545c78cb6 0xc5422045c98cb6 0x187644885ea8ba3) (w 0x17e2319c1b31049 0x15f234bc5830366 0x1ab62b285670aba 0x1b2630084d30c21))) (q (q (w 0x17f2082c1051059 0x18043088365071a 0x157432d46cd8c16 0x188409985868dcf) (w 0xa2614e82888267 0x17ea378c3650c4d 0x1c0639f85a103da 0x19c2378c6f10c2d)) (q (w 0x22a239fc62508b6 0xa0c1af40b98172 0x1c143c4428386b6 0xd7e4028261055e) (w 0xf2621783c9086d 0x3a23a8c045112d 0x7023a9c72d010e 0x1ac414b83610e0a))))))) (q (q (q (q (q (q (w 0x1814050875310b6 0x228a0e0c785008a 0xabc15482d5078a 0x822154c605003e) (w 0x3640858065032a 0x180c14b876102ee 0x10bc16a83c480cb 0x32c0328469061a)) (q (w 0xfa43df804b0552 0xa5411a800d02aa 0x20c0e083550ea2 0x2840228605010e) (w 0x12e022809d0e5a 0xf1423e81790e2d 0x1842032c471076e 0x1d740f441c189aa))) (q (q (w 0x13842f7420989e2 0x58400b42a98c7e 0x180c054856e86ab 0x121a202c4050b56) (w 0x13542c1435186a2 0x21dc1a844698b36 0xfdc28384f109e6 0x91c402875d0e56)) (q (w 0x924000824308ce 0x12fc203806f091a 0xf041ef872a8487 0x119c27884f3076e) (w 0x187405981c08493 0xa742fe435188d2 0xcb434443df8c16 0x87c351875d0002)))) (q (q (q (w 0xcb6233806f091a 0x1a0223ec8e50bc9 0x12fe2e484f30512 0x12fc26a82890be9) (w 0x1ba144c5c909e6 0x17d4158c38d0562 0x1a0225fc02d06c2 0xd8425f84d50562)) (q (w 0x17241c38289005a 0x84c10885070a12 0x90e23e8243065a 0x90c13082e50d29) (w 0x1332121c46700de 0xf0410e82f30a56 0xa26130807307a2 0x9de14482771131))) (q (q (w 0xf4413b86930fa1 0x141c246826100e6 0x1ce121846700de 0xddc2dd841b0c21) (w 0x1bc1b084d50cd2 0x172428383e30486 0xf8a13bc07308fa 0xa2623e85c9071a)) (q (w 0xa24158c0ad0bc1 0x9dc2f783770b42 0x141c1b085c900e6 0x802039c24300de) (w 0x184405682778e02 0x17241bb85bb09ee 0x1bc3d480730352 0xd42039c4d50cd2))))) (q (q (q (q (w 0x172403782898a92 0x17241f1838d05e7 0x8442838361070e 0xdde23e80730426) (w 0x87c3ae86890001 0x14241bb441b80de 0x5ac01e857c86ef 0x13dc44a8205002e)) (q (w 0xbcc0d484d50c22 0x98434a8509070e 0x844109824306ee 0xf8c233806f00e6) (w 0xe3423e403d8a0e 0x90e1f1804100e7 0x1bc1b082e110b5 0x90c03985c908ce))) (q (q (w 0x172428383e306c2 0xac414485a080e7 0x172401e806f00e6 0x37c23c403d8a12) (w 0x1782039c0e101b6 0x1d72121c61109aa 0xb1c0f4821f0f42 0xc2c01e84f106ae)) (q (w 0x123427583310002 0x1bc039833904be 0x14c423e428988ce 0xa5410f81e88563) (w 0xb1c27882090086 0x1bc01e825f06ae 0x4233848d019e 0x226415840cf88f2)))) (q (q (q (w 0x13c409383110e56 0x1bc233825f0002 0x97c1ab82c7091a 0x7a6037803d08ce) (w 0xac6093843308cd 0xa2406781e904f2 0xce412f83310616 0x33e037846700e6)) (q (w 0x1a7c14a800d0f8d 0xb1c1048043061a 0x364039803d06ae 0x9e4158848d120a) (w 0x119c037825f01ba 0x3761fb824881b3 0xb1c27885310e55 0xf4233825f06ae))) (q (q (w 0x23720f4c47d00de 0x424681e9098a 0x1cc19c830b0662 0x33c06c87d108ce) (w 0xcd419c800104be 0x1cc233806f0662 0x14f423e40cf8616 0xd4428383e30616)) (q (w 0x36606785090b92 0x36412082570679 0x33c233806f0a12 0x13542be40cf85f2) (w 0x97c14240d98aca 0x123406780010d6a 0x1cc233806f007a 0x7a644285c8819f)))))) (q (q (q (q (q (w 0x5600a808d00ed 0x1fec000850903d1 0xf04395847d04a2 0x119c24680cf04c2) (w 0x141c1f1408d80de 0xd442e8408d811a 0x1a3c2e441e988d2 0x944283850907c6)) (q (w 0x1bc233826108fa 0x9840f4847c8413 0x7a62e4806f08ce 0x560cb81bd0029) (w 0x43ae84070659 0x123403780cf0ff6 0x172414e81e8832f 0x54283850907c6))) (q (q (w 0xa8c243821d0936 0x1fec0008073011a 0x11f412f848d019e 0xf41ac846704c2) (w 0x65c104408d80de 0x123404682d5043a 0x119c130807304be 0x109c1ab408d80de)) (q (w 0x172418a808d09e2 0x1bc06787fb0002 0x65e234848d007a 0x7a62d084d50b75) (w 0xd4a0cbc509032d 0x1a8c20080910962 0x1e8420d42098782 0x87c04682418412)))) (q (q (q (w 0x123423380cf032e 0x33c10f8240832f 0x906046848d08ce 0x34148861f085d) (w 0x119c3d080730016 0xf4037835705aa 0x1222124c48d011a 0x1d423c849b0326)) (q (w 0xc0c0b380cd000e 0x12341e084eb0412 0x65c067807308ce 0x4ec4244007811a) (w 0x8e4108842f019b 0x23423380cf0ff6 0x1c124806f091a 0x103c24d84cc8413))) (q (q (w 0x8e6067848d08f2 0x3b4009803f001d 0x59c10882cb0472 0x10bc181813b019a) (w 0x65c23380730412 0x1e003806f011a 0x90406780dd0999 0xf4046835708fe)) (q (w 0x6f4009c48d00de 0x65a003c197000e 0x1c21b8013037a 0xf3a003c08d08ce) (w 0x113c32e4013857e 0x23622d8586807b 0x1b7a066c4a70235 0x6cc2d140cf9086))))) (q (q (q (q (w 0x6436185a081bb 0x2d42bd40ed8206 0x3742bf411b8cb2 0x4ee0c0871681bb) (w 0x1e9c3c881730a3a 0x59e36f80f7030e 0xf2c0e888b30dbd 0x129c392807909e2)) (q (w 0x1ada0b3c1670002 0x1c6405080b70a26 0x7643fb809d0ad6 0x60411a81c3092a) (w 0x3ec3ca81a707ea 0x59c1e080cf0fe6 0x425381870dbe 0xfd418d86df045e))) (q (q (w 0x61c36f83c101f6 0x16340568584819f 0x2942d541678afe 0x74623886c6832f) (w 0x1d32104c09f0686 0xbbc12c8309043e 0x18243008253083e 0x27a117c45f057e)) (q (w 0x8bc30842398012 0x11c01f8017005a 0xcfc307422f8f6e 0x1192120c0470376) (w 0x904124c2fb00a6 0x5c22f822f0c22 0xfc3db803302fe 0x11c11c81a7034a)))) (q (q (q (w 0x183404c809f0c0a 0x48c124422f810a 0x8e60bf8605101a 0x5c3db845f067d) (w 0x6ec3078047007e 0x26411c8611034a 0x6940d380850c1a 0x27c363809f0066)) (q (w 0x8e604f8009010a 0x18c11283790125 0x1ac02982e70f9e 0xcc23288e705ca) (w 0x5fc0e980d70272 0x180435c85590252 0x183411c822f0412 0x181404f80850132))) (q (q (w 0x10142a4858480a7 0xd842b386b70162 0x181a031c0330c06 0x24e2ff804703e6) (w 0xa2a031c0630f6d 0x1f5403141d387ca 0x2c1fa81d280c7 0x94401f874b0012)) (q (w 0x9fc016806306b6 0x70404940638f6e 0x18c1e080ff0bc2 0x18e020803f0e96) (w 0x9fc3a583d90125 0x24c06386068127 0x1edc004800b007e 0x18e36c80628127)))))))) (q (q (q (q (q (q (q (w 0x24c03180870485 0x24e36480638db2 0x1804023886b0f35 0x7063a5850709da) (w 0x181c0e081630c15 0x24c3088047002e 0x18c004800b018e 0x159c3db8041007e)) (q (w 0x10c00b40638066 0x181c023845d0a9e 0x70627683ce8127 0x4b20e9c1bd0349) (w 0xf3a096c3ed098a 0x1524300420991be 0xc7c2d183650b0a 0x1844139834b073e))) (q (q (w 0x142c14b86030c1e 0x702112c3db0a0e 0x24005806f07e6 0x26404e85490102) (w 0x2c42c287850e96 0x2841258567080a 0x142c301846b008e 0x1802058c2250a0e)) (q (w 0xc2c1b2830505a2 0xa5c0e0c273073e 0x2c4308850b0c06 0x9cc18584b8845f) (w 0xc342fe836b0e96 0x180c14b8605045e 0x11c11280170a16 0x18d42ff42258162)))) (q (q (q (w 0x180c14b8225045f 0x2c4283860f0a16 0x183c0e0822e844b 0x2c4112817b0c22) (w 0x181428585070c06 0x215415640b1852e 0x12b4303817b81f6 0x7062ff84a70c1e)) (q (w 0x182413f816d07fd 0x3a400b4225885a 0x3a613f816d044a 0x1d92112c25b0c15) (w 0x18c3cb422f8162 0x3a6074823f0012 0x9fc0b68093079d 0x69c1db820e8127))) (q (q (w 0xb2400480930f2a 0x9fc07480610c1a 0x5b411782248127 0x102c303420f84fe) (w 0x18411e8093041e 0x3a413f816d002e 0x24e30085ff0382 0xa0a107c0430d81)) (q (w 0x24c1308061010e 0x704074827f041e 0x116403080128127 0x3a413f816d002e) (w 0x4e04986090382 0x5b41dd88350411 0x9fc030853304fe 0x89613f80608413))))) (q (q (q (q (w 0x24c009804b0411 0x1c72009c1c101d2 0x5fc0e1404b810e 0x69c0d28011021e) (w 0x20dc1394093801e 0xbd426640e98caa 0x4600881bd00ea 0x19d2038c2e700e1)) (q (w 0x238a087c27f00c2 0xf4c235886501ae 0xab417880fb10aa 0x84412382288383) (w 0x8a60b6864c8413 0x9fc030810f047a 0x12c0cf8267041e 0x704172884b052a))) (q (q (w 0x19a422e886a845f 0x245c32e863f0c9e 0x5c117850b09ea 0x67c14a8267041e) (w 0x12c0b682e51096 0x1840e083c5021e 0x1bbc367420f84fe 0x69a117c64f0cce)) (q (w 0x10c07a84a102fe 0x125c34d831682ff 0x8fe34d857c8473 0xe7411f82390455) (w 0x8bc0bf801704e2 0x1840b6850b0a0e 0x1932115c1a904fe 0x8be13f816d0286)))) (q (q (q (w 0x55408f80db02ed 0x10c07a88cf02fe 0x5fc117801682ff 0x5b4000820f0456) (w 0x9fc030823d0026 0x5fe0e0810f0096 0x18c433886350ca1 0x7f411083ce8383)) (q (w 0x69c088880c841f 0x6943e783d3034a 0x1964430858c8223 0x9c4241827301d2) (w 0x4c14b82b9056e 0x9fc0b6801702fe 0x1b7c13f822881d3 0x8a60258225047a))) (q (q (w 0x8ae11d821f0a81 0x5b4115840b0cdd 0x102c320422b84fe 0x102c318422f847a) (w 0x5b4241822f0456 0x8f436f817f04fe 0x3a4114850b0096 0x89413f816d002e)) (q (w 0x3a40ec817e81d3 0xdc07d809281d3 0x24e0bf80e9046a 0x83a074c2090825) (w 0x100c07482ad0dbe 0x24c07a82c102e2 0x5b4025817f006e 0x208411d409384fe)))))) (q (q (q (q (q (w 0x1aec19c801081d3 0x4601b81d7033e 0x1d3c1098507081d 0x1de03b80750186) (w 0x1a64030810f0c89 0x9fc0b6804b0a0e 0x30e049817b0126 0x62c48681fd03e5)) (q (w 0x88447081b7106a 0x5541a38403034a 0x9a406180f50582 0x12c0bf80370126) (w 0x1c8a025c27f02da 0xc5428388a30966 0x240447587f50432 0xfa43df800101c6))) (q (q (w 0x9c402180f50096 0x30c08586c48187 0x30e02180f502aa 0x3d406181b70349) (w 0x17aa061c0f503a6 0x7940be410f8dce 0x10c433481790cbe 0xf542f781270346)) (q (w 0x42093c3d101be 0x3c407d81bd00ee 0x1daa008c005001a 0x1d84162874f002a) (w 0x141c0d181930022 0x49c19c807503ae 0x12c13f816d002e 0x34004819f0026)))) (q (q (q (w 0x6f40e980050186 0x17c40ad86728023 0x56000869d095a 0x9fc0b680c30c99) (w 0x120203ac04b000e 0x148203bc273052e 0xc2c1cb80010022 0x1aac139850902f6)) (q (w 0xe5a008c17b0a0e 0x442568001032a 0x141c28482f6824f 0x15120b8c3970466) (w 0x8cc093829703ae 0x4600884ad0002 0x1424008817100e9 0x1a72008c17b0a0e))) (q (q (w 0x141c2848075112a 0xe5a093c1a902f6 0xc22093c1270992 0xc2c03b417184b2) (w 0xdc1eb83d3099a 0x12a01bc011024e 0x5403a40778a72 0x4401b80770a72)) (q (w 0x46283850902f6 0x1d5c00780490525 0x55406183970466 0x141c284804301ea) (w 0x443278538802b 0x9fc0b68015002e 0x141c3ab40378a12 0xdc28483970466))))) (q (q (q (q (w 0x12b403a40378082 0x4432880370c56 0x9fc0b680170a12 0x460bd8507002a) (w 0xc2c2aa82fd0acd 0x182c30183970e22 0x142400886050026 0x17a008c2710a0e)) (q (w 0xbb40384013836a 0xafc0308466806f 0x13a4358404384fe 0x12c2e4848d05aa) (w 0x9c41d9830d03e2 0x7c13087d1052e 0x8f4030806e803f 0x7e021827f003e))) (q (q (w 0x18416e88070a19 0x24c11987c50e22 0x1432021c01104fe 0x7c00880410932) (w 0x21a428640498742 0x1234037804905aa 0xe8400f80110086 0x8f441882a8803f)) (q (w 0xf441eb83b304c2 0x166a00fc3a1003e 0x16ca021c58b09a6 0x5643ad404986fa) (w 0xe3c1028701002e 0x1b142cf405f8402 0x1b1400b40718d42 0x1fcc2d884290356)))) (q (q (q (w 0x16ec0c285b7099e 0x141c2da80710b46 0xed40d140758346 0x7a42d085a30e02) (w 0x7aa03bc07900ea 0x21f40ad80170f06 0x16d403a85a100ee 0x1c42d185bb0a0e)) (q (w 0x10140ec816680e3 0x6441c240758166 0x4941d24077859e 0x113400b85a50b66) (w 0x24e2d8845308a2 0x30e26984d10df1 0x49e0ac81610831 0x6ec31b811f07f5))) (q (q (w 0x1a842d0859f036e 0x17a08fc0710206 0x6ec2bf86370166 0x14242d581bd036e) (w 0x1c40d485a30a0e 0x113c049405f823e 0x7840ee870080e3 0x169408685b08127)) (q (w 0x59e02f841c823f 0x5f424e83990b65 0x5e40c080170c6e 0x694429883f01ea) (w 0x40c10081a901ba 0x16ec0b385a10e02 0x142c2d585a300ea 0x1c020b3c05f0b72))))))) (q (q (q (q (q (q (w 0x4bc487417b883a 0x60400b863702fa 0x113c1fc84a502f2 0x68c07280f50206) (w 0x214c0d285a10b62 0x6b40d886c30fe6 0x16742d681a901ba 0x16d4238805f0b72)) (q (w 0x4e4015412f82ce 0x5ac0938561009a 0x8040ff80a102b2 0x16d40978009000a) (w 0xd42cf402b82ce 0x12bc0b581610ac2 0x59c2da802b03fe 0x1ae4080402b825e))) (q (q (w 0x1a8407685a10b3e 0x17c0bd40358206 0x16c2015c0350056 0x1362da8035879a) (w 0x1341cd84e30da1 0x16e418985b50b62 0xac2d1404d80be 0x93408984128057)) (q (w 0x80403c887c81db 0x1c040bc81030fa6 0x69c0d485a103d2 0x44e2d181a50fbe) (w 0xb5c3e24005800a 0x1f4414b804d0002 0xf3426980c30b52 0xdf42d983c10b62)))) (q (q (q (w 0x30e231802b0b4a 0xd843fd830b0735 0x49e26985a90d6a 0xc2c19280dd0979) (w 0x17c2dc85af0ff6 0x97c01583c10b62 0xfe426985a9024e 0x402f85b90b62)) (q (w 0xa7401583c1009a 0x11441e784630186 0xd2024c0490186 0xac1a085b30782) (w 0x1a243d587c0806b 0x1694111800105ae 0x16c42d7821f06be 0x16c442f802b0782))) (q (q (w 0x134c2d985a90782 0x1242d5803509a2 0xac1db805f0b72 0x12603a85aa806b) (w 0x219a01ac0350b75 0x1684350859f0636 0x30e002804d8206 0x23fc11b88510349)) (q (w 0x14942d883c10502 0x118c0618035094a 0xd6015805f0b72 0x16c43ec80fb0c3d) (w 0x17c2dc84a50a4a 0x1f7c13b40c38056 0x1402682ff01f6 0x168c28585ab00ea))))) (q (q (q (q (w 0x2202093c0350b6a 0x1c0437b87d300f2 0x61446485a103d2 0x17c2dc8179090a) (w 0x142c2d580750056 0xae01a85b50b46 0x44c07a840b0b3d 0x13406181270b62)) (q (w 0x21c2d440c3800a 0x9dc04280c309a6 0x16ec01581a30352 0x16ac03a8005009a) (w 0xd42da85a30a16 0xae2858048800b 0x133c1e780231125 0x16c42d2845b0b76))) (q (q (w 0x418388ff0466 0x16dc25183130dba 0xc2c02f85b9000a 0x23fc1998738806b) (w 0x142db84a30b5e 0x133c232805f0b72 0x224a024c0050b6e 0x1262dd80490032)) (q (w 0x13635088750b3d 0x142db833f0b75 0x15fc02685b500e2 0x142c02485a70632) (w 0x16ac02f85b90616 0x1c242dc4071806a 0x16dc2dd84cf00be 0x114408f4075800a)))) (q (q (q (w 0x56c2cf8075089e 0x15fc02680710b42 0x16d402485a70632 0x16ac28585a30b76) (w 0xc2c02f85b9006a 0x1694086859e806b 0x113c22884530b62 0xc4c2d5850b0b6a)) (q (w 0x16c2024c05f0b72 0x16d2038c44f11fe 0x12400080710056 0x168a015c0350616) (w 0x1d201ac035075e 0xd2015c5a30056 0x7ea015c02b009a 0x142db84a301ba))) (q (q (w 0x134015805f0b72 0x16dc25181fa806b 0xac02f85b9000a 0x133c2dd40498212) (w 0x11741e780050b6e 0x128c0d487f30b62 0x17c2dc80050b6e 0x7ec024859f006a)) (q (w 0x16e400285b70946 0x19e2002c02b00be 0x5ac304402b8dc6 0xc8c0a440358aea) (w 0x13642387ee8093 0x14242fa87930b8d 0x1c0407181c30f4e 0x8c3cc81810be6)))))) (q (q (q (q (q (w 0xeec39b87170fbe 0x140427e81030686 0x17e07b83d1008e 0xf042fb803f0d7d) (w 0x17e08180f700be 0x176c07d87df0e89 0x40202fc6a100be 0x1d142ed81850daa)) (q (w 0x4ec07140718d42 0x12c43a1884b0336 0x1cda03ac6fd07a6 0x63c09a40c38032) (w 0x66c0aa871701bb 0xf4c425840d0016 0x1c407b84b10dfa 0x44202fc34300be))) (q (q (w 0x1343a283ef098e 0x3ec011805f08e2 0x643f940718fe6 0xfac0b883068213) (w 0x1b2086c019034a 0xedc27e84d301f6 0x1c408685cb0592 0x17c350834308e2)) (q (w 0x4164806480db 0x1b406184fd09a6 0x13202fc05f00e2 0x1dea032c0f70fbe) (w 0xf0403a406d81ee 0x1b6032806d009a 0x28405d86db06d9 0x1d14040876b0132)))) (q (q (q (w 0x17c036810900e3 0x1d140c485ce80db 0x2ec35e40758d42 0xd9403a80650bd6) (w 0x17e081805f00da 0x1b140d3810501b9 0x2ec28a85ea80cb 0x2e404e85650142)) (q (w 0x16c081803f02da 0x1b605f809880b7 0x5ac28780d5040d 0x30c12a807c8187) (w 0x160c0b684d300ba 0x16fc06080bf0aca 0x28408185e30bda 0x17626984ef087e))) (q (q (w 0x5b402e838d0bd5 0x1c041a187770b42 0x211c050804700b6 0x3d4201405d8206) (w 0x53403240398072 0x17428585f480cb 0x15941d58103108e 0x16c3bb816d0072)) (q (w 0x1742fa80a10686 0x1da201cc103108e 0x1ddc39e405d817e 0xaec01c88410686) (w 0x40c423805b008e 0x142c45085f480b7 0xe442085f90ed2 0x160c02f85f1008e))))) (q (q (q (q (w 0x211c081805b0bd6 0x211c02d85eb0a12 0x208a01cc8750206 0x1adc2b1405b8046) (w 0x28405f80bd06da 0x167c1b4816d00b6 0x176202dc0390d42 0x158c065850b09ae)) (q (w 0x642e582230066 0x27c04c82db005a 0x16c02f85d502da 0x176a02dc0390d42) (w 0x17e3a286a1010a 0x167c2ed889b0549 0x16c03c80470e8e 0x172a03ec6a10072))) (q (q (w 0x1e403e83fd0cc6 0x134c2cf836900b6 0x16e01c87450d42 0x1a842e586c7013d) (w 0x1d202fc05f08e2 0x1c402d803906ca 0x16c040805f05f2 0xe61a180390e8a)) (q (w 0x16e092813f093d 0x176a02fc2030c19 0x40c2fb86a1108e 0x19da03ac55100e3) (w 0x2cc2a6407d87fe 0x1f2061c60d0366 0x57415c801f0a5a 0x30c33e85db00e2)))) (q (q (q (w 0x1b4c272868480fb 0x188c22f80750976 0x5740d9831f00fa 0x18342cb85db00e2) (w 0x2cc00f850480fb 0x1a0c2cb84dd0c1a 0x1c42ad40c380fa 0x30c26e80cb8bb6)) (q (w 0xbaa061c07d0d06 0x1c40ae842100fa 0x139c34240d58bb6 0x18340b080b30846) (w 0x30c06a84dd0bb6 0x1f62cb807d0d06 0x19f41ca884505d5 0x1c40ae85db04b6))) (q (q (w 0x191c1b1860d0166 0x1f603e823d0b2e 0x1c40d482ab05c5 0x2cc017869b0bb6) (w 0x15e42ed860d0b2e 0x7c06540c380fa 0xbaa061c0c30c46 0x2cc34d860d0366)) (q (w 0x1f42bc860d0b2e 0x1f62ed80c30cfa 0x15c403e850b0cad 0x30e306809b0bb6) (w 0x6cc341807d09fd 0x1f630685970186 0x124c2db40c383b2 0x18340f281ed0bee))))))))) (q (q (q (q (q (q (q (q (w 0x52c2bc407d80fa 0x26c2ed80710186 0x1f6342807d0c1a 0x1f41e2807101cd) (w 0x1bb41b980508187 0x3407c83c500b6 0x25c043815702a6 0x1832028c07d024a)) (q (w 0x16e34284d5065e 0x1f204bc18f0e2d 0x1d415f848d093e 0x26c038805e8197) (w 0x98c0f080cb02b2 0x8f403e82bf024a 0x17e03a848d00ea 0x564306809b0a95))) (q (q (w 0x7bc040838480e3 0x1dc02886bc80eb 0x5cc0b7870b00ea 0xe94337405180fa) (w 0x19f4228844f0c46 0x1f402f812500a2 0x21c11a843c80a3 0x8343ff80450e5a)) (q (w 0x11602f807d00a2 0x11602280710bed 0x17dc08a807900b5 0x1cb403e871b024a) (w 0x1ffa028c04500fa 0x17c03e8051056a 0x66c3854051808a 0x1c5c0f2818f0186)))) (q (q (q (w 0x18340a881210d0a 0x26c03e80f70e6e 0x116c337820d008a 0x16e028805f0c46) (w 0x83402d849f0bed 0x11402f807d00a2 0x1460a18128808b 0x166a02dc7ed0d4d)) (q (w 0x16443d5858b0716 0x97416f87070602 0xca42cc858f0f82 0x166a02fc58702da) (w 0x164c22a816d04f6 0xca42cc8591094a 0x1c4178858680e3 0xc842c78587055e))) (q (q (w 0x1654227805e80e3 0x97438385910a16 0x1f042c382af00e2 0x11202fc3210b1e) (w 0x1ca202dc59900b6 0x162c2cd80430072 0x163c185805b00ce 0x23a419485990b22)) (q (w 0x166419f80448087 0x142c2ca84510652 0xc0447e405b80be 0xca42c7805b044e) (w 0x142c0218321064e 0xec442040438b36 0x632021c04300b7 0x10ec26883a902d6))))) (q (q (q (q (w 0xefc0ac804e80e3 0x164c21d84d10036 0x941e7858303ca 0xb342bf80710abe) (w 0x115c2cc858303ca 0x962c9843b09a2 0xf3c25188a50089 0x166c26884570b32)) (q (w 0xca42c787c1004a 0xec41d6805b00be 0x166c28585950b0a 0xdf2012c0430b26) (w 0x1f34447404f8946 0x11435a82d704a2 0x10ec012858b009e 0xe8c2cd859509a2))) (q (q (w 0x1664190805b0a16 0x10c2c984570652 0xdf42c9402580be 0xca42cc84a50086) (w 0x16542cd80250b22 0xd3a012c50b00b6 0x8f412d404383ea 0x165401283070636)) (q (w 0x211c2c080430a16 0x22742144043810e 0x9447f85910086 0x15fa021c0250a06) (w 0x160c04e80bb0dc2 0x24742af816b0086 0x11942c2850b0b2a 0x31c0224025804a)))) (q (q (q (w 0x13e1b283808087 0x161202dc08d0b21 0x170c310405f8676 0x1d6399804480e3) (w 0x11203bc2d70089 0x1224022407d8302 0x26e2458044811b 0xeea061c3c10089)) (q (w 0x121402240c788e2 0x35623882dc8197 0x1cc206ec1850089 0x11c439740e788e2) (w 0x41623883c481f3 0x112084c8010089 0x1f7c022410d911e 0x44e47e80448223))) (q (q (w 0x11208fc4710fdd 0x11c43cb4121844e 0x2460488044824f 0x112094c4710869) (w 0x1b5c022412f9066 0x4ee46280448273 0x1c3209fc6c30089 0x20c4022414988e2)) (q (w 0x53648980448297 0x1120a9c7fb0089 0x11c41b8415d8f66 0x5ae238818682cf) (w 0x18a20b7c4710a8d 0x11c43bc417188e2 0x5ee238848c82e7 0xaca033c0670089)))))) (q (q (q (q (q (w 0x11c408e417f88e2 0x16602c8044823b 0x1120c0c47103a9 0x11c413241858fca) (w 0x62e3af8044830f 0x112030c0610089 0x11c412c4085810a 0x64e238823c831b)) (q (w 0x19aa0cac471057d 0x3fc022419b88e2 0x67e18d804481ff 0x1120d6c4710505) (w 0x11c4458406380c6 0x136238804c8363 0x112024c0490089 0xd242fa40458202))) (q (q (w 0xe4c01e821c8203 0x7f434883c904ba 0x18f41898648807b 0x140422c801683ab) (w 0x5c01c85cc83af 0x11d42d141e98bbe 0x14ea0f5c6090bfa 0xdbc0f341ed8422)) (q (w 0x46e08d860e83cf 0x1fe2dc807f0c91 0x180a0cbc0b3032d 0x17e02f8197014e) (w 0x1df425a80a90c6d 0x1714023825a814f 0x14c04381d0832f 0x39e004811101ce)))) (q (q (q (w 0x21c02982870359 0x44407381970326 0x1714004845f005a 0xcc2b382a1007e) (w 0xbc0fb40538f6e 0x65e29e816c81cf 0x27c3b780f310b9 0x21c2e9801711a2)) (q (w 0x1842026c04d03d2 0x199a079c7010f5a 0xe433441ef867e 0x1ae42f740398c7e) (w 0x38406d885d0206 0x96a01cc03901be 0x142c33386610946 0xf5c0a580390a12))) (q (q (w 0xf5c0a5819307a2 0xe4423801707a2 0x7ce0f2866883e3 0x19720fac039079d) (w 0x113c00b81fb8dfa 0xf4c1e881f508a6 0x7d628586610072 0x57c23782c30969)) (q (w 0x37c06d80e102b2 0x1cd20acc3d507a6 0x199c32f843b0036 0x5c28488bb0e46) (w 0xf541e983d10dfa 0x1df42f781f30072 0x7d406f80e101b6 0x142c33081f10552))))) (q (q (q (q (w 0x14240e387e106aa 0xaa40fa850b0cc2 0x36c3be83d103e2 0x6e01c80df01c2) (w 0x5660b081590cc1 0x117432f86ed002d 0x7c61ea83d108aa 0xf3c0fac44f0721)) (q (w 0x81e195830483fb 0x142c37e81f9002d 0xf440fa865d0e26 0x1c24333420987a6) (w 0xf7401c82090a12 0xf4400d83d70276 0x82606f80db01c2 0x243432f81f506fd))) (q (q (w 0xf541e986fd0dda 0x52c104871f0072 0x36c07083d107ae 0x96c1c841f581be) (w 0x12ac01c81f5002e 0x52c1ee82090e3e 0x36c07083d107ae 0xe410141f581be)) (q (w 0x37c3be85ef03e6 0x7ce06d81f501c2 0x1bf448684ad03f9 0x11e40f98159002e) (w 0xf44104871f03ea 0x38406d877d07a6 0x29a0acc03901be 0x37c06d80e11152)))) (q (q (q (w 0x20e2053c1590142 0x29c0ac81f38142 0x52c039401b8036 0x36c1eb83d107ba) (w 0x10ba039c0df01c2 0x29e1ea83d104c2 0x5661e883d70295 0xcfa0fac45d067d)) (q (w 0x29c30d41fd8072 0x29e0eb845f0cbe 0x29c104c1fd0ccd 0x5642838039002e) (w 0x38406f80db0e46 0x24340f8833e814f 0x141c33380a70dfa 0x56401c83d307a2))) (q (q (w 0x38406f80db0e46 0xe428381ee814f 0x38406d80df0e46 0xf4437e890d03e2) (w 0x37c06d803907a6 0x3a438f415981c2 0x82422f861b0e26 0x38432e83ed043e)) (q (w 0xf4c06f80db07a2 0x7d401c80170036 0x29c31f85070cce 0x38406f80db0e46) (w 0x52c01c8159002e 0x1bfa053c3d707a2 0x1e42d7858f016e 0xd9402786e90da6))))))) (q (q (q (q (q (q (w 0xf2412882610c7e 0x115422d865f0c36 0x6c327803907a2 0x38406d877d03ca) (w 0x1cc1e3404f81be 0x29c2f7804f0072 0x38406f80db0e46 0xd72027c5070cce)) (q (w 0x11dc212863f058e 0x14dc1dc886b06c2 0x5e403c808d0292 0x197c0be81190c5a) (w 0x13c00b88bb08ba 0xf541eb83d1094a 0x1cc00d864f0072 0x1df405385ef03ca))) (q (q (w 0x38406f80db0e46 0x232027c5070cce 0xf440be817903fa 0x36c3be81e507ae) (w 0x197c0eb80df01c2 0xe41ea80171176 0x36c39180a70bde 0x141c33380e101be)) (q (w 0x13c32e86fd07a2 0x6fa027c3d307a2 0xf44070803d08a6 0xf4c10d80db042a) (w 0xf602786610072 0xf3a046c4a903f5 0x1cc01c803d807a 0xf4c1e8808c814f)))) (q (q (q (w 0x18bc09d8382811b 0x24340e384ad002a 0x384147808d0dfa 0x37c1eb80db07a2) (w 0x29c1ea83d30432 0x4ec3c9863e802b 0xf4448684ad0c5e 0x198400d864f07ae)) (q (w 0x1df439181e5009e 0x17bc06f80e101b6 0x29c04680150cbe 0x561e983d10dfa) (w 0x28405a88a90969 0x1c8c00a801702b6 0x38406d877d0bde 0x6c327803901be))) (q (q (w 0x16ba00ac04f0cc2 0x2cc056858f0926 0x37c07080db0efa 0x29e00a801b0c9e) (w 0xf4c1eb81a10999 0x37c07080db0efa 0x29c0e5804f0cc2 0x18bc32e81830c36)) (q (w 0x128c25584a90cce 0xf4c1eb83d10296 0x198400a801b0c9e 0x6e01c8017009e) (w 0xf4400d808d0295 0xe401e801507ae 0x1e74101401580e6 0x3cc38085e08037))))) (q (q (q (q (w 0xf606a80588073 0xf2027c17b079d 0x87201ec21706f2 0x543fe4059802a) (w 0x23600a87c080e7 0x38a053c0150225 0x5409040b3802a 0x36e00a8332816b)) (q (w 0x245a06fc0151195 0x540ae40e1802a 0x19e00a806681c7 0x4d2074c01505f5) (w 0x5432140f3802a 0x46600a873a8227 0x21200ac01500c9 0x57c0fb4065810e))) (q (q (w 0x84c16c80a68243 0x142409680b5060e 0x148a05ac0c30a16 0x30c22580d7001a) (w 0x9d403a850b025b 0x1d628480c3016a 0x2d4284853f014d 0x85c11a8382814f)) (q (w 0x2d605a80c3014e 0x10ac10b850b0121 0x1d60538075016a 0x9fc20a81eb0c21) (w 0x29e13e85f48123 0x1cc070825f0579 0x6a40d9859b1096 0x5ec0438192816b)))) (q (q (q (w 0x37e09180de81c3 0x1aa428380b51039 0x18440c980930846 0x133c0d481a501be) (w 0x24e0bd80e1032a 0x37c04980f101d1 0x6540c981a9034a 0x8fc308409382f6)) (q (w 0x28404980330142 0x384267809f0132 0x32409e81768127 0xb04362811302a2) (w 0x494167838501ea 0x13dc0708093002e 0x27a049c17b032a 0x3b400740b58066))) (q (q (w 0x32602080da801f 0x37e11b80fb0085 0x29e08180a7114d 0x38602386bd0dc9) (w 0x69c011818f0385 0x17e434b86f481d3 0x3b602384fd0206 0x176081805d0bcd)) (q (w 0x1d0408186a5032d 0x40c2f581d30206 0x692078c0e10142 0x1b9407a80f10032) (w 0x3d437240f1808e 0x3a40d24113808e 0x3c607880e98226 0x3c405f87cb0385)))))) (q (q (q (q (q (w 0x1bca089c1a501c2 0xc2c02e8307043e 0x17e408980e501da 0x29c07080bf0be2) (w 0x142408180f10a16 0x314372405d81e2 0x30c3bd40c5808e 0x11c37280f7018a)) (q (w 0x3a402e811f00ba 0x17407581a480bb 0x17440880470dca 0xb940f48727008f) (w 0x146c1b6405d8d42 0x176362805c818b 0x7a4070c847008d 0x3a602380870d42))) (q (q (w 0x3ae02e80190001 0x5b2076c70302d9 0x9fc0b340f189ae 0x40e35080eb02da) (w 0x14f4078852f0b9d 0x3c605086a102da 0x6ec2ee88cd0bbd 0xd3c0d4812310ba)) (q (w 0x11c042805d0046 0x44e07586a101d2 0xee407681870b99 0x17400c827f0bae) (w 0x3843508085022a 0x44c0b680e9008e 0x3b607086a10baa 0x15c09180c710b1)))) (q (q (q (w 0x1a84042805d009a 0x3b2063c0e9008e 0x17402380c70ede 0x142c06240c781d2) (w 0x3c405a80a70ac6 0x1c9c04c802d0142 0x6ec2ee83190206 0x8c1a7818510ba)) (q (w 0x3ac35085d50446 0x3a4063876f02da 0x16f2011c05d008e 0x504219809f04a2) (w 0x31c28081dd0046 0x175411180e9008e 0x8e0b680eb0d42 0x5b413f818703d1))) (q (q (w 0x1a84074805d0032 0x31c0748047030a 0x77c02340198046 0x27c42a81cc8047) (w 0x640268057014f 0x3a406381850d42 0x66070804700ba 0x7a440a81370231)) (q (w 0x640ce80e10046 0x11c350805d01d2 0x1892011c3cf0033 0x1e0448340478c6a) (w 0x182c0808200809b 0x1a4406840578032 0x51a02ec5f50cda 0x6410240c58032))))) (q (q (q (q (w 0x34600c81fe818f 0xba2070c0190401 0x643b340e98032 0x3b600c833e81d7) (w 0x5a078c0190da5 0x641be40178032 0x44e00c83a68207 0x58a08cc0190e51)) (q (w 0x6405541238032 0x49600c825a8157 0x6a027c019009d 0x129c36740198032) (w 0x4d60d480c68037 0x8a09dc69d0045 0x5bc011414191ee 0x5260ca8022828f))) (q (q (w 0xd620a8c0070045 0x117c011415980ee 0x58e037802282bb 0x18440a681e101c1) (w 0x1fc20b6c1a902cf 0x1c8c0da859b0a22 0x194040802902da 0x21408881070c22)) (q (w 0x442083c3950bf6 0x4e62fd81390502 0x142c00b88950d01 0x444083865b01ea) (w 0x6a430885fb0272 0x4e60d480e0820f 0x52c02284c3060d 0x59c0888281033e)))) (q (q (q (w 0x41c0dd81b70e46 0x4fc03281a9038a 0x166c3fb865a80cb 0x16ec05280ad01fe) (w 0x184403280850102 0x29635e801680cb 0x1a1c28c81bd0d89 0x5c31d863504e6)) (q (w 0x2b614f863b06ea 0x8a083c6df0045 0x42c059413f8f3e 0x1efc3e58155034a) (w 0xfc35f81a501ea 0x6cc343414b81ea 0x7c01141678b36 0x25e04b873682db))) (q (q (w 0x26a063c0c70bf9 0x16d204dc199031e 0x15ca0bbc5770146 0x8a08cc57b0232) (w 0xdc06a417d83f2 0x3561988464806f 0x15bc1bd81750ad9 0x2c42ab80d102be)) (q (w 0x4f409b846f088a 0x1e5404a841103c2 0x6a403480270892 0x69c0d280b30196) (w 0xc05088530026 0xb1c20280730012 0x35428681d111ce 0xf42a4800b051a)))))))) (q (q (q (q (q (q (w 0x1cc4738589080a 0x1af400b828d060e 0x10400580330142 0xc1c0c683088027) (w 0xf60ae8588804f 0x4e05080130139 0x47a034c50b02f9 0x8dc050802704de)) (q (w 0xebc029817680e7 0xc3c04080250a16 0x284454809d0132 0x12dc30440958026) (w 0x1a2c01687b70bc2 0x15a425b85748163 0x1a2c05880af0aca 0xfc012850b002e))) (q (q (w 0x1e1404e830f005a 0x25400980a11152 0x1ce03980df0163 0x4540e8825f086d) (w 0xb4285868b018a 0x5bc0a4830f011a 0x5c18e83070652 0xfc0058041061e)) (q (w 0x1cc08280130066 0x159c05185a2818b 0x31404e40a384d6 0x46416940c58142) (w 0x14240588063015e 0x94039809d0a16 0xc3c062809500de 0x9605080130496)))) (q (q (q (w 0xca419083c30219 0x940a9807700ce 0x1cc062824b061e 0x42c07940138026) (w 0x162012c15502ae 0x3e401140638f7a 0x192c1a6863c80e7 0x8a04ac5a90c02)) (q (w 0x234c01140af82d6 0x179431986268163 0x3c4272801a818b 0x6e25380230366) (w 0x1cda06ac8170045 0x25e07b8097004a 0x3ba010c0c30041 0x6bc2d240ef8366))) (q (q (w 0x189c378803081e7 0x42e0618834820b 0x5a086c14b002d 0x30c00e4097812e) (w 0x42428b8058803b 0x45606181098596 0x22ea010c021002d 0x10c291812d01ae)) (q (w 0x30c181825f01f6 0x1dc3ec401d803a 0x3f607e801681af 0x189a08cc42d0045) (w 0x64c0a3412d82b6 0x3560b780d4826f 0x15f209ec1b1002d 0x14dc39f40ad815a))))) (q (q (q (q (w 0x52648186cb03ca 0x9206ac17b01a9 0x3d43bf81a500fa 0x1f447c4025802e) (w 0x4c6098801680fb 0x1a1a0a5c45b0b49 0x18820aac5f909aa 0x21540c54157825a)) (q (w 0x72c183415d81f6 0x47608e853c82eb 0x52e0f3814b0b61 0x17ea076c0ed0cb5) (w 0x3d400b41038206 0xfe01f801681eb 0x1a6207bc0f7002d 0x53c00b41778286))) (q (q (w 0x60e3628016829f 0x5a0c2c6eb002d 0x5400b4187919e 0x62e3bd8016802b) (w 0x5a0c6c847002d 0x50c00c40178e42 0x50e00980008033 0x180a0c7c0b70149)) (q (w 0x28405241958d9a 0x4c400a8186832f 0x2e4044401581ea 0x32408340f5816a) (w 0x41e00f801502ee 0x117406482970381 0x41c285801502da 0x4c429684468263)))) (q (q (q (w 0x117433886510626 0x324000801502da 0x32436f81070a16 0x1b7c00f80150282) (w 0x56138804101b6 0x47c00a401f8216 0x11ac178401f803e 0x10400740db855a)) (q (w 0x20d414082ad046a 0x5406d8015003e 0xe41a2400f8022 0x7e26c867a802b) (w 0x172020c1a90305 0x49409e405d801e 0x340ba40db8126 0x360078171024e))) (q (q (w 0x32083c00f0779 0x22e2006c0db023e 0xc542c281950a92 0x17f41ef853d073e) (w 0x36e0068001001e 0x11c09981d9054d 0x34000800f027a 0x474092404781b6)) (q (w 0x3400084ab008e 0x42558151027a 0x3c09e81f9001a 0xcc34581f6801b) (w 0x3c42ca4047805a 0x182c05c81d90692 0x36006805c81b7 0x3202ec07103ed)))))) (q (q (q (q (q (w 0x39c2b7400d823e 0x19540b0861903f2 0x47640185aa8217 0x17ac08e80b90215) (w 0x19543018161001e 0x22e2006c13d001a 0xf7c1cf81950106 0x4ac0a7410b801e)) (q (w 0x9208ec7cf0386 0xfc04b4025807e 0x25e0068024807f 0x3c2fe81cb02a5) (w 0x496006800f032a 0xc2c1e1824510e1 0x54c236812f00c6 0x45a024c04900ee))) (q (q (w 0x2e435680e7001e 0x7e40928161002a 0x161200ac00f012e 0x42c18a88b90ed6) (w 0x3c1ef8273073e 0x5f2031c0150002 0xdac25b410b801e 0x24604880b90d16)) (q (w 0x45e007812d0bc9 0x3c2fe80910bc1 0x25c08b80628123 0x20c3b58582822f) (w 0xd9401c83370bd2 0xa742fd838d068a 0x49e0ad8518824b 0xbc04e80bd0d59)))) (q (q (q (w 0x58409381f7005a 0x40318117024a 0x25c00781f9002a 0x17200ac1170a7a) (w 0x182c06d805d8d16 0x19fc00781f90bea 0x122031c015012e 0x1572024c063001a)) (q (w 0x542fa860b0d16 0x5434080f5012e 0x7e400a813b0092 0x18c003800f012e) (w 0x7e402e860a8093 0x17600a8097001e 0x2e403c834911e1 0x340ae8473016a))) (q (q (w 0x1c04b80150bea 0x1e02e804900c6 0x195404b8161021d 0x352003c0070c06) (w 0x5bc007869103b6 0x472006c0070a12 0x11b447380670136 0x46200ac077040e)) (q (w 0x1b7c0078691021a 0x40c2f94049802a 0x3400a86df021a 0xd4370405d800e) (w 0x8c26f848f0982 0x124007869100ba 0x1b7c0868145030a 0x36003800d002a))))) (q (q (q (w 0x340a2804100ad 0x360038509000e 0x5a00ac0bb0149 0x3400380150112) (w 0x10b4033890a801b 0xdac09184d709b6 0x17f4303891d0ace 0x5600785e10c16)) (q (w 0x5e2f280e70ac9 0x34345800f0d22 0xd40078156806b 0x1c0068015123a) (w 0x158401785528083 0x8c1a281c903c6 0x104006800f0d22 0x24740a28015006a))) (q (q (w 0x62020c007001a 0x24740a280410202 0x560068007002a 0x6600786910161) (w 0x7da020c91d000d 0x1a440d584e10a4e 0xd4006800f0d16 0x12646a8022806b)) (w 0x1a4400c8041006a 0xac015001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(2,1277980),(3,131956429242400),(6,1080990366888738848),(7,1695930),(8,2040015),(9,1761313),(10,1080990366889328672),(11,4178636935572246351384127467806752),(13,37783396470472290584764441),(14,74962256311735310139998322),(15,8633634739927992721455),(16,1085496718315634734),(17,8188248174),(18,933934),(19,119861197455475),(20,123159933321309),(21,74962034432797899001028622),(24,37783396511001936975593504),(27,8043730763629938671731),(28,12483526717),(29,563003285641101341),(30,67707446605563026588688417),(31,1892398),(32,131953878769696),(33,1058472919313989746),(34,1017933376915988594),(35,8855081230604800745504),(36,8855419042361852690542),(37,14362992827),(38,127008023060646),(39,102262501171310),(40,128654404575279),(41,102813934690368),(44,14228750536),(45,1035941174194331672),(47,123155772538913),(48,12550291534),(50,12550373490),(52,1013423174044270639),(54,15100756121),(55,14631256187),(56,8855364976076176875535),(57,1116959785515597888),(58,1058472921126355058),(59,120410953375858),(61,8265069165716129185824),(62,12147957874),(63,9150566931048664883227),(66,12550619250),(70,123709622509772),(71,8855085717161930776614),(72,8855274883741255204911),(73,14429413491),(74,1008926173768138840),(81,702645114417455129),(83,136904701165722),(85,63229301317719),(86,64682844570178874350624800),(87,1117010363520278638),(89,12081004712),(90,1261713),(92,1286289),(97,129208120270962),(98,62266542443937708911370265),(99,927784407950295072),(100,1761487),(101,124808731189362),(102,549505682375368763),(103,1117021914566713463),(104,35738154893360),(105,74961887021007882399752251),(107,127008291610738),(108,102264246067216),(110,12550824050),(111,129208120172658),(112,35738154893344),(113,120410952908914),(116,68727396524142),(117,562985691307573277),(118,1008872844702892128),(119,4612230989720387321881),(120,544988885588344857),(121,62265435531203597417693216),(122,14631256209),(123,15503515694),(124,136347428741184),(126,132506654482478),(127,12550529138),(130,4422075361466646534417883798667296),(131,6862891399847138951200),(132,72846451641951824699932786),(133,1080966173338550319),(136,12550717554),(137,68727396458575),(138,8892389116448727056498),(141,1117015862554853409),(143,15503671411),(144,4058576456032551313422),(148,12483420275),(154,101709188038688),(155,1117019166055751790),(156,101709188136992),(159,1053955570690605103),(161,704545),(163,1117019159613300846),(164,614087780321072748655905833025),(165,4665464287288788970168875716714555),(166,1058449279075852402),(168,136901680873582),(170,136351925100664),(172,990912328974418034),(177,119859250643054),(178,833234654902837280),(179,1116976278793625657),(180,1117024664419229808),(181,136353804116083),(183,136354877857907),(184,1035941171979771982),(185,74961665939322519102947388),(189,12483256435),(190,1080977168454828079),(191,119861197529203),(192,1117005965138223182),(196,15101026461),(197,128655344058414),(198,1531950),(199,10537345070),(200,103915862720668),(201,14630740083),(203,376865),(205,83571139043352),(207,13356195954),(208,833228057832972320),(213,549504033309073455),(214,986405979695562867),(231,355820107844632593),(234,9150593986729276547159),(236,1253521),(246,1117015867454496920),(249,14698127393),(252,131955220668463),(261,294664187425529203101050404882),(278,4868357717033969637900457022447630),(280,981838050986819616),(289,12483256384),(293,1187873),(295,72543445311136153897451552),(309,702645114417717281),(310,72544182757539843632652302),(313,53332220182560),(332,436899196936232992),(361,8855121781696299016225),(370,1507471),(383,1892409),(391,123155504037921),(398,126457662529583),(418,508942496047685664),(445,981863890114289680),(452,436899197137412125),(454,508960090381475872),(455,8855139752660340957216),(463,53332488618016),(481,15705358563),(495,1080977166776803392),(496,563016481592983602),(499,4612122903329330552849),(510,4501523518525920698394),(514,123155772473377),(516,62264992930953464291868719),(523,131957099815024),(534,128655343706176),(540,1053962166686457949),(544,436897547735916576),(545,436897547668422673),(560,9150639005135377129515),(562,14497276047),(563,15704998011),(564,102264782938136),(566,14430126264),(574,113262180917326),(577,1117015867252736089),(584,544988887400505376),(586,1117010369157455950),(587,563003285842886688),(603,3947959048583220944910),(613,131957033476281),(619,508950193299922958),(630,136354877857856),(637,1117019165250478158),(650,4612122917624323768337),(652,963853891463290969),(655,10738679953),(658,1117010365802012700),(660,1117024663345487984),(666,1117019163908300858),(673,1458319),(676,14698127513),(679,126457662529600),(693,1117010364996706320),(736,1117024656970113136),(740,123157785567328),(777,1080990362393010288),(796,15503908953),(837,131951059410991),(838,8264533202174220697625),(840,131956832059503),(845,292764765259038737),(855,1008892086827352125),(857,5756032738067560767504),(869,126457662636143),(870,8855419053355559288864),(879,136354878636151),(880,292766414593564689),(891,53332488683552),(893,1058469622188712090),(903,3947959051882494025745),(906,136353804157047),(908,1117015867252465760),(910,1695898),(914,1117010367815278650),(917,126456320450662),(927,1117019165250486383),(932,113257147269167),(942,8486430117692468551751),(949,10537353369),(965,4464404825654161514513),(970,15503999119),(999,136351858401432),(1004,15503909074),(1017,1892536),(1019,15100747918),(1031,1035951073422860384),(1033,4612231017210325770269),(1037,131949650665584),(1038,136347697217651),(1041,1507488),(1043,1117019166458437728),(1045,1080966173405634672),(1053,3947959048583220944913),(1086,1261601),(1094,1458233),(1108,1310865),(1114,927820696397815889),(1116,85768417288256),(1120,10336018577),(1131,74957828543627195104747552),(1139,14430126223),(1149,309521584218150399996185763872),(1153,1035941176476033082),(1166,1843345),(1169,15100780686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c05d81351045 0x13b4006816902c2 0x34c1a24019802a 0x13b40b485350032) (w 0x1c2848015001a 0x17ca00ac03f001b 0x3c2f285fb0226 0x3c0be80148033)) (q (w 0xd600a81ab0486 0x34003801d00e9 0x5840078016803b 0x5ec00e8466802f) (w 0x20ac00e4035806a 0x5401a810b082e 0x3c00a81f902a2 0x1d40488608806b))) (q (q (w 0x129c00080d70c02 0xd400a80f90c1e 0x17e202bc007001a 0x5a02ec4a311ae) (w 0x7200bc4f9123a 0xd400a805700ba 0x16cc3708574803b 0x78c41d856080c7)) (q (w 0x5840838063068a 0x69c06583f080c7 0x2c00487d90996 0x2ec491882308ca) (w 0x18e006800700c6 0x129c01784b70cf1 0x18c00084950ad6 0x17400b801d0082)))) (q (q (q (w 0x1c007805702c2 0x8b200bc015006a 0x247403a868b00e2 0x182c2e0852901ae) (w 0x1c0078015002e 0x142401a84f9001a 0x361258007800e 0x36423e875d09ad)) (q (w 0x3c04e802d0046 0x28400986df0286 0x34003800f0d22 0x183c21680cc802b) (w 0x79400f40178bc2 0x6623380d10032 0x64253802b0e49 0x3ec0058043002e))) (q (q (w 0x1fcc01681a9023e 0x50c00980a1013a 0xfc345800f03f2 0x560068007002a) (w 0x2a42da85490091 0x1a4400682d30aee 0x4c294800f0c16 0x10c136400d800e)) (q (w 0x27408f80fb0016 0x92c0cb80710d16 0x3c00a85f5001a 0x208a006c0070142) (w 0x284125830f037a 0x1e003800d0a12 0x3613580a30b09 0x1b2a00ac1490a9d))))) (q (q (q (q (w 0x240c39f880f0296 0x5bc0078549009e 0x660b7804e802f 0x5c0c78029002a) (w 0x3bc02d4015801e 0x153c481873f0d96 0x5ec0b78023001e 0xc7400c4015802a)) (q (w 0x5608f8015001e 0x5200bc02f0241 0x27200ac0070a16 0xc3a00cc0a10252) (w 0x5200ec0a11152 0x5600385070032 0x1cac00d80b90159 0x11f40aa85c908d2))) (q (q (w 0x400780230486 0x20c3b5801501c6 0x6e18e80248033 0x20c00c80e30dbd) (w 0x6600780150036 0x3c00a801b0045 0x7640788468803f 0x1724012801701b2)) (q (w 0xe4121847d02aa 0x3c00a801b003e 0x4e423640178032 0x14d436f80d300ee) (w 0x5400c801709da 0x6600a8024802f 0x129433988fb0c81 0x15ec1f386868037)))) (q (q (q (w 0x2e429a84ed0036 0x5c037801f0032 0x15414d820a804b 0xe2414c839f092e) (w 0x16e4324807f0116 0xa400d86650d0e 0x14d4413802501a6 0x1bc00f84fb09da)) (q (w 0x142c00a800f002e 0x840c54017800e 0x5400b800701ee 0x20c08a80068037) (w 0x3c09f8015002e 0x454233401f8036 0x5c0038083003e 0x22e4248401f802a))) (q (q (w 0x1fca010c60f0c06 0x7c01080390272 0x5c00a80d70002 0x184428a8566803f) (w 0x3c2fe86030c02 0x161c0628618804b 0x3c011845f0c4a 0x30c09f402b804a)) (q (w 0xac05b809d0f2a 0x1bc00780f50036 0xae00a8017003e 0x8c401086390001) (w 0xac00f80170c06 0x7e00f81628043 0x179431381650fe5 0x6c010801f08be)))))) (q (q (q (q (q (w 0x15ea00dc017001e 0x1c00b80fd0886 0x73c08a8460803f 0x120c00f80b90af6) (w 0x125438c80830ed6 0x4253860f001e 0x5c00a801b01ae 0x33c084401f800e)) (q (w 0xea010c0d70186 0x73c2b581d90906 0xfc292802108c2 0x1c54253860f003e) (w 0x35c0008719092a 0x1c00b8015001e 0x3d4012401f8036 0xf9c3924021803e))) (q (q (w 0x9638a856b0e32 0x189431381e50209 0x1592015c00f0bca 0xb62f485fb0a2a) (w 0xbe33d870f0af9 0xd621c870f06f5 0xd401883e70af5 0xac016802f03ca)) (q (w 0x15bc38786528057 0x37c01585eb0c32 0x3d400c8021004a 0x6c00b8015001e) (w 0x56003850b003e 0x76402f401783e6 0x5400b8019880a 0xf200bc0070a16)))) (q (q (q (w 0x3d408d84a7001e 0x65c00b806f0286 0x3e003850b002a 0x3a00ac0ad0ce5) (w 0x21c003c0070a0e 0x5e0408006801f 0x1a00dc1dd000d 0x444003401f81ba)) (q (w 0x960a680068043 0x1a015c061000d 0x3fc003402d810a 0xc60cf8006805f) (w 0x1a01ac18d000d 0x12c0034039808a 0xf60c480068077 0x1a01fc053000d))) (q (q (w 0x54313400780ca 0x75404a40158cb6 0x10401483fc8083 0x1abc0b940418326) (w 0xbfc06340438cb6 0x12611b8026808b 0x6843f9404b801e 0xd4267881b0c22)) (q (w 0xfc305404f8046 0x11044608518807f 0x189c32d8015053a 0x8c267881b0126) (w 0x3ec0534015809e 0x11e023809e809f 0x54254804f0c0e 0x93c3154015806a))))) (q (q (q (q (w 0x1942027c4ab0092 0x13c0b88613071a 0x64c01180290952 0x4400a800f002e) (w 0x5400881f8802b 0x5643e8011806a 0x5400cc0170031 0x11c01f40118022)) (q (w 0x51a00ac035013e 0x8e00781930092 0x540078193015e 0x32401d40118022) (w 0xd400881f9002b 0x28400c80988023 0x1022008c0110033 0x3b432c403b81d2))) (q (q (w 0xa7c1f0857a807f 0x11ec1398181116a 0x5e402c804d02de 0xb44185806b03da) (w 0x239c23281a7058e 0x24c05a82e50012 0x44283809f0132 0x6b4128803a808f)) (q (w 0xd4023816b016a 0x2ba01dc0110a0e 0x64c04f800b004e 0xfc00885070076) (w 0x6a01dc0110a0e 0x1c7401d401b80a2 0x2ac0ea86f68077 0x4dc007804b0002)))) (q (q (q (w 0x4428380290086 0xee01d800f002e 0xcc2b4815f0089 0x12c01a8033813e) (w 0xc740198748807f 0xce01a803b08be 0x3c00b80f30c2d 0xfc30a83130066)) (q (w 0xc7430c85070c4a 0xec22f80110e92 0xfe38e8033806a 0x141c02580410001) (w 0xfc00b800f00f2 0x3c0bf40118022 0x1041fe86308083 0x190432885b106ce))) (q (q (w 0x5c00780790022 0x13cc01a845d007e 0x4600c80330076 0x1a6c07086b30af9) (w 0xce28480108033 0x23201dc0c10a3d 0x4423280270df6 0x1e2c2be4027813e)) (q (w 0x133c40e819b0c22 0xec013816b00d2 0x142404f800b0e3a 0x6a005c0350022) (w 0x6940d387cf0322 0x2c04f8009007a 0x2600880350a12 0x21f4004806d0021))))))) (q (q (q (q (w 0x2e48e80108013 0x189431388130c2d 0x64c039401b8b4a 0x3a40b3402783f2) (w 0x9c011816b0032 0x5c006800f03f2 0xd400580330a16 0x1d22005c0090022)) (q (w 0x2ba006c45f0036 0xc01b800d11ce 0x5c01a80330fee 0x2fc004800f0326) (w 0xe00a80110016 0x562004c00f01c5 0x1b34007839f06c2 0x141c00183df0026))) (q (q (w 0xc00482308017 0x2c307831f0026 0x1612004c6030b0a 0x141c1ef400b8d1a) (w 0x24000801d0016 0x3c01640018c06 0x17c11840098006 0xc004802d002e)) (q (w 0x180c000860f063e 0x30404740018b0a 0x842a1809d01ca 0x7c2fe80350a16) (w 0xe3a000c0010006 0xb40d180170352 0x4001801f006a 0x5c07580048013)))) (q (q (w 0x1c00f888d005a 0x142c00e80010006 0xc017809c8003 0x600080090142) (w 0xc000827f0055 0x784070807a8003 0xe41e180250052 0x274202806b060e)) (q (w 0xc40ec80fb0fee 0x6a40dc80b3005e 0x1f413f800f002e 0xac010802d0346) (w 0x8003003e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h67 h69 h79 h91 h95 h96 h126 h128 h184
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u75 := (R u91 (R u79 (R u67 Z555 67) 79) 91)
  have u15 := (R u79 Z724 79)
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
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1629 u64 64) u160 160),Z2678,(R Z4069 u96 96)⟩,⟨(R u79 Z647 79),Z1973,Z2947,(R Z4164 u126 126)⟩,⟨(R u18 Z973 18),Z2198,(R u63 Z3245 63),(R u18 Z973 18)⟩,⟨(R u91 Z1265 91),(R Z2378 u126 126),Z3922,(R u91 Z1265 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1751,(R Z2722 u181 181),Z4110⟩,⟨Z777,Z2021,(R Z3017 u126 126),Z777⟩,⟨Z1053,Z2250,Z3525,Z1053⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R Z2460 u64 64) u176 176),Z3945,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R u98 Z1827 98),Z2776,Z4127⟩,⟨(R u79 Z812 79),Z2056,(R u128 Z3110 128),(R u79 Z812 79)⟩,⟨(R u82 Z1120 82),Z2275,Z3765,(R u82 Z1120 82)⟩,⟨Z1440,Z2525,Z3995,Z1440⟩⟩,⟨⟨Z498,Z1892,Z2829,Z4146⟩,⟨(R u82 Z914 82),(R u34 Z2119 34),(R u63 Z3140 63),(R u82 Z914 82)⟩,⟨Z1191,Z2329,Z3896,Z1191⟩,⟨Z1500,(R Z2616 u179 179),(R Z4050 u96 96),Z1500⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u34 (R u1 Z1666 1) 34),Z2682,(R Z4074 u96 96)⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1983 u167 167),(R (R Z2960 u123 123) u125 125),(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1000 82),(R (R (R Z2222 u75 75) u111 111) u123 123),(R u128 (R u127 Z3296 127) 128),(R u82 Z1000 82)⟩,⟨Z1288,(R u63 Z2385 63),Z3929,Z1288⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u67 Z1779 67),Z2733,Z4114⟩,⟨Z791,Z2039,(R u63 Z3029 63),Z791⟩,⟨(R (R Z1072 u69 69) u81 81),Z2255,Z3633,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1394,Z2476,Z3951,Z1394⟩⟩,⟨⟨Z398,(R u98 Z1839 98),Z2795,Z4131⟩,⟨Z821,Z2076,(R u128 Z3116 128),Z821⟩,⟨(R Z1154 u151 151),(R Z2297 u173 173),Z3794,(R Z1154 u151 151)⟩,⟨Z1456,(R u34 (R u18 Z2551 18) 34),Z4022,Z1456⟩⟩,⟨⟨Z607,Z1905,Z2901,(R Z4152 u126 126)⟩,⟨(R (R Z941 u3 3) u27 27),(R u98 Z2148 98),(R (R Z3198 u64 64) u190 190),(R (R Z941 u3 3) u27 27)⟩,⟨Z1200,Z2339,Z3906,Z1200⟩,⟨Z1513,Z2630,Z4055,Z1513⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u98 Z1735 98),Z2697,(R (R Z4078 u96 96) u126 126)⟩,⟨Z720,(R (R Z2008 u111 111) u119 119),Z2966,Z720⟩,⟨(R u82 Z1011 82),Z2228,Z3327,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),Z3934,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z321 u3 3) u15 15),Z1789,(R (R Z2748 u119 119) u125 125),Z4118⟩,⟨Z795,Z2043,Z3071,Z795⟩,⟨(R u18 Z1089 18),Z2259,Z3641,(R u18 Z1089 18)⟩,⟨Z1412,(R u128 Z2480 128),Z3955,Z1412⟩⟩,⟨⟨Z404,Z1852,(R u63 Z2814 63),Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),Z2091,(R u63 Z3126 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2307,Z3823,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u98 (R u82 Z2577 82) 98),Z4026,(R Z1473 u157 157)⟩⟩,⟨⟨(R Z613 u75 75),(R u98 Z1932 98),Z2912,Z4156⟩,⟨(R u91 (R u67 Z951 67) 91),(R u98 Z2157 98),(R u63 Z3237 63),(R u91 (R u67 Z951 67) 91)⟩,⟨Z1214,Z2356,Z3911,Z1214⟩,⟨Z1534,(R Z2644 u123 123),Z4059,Z1534⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u98 Z1740 98),Z2707,Z4105⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z2013,Z2994,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨Z1038,Z2233,Z3495,Z1038⟩,⟨(R u82 Z1329 82),Z2448,Z3938,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1793 u97 97),Z2753,Z4122⟩,⟨(R u79 Z805 79),Z2047,(R (R Z3093 u64 64) u188 188),(R u79 Z805 79)⟩,⟨(R u82 Z1108 82),Z2269,Z3697,(R u82 Z1108 82)⟩,⟨(R u91 Z1428 91),Z2499,Z3959,(R u91 Z1428 91)⟩⟩,⟨⟨(R u1 Z423 1),Z1877,(R u63 Z2821 63),Z4139⟩,⟨(R u82 Z907 82),(R (R Z2112 u73 73) u97 97),(R u63 Z3136 63),(R u82 Z907 82)⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3857,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z2594,Z4030,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z618,(R u98 Z1943 98),(R Z2934 u185 185),Z4160⟩,⟨(R u67 Z962 67),Z2170,(R u63 Z3241 63),(R u67 Z962 67)⟩,⟨Z1235,Z2364,Z3915,Z1235⟩,⟨(R u63 Z1568 63),Z2652,Z4063,(R u63 Z1568 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1630 u64 64) u160 160),Z2679,(R Z4070 u96 96)⟩,⟨(R u79 Z648 79),Z1976,Z2948,Z4165⟩,⟨(R u18 Z985 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3246 63),(R u18 Z985 18)⟩,⟨Z1268,(R Z2379 u126 126),Z3924,Z1268⟩⟩,⟨⟨(R u1 Z212 1),Z1763,(R Z2724 u181 181),Z4111⟩,⟨Z788,Z2025,(R u63 Z3019 63),Z788⟩,⟨Z1058,Z2252,Z3553,Z1058⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u128 Z2473 128),(R Z3946 u96 96),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z1828 98),Z2782,Z4128⟩,⟨Z814,Z2057,Z3113,Z814⟩,⟨Z1129,Z2276,Z3769,Z1129⟩,⟨(R Z1446 u96 96),(R (R Z2537 u81 81) u97 97),Z4018,(R Z1446 u96 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1900 u69 69) u97 97),Z2859,Z4148⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z2122 34),Z3183,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1192,Z2331,Z3900,Z1192⟩,⟨Z1503,(R Z2619 u179 179),Z4051,Z1503⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u34 (R u1 Z1668 1) 34),Z2692,(R Z4075 u96 96)⟩,⟨(R Z694 u142 142),(R Z1984 u167 167),(R (R Z2961 u123 123) u125 125),(R Z694 u142 142)⟩,⟨(R u82 Z1007 82),Z2223,(R u128 (R u127 Z3298 127) 128),(R u82 Z1007 82)⟩,⟨(R u18 Z1290 18),(R u63 Z2388 63),Z3930,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1780,Z2736,Z4115⟩,⟨Z792,Z2040,(R u63 Z3030 63),Z792⟩,⟨(R (R Z1074 u69 69) u81 81),Z2256,Z3635,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1406,(R u128 Z2477 128),Z3952,Z1406⟩⟩,⟨⟨Z399,(R u98 Z1840 98),(R Z2805 u126 126),(R Z4132 u126 126)⟩,⟨(R Z829 u96 96),Z2086,Z3117,(R Z829 u96 96)⟩,⟨(R Z1155 u151 151),(R Z2299 u173 173),Z3813,(R Z1155 u151 151)⟩,⟨(R Z1469 u157 157),(R u34 (R u18 Z2557 18) 34),Z4023,(R Z1469 u157 157)⟩⟩,⟨⟨Z610,(R u34 Z1906 34),(R u128 Z2902 128),Z4153⟩,⟨(R u91 Z948 91),(R u98 Z2151 98),(R (R Z3199 u64 64) u190 190),(R u91 Z948 91)⟩,⟨Z1202,Z2341,Z3907,Z1202⟩,⟨Z1515,Z2636,Z4056,Z1515⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u98 Z1736 98),Z2699,Z4081⟩,⟨Z722,(R (R Z2009 u111 111) u119 119),Z2971,Z722⟩,⟨(R u82 Z1012 82),Z2229,Z3328,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R u63 Z2399 63),Z3935,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u67 Z1790 67),(R (R Z2750 u119 119) u125 125),Z4119⟩,⟨Z796,Z2044,Z3075,Z796⟩,⟨(R u18 Z1094 18),Z2262,Z3661,(R u18 Z1094 18)⟩,⟨Z1413,(R u128 Z2481 128),Z3956,Z1413⟩⟩,⟨⟨Z405,Z1866,(R u63 Z2815 63),Z4136⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,(R u63 Z3127 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3848,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1478,(R u98 (R u82 Z2583 82) 98),Z4027,Z1478⟩⟩,⟨⟨(R Z614 u75 75),(R u98 Z1936 98),Z2914,(R Z4157 u126 126)⟩,⟨(R u91 Z952 91),(R u98 Z2160 98),(R u63 Z3238 63),(R u91 Z952 91)⟩,⟨Z1215,Z2357,Z3912,Z1215⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z4060,(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1742 98),Z2712,Z4107⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2016,Z2995,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1046,Z2235,Z3496,Z1046⟩,⟨(R u82 Z1332 82),(R (R Z2456 u64 64) u176 176),(R Z3939 u126 126),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1799,Z2755,(R Z4123 u126 126)⟩,⟨(R u79 Z807 79),Z2051,(R (R Z3094 u64 64) u188 188),(R u79 Z807 79)⟩,⟨(R u82 Z1109 82),Z2270,Z3703,(R u82 Z1109 82)⟩,⟨(R u91 Z1429 91),Z2511,(R Z3960 u126 126),(R u91 Z1429 91)⟩⟩,⟨⟨(R u1 Z426 1),Z1880,(R u63 Z2823 63),(R Z4140 u126 126)⟩,⟨(R u82 Z909 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3137 63),(R u82 Z909 82)⟩,⟨Z1184,(R (R Z2326 u111 111) u125 125),Z3866,Z1184⟩,⟨(R (R Z1496 u95 95) u125 125),Z2595,Z4031,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z625,(R u98 Z1944 98),(R Z2935 u185 185),(R Z4161 u126 126)⟩,⟨(R u91 (R u67 Z963 67) 91),Z2173,(R u63 Z3242 63),(R u91 (R u67 Z963 67) 91)⟩,⟨Z1242,Z2368,Z3916,Z1242⟩,⟨Z1618,Z2655,(R Z4064 u126 126),Z1618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1631 u64 64) u160 160),Z2680,(R Z4072 u96 96)⟩,⟨Z654,(R Z1979 u167 167),Z2958,(R Z4166 u126 126)⟩,⟨(R u82 Z997 82),(R (R (R Z2219 u75 75) u111 111) u123 123),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z997 82)⟩,⟨(R u91 Z1274 91),(R Z2380 u126 126),(R Z3925 u96 96),(R u91 Z1274 91)⟩⟩,⟨⟨Z288,Z1777,(R Z2726 u181 181),Z4112⟩,⟨Z789,Z2028,(R u63 Z3023 63),Z789⟩,⟨Z1064,Z2253,Z3613,Z1064⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2474,Z3949,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1836 98),Z2783,Z4129⟩,⟨Z816,Z2063,(R u128 Z3114 128),Z816⟩,⟨(R Z1151 u151 151),Z2283,Z3773,(R Z1151 u151 151)⟩,⟨Z1447,(R (R Z2538 u81 81) u97 97),(R Z4019 u96 96),Z1447⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1901 u69 69) u97 97),(R u128 Z2896 128),Z4149⟩,⟨Z917,(R u34 Z2128 34),Z3184,Z917⟩,⟨Z1196,Z2332,Z3902,Z1196⟩,⟨Z1504,(R Z2620 u179 179),Z4053,Z1504⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u34 (R u1 Z1669 1) 34),Z2693,(R Z4076 u96 96)⟩,⟨Z698,(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z698⟩,⟨(R u82 Z1009 82),Z2224,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R u63 Z2390 63),Z3931,(R u18 Z1303 18)⟩⟩,⟨⟨Z300,(R u67 Z1781 67),Z2745,Z4116⟩,⟨Z793,Z2041,(R u63 Z3035 63),Z793⟩,⟨(R (R Z1075 u69 69) u81 81),Z2257,Z3637,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1407,(R u128 Z2478 128),Z3953,Z1407⟩⟩,⟨⟨Z400,(R u98 Z1841 98),(R u63 Z2808 63),Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,(R Z3121 u123 123),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1156,(R Z2300 u173 173),Z3816,Z1156⟩,⟨(R Z1470 u157 157),(R u34 (R u18 Z2560 18) 34),Z4024,(R Z1470 u157 157)⟩⟩,⟨⟨Z611,(R u34 Z1910 34),(R u128 Z2903 128),Z4154⟩,⟨(R u67 Z949 67),(R u98 Z2152 98),(R (R Z3200 u64 64) u190 190),(R u67 Z949 67)⟩,⟨Z1211,Z2343,Z3908,Z1211⟩,⟨Z1516,(R (R Z2641 u119 119) u123 123),Z4057,Z1516⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u98 Z1737 98),Z2700,Z4103⟩,⟨Z723,(R (R Z2010 u111 111) u119 119),Z2978,Z723⟩,⟨Z1023,Z2230,Z3388,Z1023⟩,⟨(R u82 Z1323 82),Z2435,Z3936,(R u82 Z1323 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u67 Z1791 67),(R Z2751 u125 125),Z4120⟩,⟨Z797,Z2045,Z3087,Z797⟩,⟨(R u82 Z1103 82),Z2265,Z3663,(R u82 Z1103 82)⟩,⟨(R u91 Z1423 91),(R Z2483 u111 111),Z3957,(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z415 1),Z1867,(R u63 Z2817 63),Z4137⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,(R u63 Z3128 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2320,Z3849,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1479,(R u98 (R u82 Z2586 82) 98),Z4028,Z1479⟩⟩,⟨⟨(R Z615 u75 75),(R u98 Z1937 98),Z2927,Z4158⟩,⟨(R u91 (R u67 Z960 67) 91),(R u98 Z2163 98),(R u63 Z3239 63),(R u91 (R u67 Z960 67) 91)⟩,⟨Z1218,Z2359,Z3913,Z1218⟩,⟨(R u63 Z1557 63),(R (R Z2646 u119 119) u123 123),Z4061,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z4108⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z2019,Z3001,(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨Z1048,Z2240,Z3498,Z1048⟩,⟨(R u91 Z1369 91),(R (R Z2458 u64 64) u176 176),Z3941,(R u91 Z1369 91)⟩⟩,⟨⟨Z336,(R Z1824 u164 164),Z2761,Z4124⟩,⟨(R u79 Z808 79),Z2053,(R (R Z3096 u64 64) u188 188),(R u79 Z808 79)⟩,⟨(R u82 Z1113 82),Z2271,Z3706,(R u82 Z1113 82)⟩,⟨(R u91 Z1430 91),Z2512,Z3981,(R u91 Z1430 91)⟩⟩,⟨⟨Z460,Z1881,(R u63 Z2824 63),Z4142⟩,⟨(R u82 Z910 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3138 63),(R u82 Z910 82)⟩,⟨Z1187,(R Z2327 u125 125),Z3868,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),Z2614,Z4032,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z627,(R u98 Z1948 98),(R Z2938 u185 185),Z4162⟩,⟨Z970,(R Z2191 u171 171),(R u63 Z3243 63),Z970⟩,⟨(R Z1259 u27 27),Z2370,(R Z3917 u126 126),(R Z1259 u27 27)⟩,⟨Z1623,Z2656,(R Z4067 u96 96),Z1623⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1632 u64 64) u160 160),Z2681,(R Z4073 u96 96)⟩,⟨(R u79 Z660 79),(R Z1982 u167 167),(R (R Z2959 u123 123) u125 125),(R Z4167 u126 126)⟩,⟨(R u82 Z998 82),(R (R (R Z2221 u75 75) u111 111) u123 123),(R u128 (R u127 Z3295 127) 128),(R u82 Z998 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2381 u126 126),Z3928,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z293,Z1778,Z2732,(R Z4113 u126 126)⟩,⟨Z790,Z2031,(R u63 Z3024 63),Z790⟩,⟨(R (R Z1070 u69 69) u81 81),Z2254,Z3632,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R u128 Z2475 128),Z3950,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1837 98),Z2789,Z4130⟩,⟨Z818,Z2064,(R u128 Z3115 128),Z818⟩,⟨(R Z1153 u151 151),Z2287,Z3774,(R Z1153 u151 151)⟩,⟨Z1455,(R (R Z2539 u81 81) u97 97),Z4020,Z1455⟩⟩,⟨⟨Z585,(R (R Z1903 u69 69) u97 97),(R u128 Z2900 128),Z4150⟩,⟨(R (R Z938 u3 3) u27 27),(R u98 Z2145 98),Z3187,(R (R Z938 u3 3) u27 27)⟩,⟨Z1197,Z2333,(R Z3903 u96 96),Z1197⟩,⟨Z1510,Z2624,Z4054,Z1510⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u75 75),(R u34 (R Z1729 u2 2) 34),Z2696,(R Z4077 u96 96)⟩,⟨Z701,(R Z2006 u111 111),Z2965,Z701⟩,⟨(R u82 Z1010 82),Z2226,Z3325,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2394 63),Z3933,(R u82 Z1316 82)⟩⟩,⟨⟨Z310,(R u67 Z1782 67),(R (R Z2747 u119 119) u125 125),Z4117⟩,⟨Z794,Z2042,(R Z3042 u27 27),Z794⟩,⟨Z1076,Z2258,Z3639,Z1076⟩,⟨Z1411,Z2479,Z3954,Z1411⟩⟩,⟨⟨Z403,Z1850,(R u63 Z2811 63),Z4134⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,(R u63 Z3125 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R Z2302 u173 173),Z3820,(R Z1176 u95 95)⟩,⟨(R Z1471 u157 157),(R u34 (R u18 Z2561 18) 34),Z4025,(R Z1471 u157 157)⟩⟩,⟨⟨(R Z612 u75 75),(R u34 Z1916 34),(R Z2908 u119 119),Z4155⟩,⟨Z950,(R u98 Z2154 98),(R (R Z3201 u64 64) u190 190),Z950⟩,⟨Z1212,Z2345,Z3909,Z1212⟩,⟨Z1532,(R (R Z2642 u119 119) u123 123),Z4058,Z1532⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z1739 98),Z2701,Z4104⟩,⟨(R u79 Z752 79),Z2011,Z2989,(R u79 Z752 79)⟩,⟨Z1025,Z2231,Z3488,Z1025⟩,⟨(R u82 Z1325 82),Z2446,Z3937,(R u82 Z1325 82)⟩⟩,⟨⟨(R u67 Z333 67),(R u67 Z1792 67),(R (R Z2752 u119 119) u125 125),Z4121⟩,⟨(R u79 Z804 79),Z2046,(R (R Z3092 u64 64) u188 188),(R u79 Z804 79)⟩,⟨(R u82 Z1107 82),Z2267,Z3665,(R u82 Z1107 82)⟩,⟨(R u91 Z1424 91),Z2488,Z3958,(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z421 1),Z1875,(R u63 Z2820 63),Z4138⟩,⟨(R u82 Z906 82),Z2102,(R u63 Z3135 63),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3854,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1490,(R u98 (R u82 Z2587 82) 98),Z4029,Z1490⟩⟩,⟨⟨(R Z616 u75 75),(R u98 Z1942 98),(R Z2933 u185 185),Z4159⟩,⟨(R u91 Z961 91),Z2166,(R u63 Z3240 63),(R u91 Z961 91)⟩,⟨(R Z1234 u96 96),Z2362,Z3914,(R Z1234 u96 96)⟩,⟨(R u63 Z1562 63),Z2647,Z4062,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1746,(R Z2721 u181 181),Z4109⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2020,(R Z3016 u126 126),(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨Z1051,Z2242,Z3503,Z1051⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R Z2459 u64 64) u176 176),Z3943,(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R u98 Z1826 98),Z2768,Z4126⟩,⟨(R u79 Z810 79),Z2055,(R u128 Z3108 128),(R u79 Z810 79)⟩,⟨(R u82 Z1115 82),Z2274,Z3756,(R u82 Z1115 82)⟩,⟨Z1436,Z2513,Z3985,Z1436⟩⟩,⟨⟨Z497,Z1886,(R u63 Z2826 63),Z4144⟩,⟨(R u82 Z912 82),Z2117,(R u63 Z3139 63),(R u82 Z912 82)⟩,⟨Z1190,(R (R Z2328 u111 111) u125 125),Z3895,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2615 u179 179),(R Z4033 u126 126),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z628,Z1958,Z2946,Z4163⟩,⟨(R u18 Z972 18),(R Z2195 u171 171),(R u63 Z3244 63),(R u18 Z972 18)⟩,⟨(R u91 Z1262 91),(R Z2376 u126 126),Z3918,(R u91 Z1262 91)⟩,⟨(R (R Z1628 u64 64) u160 160),Z2670,(R Z4068 u96 96),(R (R Z1628 u64 64) u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
