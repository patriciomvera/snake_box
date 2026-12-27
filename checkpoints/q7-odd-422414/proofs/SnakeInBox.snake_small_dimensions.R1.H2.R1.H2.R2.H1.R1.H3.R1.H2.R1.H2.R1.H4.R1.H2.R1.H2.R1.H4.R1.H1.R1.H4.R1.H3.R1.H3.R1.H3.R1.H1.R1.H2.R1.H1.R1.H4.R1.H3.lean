import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2514916 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 983075) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 58827831877675) (lf 1695823) (lf 1711436585663037500)) (node (node (lf 6493974569610265067656) (lf 14630559834) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 48934106488855) (lf 3473719)) (node (lf 1269787) (lf 12416622745) (lf 121510733455517) (lf 3408231)) (node (lf 18144022437905) (lf 56630151028807) (lf 128108541542600) (lf 15369109520))) (node (node (node (lf 11342651529) (lf 12214362166) (lf 11342651529) (lf 11342651529)) (lf 3288703019) (lf 5436465229) (lf 3514795)) (node (node (lf 29139004497941) (lf 1876092) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 5973401685) (lf 3244351)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 6376071249) (lf 3375473)) (node (lf 319523) (lf 5436416071) (lf 62129722712109) (lf 10201374744))) (node (node (node (lf 112161729937549) (lf 15369453626) (lf 112161729937549) (lf 112161729937549)) (lf 15906218125) (lf 50033618231379) (lf 3359007)) (node (lf 47830836371475) (lf 1499191) (lf 119311374549144) (lf 3342667)) (node (lf 103914386186389) (lf 103916399665309) (lf 15705342179) (lf 3408249)) (node (lf 30239724216359) (lf 1663051) (lf 1657386792259289136) (lf 10469810204))) (node (node (node (lf 13892722831) (lf 119860592590926) (lf 13892722831) (lf 13892722831)) (lf 97318524477583) (lf 5973385299) (lf 3244331)) (node (lf 48932092911641) (lf 101167352037526) (lf 120960977551514) (lf 3440987)) (node (lf 86441664369572614550798358) (lf 1450145) (lf 127558852821190) (lf 3441023)) (node (lf 3825541159) (lf 5436448843) (lf 68727597867061) (lf 15369224222)))) (node (node (node (node (lf 1630345) (lf 11677491246) (lf 1630345) (lf 1630345)) (lf 58827831861259) (lf 43435743043599) (lf 25636356158)) (node (node (lf 7674638256168252850312) (lf 14630649946) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 797232803100295312) (lf 12617996332616565440534) (lf 3309881)) (node (lf 50029859676187) (lf 34638710399027) (lf 121510666272924) (lf 3178857)) (node (lf 2214830105) (lf 12027736546106405347394) (lf 59930565173291) (lf 9664659472))) (node (node (node (lf 1812062219) (lf 12214640694) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 7583965263) (lf 3326221)) (node (node (lf 117108525703317) (lf 15436054630) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 66526426882121) (lf 3547567)) (node (lf 120409073901723) (lf 102816283967642) (lf 5973352481) (lf 3482023)) (node (lf 335907) (lf 5973352521) (lf 68727060930605) (lf 10201464856))) (node (node (node (lf 25839664226315) (lf 12483231802) (lf 25839664226315) (lf 25839664226315)) (lf 34637904994347) (lf 5704933395) (lf 3490079)) (node (lf 10671562903) (lf 34638441930775) (lf 51133398212635) (lf 3457359)) (node (lf 121508719730829) (lf 851282596235411612) (lf 893029) (lf 3506553)) (node (lf 10847144912192706764834) (lf 58829174300683) (lf 6644457523) (lf 10469900316))) (node (node (node (lf 11745353871) (lf 128656685744206) (lf 11745353871) (lf 11745353871)) (lf 96768768655502) (lf 7852466261) (lf 3408175)) (node (lf 84628054252200188107194376) (lf 66524279136309) (lf 6241869909) (lf 3318163)) (node (lf 88521357615255) (lf 680003) (lf 127008761233574) (lf 83572547584016)) (node (lf 7046897705) (lf 5436448781) (lf 66528306077785) (lf 10604183582)))) (node (node (node (node (lf 1368215) (lf 11677769774) (lf 1368215) (lf 1368215)) (lf 102816082665643) (lf 12322848423038629232654) (lf 3227907)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 118211661586583) (lf 3440955)) (node (lf 32437673615379) (lf 11584834534455804051498) (lf 778319) (lf 3359083)) (node (lf 88521357631633) (lf 13893181639) (lf 1630361895557480490) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 12214730806) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 7583965257) (lf 3178773)) (node (node (lf 116560313417877) (lf 983152) (lf 116560313417877) (lf 116560313417877)) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3293509)) (node (lf 119859250970779) (lf 68723570860061) (lf 1585318752055590944) (lf 3391859)) (node (lf 1417385) (lf 14027399367) (lf 130307430383788) (lf 10469269532))) (node (node (node (lf 43433863553039) (lf 14630469699) (lf 43433863553039) (lf 43433863553039)) (lf 34637904994319) (lf 6107586579) (lf 3227941)) (node (lf 14429659287) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3277139)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 1941733) (lf 3391869)) (node (lf 12282306727) (lf 99740291233316286277107722) (lf 203416228479026) (lf 95668115193886))) (node (node (node (lf 927837191354318991) (lf 119861129461846) (lf 927837191354318991) (lf 927837191354318991)) (lf 62125695688745) (lf 14832804051) (lf 3178801)) (node (lf 119307280490633) (lf 66524279119897) (lf 68725718605901) (lf 3473761)) (node (lf 720663361889681550) (lf 1679561) (lf 62129454243881) (lf 95667175669776)) (node (lf 12416589993) (lf 15906480331) (lf 1693419988130267192) (lf 12482723875)))) (node (node (node (node (lf 22541666230281) (lf 11677859886) (lf 22541666230281) (lf 22541666230281)) (lf 102266259734699) (lf 114363102478478) (lf 3350935)) (node (node (lf 5570256915) (lf 1876080) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3178813)) (node (lf 50031738740763) (lf 11584834533905444192282) (lf 6376087583) (lf 3506539)) (node (lf 10805829777) (lf 14430101703) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 9887797121271134814221) (lf 113262180548666) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686285) (lf 114912791199888) (lf 3522841)) (node (lf 30238650343447) (lf 12685090997) (lf 66526426767385) (lf 3342663)) (node (lf 51131384569883) (lf 11658900734476825231388) (lf 7181492323) (lf 3539315)) (node (lf 1876141) (lf 15638077641) (lf 62129454063665) (lf 10469531676))) (node (node (node (lf 9961593097067841052682) (lf 917571) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 11142112670088899641358) (lf 14363033811) (lf 3211559)) (node (lf 118209782210711) (lf 101717107957911) (lf 121510733439131) (lf 3424599)) (node (lf 18144022454295) (lf 12685090977) (lf 1612345848116297766) (lf 3506557)) (node (lf 15503581351) (lf 129207314800843) (lf 8121131061) (lf 113260301500446))) (node (node (node (lf 97316511015053) (lf 128657222615126) (lf 97316511015053) (lf 97316511015053)) (lf 11215841098488869093392) (lf 14832803989) (lf 3424565)) (node (lf 7969714099905612644488) (lf 12416639157) (lf 8389369933) (lf 3162467)) (node (lf 87421510402190) (lf 1876173) (lf 66528037642281) (lf 113259361976336)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 68727329366077) (lf 1876003))))) (node (node (node (node (node (lf 1171593) (lf 1015843) (lf 1171593) (lf 1171593)) (lf 32438747488267) (lf 44535523139655) (lf 1711436585662906428)) (node (node (lf 7674566190327676371080) (lf 15369715802) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 12617996333166656897094) (lf 3506487)) (node (lf 17044376608787) (lf 12416524441) (lf 121510733389981) (lf 3424615)) (node (lf 2214846489) (lf 56630687899719) (lf 128108407095464) (lf 126453501706256))) (node (node (node (lf 13490135177) (lf 113261912113206) (lf 13490135177) (lf 13490135177)) (lf 4094009387) (lf 62127843434573) (lf 3547567)) (node (node (lf 46731190542357) (lf 128658296356966) (lf 46731190542357) (lf 46731190542357)) (lf 3825639475) (lf 5973401673) (lf 3277119)) (node (lf 102815008792731) (lf 103366643826858) (lf 6241853521) (lf 3408241)) (node (lf 352291) (lf 5973286983) (lf 68726792478797) (lf 15369175064))) (node (node (node (lf 112161730035853) (lf 126456320278586) (lf 112161730035853) (lf 112161730035853)) (lf 8707709976289488486540) (lf 5839167571) (lf 3408159)) (node (lf 47832446984211) (lf 34638441930803) (lf 119311240331416) (lf 3359055)) (node (lf 103914386186381) (lf 103916399599773) (lf 1876069) (lf 3424633)) (node (lf 56628540153895) (lf 50033081294923) (lf 13577312604388730732592) (lf 15369207836))) (node (node (node (lf 96217938927759) (lf 13825253454) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 6241820755) (lf 3309867)) (node (lf 84628054144109948558278664) (lf 100617260679318) (lf 990912328639266970) (lf 3490139)) (node (lf 86441664369572614550798350) (lf 103366442483872) (lf 127558852821158) (lf 3473791)) (node (lf 7046766631) (lf 6241755211) (lf 68727329169461) (lf 126454441230366)))) (node (node (node (node (lf 1237135) (lf 113261375242286) (lf 1237135) (lf 1237135)) (lf 90067113590792198824411146) (lf 12322848423588720623686) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 14630715482) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 119311441748167) (lf 3326265)) (node (lf 50029725442067) (lf 33539064487963) (lf 121510263619740) (lf 3211625)) (node (lf 2214830097) (lf 12027736550504451858498) (lf 1630362445917470794) (lf 9664692240))) (node (node (node (lf 2885804043) (lf 15369420854) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 5436465169) (lf 3211535)) (node (node (lf 117110136316053) (lf 15704391786) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 66526426882073) (lf 3178821)) (node (lf 102265185861787) (lf 1548349) (lf 1585318752055656528) (lf 3506545)) (node (lf 434217) (lf 7047094345) (lf 110016382146554406048989228) (lf 10201530392))) (node (node (node (lf 43431850270731) (lf 12483264570) (lf 43431850270731) (lf 43431850270731)) (lf 26941189349391) (lf 6107619411) (lf 3522847)) (node (lf 100615985504407) (lf 31339772698647) (lf 50033349713947) (lf 3490127)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 958565) (lf 3187075)) (node (lf 100617059377319) (lf 58829979607051) (lf 203417436569682) (lf 10469965852))) (node (node (node (lf 13892837519) (lf 13825343566) (lf 13892837519) (lf 13892837519)) (lf 96218677297294) (lf 7852499029) (lf 3440943)) (node (lf 119307280507017) (lf 31339772715033) (lf 6241869901) (lf 3375457)) (node (lf 88521357615247) (lf 811075) (lf 1908841) (lf 85771570872336)) (node (lf 11879653543) (lf 7315628109) (lf 66528306077753) (lf 10604216350)))) (node (node (node (node (lf 1630359) (lf 15369355310) (lf 1630359) (lf 1630359)) (lf 129204361732267) (lf 114912858300615) (lf 3260675)) (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 118761685926086) (lf 3473723)) (node (lf 50029859659795) (lf 11584834534455804051482) (lf 778271) (lf 3391851)) (node (lf 10805829789) (lf 127008023060679) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 12214796342) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 7583965201) (lf 3211543)) (node (node (lf 1237015) (lf 1015920) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 8120901705) (lf 3342661)) (node (lf 1286173) (lf 68723570810909) (lf 1585318751787155488) (lf 3424627)) (node (lf 1482921) (lf 14564270279) (lf 62129722695761) (lf 95667980976156))) (node (node (node (lf 25840603750411) (lf 1876035) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 102157552558725185994768402) (lf 3260709)) (node (lf 118209782161559) (lf 11437260579666835849238) (lf 12765570287955624935450) (lf 3342675)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 2007269) (lf 3416479)) (node (lf 127005875314855) (lf 120410416455883) (lf 2007157) (lf 100066161770526))) (node (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 14295916693) (lf 3211569)) (node (lf 119309428007061) (lf 66524279021593) (lf 68725718605853) (lf 3490145)) (node (lf 87971601793174) (lf 1745097) (lf 66527500755017) (lf 100065222246416)) (node (lf 11879653513) (lf 13758980237) (lf 1693419988130136120) (lf 13825064995)))) (node (node (node (node (lf 40133852274697) (lf 11677925422) (lf 40133852274697) (lf 40133852274697)) (lf 128654538801323) (lf 114363102445710) (lf 3416479)) (node (node (lf 5570453523) (lf 983141) (lf 5570453523) (lf 5570453523)) (lf 102816619602099) (lf 118761685827734) (lf 3244349)) (node (lf 50031738707987) (lf 103916399648939) (lf 6376054863) (lf 3244397)) (node (lf 10805813401) (lf 15503843527) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 114912791167120) (lf 3244315)) (node (lf 47830836387863) (lf 12416622741) (lf 119311441764505) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 12685107381) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 1876149) (lf 15638143177) (lf 1657386792527921232) (lf 113260167282716))) (node (node (node (lf 9961593105863934074890) (lf 983107) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 11142112669538808283150) (lf 14631469267) (lf 3309863)) (node (lf 14429905047) (lf 100617327796375) (lf 120410684874907) (lf 3490135)) (node (lf 18144022454287) (lf 1548473) (lf 1612345848116068390) (lf 3359103)) (node (lf 15503646887) (lf 119860593524939) (lf 8389566549) (lf 117658348077086))) (node (node (node (lf 97316510998665) (lf 14362214486) (lf 97316510998665) (lf 97316510998665)) (lf 11216124826914660876304) (lf 9003002018649834406036) (lf 3359031)) (node (lf 7969822190145161576596) (lf 12416639145) (lf 6241755165) (lf 3309923)) (node (lf 1318945) (lf 125358554317000) (lf 62129453998121) (lf 117657408552976)) (node (lf 1400875) (lf 15906611405) (lf 68727329235005) (lf 15435874339))))) (node (node (node (node (node (lf 1237129) (lf 100067235512366) (lf 1237129) (lf 1237129)) (lf 58827831894059) (lf 44535523139599) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 126458467762266) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 12617996333166656897046) (lf 3522871)) (node (lf 17044376608779) (lf 833265998702641304) (lf 121510666338508) (lf 3457383)) (node (lf 2214846481) (lf 56630687948871) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 5436465225) (lf 3383707)) (node (node (lf 10182981059645553156114) (lf 15435956326) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074931) (lf 8120901719) (lf 3326271)) (node (lf 120407194837147) (lf 103366643826842) (lf 6241853473) (lf 3441009)) (node (lf 417827) (lf 7047028807) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 128655343566906) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 6107603027) (lf 3440927)) (node (lf 47832447049751) (lf 31339772796967) (lf 1794139) (lf 3408207)) (node (lf 103914654638221) (lf 12685058205) (lf 827491) (lf 3449251)) (node (lf 56628540203047) (lf 58829979639883) (lf 7852548179) (lf 126454307012636))) (node (node (node (lf 113810124972175) (lf 15369617486) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688294) (lf 7852433491) (lf 3326251)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 120410617757850) (lf 3244381)) (node (lf 86441664369572614550765582) (lf 581699) (lf 1044962122311188646) (lf 3506559)) (node (lf 3825606697) (lf 6241787981) (lf 112434676557187076642734132) (lf 128653464518686)))) (node (node (node (node (lf 1368207) (lf 117659421818926) (lf 1368207) (lf 1368207)) (lf 90068884478223274941366282) (lf 12322848423588720623630) (lf 3187075)) (node (node (lf 1543675923) (lf 14630748250) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 119311441748119) (lf 3359035)) (node (lf 50029725442059) (lf 33539064422427) (lf 778331) (lf 3309929)) (node (lf 2214797329) (lf 118211393167559) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 62127843434513) (lf 3244303)) (node (node (lf 98966516727957) (lf 15704457322) (lf 98966516727957) (lf 98966516727957)) (lf 7852236853) (lf 8120901717) (lf 3195205)) (node (lf 119857371906203) (lf 68723570860085) (lf 12986931216839938277408) (lf 3539313)) (node (lf 434221) (lf 7047159881) (lf 110016824868412175078228012) (lf 10201563160))) (node (node (node (lf 25840603766799) (lf 13825065027) (lf 25840603766799) (lf 25840603766799)) (lf 34637904994343) (lf 50033618214931) (lf 3178789)) (node (lf 118208171548823) (lf 30239992635415) (lf 12765570287955625001034) (lf 3539279)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 1876195) (lf 3219847)) (node (lf 11745435815) (lf 99739700883462732043010058) (lf 203417436569650) (lf 10469998620))) (node (node (node (lf 13892968591) (lf 13825409102) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 7852433429) (lf 3457327)) (node (lf 119309428007063) (lf 66524279136297) (lf 8389369947) (lf 3408225)) (node (lf 88521357582479) (lf 630857) (lf 66528037642343) (lf 86871082516496)) (node (lf 12416524455) (lf 14027432139) (lf 66527500640313) (lf 11677319203)))) (node (node (node (node (lf 1630375) (lf 126455514972206) (lf 1630375) (lf 1630375)) (lf 129205167038635) (lf 114363102478534) (lf 3293443)) (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 972895731106496662) (lf 3506491)) (node (lf 32437673615371) (lf 11584834534455803985946) (lf 6376087639) (lf 3441003)) (node (lf 88521357598865) (lf 14430052551) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 80396297311661228071944203) (lf 12214829110) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15906218155) (lf 114912858316945) (lf 3375385)) (node (node (lf 17044108140563) (lf 1015928) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 5973286937) (lf 3162439)) (node (lf 33537319477275) (lf 68723570745373) (lf 1585317652275527712) (lf 3473779)) (node (lf 1876137) (lf 15638012103) (lf 62129722695729) (lf 100066027552796))) (node (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 11142112670088899674150) (lf 120410953392339) (lf 3309861)) (node (lf 12282224791) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3359063)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 1892455) (lf 3441021)) (node (lf 12282355879) (lf 129206509478091) (lf 8389599349) (lf 102265185058846))) (node (node (node (lf 26939175837705) (lf 15369683030) (lf 26939175837705) (lf 26939175837705)) (lf 62125695672337) (lf 14832836821) (lf 3162419)) (node (lf 119309428007049) (lf 11511025036863824265240) (lf 8389369941) (lf 3514795)) (node (lf 87971601793166) (lf 1876169) (lf 66527500754985) (lf 102264245534736)) (node (lf 15637815465) (lf 14832771277) (lf 1693419987324829752) (lf 14362001443)))) (node (node (node (node (lf 10268844169) (lf 11677958190) (lf 10268844169) (lf 10268844169)) (lf 128655344107691) (lf 113813011087502) (lf 3449251)) (node (node (lf 1220629) (lf 1876088) (lf 1220629) (lf 1220629)) (lf 12215287987) (lf 118211594469526) (lf 3277117)) (node (lf 50031738707979) (lf 103916399648923) (lf 6376054815) (lf 3309933)) (node (lf 10805813393) (lf 15503909063) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 114912656949392) (lf 3490077)) (node (lf 47832447000599) (lf 12685058197) (lf 119311441666201) (lf 3195211)) (node (lf 85837127663781805736280076) (lf 12685107373) (lf 128658297356515) (lf 3252619)) (node (lf 125356406571176) (lf 14564270217) (lf 1657386792527921200) (lf 117658213859356))) (node (node (node (lf 10671497359) (lf 1015875) (lf 10671497359) (lf 10671497359)) (lf 97318524510375) (lf 14631485651) (lf 3326247)) (node (lf 963870386419859607) (lf 101167352135846) (lf 120960977617098) (lf 3359067)) (node (lf 18144022421519) (lf 1515697) (lf 1612345298024710182) (lf 3383707)) (node (lf 1384489) (lf 128656686547147) (lf 8389566517) (lf 119857371365406))) (node (node (node (lf 114910844559501) (lf 14362280022) (lf 114910844559501) (lf 114910844559501)) (lf 11879702701) (lf 1761367) (lf 3408183)) (node (lf 7969822190145161576584) (lf 12416639129) (lf 8389369885) (lf 3342691)) (node (lf 18144022470673) (lf 1630279) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 32438747504683) (lf 14832738445) (lf 68726792364093) (lf 15704342563))))) (node (node (node (node (node (lf 1368201) (lf 102266258800686) (lf 1368201) (lf 1368201)) (lf 58827026554891) (lf 44535523106831) (lf 778303)) (node (node (lf 7674638256168252850316) (lf 128657491050586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879653521) (lf 12617996333166656798742) (lf 3211577)) (node (lf 32437673631771) (lf 1531963) (lf 121510666338460) (lf 3506535)) (node (lf 18143888220177) (lf 12027664488512367419458) (lf 59930565173323) (lf 9664593936))) (node (node (node (lf 1006739467) (lf 119858981978166) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 62127843434569) (lf 3490059)) (node (node (lf 99516339658901) (lf 15436021862) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 5973401625) (lf 3350935)) (node (lf 120409073885339) (lf 103366643761306) (lf 6241787937) (lf 3457393)) (node (lf 811043) (lf 4899528713) (lf 68727060930637) (lf 128653061865496))) (node (node (node (lf 17043571204107) (lf 12483166266) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349415) (lf 50033483997203) (lf 3473695)) (node (lf 10256777044238889312274) (lf 31339772796951) (lf 51133398278171) (lf 3440975)) (node (lf 103914386137229) (lf 12684992669) (lf 860261) (lf 3473785)) (node (lf 10847144907794660253730) (lf 50033081278475) (lf 7852417075) (lf 128653330300956))) (node (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688270) (lf 6241853525) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 31339772813337) (lf 1810525) (lf 3342685)) (node (lf 86441664369572064459407374) (lf 614467) (lf 127558852591782) (lf 3539327)) (node (lf 7046832169) (lf 7315529805) (lf 16443539636) (lf 10604118046)))) (node (node (node (node (lf 1630351) (lf 119858445107246) (lf 1630351) (lf 1630351)) (lf 90068884532266470469812234) (lf 12322848423588720590862) (lf 3195139)) (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 119311441649815) (lf 3391803)) (node (lf 50031738724379) (lf 32439015923739) (lf 778327) (lf 3342697)) (node (lf 88521357631641) (lf 127007486189767) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 7583965261) (lf 3522833)) (node (node (lf 116560313385109) (lf 15704490090) (lf 116560313385109) (lf 116560313385109)) (lf 7852171285) (lf 5973385241) (lf 3227973)) (node (lf 119859250954395) (lf 68723570860077) (lf 1585318752055656480) (lf 3359091)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 130307900154029) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 14362001475) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 5839151123) (lf 3195173)) (node (lf 12282175639) (lf 11437260579666835947558) (lf 104575551798932480008470554) (lf 3162451)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 1908965) (lf 3375485)) (node (lf 127005338443943) (lf 99740291179273090748661770) (lf 203417436438578) (lf 10603487262))) (node (node (node (lf 113811198828687) (lf 13825441870) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688749) (lf 14564368595) (lf 3522863)) (node (lf 101715094446217) (lf 66524279136281) (lf 6241869853) (lf 3440993)) (node (lf 87421577519247) (lf 11953940565911115726914) (lf 62129454243913) (lf 9663963152)) (node (lf 15637749927) (lf 14832738507) (lf 1693419988130267224) (lf 12214255651)))) (node (node (node (node (lf 891803995751956616) (lf 128654538260526) (lf 891803995751956616) (lf 891803995751956616)) (lf 129205167055019) (lf 936862535504150670) (lf 3326211)) (node (node (lf 3422773267) (lf 917605) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 118761685926038) (lf 3522875)) (node (lf 50029859659787) (lf 11584825526706189451290) (lf 6376087631) (lf 3457387)) (node (lf 10805829785) (lf 127008023109831) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 15944059559947) (lf 12482797626) (lf 15944059559947) (lf 15944059559947)) (lf 12685025453) (lf 114912858284177) (lf 3490073)) (node (lf 30238247673875) (lf 12148170901) (lf 8120901657) (lf 3211591)) (node (lf 51129505521691) (lf 11658617006051033448476) (lf 1859683) (lf 3506547)) (node (lf 1482925) (lf 14564335817) (lf 62129722499121) (lf 102265050841116))) (node (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 11142112670088899674126) (lf 119861130461395) (lf 3326245)) (node (lf 14429708439) (lf 101717107957927) (lf 121510733439179) (lf 3408215)) (node (lf 1302559) (lf 11732412989545260630046) (lf 1612345848116297798) (lf 3473789)) (node (lf 127005875364007) (lf 129207314784459) (lf 8121131093) (lf 10603749406))) (node (node (node (lf 82209907429036952849072136) (lf 126458199326806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695639569) (lf 14564368533) (lf 3277107)) (node (lf 6789122479188201341064) (lf 11511308765289616048152) (lf 6241820701) (lf 3539297)) (node (lf 87971601760398) (lf 1745101) (lf 66528037642313) (lf 9664225296)) (node (lf 15637881001) (lf 15906513101) (lf 68727329366109) (lf 14630469667)))) (node (node (node (node (lf 11342585993) (lf 102266795671606) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 1712209) (lf 3482023)) (node (node (lf 15944596496403) (lf 1015909) (lf 15944596496403) (lf 15944596496403)) (lf 12483723443) (lf 1777753) (lf 3309885)) (node (lf 85231410240267290920763402) (lf 103916399583387) (lf 6375989279) (lf 3285391)) (node (lf 10805780625) (lf 1646665) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 112711552966797) (lf 12483076154) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 1728595) (lf 3522845)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 119311374647448) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 12685107357) (lf 15436906723) (lf 3375481)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 11745239183) (lf 117661569302606) (lf 11745239183) (lf 11745239183)) (lf 97318524510351) (lf 1744981) (lf 3162411)) (node (lf 1253401) (lf 101167352135830) (lf 120960977617050) (lf 3391835)) (node (lf 17044242358287) (lf 1515681) (lf 127008828350631) (lf 3408255)) (node (lf 3288670247) (lf 128657491853515) (lf 68727597867093) (lf 10604027934))) (node (node (node (lf 114910844690577) (lf 14362312790) (lf 114910844690577) (lf 114910844690577)) (lf 11879702697) (lf 48934106587207) (lf 3424567)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 105181121517887267174711324) (lf 3359079)) (node (lf 2214846493) (lf 47834058006599) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 58827026571307) (lf 15906480269) (lf 1711436585663037532) (lf 917539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a445bc5110815 0xd941b585569173 0x6840d385589177 0x22fe1db837a917b) (w 0x230620e83b10831 0x1bfa461c04d04ad 0x1d7432048c58eba 0x231e3a2866a8c83)) (q (w 0x15b4464c4b70f49 0x22c425b87a89197 0x233e21a8418919b 0x1d0a464c8c9114d) (w 0x1d1439248d18e8a 0xedc26148d38e86 0x235e25e837a91ab 0x1bba333c75d0ccd))) (q (q (w 0x236e3a188d98e8a 0x237e2f988dd8a66 0x210a470c56d0bdd 0x1baa471c8850232) (w 0x239e0b288e58c82 0x23a6312875b0c11 0x1baa475c75d0e7d 0x1d743ad48ed8eba)) (q (w 0x1824478c6eb11df 0x1cfa47ac53311e7 0x15b44708557118a 0x1a363ae868c91ef) (w 0x23e645284330f05 0x23ee3f384330ed9 0x157447ec61f0e09 0x23be477873e91ff)))) (q (q (q (w 0x23ac33d49018c12 0x240e1ec84dc91d7 0x106a482c1ef0b05 0xfb445f49078016) (w 0x1c82485c41b1213 0x243e3ad890d8eba 0x244621a843706f5 0x1c6a489c6230c95)) (q (w 0xdbc2d686af0e7a 0x1c6e10b826a8b5b 0x1c8248ac1c504a9 0x1d9430449178cce) (w 0x182431187669233 0xdf420d464b8c96 0x1f4410b87d49237 0x247e05982de923b))) (q (q (w 0x2486219818d0a65 0x21c2491c0d10935 0x58a492c50d0a1e 0x242c20e49278232) (w 0x143428987dc9217 0x24ae10282569253 0x20ec42484a511e9 0x24be0ec8566925b)) (q (w 0x5e233ac74b0ce9 0xcb4300493181b2 0x15e42de49338bc2 0xedc24d493584e2) (w 0x243437f49378762 0x24e61af81768dff 0x158a49dc46f1211 0x1d4c376493d83ae))))) (q (q (q (q (w 0x3340bb493f8ea2 0x250e03781749283 0x1bca4a2c6250e9d 0x1ca436449478dea) (w 0x1b2e37a86ca8d93 0x14c24a4c61d0cfd 0xd2c3ea494b91ca 0x1b763ae86dc929b)) (q (w 0x1d4c347494f8dd6 0x1d3a4a9c64312a3 0x186435949558dba 0x10524abc65706de) (w 0x1d843044959872e 0x235e25d88d68ec3 0x1d3a4adc61f0cd9 0x143c406495d8cce))) (q (q (w 0x25863ae867a92bf 0xb4c4b1c6210d05 0x1d1436c49658c92 0x1b563ae86d492cf) (w 0x252432249698e7e 0x19b4394876292d7 0x25b612c866d8c12 0x1b1a337c6230cdd)) (q (w 0x1b1e207848712ce 0x20ca4b7c29505a9 0x1baa4b8c825094a 0x1d4c3a849738daa) (w 0x1886310864892eb 0x193a324c34b12dd 0x25de0d786870e9a 0x20744bcc27d0379)))) (q (q (q (w 0x1bc133497b9142 0x25ec13f881c92fb 0x25fe43a81bc92f7 0x6f24c0c6ab06dd) (w 0x186432b49839142 0x1cc42e74619835e 0x1bbc29a46578c36 0x14c24c2c7430c3a)) (q (w 0x199c375498791e6 0x143c41d498984b2 0x1894361840e9317 0x263e10b8598931b) (w 0x5e24c6c98d0dd5 0x254433e499180de 0x265649f85349327 0xc924cbc2950625))) (q (q (w 0x143c29849998516 0x26763ae86c29337 0x1d4c36f499f8dd6 0x106a4d0c6d70dbf) (w 0x1b24323438d871a 0x231e463867e8c8f 0x268e3e8834f100d 0x268c1aa834d0fa9)) (q (w 0x26960a080b09347 0x9aa4d3c1d70acd 0x112c44249a983ae 0x26b62b6855a9357) (w 0x17024d7c7e30fce 0x1f9c2b689af0dfe 0x144c3ed49af8fc6 0x144c3f149b18a1e)))))) (q (q (q (q (q (w 0x26d629c87e49367 0xadc05849b78a26 0x26ee28987e09373 0x1d924d7c9af0fd1) (w 0x192c0b247658dea 0xcec14d8322937b 0xedc1f6843c937f 0x1c9a4e0c41b083a)) (q (w 0x129440d47278c3e 0xfdc2d849c3901a 0xddc21e49c58aa2 0x17542f949c786e6) (w 0x272e30e87431393 0x1cfc4e6c75d0e21 0x16ec46985f4939f 0x274e1cd841a93a3))) (q (q (w 0x275619882050629 0x275e0d881b70609 0x13924ecc73f1391 0x1cca4edc3c1087e) (w 0xfb41ef49dd8e8a 0x2786486871093bf 0x5ca3aec75d0e5d 0x278e066818f831e)) (q (w 0x137c27283ef07b9 0x279e2ea860293cb 0x5a4f4c61b0ea2 0x71444249eb8732) (w 0x1d7439049ed904e 0x1cc43a9867c93df 0x27c61fa850a8cfb 0x17d2397c9450e5d)))) (q (q (q (w 0x27842c749458e7e 0x18743aa49e18b7e 0x106a3a1c7430c06 0x15b44e849f3883e) (w 0xae419249d18b3e 0x25d43a049f58566 0x27e6463825a93ef 0x19344fdc74b0c15)) (q (w 0x81c4fec1af0002 0x1943ba49ff83fe 0x17ca500c8390faa 0x17543f44a03896e) (w 0x1cc63a98730940b 0x1cfa503c8eb059d 0x282e2e68a098eba 0x2c2506c20504b5))) (q (q (w 0x65c3cd447788ee 0x281650287ea941f 0x182e306860b0001 0x1632306c4b70a69) (w 0x1c8a388c6250e22 0x4c20d4a1192ea 0x28562ea85ce9427 0x87250bc5390b21)) (q (w 0x11c42854a19845e 0x286e14a82d08a17 0x287642482051035 0x21b250fc5111045) (w 0x14444374a218a22 0x143428888609447 0x289e177878e944b 0x28a6093806d0431))))) (q (q (q (q (w 0x28ae30382950631 0x1a5a516c1c504b5 0xf642ca46238c46 0x280e1778a028d2f) (w 0x5e24c2c4b7130a 0x7142ae4a2f8166 0x14fe2a6853e9463 0x5da519c68d0e9d)) (q (w 0x13f42ff4a3580d6 0x28e62ce8596946f 0x173a51dc3d90839 0x217a33ec2cf0cfa) (w 0x24941ec8a3d8a1e 0x236c2fa4a3f8a22 0x9cc2e04a418a6a 0x15b42fa4a438866))) (q (q (w 0x1b0e48686c2948b 0x243628885130fb1 0x9aa523c92907b2 0x292e0df8a4983f6) (w 0x27aa347c68f1455 0x17020f9c1eb03e6 0x144c3c749eb8866 0x293e0228256949b)) (q (w 0x1742528c5130fa5 0x144451e4a53852a 0x28b63038a2c947b 0x19321dfc56b077d) (w 0x29560d786cf0e96 0x1f9252bc5130fa1 0x1ca438b4a598a26 0x28ac2c886930e2f)))) (q (q (q (w 0x8c411b82668d27 0x296e0f582668e53 0x1e72389c7530e25 0x1c5252ec2ef032e) (w 0xc42399c7330e8a 0x245c12b4a5f8c46 0x29861398a43122f 0x20e2531c06b143d)) (q (w 0x1ac5124a658a22 0x19a430d868e94cf 0x1a3e28888668c37 0x28841778511141d) (w 0x1b3e3a586ce941f 0x2906219856d1481 0x1aac35dc74b0d75 0x21ba534c36f079a))) (q (q (w 0xf642724a6b8baa 0x29be2cf860494db 0x5e2538c06b0839 0x16fa539c06b0022) (w 0x1d143814a758b3e 0x29de1cb841c8e07 0x29e600880150939 0x125c53dc47506f5)) (q (w 0x106253ec3f5126e 0xfbc26f4a7f80de 0x24ee49d849a9503 0x9542ac85890b79) (w 0x1a4e29c86928b13 0x952541c3990939 0x2a1616988c7918e 0x17542f98a090b9d))))))) (q (q (q (q (q (q (w 0x2a1e25585f29413 0x264c1684a898baa 0x19ac38285889327 0x189430e861f0e42) (w 0xb4c33d867f0d02 0x71430382ef0ada 0x1876238845a8b13 0x181230fc7170b1d)) (q (w 0x8142cf825712ba 0x1bc20e46258c0e 0x28ac14a89928cf7 0x27ec355467f8c0e) (w 0x6c355c36f0002 0x39407380a3013e 0xa4c4fe401b830e 0x255c0d74705851a))) (q (q (w 0x181c46382d492af 0x153429e48c7838a 0x257628888688a7b 0x14224c9c5111015) (w 0x14ca283c50706ee 0x1bd439545098866 0x2a2e46b892293f7 0x1dca546c3d90829)) (q (w 0x1392547c805009a 0x23bc2f94a819502 0x2a462ea88ef8c12 0x1d7a549c8f30a5d) (w 0x18242668a958dbe 0x2a6628684ed152f 0xf0e1e183c70d55 0x2a6e1dc83b10acd)))) (q (q (q (w 0x2a76168896b02c9 0x2a7e2c8830f0ba1 0x14ca550c59f0b15 0x582551c48712e6) (w 0x134a552c119069e 0x14ca553c3c50212 0x41c0b048e591ca 0x23742fa4aa9869e)) (q (w 0x2aae2b688dd896e 0x21e0458003010d 0x134a556c3970939 0x296c1354aaf89da) (w 0x2ac63af860894b7 0x2ace268894f0a5d 0xf3c30b86a70d81 0x6540bb4ab58002))) (q (q (w 0x1bce4fd86f2956f 0x27ee2b784310b75 0x64455cc12302e9 0x4940ba4abb80ca) (w 0x258e4b186da957b 0x14ba55fc96b05a1 0x58236cc6d911b2 0x10a42dd48d991ca)) (q (w 0x2b0e21285329583 0x1b6a562c1830f25 0x121c3b2c6090eca 0x2b2627e8a92958f) (w 0xbfe0e882ff05c1 0x1d7a565c4ed1525 0x1d4630487510ea6 0x1acc1b747538bfe))))) (q (q (q (q (w 0x1d7e00e80f68d67 0x2012566c74f0c01 0x23b42954acf86a6 0x1bfc2ab475b8eb6) (w 0x1bd436d46ff8b76 0x3141a98ac68db7 0x2b1e311876691db 0x1f4218cc6090632)) (q (w 0x1aa43424ad182e6 0x182416887670d0b 0x124c009849695a7 0x1064007841495ab) (w 0x2b66005841c95af 0xc4a56dca830732 0x1bcc2954add8662 0x16ea570c5bb15bf))) (q (q (w 0x2b8e21488b90d86 0x2382572c68505a9 0x4416f4ae79202 0x253c2984ae985ba) (w 0x1dc40c287d095d7 0x2bbe062816095db 0x2bc640381290fa1 0x155a487c90f0c11)) (q (w 0x259c2424af38ada 0x1abc1b74af58dde 0x284650885fe8d5f 0x542b14af78b76) (w 0xe6c2b44af98ac2 0x1584482856895f7 0x2b1656287d0920b 0x2bc257ec3c10b31)))) (q (q (q (w 0x134a578c34b06a6 0x25cc2954aff8232 0x1ac41b74b01890e 0x2c0e28c86088d63) (w 0x17ba114c2290b59 0x5fc2974b0591b6 0x1d6e3ad8608960f 0x13c206899f0a61)) (q (w 0x1b8e37a86e29613 0xb42563cac70c11 0x2b9c40c4b0b818a 0xd2c4034b0d902a) (w 0x2c461ed8594961f 0x1f42589cac70625 0x23c42984acf959e 0x1342478c4ed1606))) (q (q (w 0xc9254ac609152a 0xe142054b03867e 0x2c5e1c288b8962b 0x156258cc3970925) (w 0x13c0b14b1b837e 0x154e2a985e6963b 0x160a2c0c54f0b01 0x15442d845838a9e)) (q (w 0x179e53389288b63 0x832533c35115e1 0x151c2be420d8346 0xe2e1b2838a8afb) (w 0xf3a1e8c36707a1 0xd9c1e643cf86ce 0x83e0d1820e879b 0x17922bfc5470afd)))))) (q (q (q (q (q (w 0x69414c45e58a96 0x16ae2a485aa8533 0x82a229c36908a5 0x6840e4420b8346) (w 0x71e0d081c68393 0xe1a1c4c3650711 0x69c29d438786ca 0x298e5318a508a77)) (q (w 0xbfa552c5191549 0x143455742ff819e 0x297652e887c955f 0x2bba507ca0f1219) (w 0xd9c55a4aef86a6 0x27fe0d189fe956b 0x2a8a54ec3531539 0xd9c1e14aa38a1e))) (q (q (w 0x2b2e2868aca8787 0x2362578c50f1601 0x143455948d98a26 0x23c628988f09567) (w 0x230ac6150001 0x183c00046178c2e 0x184630880008c1f 0xd2000c6130001)) (q (w 0x19340d740358c4e 0x189e32781ae8c27 0x6ba326c651035d 0x19540d7464f8ca6) (w 0xac633c82b0835f 0xd5a328c6a506ad 0x1a8c1ab46538d42 0xdbe356836e86af)))) (q (q (q (w 0x182232ac7670c11 0x1d1415846098ec6 0x18de37a86368563 0xd231ec6f50c79) (w 0x1aa431740358dea 0x18e635486388c5f 0x1be231fc6a90c7d 0x1d2c35a46798e96)) (q (w 0x197e3a5865e8d43 0x183a351c74d0d79 0x1d34313460f8e9a 0xdbe3a6836e8c4f) (w 0x1932308c73d0c21 0x1cf4357464d8e7a 0x638f80008d4b 0x1852327c71f0c9d))) (q (q (w 0x1ba435846158dd2 0x18a635386288d53 0x199232ec6a70cb9 0x1a9c34546658d4e) (w 0x185e35386168d17 0x14ea328c6a70ca1 0x150229dc54506d6 0x147457745418a9a)) (q (w 0x1ab61a689d48d4f 0x24b2357c51d11d9 0xdf420a46b19316 0x12240af84108d6b) (w 0x1b7c4b386c909aa 0x1af655887610c12 0x1b12374c3c51629 0x43c56e46c58dbe))))) (q (q (q (q (w 0x1be61d489568deb 0xca419282310435 0x1cf648785be8e3f 0x1d162f989690909) (w 0x1f423a5c3d315ad 0x1c5c304474d82c6 0x1d8e40b88191542 0x5943b3c0c10c2d)) (q (w 0x24b62798aa691db 0x5c24b4c04f0819 0x167c39e41718166 0x275621f84de8e7b) (w 0x2b762428aa78202 0x2bbe48c862102c1 0x1c02580c9750c05 0x16742ff4b1592ea))) (q (q (w 0x13444d08484963f 0x1d1605e87449643 0x17fa580cb011561 0x25d426685cb0b0e) (w 0x2c8e2e386028b0f 0x16c2592c59d0b29 0x16542cd8b27846a 0x2cae059849a9653)) (q (w 0x15dc2bc822712ad 0x16ec2df86011266 0x247a596c7210e9e 0xbbc3a2491f8516) (w 0x1d0e3a185f28e8b 0x1c32597c37f0785 0x1aa438e4b318d52 0x1c7611585ab8b56)))) (q (q (q (w 0x1382599c59d0d2d 0x1740bb4b3587b2 0x23844e78aa0966f 0x13824e7c5d50a72) (w 0x11448d4b398252 0x136c56b491b890e 0x2cf62ea881c9677 0x2cfe2d485a712ad)) (q (w 0x16ea5a0c90f0b75 0x1ae41c44b438b3e 0xf645944b458c2e 0x2d2621f8496968f) (w 0x2d2e08484f309a1 0x12724ccc1011331 0x116c24e4b4d801e 0x2d4635b838a969f))) (q (q (w 0x2a5a5a9c8130379 0x6fc2b14a97878a 0x1d6a5abc56b16ab 0x17543a94b598852) (w 0x7942f84b5b8b3a 0x14ea5aec5790b82 0xaa42e685f10ada 0x1bec5ae81af054a)) (q (w 0x180c2d485a70d52 0x1c9c25984ad0bfe 0x2d644ee88d112ea 0x17543b08ab10c12) (w 0x167c2ff4b5f8852 0x13b42ea8b5f16c3 0x206c40e8ab112ea 0x2d8e40888090fda)))))))) (q (q (q (q (q (q (q (w 0x12dc3d9819b0f25 0xdf421f849296cb 0x2da622d849296cf 0x17325b5c5370b99) (w 0x2d8c40c4b6d8a76 0x2dbe1ce892296c7 0x2dc61f283e30815 0x103c205802d0c2d)) (q (w 0x2dd609284e096e7 0x5d25bbc28b16d5 0x89c3004b7980ba 0x6bc2d48b7b8b7e) (w 0x1bec29d85cd0546 0x2d742f785770d52 0x23444ee85d51522 0x1c9c55889750ec2))) (q (q (w 0x17dc2f74b7d8c12 0x2df25c0c5bb16ff 0x1fb440488110b0a 0xaa411383369707) (w 0x17545488601165a 0x205c2cf8b2d8b7e 0x1fb440488111706 0x1c9c558897511d2)) (q (w 0x1a6c2b688190c12 0x13d45c085770d4a 0x202440884fd09f2 0x1824393876111a2) (w 0x270c40e88190852 0x1b9427f4b819036 0x26c22946e58d4a 0x14ea5c1c5cd0b96)))) (q (q (q (w 0xb41e84b858df6 0x20625c3c40f0816 0x1a6c5964b898852 0x15dc5be86a50b3e) (w 0x17bc5c4881911c2 0x13f427c84f50baa 0x206c3f688091022 0x25d43b088d111d2)) (q (w 0x207430487271562 0x35c0688ac4965b 0x1e4c5b78814958b 0x248a5bec49f096e) (w 0x2df429c8b8706fa 0x204435286bf0a46 0x1e4c25984ad1012 0x2e0c27c849f096e))) (q (q (w 0x1d8448c89dd0d96 0x13e42ea89810d9e 0x12cc23e88091022 0xfac11446a5895a) (w 0x8a62b685bb0b82 0x162a491c37d0935 0x20725bec3eb07c6 0x2cb45b18b810d4a)) (q (w 0x186438746a59036 0x2cb649f852e8e1f 0x2d7c40e4b638c06 0x1fb440488110b0a) (w 0x2d7e40c86a51036 0x20745b0c5d516c1 0x206c5af88171703 0x20643528ab112ea))))) (q (q (q (q (w 0x15a41da85628d4b 0x2bd657a852e96bf 0x1ecc3e884fd160d 0x126a583c1270252) (w 0xad414e4b83873a 0x2e2e19483271713 0x120a5c6c2e511dd 0x8541934b8f870a)) (q (w 0x169c2dd4b91867a 0x2d260598b489727 0x2e56145843f0b9d 0x172a5cbc3c109c1) (w 0xf742704b998a76 0x2e7627e85309737 0xdea5cfc4f90d65 0x2c9a280c5030a02))) (q (q (w 0xfee2ca859b07f6 0x126a281c0d71705 0x1aec4c04b2781ae 0x2cc42bf4b87970e) (w 0x79c1d684f509f2 0x16ec2df85310a66 0x182448c8727128e 0x4940c88b789663)) (q (w 0x24fe49f86049743 0x2e8e27e83310a62 0xb8c17082b3053d 0x2e9e06a81db174b) (w 0x8625d4c43f09b9 0x2eae2ca859b0b5e 0x14aa5d6c0db1705 0x22fa5d7c4f50942)))) (q (q (q (w 0x137245fc47507ea 0xa741914bb188b2 0x60c05d8aa29767 0x184c32f820a976b) (w 0x1d844ee85ca976f 0x2eee2b585609773 0x2e3a592c3c11649 0x4040b94b8f8896)) (q (w 0x1d963b28b8e977b 0x2b86214859f15c1 0x2d0a5dfc3f506f5 0xec0404b438852) (w 0x13341e086b49783 0x1ad636a86dd0906 0x2d1c1fd83771761 0x5640808ad09787))) (q (q (w 0x1b8c24284d10166 0x1582568c17b0db6 0x2b140bb4bc5872e 0x6343e8877100ca) (w 0x5d2562c17b0306 0xcc5344bc780ca 0x2f26237890294d3 0x2b4648c8ad11525)) (q (w 0x1d36022806b0e99 0x862568c44b15a1 0x189c3394bcb846a 0xe64483849a8ce7) (w 0x260435d83ce979b 0x174415385e4979f 0x18420c45e58b96 0x10cc0c5853097a3)))))) (q (q (q (q (q (w 0x10cc5e8877097a7 0x2f0e1ec8bc297ab 0x16fa3a6c1010e99 0x14042704bd78de6) (w 0x177414785cc97b3 0x10fc005849c97b7 0x14bc37586dd099a 0xf5446b8793158a)) (q (w 0xe5c4ac841b0782 0x127c352880b1026 0x2f761c48482958b 0x2f325e4c4751791) (w 0x2b16352880b158a 0x12dc24d80d10f25 0x2f863ad8bdf893e 0x202c1cb8ac5083e))) (q (q (w 0x2b16407881b0d4a 0xdf459f81e10ab5 0x12cc2568bdf0552 0x2c3430185f10bfe) (w 0x1fb440488110baa 0x1cfc40c88150ada 0x1d8438188e90e9e 0x2b1640d8ac5103a)) (q (w 0x107c1cb8be11035 0x202c56283d912b2 0x1d342704b0d8d4a 0xf6456b474d87b2) (w 0x166c11a89c517bf 0xf64586853f0b2a 0x2b16352880b158a 0x1a944058bd50eb5)))) (q (q (q (w 0x240c59d84e0961b 0x2c3440c4b3b87b2 0x202c568880f07b2 0x1d6a568c80d0d4a) (w 0x2b144e18ad1083e 0xe5c006841a958b 0x2c3620984dc95a3 0x2e02482c3bb1209)) (q (w 0x205c40c88e90e9e 0x236e46d852e9703 0x2b165628b811035 0x15625c0c36f0d6d) (w 0x5920e1c5750386 0x112c35a4575818a 0x10dc1c8841a8d6b 0xf54467439180c2))) (q (q (w 0xe44030837b119f 0x19dc14c43919026 0x16ec37985328cef 0x15ac568841f17ab) (w 0x2b461cb8bc50ad2 0x1c9c2c689fb14d1 0x2ac430487630e26 0x1a9440488110a72)) (q (w 0x1d8e40b88190b3e 0x1d844b38389090d 0x163c016816294d3 0x29a25f0c209022a) (w 0x1acc4c086a10ece 0x13e427a85230862 0x29a625285328ecf 0x1bdc20e89130e99))))) (q (q (q (q (w 0xf6420f85330732 0x13b440784e71676 0x1d36352880b158a 0x1d8c2cf8ad11029) (w 0x202c3a688170a82 0x13b427c84f50d4a 0x2d1a3a6c819158a 0x2e0c29f8ad19756)) (q (w 0x49c1cc841d0016 0x15a25d5c3d909c2 0x20541cb849b0022 0x127c5d585410ec6) (w 0x13e427a84e70e9a 0x13b440784fd0f66 0x1a944058ac5103a 0x2f8e1cd841c8e9b))) (q (q (w 0x2ec429f89c700c2 0x2f9659d83d91786 0x201c2418b0713a9 0x26045f086a10712) (w 0x204429984310ece 0x13d427387ed1012 0x2b14276880f09f2 0x23a4375859f0d4a)) (q (w 0x1c4c48c86db0c42 0x205c3b189c31562 0x20643a6880d17ca 0x13d427386a51016) (w 0x2b14276880f09f2 0x12945984767903a 0x23a437584330a12 0x204440c87630b3e)))) (q (q (q (w 0x12124eac8171012 0x1b6c032819102e2 0x202c4ea89190ee2 0x203440781250d4a) (w 0xf6426f843f0e9a 0x203c273812509c2 0x1d9c3e886a51016 0x13d427c84fd0f66)) (q (w 0x270c40e8ac509da 0x11bc22d41718e9a 0x1d3648285608323 0x1cda3b3cb050a65) (w 0xfdc1bd49058db6 0x2c1637985c093ab 0x2eaa583c4330a12 0x1582598cbe51792))) (q (q (w 0x16ec2b58bab8736 0x20642cf88e90e42 0x2cec40b81710a4e 0x2b14276880f09ce) (w 0x20525f0c6a51016 0x15045f087638ec6 0x13e427a84e71676 0x202c56284ed101e)) (q (w 0xe445764be18d4a 0xf6459884e1024a 0x20345d484828723 0x15845e2837d0826) (w 0x1b6c39085bb0ad6 0x15042cf891911d2 0x139c40c8391102e 0x13f43d985270a4a))))))) (q (q (q (q (q (q (w 0x2b14276880f02e2 0x20745f086a51016 0x1a9440583910ec6 0x13e427a817109ce) (w 0x13f43d984ed101e 0x12120b8cac5103a 0x112c24143918896 0x1d8e2b685c08d4b)) (q (w 0x1d162ea844b0e89 0xc52562c0b91539 0x6743d94aed8c46 0x13f449f852e9663) (w 0x2ea656f85c0927f 0x14224f4c9e90dd9 0x2d8a5ebc43317ae 0xb0c14c4b6389fa))) (q (q (w 0x14ec2e585cd0892 0x186430986fd0cea 0x17543a14299967e 0x16de2db852a8893) (w 0x1bba33ac06502ed 0x7d42c147439396 0x2e5419249cb8776 0x5ca5cac12709be)) (q (w 0x177c59f4be181aa 0xfcc0204be58bc2 0x15e42bb829897cf 0x238419a83330662) (w 0x2d842ff85f30bde 0x1bac3ae85d50c06 0x1bbc46886ed12ea 0x19e41518b6c8533)))) (q (q (q (w 0x15dc2cf8981167e 0x238430084f509f2 0x175430185f30bde 0x1bb44ba86eb0eba) (w 0x17d25f4c6ef11a2 0x17025f5c57905e6 0x13425f6c4310aee 0x76429e4bef821e)) (q (w 0x20b229ec21704d2 0x15ac5f8c56d0ace 0x14cc37887270b82 0x2094287883312e2) (w 0x2fd62738a9297e7 0x20ba5fbc8f30a11 0x2fe62ce859f0b32 0x1b242df840d0782))) (q (q (w 0x7ec12b4bfb8e4e 0x2fee304895b17f6 0x20c25fec2731061 0x48c3da4bff97e6) (w 0x146c5fd88309803 0x62c60081729807 0xd3440f8bff02f6 0x300c41a4c0197fa)) (q (w 0x1dcc2158bfd1802 0x340078823100a 0x2c035806900ba 0x20ba600c47d008a) (w 0x112c5594c03842e 0x301e2b68832980b 0x1e52604c2a9035d 0x1e52605c833096e))))) (q (q (q (q (w 0xeec5f84c0d819a 0x20cc41884c30b82 0x14cc3788727032e 0x34531817302f6) (w 0x127424d846f093e 0x3c60088250016 0x2ff403588230856 0x1ed25f8c05d0ee6)) (q (w 0x207c29981230316 0x2fec395834d128e 0x2ff4215856d0b82 0x127c41a88311066) (w 0x3c412800b0936 0x1ac411805d0ee6 0x2fc40228c0114c6 0xd8c4d280f694c7))) (q (q (w 0x130c2c181b30606 0x20b42b389cb0776 0x11bc5f8816b14c6 0xc007849d0936) (w 0x3004412800b001a 0x26940348804934b 0x272e25b8832934b 0x298e3da8125104d)) (q (w 0x9a24cdc2991335 0x2ff44028bf18022 0x12dc6064bfb84da 0x1ed2600c83312e2) (w 0x2a4c41384fd157a 0x9a2606c9a51596 0x10744114c0f8506 0x13b41e08b591823)))) (q (q (q (w 0x1ed40928827155e 0x303455881890dbe 0x20d460088310a1e 0x4c0b48101134a) (w 0x3243ca80d7104a 0x10a420d8822981b 0x1ed40c48bff083e 0x20141a6881f0246)) (q (w 0x304e4d28c0f1062 0x30461e083c51821 0x4c3ca8c131819 0x1dcc06b80c90022) (w 0x3006600852a981b 0x20d2609c0050111 0x2cbc4114c1589da 0xf042268441083a))) (q (q (w 0x20d45578af1090a 0x4c4128795094e 0x20a43f780d70192 0x1b7436a80b30202) (w 0x107c60a8c010dd6 0x26940b4826d1826 0x2cbe198860495e3 0xd8a578c50d15e1)) (q (w 0xfe4021823d13ae 0x2af406480050102 0x9b46098af1104e 0x1dcc4d28169181a) (w 0xe6426d841c95e3 0x11bc4854c019506 0x303654183990936 0x2fe62cf8c0317f1)))))) (q (q (q (q (q (w 0x1dcc578819902ed 0x13b45314af1934a 0x15e459f4a6389fa 0x27c3ca4c038aee) (w 0x5dc0d781970c2a 0x300c2e08bfb04ee 0x8b401b846d055e 0x2e8c09e813b0c06)) (q (w 0x49440f87b50662 0x20a43f788210252 0x18fc4198101134a 0x25d437887270dee) (w 0x20d453185310dda 0xde57888310866 0x8b61988b23062d 0x85c41780151821))) (q (q (w 0x99c0fd822d103e 0x9b45fe880504d2 0x25d437b8623134a 0x209c26884d30dda) (w 0x1bac36e8101006e 0x2bc441884330a62 0x300a116c83514c6 0x2f943018333088a)) (q (w 0x20842df85c10aee 0x17042bc88290fde 0x1bc43938833045a 0x209c26886ed12ea) (w 0x1bac36e8101006e 0x2bc441884330a62 0x2fca01bc83514c6 0x2fec06b80110026)))) (q (q (q (w 0xdc3da819302ee 0x2bc44188433134a 0x209406b8c0c806f 0x20ac01b8a1f0a1e) (w 0x3243ca4037934a 0xdc0bd8177031a 0x2ffa01bc9a515e2 0x4c134880517fa)) (q (w 0x1dcc21980d70022 0x5e40cc83611062 0x269401b817502f6 0x143c3a18532806f) (w 0x12dc549422d894e 0xc5e2ea8832855f 0x269608881150c2d 0x9aa531c32b13cd))) (q (q (w 0x2bc60ec85690b26 0x2c8e08981170c29 0x133e298894f099d 0x2e8e19382b50651) (w 0x2aca5f9c127064d 0x14dc5dd4bfb89de 0x2ffe02f826897fb 0x1f4a608c5d50bdd)) (q (w 0x305e0c28c13806e 0x9aa60cc02d1569 0x28641354c1b802a 0x1bc20d4a1984d2) (w 0x307e36a8944983b 0x3086297894f0999 0x166c2cb83f107b5 0x30964cf840c9847))))) (q (q (q (q (w 0x12fe25f83730981 0x1f4a260c82b0379 0xd142604c278306 0x17a42ff4c29868e) (w 0x73e0e782649857 0x30b619e833b0981 0xc8c1958b5d17d1 0x14dc2ea85cd0516)) (q (w 0x1d7441487ef1042 0x1cac37788d10dd6 0x25a43e94c2f928e 0x209c1ec81291046) (w 0xf043038101155e 0x1ed24b4c6dd133a 0x13b427e8827024e 0x181c4b486eb0a62))) (q (q (w 0x99c006826492d3 0x9b413988051863 0x53c11e80409867 0x1b541c8414d829a) (w 0x130211ec52d0dd6 0x58a296c3010606 0x295a61ac1090a32 0x19fc0fd820504d6)) (q (w 0x29e454180b30016 0x1fa417784db0202 0x24341e988d7149a 0x144c4dd89b11252) (w 0x261233fca4714b2 0x1fac50284fd13e6 0x2a0c00581890fd2 0x1f5409387af0732)))) (q (q (q (w 0x235c52684db0cfe 0x26c4494890d07a6 0x298233fc5131376 0xfdc2cc87e703f6) (w 0x295c1bd85410ad6 0x24dc2b485670eda 0x34030806d08aa 0x10740228adb0016)) (q (w 0x26ec3038959072e 0x144c494890d1362 0x165449b89d494c3 0xbf446a4937951a) (w 0x9640e28a5105c2 0x1db452b87e704e6 0x114006806100da 0x26cc3038ad7083a))) (q (q (w 0x2a0c22a8a610936 0x243449485130732 0x62c3d749b39362 0x296453a87ea93ab) (w 0x199c13989370e42 0x29844d987e70a7e 0x184036876d14ae 0x115456b841d083e)) (q (w 0x26c44dd83991506 0x2c32333c929121a 0x2b5249bc49d14fa 0xdec22a84dd08ea) (w 0x26ce4dd89b11252 0x137c33f80db14a1 0x26cc2098493117e 0xdec22a890d126e))))))))) (q (q (q (q (q (q (q (q (w 0x10dc49489b11376 0x1bfa209c90d086a 0x14e450288f70a42 0x29ba21ac7e90ada) (w 0x10de19886ad1466 0x14861cc80610835 0x19fe1bd847509bd 0x10d237fc0db1361)) (q (w 0x26c221ac7eb0b3e 0x104e48684130a42 0x274247bc5410e99 0x2b6c4d849378866) (w 0x24dc3f349b3921a 0x1db437f8a5105de 0x127c52c87eb0826 0x235c52687e9093a))) (q (q (w 0x124e4dd89b10926 0x243424983d31365 0x265453744939252 0x10d43f346ff8866) (w 0x10d6249837d14b2 0x16ea249c2950b99 0x28142b685cb13de 0x2c33349378fd2)) (q (w 0x1bfe27e86fe8ccf 0x1f9c219859f126d 0x296421a843f136e 0x104e3f584130eda) (w 0x10d648683991361 0x8d421a89c51519 0x243429f85950b36 0x15542098a471252)))) (q (q (q (w 0x104e2ce85be846b 0xe5c4dd8a4711ed 0x26c448682350fc6 0x23de008849a886b) (w 0xe5c2a08569086a 0x291c4d882350fc6 0x199c20e4435921a 0x8d43f1890d072e)) (q (w 0x8d628989b1086a 0x7ec21ac66f04ad 0x29d410289168ccf 0x245e1b08268921b) (w 0x1a444a48a0f059d 0xd8413381fb1456 0xd841334929852a 0x26560c8849a926f))) (q (q (w 0x13942708471177d 0x28621d8c3b11363 0x4c008867b147e 0x106a4d9c23501ae) (w 0x26ee33d89b793be 0x106a4e8c3770985 0x2a0c33d893b9276 0x65c26149df8732)) (q (w 0x28ce2d286009457 0x8d4523c0d702ed 0x293611a8069147a 0x181c48b81bf1251) (w 0x4a441c8101149a 0x143c42f80d702f2 0x144411a8a2500d2 0x2946219886a9253))))) (q (q (q (q (w 0x272233fca810cfd 0x29024e4ca21141e 0x75448b4a41896e 0x287c526823502d6) (w 0x1a44984a4d9252 0x8d44948a1f149a 0x24a6287851110be 0x245a526c1d705c1)) (q (w 0x1bc0ba81790022 0x1a4a52bc929046a 0x24dc43c882503f6 0x19ec43b83c107b2) (w 0x245c0ea801503b2 0x5dc080850f1316 0x1bc52b81291366 0x19ea349c2351252))) (q (q (w 0x1a4c1cc8a8309b6 0x1bc52b81291366 0x277a349c2351252 0x21c449bc06f01ae) (w 0x143449486931106 0x5da349c2350a1e 0x249411a80d70bce 0x24a614a82ce8bcf)) (q (w 0xe64541846f0935 0x277e3038a849367 0x287a52bc06b13a5 0x2966145829505c6) (w 0x186e303861b04ad 0x29862cd8bcb0b29 0x15ac3938a4310d5 0x14fc2e885670e6a)))) (q (q (q (w 0x8144ae859b0a6e 0x1444349880b03f6 0x186c139886a94fb 0x29645d2803714fa) (w 0x1de424e843f09b6 0x20e402e800d001e 0x8d4080812902de 0x143c42f80450bce)) (q (w 0x186e28886931016 0x8d253ec3bb0acd 0x186e005861b02e6 0x1052542c3970ad1) (w 0x10561b883d31362 0x186a56dc30506c5 0x8d230dc23500d6 0x262a586c61b02ee))) (q (q (w 0x4a427e887b086e 0x21e40ba887f0202 0x179c11a841d07b2 0x1a4c4068a3d0c36) (w 0x2af43de4bbf8a1e 0x179c11a8013177e 0x10622f3c50f0c36 0x2c321d8c41d0762)) (q (w 0x8d458680d70bce 0x29d437985348bcf 0x2a0c4d9845a8a6b 0x186e2f3823502d2) (w 0x1dd24d9c4fd086d 0xa542e74a8384e6 0x5a4600861a961b 0x290230dc5e7046a)))))) (q (q (q (q (q (w 0x2e041c34a4185de 0x35c0bc4b8186ca 0x95230dc2350c36 0x2f144484bbf8cde) (w 0x2ab25e5c54d0a9e 0x24ee1cb8a771276 0x122e237848b1215 0x27f61b5854513f9)) (q (w 0x219253bc3970acd 0xed424d4c018a22 0x71429d43b58776 0x5c1ce868e986f) (w 0x186c4c981bf038a 0x136c24e4c398d26 0x1c0261dc39d0b32 0x26cc43747018e26))) (q (q (w 0x21ac349899312ba 0x1a4c5308c3d8a22 0x20e45d281db0a7e 0x2e9453c84db0a22) (w 0x14443dd81290202 0x186c5128179024a 0x281c5224c3f846a 0x179c3038a21141e)) (q (w 0x1a3c24f8839052a 0xe740048c390c36 0x287c435849d092e 0x5e45128129187e) (w 0x281e30d8511046a 0x30f4620c53f14c1 0x136c08081250f76 0x4a42888839140e)))) (q (q (q (w 0x186c512823502f2 0x257261ec5550d26 0x16740fd82051876 0x1c9c4ad85bf04aa) (w 0x10cc61c82cf0d02 0x130c3bc83bd04e6 0x181c50781970332 0x21ac34989930bce)) (q (w 0x20e4503829508aa 0x287c51281290a22 0x30f43478b83187e 0x35c30d823502f2) (w 0x14443dd44c3846a 0x179c11a83310326 0x17342ea8a208c37 0x181c188869113ba))) (q (q (w 0x186c3498993040a 0x186c0068a588c37 0x8d42f384c302da 0x174230dc68f0a72) (w 0x1cc4340c59113b6 0x14e451686690e26 0x1a440fd8b8a8d23 0x130c0b58045143e)) (q (w 0x1a4c4c982350bce 0x279c5104691944a 0x341ac82e093b7 0x2994348816b064e) (w 0x8d40b68a230c36 0xd6634784c30bce 0x276c2fc85f31441 0x126c17284e7093e))))) (q (q (q (q (w 0xf0400782e109c2 0x96c2c8858d037e 0x1cfc3a7835903f6 0x1cd43ae866f0e2e) (w 0x181c34885d10e72 0x1a4c4c9816b008a 0x8d40b68b4d087e 0x1a3c29c84c30bce)) (q (w 0x2894511861b14ca 0xd64145871e86b3 0x5ac349861b14ca 0x288c11a85e70986) (w 0xfec27043598b0a 0x19ac46889c88c37 0x287c24f866b945a 0x3400782e30936))) (q (q (w 0x114145832903f6 0x1a3c349899302d6 0x179c11a816d1446 0x19ac50f46918986) (w 0x1a3c3498993008a 0x127c26185e71446 0xb945048a208cd7 0x126c24f866b05c2)) (q (w 0x10fc0fd800d001e 0x8d40b68b4d1446 0x19ae34884c30bce 0x1d743a78a390c01) (w 0x14fc21f85d50b9e 0xc9c19586911446 0x2d341ac895d0cd6 0x179c261816b02da)))) (q (q (q (w 0x8fc2d84359846a 0xd661ac8a208cd7 0x71414a8a0f0cf9 0x1a4c4c985e70c0e) (w 0x1a460068ba48cfb 0x287c51085d50cf9 0x288c1ac8a650d22 0x5b45a6843f0d1e)) (q (w 0xd6626185e7046a 0x15a233ec49f1245 0x17c2347c00d001e 0x150434747398baa) (w 0x125c1c9867e9247 0xed4515467f893a 0x3c00684550ace 0x5ac600867f1706))) (q (q (w 0x130c0b68359144a 0x16020b6c5e7046a 0x1ac0b64359876a 0x257a0b6c2350986) (w 0x1bda1dac16d0d26 0xfdc30685990cce 0x1064460843d10fa 0x13f43128879147e)) (q (w 0x65c3de879d0662 0x5ec11a86070326 0x143c0b68a3d0bce 0x10cc1da827300e6) (w 0x143c0b6898b10fe 0x160600985688987 0x6fc0e2853710ee 0x19bc4e682591542))))))) (q (q (q (q (q (q (w 0x21e453a872d0e42 0x27c2306c3c107b2 0x11c400984170326 0x181c30684e509c2) (w 0x5e41da8a3d0bce 0x21fc49282350252 0x18360b6882502da 0x1896270847108b1)) (q (w 0x4a40bc80d50c19 0x5b449282350986 0x10cc1da82730a1e 0x5b451e823500d6) (w 0x183651f83b08987 0x8d40948875147a 0x1dea333c16d124a 0x8d4261867f8332))) (q (q (w 0x130e287816d0bce 0x1054349ca9b0879 0x4c0088a3d13a6 0x249411a812902f2) (w 0x162443e441582da 0x105443b458990f2 0x1e7406a88250b12 0xed42f381970332)) (q (w 0x2cc287866710ea 0x4a4261804502f2 0x10560b68925046a 0x5e22c4c2730cfd) (w 0x8d4261804501aa 0x189631284e48ccf 0x274a33fc16d124a 0x1a4e0b68a3d0d26)))) (q (q (q (w 0x1c4c0d785a10b1d 0xa3433482eb0c2a 0x231c12a89df0526 0x443498877038a) (w 0x209433f83c107a6 0x28f430382050cce 0x21cc42787f5124a 0x1e742c484151316)) (q (w 0x6643bd8049032e 0xed40b6850f0bce 0x130c02281790166 0x183443c4049846a) (w 0x21d44928a3d0092 0x130c022816d0a1e 0x143c4d9887e8093 0x21dc52088248c1b))) (q (q (w 0x54170887d09fa 0x10741af887f0736 0x5a43068879147e 0x1e743bd80490202) (w 0x64c0cb81990f7a 0x130c0228a3d02f6 0x143c2c484151316 0x5b411a85e7076a)) (q (w 0x5a60fd8a4e8093 0x180211ac0d505c1 0x143c43d43b593ee 0x952024c04902da) (w 0xcb4188416d837e 0x29f2146c34b051a 0x17544464415871e 0x16264e68a168987))))) (q (q (q (q (w 0x179e085809f0275 0x166a306c5390b99 0x1db21f8c59707e2 0x1de2333c05100ae) (w 0x199e33387d9009a 0x1de2334c385081d 0x10b42e0467f8852 0x1cb62148bd48d27)) (q (w 0x23061aa83510fa5 0x1212463c0571379 0xf40454925818a 0x257e27e852e92bb) (w 0x10324c5c0c51539 0x19ac19349938852 0x1952335c3f10b2e 0x2bac26949b394be))) (q (q (w 0x198a4e4c60709de 0x25e2105c20b0c2a 0x21040de497984fe 0x277e034817693b7) (w 0x25343e949f18192 0x27de1a88b0e929b 0x181c26986c50819 0xcf41a88b528d8b)) (q (w 0xd3c40f4a07985a 0x23045674a0986a6 0x205c10a8bb2941f 0x10a427986c5078a) (w 0x202c022880f0f66 0x5dc08081290246 0x207440c8173146a 0x1b164f880c916a6)))) (q (q (q (w 0xd4436289f113ed 0x28244a646c5806e 0x285e1088c309413 0x14b250fc7e1037a) (w 0x282450f8353142e 0xd6c1af86c5141e 0xbf4180830306ba 0x136626c861c8d8b)) (q (w 0x103250bc7e10379 0x10b41e28a750d86 0x282e50585f08d87 0x1fa414589b5140a) (w 0xed61da85f09443 0x2884191832b140a 0x15b43f287eb0b3e 0x181c3614a218fd2))) (q (q (w 0x288e39789e68d87 0x10ac4e44a258b9a 0x236c2f94a2b878a 0xae615c832291b7) (w 0x7c60f881ed04c9 0x3e20cac195166d 0x1a40bc40238046 0x8443948326945b)) (q (w 0xae615982b89473 0x1f3251ec42b14a1 0x14ca51fc4ed09de 0x19fe30385090cfe) (w 0x1e4a520c429108d 0x1eda527c7b30312 0x1e32528c7970312 0x1e7a52cc7cb096e)))))) (q (q (q (q (q (w 0x212252fc88b096e 0x10cc5554a65896e 0x2e9254dc18d14fb 0x3449c4a9d81b2) (w 0x2a7606c8a9d159f 0x2bae4ed834b0981 0xda587c4ef0f6d 0x280a5eaca9d0696)) (q (w 0x1bbc4688c018baa 0x12dc423884b1242 0x212436287970c0e 0x30e654e8bd5103e) (w 0x291a61dc3c50815 0x30e43ba819900c6 0x2a745ea881f13ee 0x29e400a8994953b))) (q (q (w 0x27343ae868097ab 0x164439985d08d03 0x138426f83c1087e 0x1a04375853109ce) (w 0x28b2340c6070a72 0x17544c2473381ae 0x30e651587c2945b 0xd7c61ec069148d)) (q (w 0x3c4ca8b4c987f 0x203c1a88826932b 0x311622d84969887 0x28fc3df84fd1119) (w 0x22b45158788988f 0x1e2a624c86d0f96 0x181c46d4c4b8baa 0x5da626c5d511b7)))) (q (q (q (w 0x313e0b98129132a 0x2a7654e835f01ae 0x20d4224c4f30891 0x206a628c7b51066) (w 0xd443d9881d0892 0x181c3a2444998a2 0x181c59047458956 0x20c41a888189643)) (q (w 0x20941a8880c98a3 0x31561a8803698a7 0x1b1a62bc00b02e9 0x181c1c2842d00a2) (w 0x31661c288228d8f 0x20b236cc6d90721 0xdc5074c5b8a72 0x2241fc804298bb))) (q (q (w 0x112c5fd4c5f8102 0xf0c538880a98c3 0x134c1d3837d0782 0x1b5436e80e7090e) (w 0x110437b86eb0c72 0x293c590852f089a 0x20441728607094e 0x1b143c980bd0fda)) (q (w 0x48c0808a9d18a6 0x31741a88a671886 0x13cc40e43a7941e 0x48c62187b3074e) (w 0x31741a88a0f14ce 0x110662b8172874f 0x2bd21d3ca0f074e 0xcec5034a4f8c0e))))) (q (q (q (q (w 0x315c0b98a0e940f 0xd443b94a67941e 0xd444054a718ee2 0x11dc07b4af59046) (w 0x324010847781fa 0xbbc25b844898af 0xd4440d8c570f26 0xcac19d8a07006e)) (q (w 0x4a46218123074e 0x2bd2224ca0f14ce 0x205420f842914ae 0x2fac5f2856d0b7e) (w 0x1c9c4688bed0bea 0x236c29786f10dde 0x181c0c482ef096e 0x1fb44048811141e))) (q (q (w 0x127c14c4a0786a2 0x62c21980fd0a62 0x6540bb8a710006 0x206c50387930192) (w 0x20243f687b3103a 0x31441a88a3f1022 0x11241b1826d006e 0x299c09181291886)) (q (w 0xe9e3038a0f074e 0x62c224c59f17ad 0x1da4252826d0f4e 0x85c3d487ab0f5a) (w 0x9ac607879d04d2 0x5dc3c680d70022 0xe9c034860713e2 0x3dc15b8322940f)))) (q (q (q (w 0x11da51fc00704ba 0x840e682690016 0xd8c19d8c2d08ef 0x12b46174a67874e) (w 0x300c2ce82170b2e 0x29d42e085bf105e 0x10cc29886f10e4e 0xa0c4bc87730542)) (q (w 0x5fc27e8a6704da 0x1b144188833106a 0x20a43da87950fa6 0x181c41588210fde) (w 0x9aa533ca07074e 0x1f8c0ec892f001e 0x1f942b5856d123a 0x1bc43938a750b82))) (q (q (w 0x13f40c584330a62 0x1f9c3b687e90fd6 0x914183826d0506 0xcec23b8a1695eb) (w 0x1b1457a8363067a 0x299c1a987af0f1e 0x11de1d38607140e 0x5d2503c56b0ac5)) (q (w 0x1e3c533c12300d2 0x11dc1d3879506a6 0x30b603483a695eb 0x30be50b83530981) (w 0x2c00180f7056e 0x97c13e827f0646 0xe9c616833f06c6 0x310e57a86c508ee)))))))) (q (q (q (q (q (q (q (w 0x284251fc011147d 0xafc2cf8a750ba6 0x9ac48e83210fca 0x10cc27680a7147e) (w 0x1fac3b68a170fba 0x9b412283070fce 0x29d44174a11824e 0x9ac37882170e4e)) (q (w 0x10cc2768a3f0a62 0x20c441a84c1030a 0x28441a98773104e 0x9b46218607024e) (w 0xd8c13f827d0506 0x2bd43628477067e 0xff40204a11874e 0xa0c508814b029e))) (q (q (w 0x9f413f8c2f014e 0xe9c362833f06c6 0x310c55c847715ea 0x299c1d343fd88ee) (w 0x284610b8c2288ef 0x12940c4842b0a69 0x30b40ba453589fa 0x299e0088176947f)) (q (w 0x9aa55cc0690e36 0x1d144574af580d2 0x5dc06b8879115a 0x2ae4417888700d2) (w 0x28fc09483fd074e 0x39404e82be9573 0x1bdc46d86390ba6 0x13bc624852f05de)))) (q (q (q (w 0xafe30384a70312 0x10b40c682ef0459 0x1dac3e487cb0f9a 0x28aa116c2bf0f76) (w 0x217c3de877b0312 0x2182116c585045a 0x222c44688710a6a 0x8b43df877d1112)) (q (w 0x444dd8af50642 0x5dc05980d70026 0x11dc1fe803706ba 0x161451f81290202) (w 0xa0c13680691572 0x8b61d389790676 0xafe1e2842d13c1 0x219229ac0bd1545))) (q (q (w 0xdd421e8c3914fe 0xf7c0c3878106f2 0xde43e187811106 0x11dc1fe8283045a) (w 0x161451f81290202 0xd8a0c3c3a71572 0x9a418f80111272 0x1a451f81871862)) (q (w 0x153c57c4187874e 0x10f62ce898e845b 0x11de41883530fcd 0x16342dd8537140d) (w 0x1bc441689cd0e4e 0x24842198a7d0dd6 0x167c03384b70ee6 0x20bc41188351066))))) (q (q (q (q (w 0x174e30383530306 0x12dc0c48a0511b5 0x276249cc7e90f5e 0x10f43f249d98daa) (w 0x27862cf87e4887b 0x85c4c78969064d 0x2f5c2ce859f105e 0x1dcc0c184b70866)) (q (w 0xa0c23b8833106a 0xe9c303836304da 0x281e1a9818707fa 0x19fa515c4e71899) (w 0x1b402f8719128e 0x7ec29b853d0b1a 0x1ed45ca88268a7b 0x1cfc27e84ed0eba))) (q (q (w 0x28ac2ea85f311b6 0x20cc41a8183096e 0xff419d8a0705ca 0x2aac416467f86a6) (w 0x174c00784290ace 0x60c13481fb042e 0x20cc0f681f703e2 0x37c3038477060a)) (q (w 0xff41d382e506a6 0x30c2182c67f030e 0x1c6641785d3842e 0x14bc376897514de) (w 0x1ed40c184b709fa 0xcac19f84771066 0xe9c303830506c6 0x20d41a9818707fa)))) (q (q (q (w 0x9fc617430586a6 0xe9c33f830504fa 0x6345eb4305830e 0x2fac5f2467f896e) (w 0x1c9c4688bed0be6 0x19fc49086f10dde 0x1fac3f482ef096e 0x9b4141876d08ee)) (q (w 0x1f4c1fe83a70c0e 0xc143ef87d70f9e 0x7641344a07830e 0x14f43f1868f1457) (w 0x12dc303818d14fa 0x163229ec2170fca 0x26d42b685590e02 0x9a40df81d90fc6))) (q (q (w 0x167c29e876d00be 0xae40fd82170fca 0x1fac3f4833b06c6 0x285c0e68bfe8e03) (w 0x17c1334a3f8422 0x14f40f84a3f947e 0x18141958363143e 0x9d40d786a909f2)) (q (w 0x17842bb8c030cfe 0x17cc5f585f50bbe 0x1bb4377897511a2 0x1c0451f876d1242) (w 0x1fa43f582ef096e 0xff41d3860708ee 0x1f7c3eb87cf0fa6 0x61e5038187060a)))))) (q (q (q (q (q (w 0xc1653a843d0b7d 0x287a1d3c00b17e1 0xff611d81b1036e 0x79415483e50df1) (w 0x18042ff85bb044e 0xdc421d443d8b7a 0x10a429844398872 0x14f62b685bc8877)) (q (w 0x1be655887130b19 0x134a380c3c50fb9 0x49c26f4a07878a 0x29f62cf8b40947f) (w 0xeee0fb83bb0b05 0x1f72555c2050b19 0x19c20c4ab989da 0x14e447f860895eb))) (q (q (w 0x2be636280fa91ff 0x2d0642484ab0f2d 0x28221dcc3b90b05 0x2fb61a58307006e) (w 0x2fc625284a70f55 0x21f4611c4b70f39 0xf144574c2d97e2 0x1cbe39786009873)) (q (w 0x1e9a58acb150ab1 0x30fc6164c43894e 0x312614f82dc987f 0x1e3c626c4b70fd1) (w 0x315e0ea82e098a3 0x314461f8c2d01b2 0x206a61fcbed069e 0xd3461f8793096e)))) (q (q (q (w 0x5dc00682e0987f 0x65c631c0cb18bb 0x319e362880518cb 0x1b1401b80cb18ad) (w 0xd341a58c3f18ce 0x1ebc2198b9c8697 0x5ec0cf819b0eda 0x25e41a38362973b)) (q (w 0x11cc15b89b9142e 0x1c1c4a38b9d15f2 0x75c3f1856d0ab6 0xb841be81bf0396) (w 0x34c24b82df0936 0x1fa43f384a50fb6 0x25344d187e10fd6 0xd3c61f86c50696))) (q (q (w 0xd2e183849f0c0e 0x1c1e24d801505c1 0x12943ed894d81a6 0x2be624f82fd0fd2) (w 0x30fe1a38345142d 0x319e0fa81ef04d1 0x121424383851355 0x139c26f8c4698d3)) (q (w 0x31b6364860898d7 0xf444ad803304ad 0x260427686bb0c12 0x23cc1b38baf0a56) (w 0x17042df85470b4e 0x1034207837f121e 0x2ebe214851118da 0x2eba636c00b02e5))))) (q (q (q (q (w 0x208a5d7c4290e7a 0x542637c8310852 0xa1c2604c7187e6 0x29c07f44c1850a) (w 0x31d602b882298e7 0x31de35980530c2d 0x308a296c2fd0a59 0x146457f4c23894a)) (q (w 0x249628e892495ff 0x6521c8c5150721 0x1a450441958192 0x1ba628b86e898f3) (w 0x2c725a5c5191695 0x145c4964b1d8a3e 0x249e28c8926925b 0x15d25c7c517171d))) (q (q (w 0x144439645758a3a 0x27f60d389fc8e5b 0x2f3a5dac4a71769 0x145c3b24bcf86ce) (w 0x82e0d1820a8ecb 0x2cfa570c51115c1 0x14342674b3f8a92 0x300e2a38c02899f)) (q (w 0x23b25f2c54917c9 0x147c35e48ed8a3a 0x249e1a789268d7b 0x15d2352c5150d49) (w 0x14444c9457586a6 0x10ee288843a9327 0x2a5a5acc51116b1 0x1bc4dd4a978a2e)))) (q (q (q (w 0x2e760cb8b9c9377 0x2eba28ac5150d69 0x18b402d46b58a1e 0x5fc3e64baf8c22) (w 0x2d360058b4c98f7 0x137a4ecc9d90d49 0x14e42ac4c7d89ce 0x32061ec83b098ff)) (q (w 0x1e2a49fc607127d 0x1eea641c86f0856 0x6f2642c76b0856 0x9a2643c2fb05f2) (w 0x2c42644c045037e 0x322e2a683790aa2 0x2d4e17d82f916a5 0x22a2646c2130a81))) (q (q (w 0x2d8a647c86f070a 0x25d45374b638c0e 0x158c5af85829923 0x15346468c869927) (w 0x2fb417082fb1926 0x3236134800b04ca 0x27342c6859f0fd5 0x1f942b685f50e7e)) (q (w 0x1f9c3f487e3136a 0x1a4172834b069e 0x7ec1348c8d0426 0x2a6c3c04c9584ca) (w 0x2264448889d00c6 0x32546438a170f46 0xb9436282fb05f2 0x32345f6834f0c0e))))))) (q (q (q (q (q (q (w 0x2c1704c8d84d2 0x9a45f68c8d192b 0x15b460f8486991b 0xbd260fc607070a) (w 0x10a313c6270d0e 0x15b445a404387e6 0x75464643f39152 0x2fa4297468797da)) (q (w 0xd2c303833109fa 0x323606a817697d3 0x10cc405877100ca 0x14ac0bd8c978852) (w 0x2fb41a586070a5e 0x1a1c40c83071346 0x2e844074c99869a 0x2e8627e84ed0f66))) (q (q (w 0x64c5f0c12517c1 0x13f427687b3101e 0xd2c3a18c989937 0xc1c4d18c9b1036) (w 0x1d0e1a68bed0d0e 0x107c2148a571015 0x3a403a813e94af 0x1a1c3a1881c80eb)) (q (w 0x74c624413f869a 0x327610c85968e87 0x1ecc3c982f317d1 0x1fb40bd8193032e) (w 0x4fc40e88091022 0x206440d83071346 0x32625f4c34d0d0e 0x268c40e8c9b13d2)))) (q (q (q (w 0xcac40d8bed060e 0x1a1c1a68be906c6 0x2db209fc13f05ca 0xaa433cc6130cf2) (w 0x29d42d486030612 0x15541a688110fda 0x207409f826d0b7e 0x1bac3ae834d0bd6)) (q (w 0x1bc439386ed12ea 0x15e41a586070a56 0x17cc5f2881c8613 0x1fb42bc85770612) (w 0x1bbc468834d1012 0x14ac37887270b7e 0x4fc136834b0c0e 0x1a1e387857e8613))) (q (q (w 0xc261a683091035 0x3122387cba11039 0x2d4c14481b303d6 0xd345f6813f060e) (w 0x6dc64d897a93d3 0x295c184870f13d2 0xc1c4d1813f17da 0x25d45b04309869a)) (q (w 0xd3418488188e1f 0x9b452b85c08613 0xd3418389a3027e 0x326c52b8adf0612) (w 0xd2c303881d1032 0xd3418389a317da 0xd2c3038ba88613 0x207464d813f04da))))) (q (q (q (q (w 0x15b45f683071346 0x206418488151036 0xd8440c8c97069a 0x2fb41a683071346) (w 0x1bc6464309827e 0xa0c1b0876d0ef2 0x8d60ea8234869b 0x4fc5f6834f0699)) (q (w 0xd3621984290612 0x25ee184806d1425 0xb840df81d7135d 0x285c17c834d04da) (w 0x4fc184827f04fa 0xdf44d1cbed069e 0xc24036897b0836 0x1bac36a839092f7))) (q (q (w 0xe144d387e2935f 0xe144d149e986fa 0x285c17c8a4d0fc6 0x4fc184827f04fa) (w 0x1e3a4d1cbed069e 0x2a8c0c68adf819e 0xa0c3b68bed0696 0x2cc1a7813f0612)) (q (w 0x1d7450285cc96db 0xb7429b87210516 0x15ac0eb85690b82 0xdf41c289e90fc6) (w 0xd3413689a316da 0x9fc13e8a1705f2 0x2fb41a7813f0612 0x27a62b687e89347)))) (q (q (q (w 0x9f450b82f918ad 0xd3c09f830904fe 0x1f6c06d8b6d97da 0x1f645f6834f1346) (w 0x2b7a4bdc34f12f6 0x1db41a586071242 0x4fc141834f17da 0x4c4d3434b8612)) (q (w 0x1c9c2e0856d0fc6 0xd34136834b0de2 0x9fc1dc87e917da 0xd3c184897b027e) (w 0xfc42d8434b96da 0x22740de434d8b2e 0xb84130817692f7 0x4fc5f6835d06c2))) (q (q (w 0x15624d1c34b0612 0x175443f45c58b8a 0xd2c06a89a295bf 0xbe44bc434b97da) (w 0x16424d1c899046a 0x268c5f64b6d878a 0x4fe1a58309027e 0x1f9a184c36102ed)) (q (w 0x4fe1a7834b027e 0x23721a5c4b711b5 0x6f21a7c6070856 0x26fa46ec33d0676) (w 0x255a4d1c1b70436 0x34c16f4ba185e6 0x2fa622585ca9753 0x236a5f6c8bf09bd)))))) (q (q (q (q (w 0x180246dc4b709fa 0x2c562cf8539162a 0x228264bc54d190d 0x6f464cc89d0baa) (w 0x32862a681bc993f 0x22ca651c29b0379 0x27bc2de4ca58baa 0x27be29c856d0b9a)) (q (w 0xcda5dbc223176d 0x1ed234dc64d0d36 0x2f5a653c7af06a6 0x5ec303876d18a2) (w 0x61c0cd819d08ee 0x19fc4194ca99412 0x32a41a987730f2a 0xcd4653819d0336))) (q (q (w 0x61c30382270b52 0xa72655c4771412 0x1a7c19283370542 0x13e441386a9024e) (w 0x14c425a84af09da 0x5ec09f86071242 0x20a4410832b030e 0x17743434cad8866)) (q (w 0x1a042e78b61073e 0x138421f84e70a02 0x16ec1e0827709ca 0x20bc2cf858f14ea) (w 0xc940fd82170516 0x61c0bd8127064e 0x10cc41588290fde 0x9dc156869a8bbb)))) (q (q (q (w 0x4fc2cf8a750bfe 0x30cc209898e8d03 0x20bc10b832712d2 0x177441384ed0d02) (w 0x1fbc195817b141e 0x1d744e684331052 0x25d437887270dd6 0x66c3ca8cad0dda)) (q (w 0x329c0c3819d0ee6 0x104e50484771956 0xc143ee83c109a5 0xc9c1368101024e) (w 0x1a043f282170ba6 0x1bb436e872712ea 0x181c29886eb0de2 0x32ac195817b141e))) (q (q (w 0x1db421987df0f9e 0x329c0ce841306a6 0xc1623b8a09030e 0xf74340c06d04d1) (w 0x2bc50b8377039a 0x13845f38153056e 0x85c1088ca904da 0x1f740938327064a)) (w 0xc1427384ed0bfa 0x6740cd841306a6 0x28240c38a0f194e 0xaf8656))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,3122240455364105195389349438561857214248787978),(17,7969898751338826875028),(26,129660024460957366941220875),(27,12215115830),(33,111611974221965),(36,95),(58,3167086949730206889318536343312767618132377617),(67,936845490254913676),(87,6715326480295106420764),(159,516155),(166,66498447071048940483936400),(180,11142603614676092059695),(182,11142585555746422120490),(184,95663820357678),(195,102816552321087),(199,716158662750707862),(200,14631510227),(202,10671562897),(215,14905419600110310195234),(225,13208413748962376736809),(227,1324114368627277863),(228,1324114369164148775),(231,1040428282691272873),(248,101716571013289),(249,7933032294136094572686),(261,19949416053143706691321866),(262,10994736874783114616842),(263,10994736881380184383498),(276,4103505916690493054526937070523963172245274690),(278,15504023778),(282,101167352111263),(286,232760536037206414168525373462),(326,11585118260682304167978),(332,480499473734250616438069772547065448251421),(343,4464535454784380207129),(344,127243722429311588778786836),(348,102816753819818),(351,279807093823638639888784769041),(383,12282306713),(388,97317450596494),(395,100063947694134),(396,3468267141473241481242),(421,36574286102333437243555865),(422,129207784276138),(423,299612924493241328095237185553),(427,14757679017633627095070),(428,128108541436054),(439,14499591248083033849922),(451,1468220762757857351),(452,1468229558850879559),(453,1468229559387750471),(454,968388282987126926),(456,1540281106246066198),(467,11812593815),(472,8412701699742960402574),(474,37783396497499936803749944),(476,15638077608),(477,15638143161),(479,7969930299079226622057),(481,247615514018881117783834509330),(486,12175256455500821782538),(487,12175328513094859710474),(488,12175328519691929477130),(504,129207784546474),(505,126452159619177),(509,129207784677578),(510,8744598960287524306974),(522,1040450824827379878),(538,15975159617400802197518),(539,309519165923766777377276010522),(540,14027440272),(541,1585329197416046624),(542,34714767393885933500583382057903757640672481845282),(544,10738720922),(548,309519165923775800519516487697),(553,12470404365078758055954),(571,100066162245695),(581,8412692696942356586638),(585,1666395640378646583),(607,14564376728),(608,819754100107386934),(609,119854888558682),(615,27808651527897041032445978),(620,14832787611),(640,1026942225773822109),(641,127008090284191),(643,14832844956),(644,12987016786332369551377),(645,121510196510876),(650,124829265653040831970082903),(656,118211460325521),(662,101716369547318),(666,26599578125317124093378585),(669,194620672491619),(670,13577348635934797389872),(671,1884387),(672,1917155),(681,2007220),(698,10551929453568162258958),(702,13282160193960348811304),(703,13282196222757367775272),(704,127008760971415),(705,15638003880),(707,69293514628534381390640472835958202450),(708,1860045476888920106),(725,2271899778577775247328590166507564),(726,2515288693821595292415957181939756),(728,15906472108),(731,106389641581192068337434673),(738,13208395735113958842406),(745,129205167063215),(750,19084657644379352453642708768365341242381745821246339850534929),(754,112443752373287389384835154),(755,703177750965524787600633831443),(772,28454928446),(773,1751936541212688394),(774,1666395640982986802),(775,1769950939722170378),(776,1787965338231652362),(777,14315123789751604543522),(778,1823994135250616330),(779,1842008533760098314),(780,15089887040847405711394),(781,1058470171944501402),(782,14832845011),(783,1914089222441615402),(784,3514655),(785,3547451),(786,120410886193306),(787,247605237042488134778759692312),(788,3350797),(791,3547409),(795,3514649),(796,3547417),(798,3514653),(799,3547421),(800,3383583),(803,2744607),(804,1396148323769171990),(805,19261014078),(806,14647165183078376472610),(807,14794739135668052885538),(808,15089720410960399024158),(809,14610105065043950682142),(810,28991799358),(811,229255959691314),(814,3350823),(815,3186987),(818,3350827),(819,927828394320977935),(820,100949106390486919353589774),(821,1058470169796755610),(822,20334755902),(823,3547439),(825,11252964273515818975266),(826,932333094467453073),(827,14757656497436332810258),(828,61479147827040502342054075154961858594),(829,932356186829086879),(830,118207567044679),(831,36574175493943630917476369),(832,113811266068646),(834,3547447),(837,3350841),(838,3383611),(839,15503999119),(840,102266863534223),(841,13577312602188029493265),(843,1062978719844098255),(845,247606446115881701997610811420),(848,3187015),(849,3219787),(850,1540281106246066246),(851,10551929453568162258970),(852,14942313105852063088706),(853,247613398103517356855681761290),(854,94905289007684416478355482),(855,396364600662482975),(856,7896044177063005339680),(857,15052993570294320398402),(858,2535581001504915419744659562684430),(861,3187019),(862,225331384312137681361747558431),(865,2535581007247460636867287574519822),(866,12416393279),(867,2292167327460309667052344253267985),(868,3481935),(869,3514703),(871,3187027),(874,3383639),(876,28413151371729298604163094),(877,3514711),(878,3383643),(879,3416411),(881,3514715),(882,2515266406971510306941989988876316),(884,100949254004974105169363023),(889,3023201),(890,94905288935628472513347613),(892,3984978658963770294314),(895,309519165923748763527515709457),(896,8043492043707663343646),(897,3449191),(898,2028404386284037923462673126932490),(899,972895729361543318),(903,15385147573955225018460),(904,1860046026913366058),(905,3416427),(907,3481963),(908,6899902035468321898550),(909,1058448728514674830),(910,2271899778577775247328590166507581),(911,1053945129088696474),(915,3481969),(916,103915594293390),(918,4169450606598625550368),(919,1670904189016703036),(920,3416435),(921,118209245339802),(924,1693422187489067064),(926,37783101309054662612598832),(929,8523233532751855911081),(930,37783396384898398495891481),(933,120410483581133),(934,1040456873416532166),(936,25569247294),(937,4612208495364099768382),(941,423388948413939774),(942,3383667),(943,6789122479188201341073),(944,28186492990),(945,13577348635934461657136),(946,3800439155134609088574),(947,36574286156393677350109216),(1115,1504246261309063238),(1116,1504264403250921542),(1117,196819561537603),(1118,196819561537571),(1119,125359158403281),(1120,100066161844271),(1121,91276186993368266130579473),(1122,3383655),(1123,28412671625756449282711574),(1124,126454038577241),(1125,8486186887577791701081),(1126,10201464921),(1127,1058459725644046478),(1128,3449209),(1129,3088753),(1130,119311240405144),(1131,1026940026482163865),(1132,26599319789814406535397398),(1133,309521584107316793922929532953),(1134,125357010673832),(1135,36574286111354382004453408),(1136,13872496542763753201752),(1137,8486484160886587252763),(1138,1292584776008073248),(1139,106691171848117653227094030),(1140,27716730942),(1141,3088695),(1142,67962582269071984779177599206112215050),(1143,4464634535077439062072),(1144,4612095889978104741919),(1145,23690199102),(1146,423386748853665824),(1147,118761685827751),(1148,126453501706321),(1149,86871082934302),(1150,3481959),(1151,3948067154217207840806),(1152,25300811838),(1153,1058466873409683663),(1154,3039575),(1155,114363102445719),(1156,1026940026280878283),(1157,8412692695292820635790),(1158,2535581007247054731934273276076046),(1159,24763940926),(1160,1026937277300465809),(1161,3547423),(1162,91277699689437103546294314),(1163,96218408820878),(1164,28723363902),(1165,846813858651195502013163159567),(1166,8670739917045080899614),(1167,101167351095319),(1168,12987016786332369494033),(1169,15705366671),(1170,12617969311018801094687),(1171,10551947470165694996494),(1172,11437260581316170539046),(1173,91277847263391892245962766),(1174,104576695564619044209549341),(1175,127558852591791),(1176,968374535870169230),(1177,14020088512500382261301),(1178,13577348635934796931113),(1179,1026938926433427615),(1180,47758325673294653873700889),(1181,8523422700980246069390),(1182,1044962122311065775),(1183,37782916756028488824389661),(1184,968361891486441614),(1185,932341340871843994),(1186,1855549573910167608),(1187,3514721),(1188,3449143),(1189,1292584776276508704),(1190,972895729361543321),(1191,2892123),(1192,3416379),(1193,2580767),(1194,3121499),(1195,2028448957264014187371642338213922),(1196,1040449725382910154),(1197,3481903),(1198,62871706577752443885592712),(1199,12987070829527897997341),(1200,3383607),(1201,2810167),(1202,10588710352276196474902),(1203,3449175),(1205,2547999),(1206,3468267135425726169102),(1207,11437260581316103290902),(1208,117659958714422),(1209,2892119),(1210,3416445),(1211,11548112178695171801122),(1212,125356406612143),(1213,98967590600824),(1214,932341891634380959),(1215,963869287847886934),(1216,14315123807345938333762),(1217,98967590600828),(1218,36574286102342783025283097),(1219,423388947876921376),(1220,13023680565607273906190),(1221,232759023588511171590498803726),(1222,13023824698389683552270),(1223,1062978718233223343),(1224,932341340804694166),(1225,1504264403250921486),(1226,119861197062287),(1227,11584834534455804092442),(1228,103366642786331),(1229,11419330890556437215577434880364335338065567678493),(1230,3383631),(1231,2892111),(1232,2842967),(1233,1053945129424298158),(1234,15089733922307694649371),(1235,1044962120432017583),(1236,1040432130981970062),(1237,1035947767908458579),(1238,13208413754460270542886),(1239,1589820702147141654),(1240,8412701700842472407194),(1241,3468267142023601340458),(1242,1053929181136314398),(1243,8634058125027915120782),(1244,116560246309013),(1245,8634058125027579388063),(1246,3468267126628559273998),(1247,102816619602090),(1248,977394931881607310),(1249,117659421843502),(1250,15906513068),(1251,14295900304),(1252,27506014208585616442236954),(1253,100061531258905),(1254,3383659),(1255,37783396483988588098945098),(1256,119310770569368),(1257,127007553347726),(1258,711654505246343185),(1259,101717040799896),(1260,37783396384898949862441016),(1261,837768498281513018),(1262,3449203),(1263,96218006151318),(1264,8633787863964255625246),(1265,968361341596418201),(1266,1053962723422486682),(1267,1711436585998450748),(1268,711630870578782238),(1269,1657386792259026961),(1270,8486484158686758821927),(1271,299616552525281459020553928752),(1272,96218006151321),(1273,113812742193233),(1274,102816753819802),(1275,102266258841655),(1276,11474154062865580212238),(1277,1657386792527913033),(1278,3652689537967054798858),(1279,264949393987766175309473579026),(1280,6862832853051513225232),(1281,1693419988129865753),(1282,10604159006),(1283,104576031423286146071388186),(1284,102266796490815),(1285,4464634540575668240434),(1286,91277847263391892178780174),(1287,100067236364351),(1288,8670987648019868377263),(1289,114363102060686),(1290,1666400589724663858),(1291,810742502202261534),(1292,1053944579131490446),(1293,11437260581316170539030),(1294,837765196256469035),(1295,56523923687580202316316702),(1296,579412461940229568498399379486),(1297,1670904189352116284),(1298,37783396497494438440304690),(1299,5829855740959857762334),(1300,66196326350660617758793871),(1301,127005405601934),(1302,37783396389398149295505433),(1303,87421510336535),(1304,13208332681418425950255),(1305,14020088509751536091181),(1306,113810192195734),(1307,1711436585663037469),(1308,842269349196808334),(1309,1058466322848465038),(1310,13825089553),(1311,990912328639144093),(1312,102260017848378),(1313,1657386792259018769),(1314,13872496541113814548536),(1315,118208238706830),(1316,96218408665131),(1317,96216797241383),(1318,1040432681274695830),(1319,27808540869951695685419030),(1320,837755302798901281),(1321,1666385743700254775),(1322,12507342870528068485154),(1323,8523179475807733686318),(1324,85772108242972),(1325,96218677321870),(1326,7895931630504640978999),(1327,119856968712281),(1328,1058470170803519662),(1329,1711471770639212636),(1330,102260554547225),(1331,91819959640206),(1332,12987052815129321799712),(1333,113257818792014),(1334,1058466323049865370),(1335,14020088508102268911676),(1336,819750799357239312),(1337,113810661957786),(1338,13577366650333239574576),(1339,1044962121573064870),(1340,14430126247),(1341,1026942225639637192),(1342,37783101309060161110409278),(1343,936862535503962271),(1344,120410617782426),(1345,6862837375892594237487),(1346,1040455773166624934),(1347,13872496542762007986201),(1348,13872514559909296537625),(1349,1026938926232289433),(1350,1058466322915647686),(1351,6715398548333900587023),(1352,4612231005665252327480),(1353,423388948413792288),(1354,3468402267056396288026),(1355,3948017612972844769342),(1356,562999986703908926),(1357,36574175471425633317494801),(1358,118209916428351),(1359,916185040805901156987932467227),(1360,13356005721448725102666),(1361,3247018814125625311254),(1362,10551947470165694996502),(1363,120960976576539),(1364,86441664356061815668711446),(1365,13355929156955920621615),(1366,1040449725517127830),(1367,1558314196654440474),(1368,27918057534),(1369,3394610785512663023642),(1370,32039412254177977467813898),(1371,716156463458951310),(1372,981871588574732318),(1373,932347937874485393),(1374,986376289995956366),(1375,10588710352276196573206),(1376,1657386792527921231),(1377,12986931214640310984736),(1378,232749654376493142173167067150),(1379,21140062270),(1380,4612109405175033364509),(1381,562999987106463776),(1382,1855551773738893372),(1383,101716034052246),(1384,71032730817082912136446126),(1385,3468267139824309649430),(1386,14497276114),(1387,13960339658),(1388,113813011087511),(1389,56826228947475102713512088),(1390,846817485871376203669716557846),(1391,117655865303126),(1392,37783101309060160976257103),(1393,4169450606598021529670),(1394,15975159621249294188566),(1395,36574286196931022201487422),(1396,12349530290),(1397,6863008549519725232191),(1398,15975159623998677270554),(1399,3468267126628559306774),(1400,8671010157771131052174),(1401,13208413754460270772294),(1402,936862535503962257),(1403,37783212016548400826384464),(1404,824245603495780382),(1405,127008761307302),(1406,129758144053323),(1407,12765561280205473407007),(1408,4612208487667383910460),(1409,102816283861146),(1410,1589832797848731696),(1411,34155991750267352478122001),(1412,232760535631337505000222089233),(1413,93694961032856553415655455),(1414,1666395639304904759),(1415,837755298839748666),(1416,8707921672962785788108),(1417,3468267142023601340442),(1418,309520072839559995970852192294),(1419,12322934004626561294410),(1420,1040450275608510671),(1421,1612380482799722594),(1422,86441110967250403264249873),(1423,1711498158918238300),(1424,227808473537925018619830550550),(1425,14942272563556993196059),(1426,129207783759947),(1427,118761685827743),(1428,129207784538314),(1429,118761685827607),(1430,1715923141249400864),(1431,14020088505352482938909),(1432,783714855579664412),(1433,1058470171944542317),(1434,1058466873409659034),(1435,87971601760401),(1436,990912328102273183),(1437,1058466873409667279),(1438,95665632747566),(1439,2535581007851665260734022372622370),(1440,837753099548024890),(1441,13577366650333239771215),(1442,252563344724350999822212415498),(1443,1058470171944542412),(1444,118761684885527),(1445,12765709898993713274909),(1446,14430126223),(1447,981902930495455382),(1448,1765467134794203207),(1449,833266548055834670),(1450,127558852821031),(1451,127008760471591),(1452,508957341333971006),(1453,8744319707418511245374),(1454,113652604392412726822567977),(1455,127008761258150),(1456,14020088512500718198876),(1457,37783211903933668177215517),(1458,6420192083717357158428),(1459,118761684885575),(1460,981903480452710598),(1461,203424885801010),(1462,13355924648408021327914),(1463,127008090284185),(1464,12322848430735546228806),(1465,8296332500252484433236495423520786),(1466,990912328102043805),(1467,203424886317172),(1468,87971601793169),(1469,940945655644502052921225642029),(1470,1630361895557636173),(1471,113643639274789055085912152),(1472,30226318708691662164000839),(1473,127008090284182),(1474,222108463186019),(1475,3724368744495445259213762556098501381221564482),(1476,12685066419),(1477,102816552403098),(1478,6825840306605429293118),(1479,12618036867212637823055),(1480,129205167038618),(1481,13577366650333038248013),(1482,111833755868137315900825716),(1483,120960977158219),(1484,13652184952591946137682),(1485,8634067138824441004186),(1486,106391412666798571898257438),(1487,123315045737121698873409602),(1488,164713282643592123120496281013406914592793),(1489,102816485294234),(1490,102266863665302),(1491,127006076756127),(1492,968375087236792473),(1493,127558852821199),(1494,127008090284215),(1495,193138595101796551330933891082),(1496,990912328907784394),(1497,846779546498138282),(1498,391857152744218649),(1499,2028392006581302911773276692037642),(1500,522471439153643582),(1501,127008761233513),(1502,87971601760283),(1503,15975159617400802197542),(1504,53199119357155448965939336),(1505,1058470171944599759),(1506,1044962122311327951),(1507,932333094467485841),(1508,1058466323519676623),(1509,125908511481958),(1510,118761685909711),(1511,262473514573395310948597170186),(1512,114363102478481),(1513,12987016786332637962257),(1514,119861197201558),(1515,34156139324219942154534929),(1516,8412701696994047139994),(1517,1666400588180938805),(1518,6937391252185562137352696987500616),(1519,129207314809039),(1520,986388934446801053),(1521,127007486197902),(1522,2535600817311215543840439949131810),(1523,111611974123661),(1524,1666395640378908759),(1525,13872496541112807530521),(1526,8412701705241055862938),(1527,104575551798932480008347677),(1528,10201276503),(1529,986391685037899933),(1530,995347200601473056),(1531,4169387547406004125713),(1532,500184299868763656465291255862),(1533,3357703783264471457818),(1534,127006881423459),(1535,96768768655505),(1536,1693422187488665625),(1537,2535600816102142132265419658395682),(1538,3394610785512998567962),(1539,819717261635674166),(1540,122105197404643204859756578),(1541,100065759404086),(1542,1026938926433222798),(1543,96218408689806),(1544,1693422187489067096),(1545,12214255646),(1546,100061799997494),(1547,100059182276625),(1548,32039412254177977467813903),(1549,109413152407694),(1550,936862535235526815),(1551,2454451367623817491130021256298518),(1552,28413151371729298268962848),(1553,117657945710681),(1554,13023824698389683585038),(1555,819741997224173593),(1556,851280396406726710),(1557,114852565094403134571905113),(1558,14362542169),(1559,6715425585332479049791),(1560,11812593834),(1562,86441553689108172293513230),(1563,13060772240176380764199),(1564,1053910488633172043),(1565,100949253964441708053258310),(1566,118209245347999),(1567,851272699154243614),(1568,1058472369826775214),(1569,1053925882802675799),(1570,981903480452710550),(1571,14631010397),(1572,837770698043064486),(1573,79172958330896),(1574,86867391528985),(1575,968376734960574614),(1576,86871619870750),(1577,963870387493060671),(1578,100066228953135),(1579,101167352111254),(1580,7600878270131204579382),(1581,1035927977034801206),(1582,828762947488833686),(1583,53199082463666751791022216),(1584,3357703786013250527258),(1585,828762947488833689),(1586,101167351980185),(1587,128104850071694),(1588,846820508149031752095234646038),(1589,115459191160925),(1590,87971601793167),(1591,113261912137782),(1592,66498484158208914712928410),(1593,65288783476248604570755208),(1594,7600878243190485016591),(1595,16617053857906804222925970538349346831),(1596,837769597994262591),(1597,85770228736031),(1598,120410617364573),(1599,1612347497450889254),(1600,8670996655768945770638),(1601,113259362353233),(1602,927827294809628700),(1603,125356742205612),(1604,96768767614991),(1605,129207985979598),(1606,100616052662414),(1607,1035941172315086919),(1608,15385147569556775731260),(1609,127008760987814),(1610,101167352037519),(1611,124806986391724),(1612,1876085),(1613,6752292044732422135854),(1614,8707921672960638042284),(1615,98967590600821),(1616,124806650757288),(1617,8412557571359201657000),(1618,8121131120),(1619,819742004069523484),(1621,6715326480295106420781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514916,get4 s2514916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e3ee8353104d 0x2812182c4fd015d 0xc9a209c31706a6 0x104c2ff45fd825a) (w 0x208c1a987d88d0f 0x30ce2b685f092d3 0x1a1a5f1c06d17c5 0x2fe4343c6ed12ea)) (q (w 0x267450789930782 0x61c0bd843b0dd6 0x13c23b83051412 0x9e25fcc3530ee6) (w 0x2b042df81e70ce6 0x167c38c42798852 0x2fe4039828304f2 0x283c1a987ef1052))) (q (q (w 0x2bc1998cab1182 0x5ec21d86f10e4e 0x11dc1828a09030e 0xc8c5bb859684f3) (w 0x167c2fc87e5042e 0x1d741958a0f0b3a 0x61c0bd843b0dd6 0x9e423b83051412)) (q (w 0x19cc50285fe8ce7 0x10ec376897504f2 0x11dc504818702f6 0x280c3c74279860a) (w 0x1d544a388d1173a 0x1fa420985ff0eb2 0x11dc50481870c0e 0x1a1a209c7d3060a)))) (q (q (q (w 0x67c6054673860a 0x14bc29884330ee6 0x181c20983530ce6 0x11dc504818702f6) (w 0xd4c4174305860a 0xf642fe44138fca 0x167c2098217131e 0x9e44b483050b3a)) (q (w 0x282419580af0266 0x30c2057c477141e 0xc1610b827986c2 0x61c507859f0826) (w 0x61a2fec4771412 0x283a339ca0906c2 0x106a339c6731862 0x40c30b4687802a))) (q (q (w 0x2bd43b94103820a 0xf044b4841f0866 0x251c2c7843b0a62 0x29bc3a78759139a) (w 0x11dc0c3817b0c0e 0x104c0fd85fd015e 0x283c5048673042e 0x27345cb858e820b)) (q (w 0x1c9c2ee47198e9e 0x1bc413a89cd0eba 0x272c2998bd70dd6 0x1dcc3ca84330e32) (w 0xcfc0ce819b024e 0x13f42768ca702a6 0x5ec303810509ce 0x7ec2fe8477030e))))) (q (q (q (q (w 0x282433982170826 0x49c2704105941e 0x61c3038b9c8bbb 0x4141a984771412) (w 0x107c57a89688e33 0x283c30385310876 0x11dc504818702f6 0x1db421985309183)) (q (w 0x27342c783c11182 0x5ec3038a6f0e9e 0x17f40578477030e 0x19cc10b841303f6) (w 0x4141a98a0f1412 0x1db462885089183 0x61c0bd8607033a 0x4141a98a0908ee))) (q (q (w 0x13f4460496981be 0x329a460c969194e 0x13b427e81530bba 0x163c53783c109ce) (w 0x1bac37689cd12ea 0x17f405784771182 0x19cc10b841303f6 0x32420a9ca0f1412)) (q (w 0x1c6465386ed09fa 0xd4c0a9878f0336 0x19cc10b8413020a 0x283c0c38477015e) (w 0x193432940af9412 0x16ec2df81e704e6 0x285a082c13f0866 0xa0c14382851346)))) (q (q (q (w 0x1db40cf836302a7 0xcac1998335020a 0x1bb4393897514de 0x1f5405782c10de2) (w 0x1b143ef87cf027e 0x2f4a082c59f0b0a 0x34c07e44138c0e 0x285c25280250fb6)) (q (w 0xd8c19e833b0fd2 0x5ec23bc153093e 0x1f5430385310a56 0x285a2fec6c5027e) (w 0xcf419d8089004a 0x5ec0a9836300c2 0x181c5ce847682a7 0x1b1409f87d5015e))) (q (q (w 0x10a43ec81530a5e 0x104c3b685fd083e 0x2bc3038585020a 0x416362813f0faa) (w 0x54e3ed84a50fd1 0x4b45c8447781a6 0x540068ca31476 0x4fc3ea87e105fe)) (q (w 0x5424d8152825b 0xb6e05782db093e 0x2bc16d847705c1 0x54a16dc78f0d8a) (w 0x1b1405782db1752 0x33c16f41538f1e 0xb6e3c786c5015e 0x10a429582990fd1)))))) (q (q (q (q (q (w 0x33c170812d0fb2 0x1f7c3e787d70c0e 0x4143f281330d8a 0x54c05782db0f1e) (w 0x263421d41058fce 0xc9c1a18ca2825b 0x2b843ec41538652 0x165c4f489c10fca)) (q (w 0x8bc29f87e301fa 0x76c00382850476 0xb846518015001a 0x2be406782ff05be) (w 0xcfc0cd87e706c6 0x1e3c36281050f5e 0x1f8409f87d5015e 0x1f7457e8aae820b))) (q (q (w 0x16741938101024e 0x1c9c53a85bf0fca 0x14c437586f10dba 0x181c1398433031a) (w 0x1f5419f87e70fa2 0xa1c65142db827e 0x6741b18343850a 0x1f8419f82db0eda)) (q (w 0x11de09f87d5015e 0x31442fec2990a5d 0x1f3c3eb86070fd2 0x62406f87e70fbe) (w 0x41423b81050f5e 0x25d458f824288ef 0x1db43a083430076 0x328c16d84b70be6)))) (q (q (q (w 0x24e43f48a05187e 0x2bc23b82e505f6 0x4143f0813f0faa 0xbec0e882dc8487) (w 0xc8c19d833d037a 0x1f8409f87d5015e 0x12dc2fe42438486 0x2cb45b042db8c0e)) (q (w 0x1bb223bc607096e 0x21a326c7e90e1e 0x1f94326852b083e 0x12dc11782150466) (w 0xbe417d87e9142e 0x5ec3f380af0c0e 0x4fc3ea818d0eda 0x194e0ed82dc810f))) (q (q (w 0xd8c339c34315d1 0x1ebc19f80870e1f 0x5ec0c681890eda 0x1f8409f87d5015e) (w 0x1c666518ae8810f 0x238429b85690fc5 0xa2c0098a050b9a 0x1c640e882dd05c2)) (q (w 0x4fc3ea80af042a 0x23063f487e70fc2 0x234446084770fc9 0x1fa437586ef0eba) (w 0x37c3038c510a5e 0x1fa2460c0870fce 0x4c170447788ee 0x1f8c2b581db0ace))))) (q (q (q (q (w 0xb7a49cc8e10bde 0x25a600881d11946 0x230608288c10485 0x854297864d0fc9) (w 0xbec3f48a17096e 0x90c04388c105f2 0x1f5405786070fce 0x1f92043c105027e)) (q (w 0x10ea082c10508ee 0x1b43ec8429184a 0xf0429f89a9008a 0x285c1fe898f0b2e) (w 0x41410b82b903e2 0x4fc3ea80af0c0e 0x2c4d44105810e 0xff42cb853f149a))) (q (q (w 0x90e09f87d5042e 0x328c16e81d70a7d 0x2bc121834d0fc2 0x21c09f87d5042e) (w 0xdf4219812c88ef 0x1b42b3876d0fb2 0x14fc0fa8281008a 0x11dc0e5826504d6)) (q (w 0x181c10b8243069a 0x21c09f87d5015e 0x118421e4105820a 0x1d3c2f785f10b96) (w 0x273446889dd0e42 0x26d42b6858d0e2a 0x167c3ef87cf0fae 0xe9c170412d8fca)))) (q (q (q (w 0x324c51087e28503 0xb5c3f382e50a82 0xbe450b833d0646 0x182a23bc13f0faa) (w 0xd43ee864d88a2 0xccc3d78039024e 0x260435986290c32 0x9441f2855b0742)) (q (w 0x118c139824d0492 0x17fc49a85bd0b76 0x1d744ba87270b9e 0x1d043a38749118a) (w 0x28141da85f10e7e 0x166c2ce83c10fd6 0x15542b6853f0b2e 0x1f543ef87cf0fae))) (q (q (w 0x40410f87e9027e 0x165c3f183fd0fa2 0x1d742e685371926 0x281462885f30e7e) (w 0xc9c14582d708ee 0x1f9c36282e50646 0xbe450b833d0fd2 0x2e7a01ac13f0faa)) (q (w 0x177c2f080870c32 0x17d45f585770fd6 0x1f7c3e787d70be6 0x87c3f3878f05ca) (w 0x4fc3ea821118a2 0x1eba01cc6c50fd2 0x13f41e087dd0bba 0x21c2c784e709da))))))) (q (q (q (q (q (q (w 0x4fc3ea87eb0b3e 0x1cfc4e6824d8fce 0x84410a87e50072 0xbe450b803503f6) (w 0x29ea01ac13f0faa 0xe624b849d0766 0x1eba128c5e112ad 0xe421dac19d09fa)) (q (w 0xbec01a43fd8956 0x11de15c8bb2806b 0x156e25b843311bd 0x4fc3ea835f030d) (w 0x181c2ad4035806a 0x18a605787ea8ab7 0x18a238ac00d1929 0x992460c03515d2))) (q (q (w 0x18a414d87e112f2 0x2636460813f0faa 0x1f9a4d1c59f13dd 0x23f42ac89a98ada) (w 0x90c4da85cd0e6a 0x72c0eb8ca30fc6 0x1f84502898d037e 0x230414587e9006a)) (q (w 0x72e09f87d50c52 0x279a121c1d10c51 0x17343ae874f09fa 0x4fc3ea866b0a6e) (w 0x1ebc50287eb0fd2 0x16f4124824c931b 0x167c3e885630ad6 0x17344da87e30fce)))) (q (q (q (w 0x1d5c4e6875d0e4e 0x15042cf86010e9e 0x328c121898d0fca 0xcf43f58a050fce) (w 0xa2c18e81cb067e 0x4fc3ea87e11182 0x2c520e5c32b0c52 0x1fa2121c5d50ada)) (q (w 0x72c19142499352 0x10f2126c13f0faa 0x1fac2cf8b6108ce 0x1c9c39f874f11c2) (w 0x173450587350eba 0x1f3c3eb87e5136a 0x93414587e90fbe 0x165a126c2490fce))) (q (q (w 0x314218ec34d0476 0x238418e8363173a 0x1cac392894711a2 0x14fc3f480350c0e) (w 0x9343f381cb0aaa 0x9cc3b6472b8fd6 0x1f441da85bd131b 0x165c61880870b3a)) (q (w 0xc740e5803506c6 0x14fc12687eb0e56 0x21e12487e70aaa 0x76c124c58105c1) (w 0x18a404387e3006a 0x33c6288938849b 0xb841dac629006a 0x17343ae873f03b6))))) (q (q (q (q (w 0xc8c145824d0a6e 0xd404387e30fce 0x1f5431481cb0fd2 0x1392043ca05027e) (w 0x10fc63e41cb8782 0x1cae0ed8c92849b 0x28143f4812d0fc6 0x328c5c885410fd6)) (q (w 0xc843f381fb0fc2 0x1f5431488c1010e 0x25e4140412d827e 0x74414d80350fc2) (w 0x1f5431488c1025a 0x1d745ca4281827e 0xed43d787dd0e7e 0xb8427384fd09da))) (q (q (w 0x28143f4817b020a 0x1f9c01a83630fd6 0x18a446081d10636 0xa0410d813f0faa) (w 0x41609681b1010e 0x1f7439f86d507f9 0x86c5028bc3076a 0x1f6429f878f0362)) (q (w 0xbfc0438c510d8e 0xa043e880db0fb6 0x1f841a1876d0fce 0x7d400985670fc6) (w 0xd417080b3020a 0x18a4460812d03a2 0xd63f4813f0faa 0xb7c17081d31945)))) (q (q (q (w 0x41621487e6810f 0x73a096c75113cd 0xe143ec41cf84fe 0xd409687e883a3) (w 0x1fac27e80490656 0x73a140c33f0f5e 0x12a42f74321842e 0x17321dacb3f1806)) (q (w 0x7c465044a98e5e 0x4c04341f18572 0x74c2b1856903ee 0x4fc0c387968d8f) (w 0x1d463d181bc8e5f 0x6f2460c8950379 0x714411493990ca 0x4fc40349a990ce))) (q (q (w 0x14e444249c182e2 0x4fc1a8881e9397 0x6fc0fd826493d3 0x2f4253823c9417) (w 0x31405c879c847b 0x207c102882e9443 0x2be6059849695eb 0xabe02482af0f2d)) (q (w 0x2bf60c581890ed1 0x24a258ac04102a9 0x4643d74929827e 0x4243db4b1f821e) (w 0x1f5405d883a96ef 0x2ec4124b9f8f2e 0x6f2510ca210f2a 0xf042c74bd39122)))))) (q (q (q (q (q (w 0x2efe5df865497d7 0x2fe641981c5114d 0xd8a605c13f0c11 0x4fc5894c2585ca) (w 0x5e41af87149627 0xb8a63ec0d50882 0xb8e06a82df159e 0xb524b4c96905c1)) (q (w 0xbc10642938526 0x2b3e09f83110626 0x6ba648c3ff0b61 0x32562a581e10556) (w 0xd2586c44b1619 0x7144514ca986aa 0x32ae12c892b105e 0x992656c59f1555))) (q (q (w 0x20e2657c32305ae 0x58a658c13f030e 0x1d2c5a34cb3809a 0x21ec20f842910be) (w 0x240648085f08e97 0x1aa265acadf0be1 0x17543004cb789ea 0x32ee1ec88709973)) (q (w 0x165c10a82ff0e31 0x954406471990ea 0x2cfc1b181e10506 0xaa461684ad033e) (w 0x17e42f88ae705ca 0x13b40fd812d0656 0x1674438877b0b2e 0x16f4218874b0866)))) (q (q (q (w 0x14dc3fa884f0b82 0x21fc43e856d10f2 0x2344304895b0e4e 0x32f643d80490ec2) (w 0x20ea5c9c42f1725 0xd8c151833f0622 0x30b4259819b167e 0x17dc2cb8ae703f6)) (q (w 0x1ef43a585bb0b3a 0x13b427e84f510e2 0x21e429b87f513ce 0x2ac44ba86550c46) (w 0x1ce40f282e504da 0x1d8446886090e4e 0x21ec2b6887f0092 0x1d2e65e884f10fa))) (q (q (w 0x2b9c25684b30d51 0xaa411381af0baa 0x2e4c39c81e50e96 0x1d8439388d1197a) (w 0x1fd4439884f0c12 0x12443e887b0ada 0xc74618474b90fe 0x6646464cbd842e)) (q (w 0x217c3bd8065191b 0x32fe2e084290866 0x23841728c651859 0x330643e856d0be2) (w 0x13f44388be10f79 0x16dc2ff4be189da 0x6640ca8c2317c2 0x251c65f82730ef6))))) (q (q (q (q (w 0x1d1c3a489750e4e 0x32a456f8cc10e82 0x21fc65e880d18a6 0x20ec303887d0ada) (w 0x21e443d874b027e 0xb3c41245b78a6e 0x1d2e0fd8bea8e8f 0x2fae03382670832)) (q (w 0x1dea660ccb510f9 0x16da661c85f17d6 0xac10745b78a72 0x32ee5578cba998b) (w 0x331e27c84f50d65 0x332610f81fb0699 0x962567cacf0622 0x2b0a662c255198a))) (q (q (w 0x13e465b4ac38966 0x332e02488e8996f 0x33360ed80cf05c1 0x1b1a65cc59f1971) (w 0x333e0eb8c930362 0x952668c0a908b1 0x1d2c1934cd38392 0x24a23a5c12709c2)) (q (w 0x2d5c12a4cd5837e 0x24f42b58cb496af 0x21f42db88770a6e 0x1dec0c287da996b) (w 0x324a66bc06700de 0x2b3a66cc56318ce 0x30ac2954acf852a 0x15ac66a85629857)))) (q (q (q (w 0x1a1443b85370e72 0x21f4665873f0caa 0x336e024887f0b6e 0x217c3bd828317d5) (w 0x336c4124beb8866 0x32d6665873f196a 0x334c0fd8b5b0b2d 0x15dc2bc8cb70cba)) (q (w 0x1ce466d86fb0dfa 0x256c29b88790a76 0x21f4665873f1816 0x21ec42788730b6e) (w 0x32d4406887f0092 0x8145ab85bc96b7 0x32d44068b5b0b3e 0x21dc29b8c0b12b6))) (q (q (w 0x21fc43d80490b6e 0x170a5abcccb0e42 0x180465b85eb0862 0x170e19785a90c0a) (w 0x2d6e17682e90c31 0x32d60eb85811499 0x167449989350c31 0x6fc12a81fb0b2e)) (q (w 0x256c65a880d0492 0x170c5ad88251816 0x21e429d86fb0dfa 0x14dc3fa8873109e) (w 0x21fc02485b710ee 0x1d3c390887d10f6 0x170e5ab82e51996 0x17ac0d78cb70ea5)))))))) (q (q (q (q (q (q (q (w 0x16f4218832f0af2 0x167c53a8cb91266 0x1c843a78b570b86 0x1fd4439884f1996) (w 0x21f443d887f0092 0x1d4c2d386a88b87 0x21f456f85f3095a 0x213c439887f196e)) (q (w 0x332c39f87390aee 0x1242db853b0df6 0x1ce643e887b10fe 0x10a42b58bab10bd) (w 0x23a43908a750b7a 0x16dc43b85370b3e 0x24d643d887f0092 0x20942de85a916b5))) (q (q (w 0x21cc2b182490ad6 0x16dc43b85370fea 0xb9443e887b10fe 0x9546648cc496af) (w 0x1c845ab81bf0cda 0x1bf440686651996 0x21e429d8739197a 0x14dc2e1883b126a)) (q (w 0x9222e1c0490b6e 0x9262b18c9303ee 0x158a49accb70bfd 0x1cfc660856b03b2) (w 0x16dc43b85371996 0xa9417e874696af 0xcac0cf81af06c6 0x1d4c3008c2d196e)))) (q (q (q (w 0x9cc2ea877b11de 0x6fc5ab880d04de 0x15ac2bb85790ac6 0x167c32a86851982) (w 0x1fd4439884f0e72 0x1242db88770a6e 0x9b443e887b10fe 0x332c3a7873f0b86)) (q (w 0x2d6c1138ace8e73 0x20ec32a88250c46 0x21cc1228cbd196a 0x12443b85370fea) (w 0x170c39c82e510fa 0x14ec37e866510f2 0x12cc2f746658b6e 0x279c2da8747996e))) (q (q (w 0x16743004acf9266 0x1e74567883b0e32 0x186441282a905e2 0x20341378b5b0baa) (w 0x14ec37d86fd0cca 0x1fd4439884f10f2 0x21ec43f85b70a6e 0x332c3a7873f10fa)) (q (w 0x170c39c81e505ca 0x2d0c20f8bea8ccb 0x1c5c43d859f14fa 0x1c66024887f0c12) (w 0x180465b82271811 0x7942bb85eb0ea6 0x1d4c29185ee8bd7 0x167c2f58a7d0baa))))) (q (q (q (q (w 0x1fd4439884f0cca 0x21f443d887f0092 0x1ce4665874f0e7e 0xbe404345c38b86) (w 0x85436380d512fe 0x21dc29b88750b2e 0x314c09f883b0b6e 0x19962e1880d1952)) (q (w 0x314c66088d3197d 0x1b1e2e1880d1952 0x17cc21784ad0d51 0x1d5439388d10b7e) (w 0x15dc65b85ff0eae 0x2b7c332859d0d8e 0x21cc4278cbd10fa 0x170c09f883b0a6e))) (q (q (w 0x16dc29d86fb10f2 0x30b43628c628d8f 0x17fc3aa88d10be6 0x9cc3bd819917c2) (w 0x1674654887f0d8e 0x203443e8adf0cca 0x20ec43c8cbd18a6 0x1b1e29b85c3027e)) (q (w 0x25d446887470bfd 0x213c65f87230e4a 0x14ec37d887f10e6 0x19942ce8ca90b6e) (w 0x314c406887d15be 0x4fc41d8879197a 0x158a332c5370b86 0x21dc332856b03b6)))) (q (q (q (w 0x21e465e8c530b6e 0x14dc2e1813f1076 0x32c19e80868ccb 0xbc40cc879d06c6) (w 0x9bc13986190ef6 0xb94332826d04e2 0x314c654887d0d8e 0x14ec65e86fd101a)) (q (w 0x1fd443a887310f2 0x20ec2db88770a6e 0x1dea065c5c3027e 0x65c0cc879d0cfe) (w 0x20ec30380af030e 0x1b146324665827e 0x217c55d87bc8d8f 0x16fc29784290312))) (q (q (w 0x1d5c3ac8727128e 0x1dec0cc8be10bfe 0x1b1c3ce8c230cfe 0x333c56f880d1952) (w 0x21dc29b88750cca 0x4fc41d86070b6e 0x32c2cf887d0b86 0x17542ad466590fe)) (q (w 0x6642adc79d0ef6 0x61c0bd8a5d032e 0x4fc41d8825015e 0x16e42f7467f90fa) (w 0x1d544a388d10a56 0x6645f085ff0eb2 0x9cc363877b1846 0x333c56f880d1952)))))) (q (q (q (q (q (w 0x32c2cf86650cfe 0x16dc43b853710ea 0x170c09f883b0c0e 0x32e43d887d10fe) (w 0x15a4649800f18cd 0x2cd2332c93d03ae 0x13f443887bd024e 0x1dea33fc4e709da)) (q (w 0x107c219841b00ce 0x124e56f84928e73 0x10623a3c1270f79 0x32ea0b4c59902d2) (w 0xf042c983270202 0x964022841a8eb3 0x274a469c1bf0abe 0x18c0ba493d80c2))) (q (q (w 0x16b61f585ac9577 0x1cfa567c4ef130d 0x75c5ff47118e22 0x2d5e1958362966b) (w 0x32c24987311561 0x1994412887d0092 0x2f8638b858c9757 0x30c42cf81fb0df1)) (q (w 0x2eac41d8cbd10f2 0x1be643f80490196 0x10a41be873910bd 0x1c9c47e85c115e6) (w 0x124304856d0196 0x13b4298473990fa 0x1ce437c88769757 0xc7439e88788df3)))) (q (q (q (w 0x324c3bd825d0866 0x21dc37c827f0506 0x1be643f80490e72 0x209239cc4ad1719) (w 0x2ac43988493166a 0x20ec065887d0092 0x1ce416e4b358ba6 0xa2c1488b3f03ae)) (q (w 0x124c2e68577104a 0x23442e085bf16ba 0x2ac43b087270e62 0x2cd43bd84330c12) (w 0x213c56f85d31076 0x21fc02480cb0fea 0x1c5c661473990fa 0x182420f84290866))) (q (q (w 0x1ce443c859f0e7a 0x14aa39cc87f0092 0x16fc60184ad09ea 0x246439389470b82) (w 0x1243fa884f0c12 0x1dec219887d10fe 0x9f44bf82a10506 0x1be429f873904fe)) (q (w 0x9941098c868df3 0x209414581d705ba 0x2ac439884930b9a 0x21d42e9883b15be) (w 0x9b443e80490196 0x185c66347398df2 0x213c66b8987166b 0xe2a5c6c7f510e6))))) (q (q (q (q (w 0x217c20786170d72 0xb3c1698093171a 0x6fc0eb8045104a 0xcc0fd826504ce) (w 0x16342dc85eb0aee 0x1c5c4ba87191542 0x2ac434287270d92 0x21e42cf86550c12)) (q (w 0x1fd4439884f0e72 0x21f443f80490196 0xe2e2aa86f904da 0x23f42ac81bf0d01) (w 0x21f42b680490c12 0x9b41c588770196 0x2c944c945eb8df2 0x1142f5885f1582))) (q (q (w 0x23f42ac81bf04d2 0x32c30487270d92 0x15b437c826d0092 0x14fc43e838b10ee) (w 0x243c38c45eb8716 0x21dc2b685eb10f2 0xe2e43e80490716 0x17bc17484ad167d)) (q (w 0x16f42188be50be2 0x20942b581dd0b82 0x213c12485631926 0x212124c87d0fea) (w 0x15ac3bd85610012 0x16fc2de841f0866 0x165c1a6859d0482 0x95412c81fb008a)))) (q (q (q (w 0x19bc43f8249037e 0x234430487270caa 0x1241c5880d0ec2 0xbf461185f28bd7) (w 0x14aa37cc2dd05ca 0x2d742bb8b3f095a 0x5a238cc5c10b7e 0xcac20f859d0eb2)) (q (w 0x19fc30187190bfe 0x19bc43f87f5109e 0x1b7c30487270caa 0x251c3b088d112ea) (w 0x2b7c2e6828f1232 0x2ac439884931076 0x21f41c5880d0092 0x13d460141698196))) (q (q (w 0x10a42e085bf0e32 0x213c147816910be 0x1824393887f0fea 0x24644a3876111a2) (w 0x12455887310b9a 0x5a6065887d15be 0x13b430182a50e31 0x234c51d841f10e2)) (q (w 0x1c9c43f87f5109e 0x24644a389750c12 0x6fc12c80450abe 0xa2c0b488250df2) (w 0x32c55887310b9a 0x21f43b088d115be 0x203402486550cde 0x32343ed44938716))))))) (q (q (q (q (q (q (w 0x217c02880570ef6 0x6fc12c80450926 0xa2c0b488250df2 0x32c2f58adf0b9a) (w 0x1cc432a866f10fa 0x20343b088d11562 0x2cfa2afc0490716 0x17bc15184ad0966)) (q (w 0x114a2f5c5b50be2 0x13b427a82a514aa 0x26c2f587530c02 0x9bc56f8bb90b9a) (w 0x25d4468855f04e2 0x213c55887610e62 0x12406587f510e6 0xe2c406887d10fe))) (q (q (w 0x12b42598b808137 0x157c56f8ae68abf 0x15b45c9804910e6 0x264a2afc87f10fa) (w 0x167412785950782 0x157c2148ac10b82 0x1b2447e8af30ab2 0x12406586090e4e)) (q (w 0x21f42b6838b101a 0x26c2afc53f10ee 0x29bc27e87bc8137 0x217a2f5c32b067e) (w 0x19fe20f842915ae 0x13b427e874710e1 0xc9c33f8a7d1856 0x20ec1e081fb0bd6)))) (q (q (q (w 0x251c6568aa10b1a 0x2ac448c871712ea 0x124065859f0c12 0xe2c406887d10fe) (w 0x217c49e877a8bd7 0x19fe20f84290866 0xc7412481fb02d9 0x21e404d826d10fe)) (q (w 0x1c9c32a866f0bd6 0x20343b088d10c12 0x1f6a0b6c0490716 0x6fc12c805701aa) (w 0x209414586f905be 0x124c0b4885f0b9a 0x15e42bb8be502da 0x213c33f85c10b7e))) (q (q (w 0x21f443f80cb0fea 0x21e404d835d04da 0x1c9c32a866f0bd6 0x234455887310c12) (w 0x1241c5880d0ec2 0x26e2f588790abe 0x9a20b4c06d1431 0x21ea0b6c71503aa)) (q (w 0x9f4650409b8136 0x26fc29f85d30642 0x85c65e8279030e 0x9e60c48b628493) (w 0xe2e09181930881 0x2b7c13c84938f7a 0x32a4363879d1846 0x20ec124880d18a6))))) (q (q (q (q (w 0x9e643e809b027e 0x1dec3de8c230dfd 0x5ec0cc8193032e 0x4fc41d80af030e) (w 0x23440df86f88abf 0x21dc3aa828b0486 0x2b7c33286010952 0x157c2cf80cb0a82)) (q (w 0x21ec43e827910f2 0x62449f42438136 0x1e7461184930953 0x90c4068ca90d8e) (w 0x9e443c859f0abe 0x4fc41d887b10fa 0x156c43e42438136 0x6640cb8a5d10f6))) (q (q (w 0x2094057818702f6 0x21fc04d813f1076 0x321c0ea82dc84f3 0x20ec43a83230422) (w 0x90c195809b027e 0x2f82249c27910fe 0x1734618873503f6 0xa2c14d8adf12f2)) (q (w 0x21f443c859f0926 0x32c43a824910f6 0x21fc04d813f1076 0xb8c13c449384f2) (w 0x26c249880d1952 0xd0c0cc836285c7 0x24842f9877b05ca 0x1cdc3ae89470e7e)))) (q (q (q (w 0xb8c1458adf0b9a 0x1e74616887b10fa 0x124c4068ca90d8e 0x21fc121832b04f2) (w 0x26c09f86071076 0x182a065c8750196 0x2cc4de4243822a 0xb8e08387bc84f3)) (q (w 0x124e2cf8be11815 0x6ba2adcaed0ca9 0x10cc5d5455f996e 0x10cc27e89868bd7) (w 0xea4355467f8092 0xfa4013846d011a 0x58429785310c06 0x1d3c09e813b02c6))) (q (q (w 0x1a3431e8621128e 0x41c27e83130d2a 0x9e289813f0662 0x23ba046c4ef17dd) (w 0x16fa09dc049185a 0x4fc4cb413d8866 0x11b614a8b1287d3 0x2b3a289c64b1639)) (q (w 0x704167463d827e 0x57c16a464b85da 0x444121469584b6 0xcbc0e086130487) (w 0xc64188828d0d2a 0x195431186850cde 0x2fc305428d827e 0x80c0e087048d8f)))))) (q (q (q (q (q (w 0x12cc29546f983fa 0x4fc10289b28dff 0x1c661388be48e0b 0x6bc29d85d90b99) (w 0x14c30a47358df6 0x1ce651087da8e6f 0x8ee117823b0b31 0x102a3a3c2050621)) (q (w 0x1acc1e88381084a 0xe9c52643818d82 0x1d5629c84928817 0x16423acc0510819) (w 0x1e7629c8ab10e26 0xb823fac13f11d1 0x96c0b281bf0166 0x3ae0758082901b))) (q (q (w 0x222a412c5d50f99 0x14ca43ac8b509da 0x10ac43648d391ce 0x239e2978531094a) (w 0x486308863b0241 0x243e1b283690911 0x6fc127826902e1 0x28aa127c26d008a)) (q (w 0xdf420b492180da 0x31455f86a6932f 0x26fe21988b29367 0x2d2a52ac4ed0c05) (w 0x1b41354a5d8896 0x14bc2528788957f 0x321453448e791ce 0x320c5344acf8f96)))) (q (q (q (w 0x239c56784fd116a 0x1de4214878691cf 0xd4c41a4a3d947a 0x261a057c0af0c52) (w 0xa6420946298866 0x13c4de4a6989fa 0x13b42158860959f 0x2c02576c52f0a66)) (q (w 0x31d43e94b0189da 0x288405e878e9627 0x2b2c4304b2588fa 0x2ec02b81649697) (w 0x2e36026825896c7 0x31da4b6c1c512d9 0x30d4228846107c2 0xea448984d109a6))) (q (q (w 0x261c32a8a930dbe 0x2eae08484ef1562 0x216c44d88010f96 0x202c5c7881497d7) (w 0x1bcc5604b8f901e 0x2c1421d4c098876 0x6dc14e4b058852 0x314e27688889847)) (q (w 0x318e3c584ed0ef9 0x1aca55ccab90fd5 0x2bba27bc4fb09ee 0x151c2f744fb8232) (w 0x3144134c678a96 0xf9c38e4c7590e2 0x134a301c5ff0c06 0x2ac44c386df07c2))))) (q (q (q (q (w 0xb94548471d89d6 0x321e24f80fc98ef 0x207a646cacb1069 0x2cc5774cb58232) (w 0x32fe05380f69977 0x31a50eca1d1159 0x19b412d40c78c66 0x19b64fc82d48c67)) (q (w 0x47e308863b023d 0x109437f463b8132 0x21b42528c108dff 0x21a42cf886a93f3) (w 0xa5422585d09983 0x225c42c89569987 0x1d3c4f349578ffe 0x13b4443468d8d1a))) (q (q (w 0x2abc19c4cc9915e 0x25de4bb82f6999f 0x1aaa271c4e709c5 0xf2c26a4cd78886) (w 0x8bc0de4cdb822e 0x337e0bf87b699bb 0x2122670c1c518fd 0x338e42188471866)) (q (w 0x33960bf81850ed5 0x1ab24c6c98d0fcd 0x22d43e587e9020e 0x6143ba46ad9092) (w 0x31ee63d87ea99cf 0x33a642382051155 0x33ae42589270fd5 0x33b60d981b70511)))) (q (q (q (w 0x275667289d50ed9 0x339641c80570fa9 0x1de2541ca83108d 0x2702677c86b04e6) (w 0x283c0cb818713d2 0x33ce2a881bc99e3 0x20ea67ac17f1551 0x14e455542e385c6)) (q (w 0x33de56588269557 0x60c3b482850ea1 0x5fc3c64cf9830a 0x6243d74cfb8306) (w 0x6f267eccfb0f1e 0x10a44724cff9132 0xe1445248e596c6 0x1e6c25b886c96c7))) (q (q (w 0x340e21488f49a03 0x341644581191091 0x1da2683c8830379 0x34042158789096e) (w 0x6f2684c52f0a62 0x6343b547818f02 0x22d257ecafd0f1a 0x1e5a685c7ad096e)) (q (w 0x13f43e54a6594ca 0x1eec27e886e9a1b 0x14bc2768c829a1f 0x13f43e44d118a66) (w 0x13b46854d139166 0x129c43f4d159a12 0x343445a4d178f5a 0x344668a8d109a1b))))))))) (q (q (q (q (q (q (q (q (w 0x32ce3bd8cb30fb5 0x40409381630fb9 0x340421488cc9a2b 0x1e3a68cc52f0a62) (w 0x1da268dc185031a 0x347668d876d0306 0x347e43080510ef9 0x2a4a690ccc110dd)) (q (w 0x6243dd4d23988e 0x13b43d64d258f36 0x349e631818d0f3e 0x1d6e6168a3d0eb6) (w 0x34a63d481890f91 0x1032692cd2516b2 0x347e26988611a3e 0x22343fb82991111))) (q (q (w 0x2146428888b0f7e 0x2cd20e4c1df0391 0x2bbc21880530222 0x1fcc431886b137a) (w 0x32a44744d2b909a 0xa141b14d2d8dd6 0x2b72698c19d1a5f 0x2b763b08aef12ce)) (q (w 0x259c48d4d338176 0x16fa48dc761137a 0x17ba69ac5c11806 0x1d8446887530b66) (w 0x21bc47288b29a6f 0x107c48d48e58306 0xd14683491b91ea 0x28f44694d39868e)))) (q (q (q (w 0x112269dcca90cce 0x318c664888904e6 0x139c699444989da 0x34ce25381831526) (w 0x231c2538b4b11c9 0x34ca472c0bb0306 0x246c4724b4b9952 0x129c0c18ca91696)) (q (w 0x9cc48648e58176 0x2bb2486c04d0866 0x3444631888d14be 0x33ac446491b9a12) (w 0x2d2e1a38d3095db 0x14bc6318449137d 0x46444644498a66 0x1d3424d49bf9096))) (q (q (w 0x34460068c0c99d7 0x1dd2698c0611819 0x584026877d0232 0x41c21b4d3382ca) (w 0x2a444bd443789fa 0x1ab44564d3d9306 0x34fe2148d128d5b 0x34f64bd84b71a79)) (q (w 0x226c45a80270f95 0x3506424885b1002 0x343a6a1ca911165 0x351629785330852) (w 0x33aa6a3ca9110dd 0x1f12675c3971796 0x22ba6a4c82511c2 0x21aa6a5c84b040a))))) (q (q (q (q (w 0x34ac4374d4d918e 0x34ae6a684291072 0x14ca6a7c3b90835 0x32a4696852f1a56) (w 0x34b60088c929a57 0x22c2568c3d915a1 0x229c4568a1d0eaa 0x26a3aac849116a)) (q (w 0x23946548a1d81b6 0x182c21289809aa3 0x1ffc44b886b09ea 0x354e1f288b310b2) (w 0x1fcc4268b3510dd 0x354c214843110c6 0x2354546845a966b 0xbc0b148d588de))) (q (q (w 0x15546754d5384b6 0x22c4681886c99d7 0x18843378d529aab 0x354e02989190caa) (w 0x4541708c771095 0x14c6a98163037e 0x2a4c05a8621166a 0x3554695891911ea)) (q (w 0x1a1a63bc1831952 0x107c343cba50d22 0x32a40c18c7711ea 0x545d24c779aa2) (w 0x354463b849f0936 0x31de4728ca90136 0x2aaa3a1c1b30e85 0x1e1c3c587750b3e)))) (q (q (q (w 0x8641a64aab8f0a 0x3546463886c9a57 0x217c02b842911a5 0xeec2b2485f90f6) (w 0xc9416b839d1706 0x15966a3886c85af 0x1582469c1db05c1 0x340c49c4d478a9e)) (q (w 0x350c458493999fe 0x2e442a082d69aab 0x1bdc48981630202 0x15c6aa84290a66) (w 0xbe41ad8d3d0aca 0x26c06d88d305ca 0x60c4728c771952 0x126c46a854085af))) (q (q (w 0x26c1cb8ceb155a 0x37c65482d7143a 0x36c42f42d791ca 0x23940c18ca90166) (w 0x2d44638d0e90bf 0x354c51e8b351696 0x6fc49c88f51526 0x60c57482e10536)) (q (w 0x15946818d5491ab 0x32a442f88d505ca 0x22422b2cc770306 0x25ec6518c9f11c2) (w 0x238242fc29b19fe 0x1e2447c87871896 0x327c573889091ab 0xa6c67f897b1946)))))) (q (q (q (q (q (w 0x36c68882e09273 0x287657489390372 0x10cc39f852111a9 0x355447a88e9083e) (w 0x159404d8a1d05ca 0x23940c18ca905ae 0x6741b142d798ee 0x23cc6a24565867e)) (q (w 0x34ec14385651a9a 0x36c04348f39952 0x287617d81b50362 0x6c447980b312d1) (w 0x31dc16b82fb036a 0x159463548f38306 0x106c46a8491050e 0x1cfc0808045009a))) (q (q (w 0x23a457789bd083e 0xbec05988f51526 0x26c50e88f312d2 0xb5c0d881b505f6) (w 0x31dc47281831952 0xf8401886aa85af 0x126c1be8411081e 0x15c05980b502c6)) (q (w 0x127c0c18d011aa2 0x37c61684b5095e 0x12dc44d880110b6 0x23ce5d68c2c91cb) (w 0x126a50ec3970935 0x1b2c47280db0732 0x32a461689190c42 0xb5e16b849f01be)))) (q (q (q (w 0x2182472c8e91289 0x58402b8ce50232 0x23924a2cca902ca 0x2a6c3ba4b358ada) (w 0x2a6e4248843108e 0x242a635c26d0b81 0x2c3c41e4c77872e 0x180419781ae961f)) (q (w 0x13d43a78cb7167e 0x23a417982f10862 0x281454888f51526 0x1fac3ef87cf0fae) (w 0x6ba688c7e9096e 0x32a46884d3b84de 0x34dc2954d118fce 0x16fa69bc919128e))) (q (q (w 0x34dc27a8527167e 0x30fc2bb836304da 0x1c8439f87430bde 0x23a417282f305e2) (w 0x1f5c6548a051522 0x1fa425b87eb0f9e 0x34440bd8cfd0fce 0x1d0e06f82d70faa)) (q (w 0x1f8c688ca0515cd 0x1fa425b87e70e86 0x334a3a1c2d71952 0x180432d826f0446) (w 0x13d465b8b3f035e 0xbc4337874f0862 0x23a447a8a9305e6 0x1fa45028a910caa))))) (q (q (q (q (w 0x32a41608c510fce 0x1f7c3e787d701be 0xbce2aa82d70fd6 0x1db41b183430ca5) (w 0x5ec67e8d1b067e 0xb5c3f080df05e6 0x34443f442f38e86 0xbcc3f18c4d0fce)) (q (w 0x2a42179c2d71952 0x1fa425b82e51952 0xb5e16b87eb05e6 0x13428482731311) (w 0x225c01387c885e7 0x22cc42388590ffe 0xb8414581bf05e6 0x9e6026827905be))) (q (q (w 0xb8e65482e31965 0x24cc148859f0e69 0x1a240d6c2f5035a 0x17bc2bb8579196e) (w 0x34dc39f874f0e62 0x175454888e91562 0x1e5c3d687a90f56 0xbce3d087910f32)) (q (w 0x1ec0808cbb01ed 0x3272329c155029e 0xd141a38ca119e6 0x155466682f28e87) (w 0x1f5e1608ca905ae 0x1e2c62584fd1a6d 0x9e613c876b0f0e 0x275413c8d0d1525)))) (q (q (q (w 0xa4439a42799952 0x614026880c8523 0x32a456386ac901b 0x1f5c24f88f28d5b) (w 0x343431487888faf 0x33343eb46299162 0x3ec23989b88faf 0x23ce0698ba9092e)) (q (w 0x290a4c4c26d06c5 0x290e3d489b98ada 0x1da43d288e90e42 0x2b1e16b8ca90f56) (w 0x3504252894d0135 0x26e24f8ae90516 0xd8c144822f0639 0x6c469547438e86))) (q (q (w 0x9e40cd8c4d8e86 0x9143eb853f158e 0xb8c252862884f3 0x2032171cca913aa) (w 0x12941a6878903f6 0x66c3a180cb0362 0x9e424f894d05c6 0x246432a86210cde)) (q (w 0x2b1c65482450a7e 0x247c67a42798fae 0x1e8467d878d004e 0x3272013c7990f22) (w 0x17c4256843d0b3a 0x14fc2b685d515ce 0x18840138b4b0f52 0x2464390873f0e9e))))))) (q (q (q (q (q (q (w 0x1eb43d587a511d2 0x1e843c887990f2e 0x1f5c16b8ca9048a 0x5fc6a0402784f2) (w 0xa7c57442e38f96 0xd8c10c831c8e87 0x2ba43a181b7056a 0x914013819f0a7e)) (q (w 0x1ea2013c2790fae 0x1e9410285390926 0xb5c3cb87ad0f4e 0x1e0a13cc7d7004e) (w 0x210c45488a3121a 0x167c29e490d914a 0x247e3c587850f0e 0x2b1e4dc8ce91019))) (q (q (w 0x22a445184370f89 0x194a21bc8a51086 0x2d8453a84e70a4e 0x1c8445288a91146) (w 0x32ce13688e90e9e 0x127c252894d0195 0x194e5fa8652929b 0x2fd64558ca50c19)) (q (w 0x19bc495815b0631 0x22bc6a5884b0caa 0x194c5fa88e10baa 0x9b41448cb3129a) (w 0xd1405383630eaa 0x2ba43a1828b036e 0x23a439f819b048a 0x2aaa329cab10e62)))) (q (q (q (w 0x228a486c90d158e 0x2b1e45288a91972 0x1c0c2b685c511c1 0x1716474873f0ec2) (w 0x32dc151868905e9 0x22cc6a18bf513ce 0x121424383830b8a 0x2ea405980cb121e)) (q (w 0x1b6c3a782c105be 0x319c55887311232 0x2b1c14f88e90e7e 0xd8c1958755129a) (w 0x77462481bf03d6 0x23a43a786530366 0xb5c65482450336 0xa7e13c87d7004e))) (q (q (w 0x188433787131219 0x246432a8ab10e42 0x9c65486ad11d2 0x21fa151c29f0fae) (w 0x13f405980d315ba 0x2a4c6a4868709ce 0xb8c04d8d451a46 0x1cfc3758ae90516)) (q (w 0x14a46a4409b91d2 0x170420f809b02fe 0x1cfc3988bf50ada 0x9b44748ab10e42) (w 0xad41b182e3086e 0x67c57487430516 0x32a413c829f0546 0x2b9a013c7d7004e))))) (q (q (q (q (w 0x1fa450287e7129a 0x1f8c65482d70f1e 0x2cfa013c0270fae 0x4b43008cb70522) (w 0x1cc4474874f0baa 0x2cfc49a409b9562 0x167c04d4279835e 0x15e413c832d1266)) (q (w 0x1cfc3a785f10ada 0x2a4447484ad0966 0xb9465485d50f52 0x1eac3cc87910f42) (w 0xbec17c8751043e 0x9c17e87970f5a 0x9cc583402785ae 0x2aa455287be8137))) (q (q (w 0xa464dc87e884f3 0x1d4a14fc2d70f55 0xbf466642a38b3e 0x1e22171c29f056b) (w 0xb841a181bf171a 0xd8c13680cf15d2 0x227417e833f0336 0x1aec10383cc85eb)) (q (w 0x167c4c08aa10b1a 0x32c45684a10a72 0x10bc43688f31786 0x222c0cf849f0752) (w 0x18a454989870876 0x1c4c17a8d0d17d6 0x195455886eb0cde 0x226c453853f11d2)))) (q (q (q (w 0xb8c45888b510b6 0x9c654829f05fa 0xa7e3398564840f 0xbf444e87cb0f12) (w 0x81c0bf81850f56 0x54a103c02705ae 0x17ac4068d1503f6 0xb72171cca9009a)) (q (w 0x2d2c1a180870022 0xb8c3b4856505eb 0x113c09042e38f46 0x36c02985c30896) (w 0x26f457785cd0b9e 0x21c16e80b30516 0xc1c17181b103a6 0x4cc3cc87a30f22))) (q (q (w 0x246431088e90dd6 0x2ac439886550cde 0xb5c3d48ca9004e 0xf644ac40878baa) (w 0x107c61687a71a32 0x2a4c151879f0dd6 0x17545d588e9130e 0x1ea4043878d09fa)) (q (w 0x1e443d082071952 0x21e16b87ad0f32 0x1c844dc829f0ed1 0x1e8c0138ca911d2) (w 0x74e16b87a90f4a 0x16743d386971a31 0x1d4c151879f0dd6 0x14fc2ea8bab11d2)))))) (q (q (q (q (q (w 0x1ea40e9878d09fa 0x1e841038ca9010e 0xb5c3d687990f22 0xa7e24f8bac810f) (w 0x175409dca910276 0xb943d682071952 0x2402171c2d7010e 0x1e942b683838baa)) (q (w 0x21c17287a905c6 0xb5c3d682071952 0xcfc17a8362810f 0xb8c172813a85c7) (w 0x1da43d687a30baa 0x4ee67d817b030a 0x15b40e982e50705 0x33ec3d4813b0f4a))) (q (q (w 0xb5c65487ad010e 0x1f0a043c207004e 0xad4043413b89fa 0x6f409d8b6083a7) (w 0x4ee4c18cff1182 0x13417ac91f0f05 0x6f21c1c10102c6 0x10cc68944378f86)) (q (w 0x1cfc54988f511aa 0x19fc43f45c391d2 0x12943bd887b0f7a 0xfec5d845c58b86) (w 0xa22329c37707ae 0xd8a33fc31d042a 0x1c1a356c33f0336 0x17142e180d3093e)))) (q (q (q (w 0xbf433f86ad0b8b 0x54a35dc2ff0a7e 0xa240dc822f0706 0x91417e86ad04da) (w 0x23a439082fd0b8a 0x74c35d89190c42 0x32a40138207010e 0x23e453a4153848a)) (q (w 0x21c17f81528513 0x33c00e8c8682a7 0x67c17e8b4b10be 0x129447985b68707) (w 0x217c44885cd093e 0xbf41428343193e 0x16de14d828b033e 0xd8c19e831b0699))) (q (q (w 0x14fc17e83830b6e 0x1834448431b833e 0x2d2c1a18c9f1182 0xd0e14d828b0aca) (w 0x4ec2db833d06c5 0x2ba414d831b0686 0x54c17f819f05fa 0x2ac439f874f0e62)) (q (w 0x32a4013808711d2 0x34ba09dc20703a6 0xbfc33f4153867a 0xad429f8783123e) (w 0x1ab413688e90e42 0x61417e8ca913aa 0x9c10380870276 0x1c8463542b5848a))))) (q (q (q (q (w 0x14a4474856d0aca 0x24e467f88910f86 0x32a4574829b1946 0xbfc013817b02a6) (w 0x4ec0bf82b503a6 0x21e103808705fa 0x4ee3c4813d1161 0x1c844dc8ccd0fc5)) (q (w 0x1db43f387e911d2 0xb5c3c782fd1952 0xa04387413d810e 0x4f417e87e1033e) (w 0xb5c01380870f1e 0x320c27e8c84804f 0x4f606a8686810f 0x54e549808711e9))) (q (q (w 0x342468584fd14b1 0x23a43758afd02a6 0x1ea4253887a82a7 0x1dac21987c883a7) (w 0xad65378888840f 0xb5e20f841b1479 0x23d217fcc4310f1 0x20ea18dca3d0eb6)) (q (w 0x22ca1a1c797094e 0x1ef21c1c78b17ee 0x1da22dbc78d094e 0x22ca2e2c4b71372) (w 0x81a33fc78b0136 0x1a1e54988f509fa 0x19fa35dc1931899 0x317233fc8b307e6)))) (q (q (q (w 0x2e9c013470f81b2 0xe0e34383828e87 0x14cc20f813d1479 0x290c179413d804e) (w 0x2aac3c142f3831a 0x1d54616813d05e6 0xb040c986bb0e1e 0x1c5c393853f004e)) (q (w 0x1d0c47486eb0c12 0x1714466413d848a 0x2bf42e186291192 0x1d0c3048727027a) (w 0x15b45d38842827b 0x2124532818d0136 0x4fc3cb8775108e 0x2cda04dc027027a))) (q (q (w 0xbce0cc813d81aa 0x2a4a04dc0270136 0x319404d45c39a4a 0x2a6c3cb409b804e) (w 0xabe15788488b8b 0x2bf461686870cfd 0x1edc2ea88da8c53 0x4fc3cb884b1092)) (q (w 0x1a1e1af809a8cff 0x1a4606c869102ed 0x28d40b981250635 0x171409f862901aa) (w 0x1a1c3a18691185a 0x26c17e82e5004e 0x4fc528867e8137 0x9c179809a8637)))))))) (q (q (q (q (q (q (w 0x25ec64f834a8137 0x90464842f38ea2 0x17160d08c948483 0xc4a314c2c11649) (w 0x4fc18a4313827e 0xc4609f8310862b 0x19421abc13f06ad 0x4fc37a4651827e)) (q (w 0x1a1e09f892a8cff 0x30ea28dc51b0cd1 0x143404646698a2e 0x146628c8cda811b) (w 0x17aa348c5111585 0x68c5db45eb8a1a 0x1bd60c488da8d77 0x16aa1a7c18d069d))) (q (q (w 0x14744c545ab8a92 0x16b62a485ac8a3b 0x26ca37cc1a50df1 0xd444b6474386a6) (w 0xc6609f83188eab 0x8f23adc13f1955 0x147c463423d8a1e 0x156e09f855a8f47)) (q (w 0x19b236cc50d0db1 0x147c289466d86a2 0x143e28788e68a27 0x1a5228fc13f0d69) (w 0x2204428469586aa 0x1f5e0cb89408f7b 0x33c23f0c1931579 0x4fc50d46078c0e)))) (q (q (q (w 0x192e1a8864a901b 0x2c2a37fc5110dfd 0x145c503485186a6 0x1d1e09f87468a2f) (w 0x1e8a286c50d1601 0x14441c047a386aa 0x14464fc886e8703 0x229242fcc7d004d)) (q (w 0x2e6a463c8b117ea 0x279422c847106ee 0x14bc60287bc919b 0x5ec0658c2d0706) (w 0x311c08081970332 0x64c04d885f0252 0x3294543485f804e 0x23563d488b110f6))) (q (q (w 0x317246dc44b0195 0x239e013885f01aa 0x2aca474c1290881 0x1ef4220810111b6) (w 0x30b42248383188e 0xb64192438395fa 0xb66091833f02e6 0x23a447382fd0706)) (q (w 0x4f4013809b10be 0xdea1c1c85f004e 0x16742d785bb077e 0xf040dc82150b32) (w 0xc0078d1f05e6 0x28f421c815311aa 0x1c9c468847b02ee 0x35451a899d0dba))))) (q (q (q (q (w 0x1bc4377845d015a 0x110429781010dd6 0xb6457e8c470a0e 0x30b425f82fb05ca) (w 0x239c17c855305fa 0xe0c013885f11d2 0x9c42f813d0136 0x4f638a8930815b)) (q (w 0x4f406c812917a9 0x9c1af80d905c2 0x26c62780ad0136 0x9e01380ad01b2) (w 0x1e5a04dc56d160d 0x2222056c775031a 0x22143be888b1372 0x1b7c398858681b3))) (q (q (w 0x54e0e887e2827b 0x81467482730f09 0xb6620f851483a3 0xbce4728a9107e5) (w 0x1f34026817d1869 0x32a43f5878b111a 0xe0e19f8bf282fb 0xefe676834506c5)) (q (w 0x203a21cc23f0699 0x22421fec6d507fa 0x326445088991346 0x350a224c28b1946) (w 0x112444a42f385e6 0x26c3ba44499946 0x26e09f88471086 0x1c4223dc4a51075)))) (q (q (q (w 0x19da25fc59f0a72 0x175445745078002 0xe145e188388a2b 0x1b541c88487107a) (w 0x12ac2ea88e10e7e 0x212c4238843173e 0x14fc42487971076 0xcf410b834c8aa7)) (q (w 0x16be252887e8b0f 0xa2c4628b1b05b9 0xaa435d46778e42 0x18042f881e10066) (w 0x23442ac858b0b1a 0x1c9446289cd12ea 0x17542de87210e46 0x205c2b6859f0a72))) (q (q (w 0x204440d881d102a 0x9cc3c147119032 0x15b45e94723914a 0x1c9667f8c9f0be2) (w 0x14f241dc37d1655 0x15b42cf89ef0cee 0x211442185d50a72 0x14f609f884b108e)) (q (w 0x15641d286b9070d 0x14e447f8acf134a 0x22ac4528787108e 0x2bbc3b0870310b2) (w 0x217e2198c628cef 0x17c42e087190b75 0x1c662b688bb117a 0x2a1467581ef1a59)))))) (q (q (q (q (w 0x9fc20541ef978a 0x9c40e487f85f6 0x1f8c01a8ae69143 0xc4245dc7e70fd2) (w 0x99245ec32b03f6 0x12944bd421d843a 0x129443d48d592fe 0x11ec42448db9162)) (q (w 0x9b4141809a88f7 0x10ec4a785168137 0x2862473c10f09de 0x257c59848f3837e) (w 0x1d2421989470ee2 0x15b42ea85ef0ece 0x270c40d88151032 0x24060bd88a1004e))) (q (q (w 0x2bdc3b384fd16c9 0x13f416d490d82f6 0x6740cf87b30f26 0x167c48684330ee2) (w 0x206440b856d0baa 0x20443f68809102a 0x2284013881b02e2 0x8544b442db82f6)) (q (w 0x16743c9859701a6 0x5ec3b3890d096e 0x167640c881306be 0x10cc40585210ee1) (w 0x17542ce841f0852 0x206c40a88190ada 0x14fc48082db004e 0x266c3d942db9142)))) (q (q (w 0x5ec0c98c9b14ae 0x206440487ed1022 0x17f627e85fc8b3b 0x15ac1be81db0acd) (w 0x1e4c2198767176a 0x1ecc0ce819b0ee2 0x17542ce87d10bfa 0x20443f688091032)) (w 0x9c4e1881b02e2 0xb6c0bd88a10196 0x3b7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(13,3122240455364105195389349438561857214248787978),(17,7969898751338826875028),(19,12281692207),(26,10603716638),(27,12215115830),(28,8412710711340798935190),(33,111611974221965),(36,95),(58,3167086949730206889318536343312767618132377617),(67,927827294809727057),(70,1558295504352665629),(77,4665414776035922782330507458240544),(86,837753103238774817),(87,12215107647),(99,14462634693044667080722),(101,1753174),(108,13577839586020957044783),(117,537328847096122237376208683148),(129,15089733908563597959195),(130,86866855059486),(143,163425615864568328805763137546),(144,222849156487367541195838472202),(150,4612231005665520762940),(157,1657403835763490864),(158,1032479775975996668371545055314),(159,516155),(166,66498447071048940483936400),(169,8486430102296889712670),(180,1053956124741853350),(182,101167352119471),(184,95663820357678),(190,86446239594516636052193327),(195,102816552321087),(199,716158662750707862),(200,14631510227),(202,10671562897),(214,2476797177598539945268245591536578039607176834707651575832),(215,14905419600110310195234),(225,13208413748962376736809),(227,1324114368627277863),(228,1324114369164222503),(229,120410617364555),(231,127005338452137),(232,70729023284802011896602667),(233,117657945636953),(237,7896048737294998577246),(247,127008761372879),(248,8375664084311025746090),(249,7933032294136094572686),(259,85771571306524),(261,19949416053143706691321866),(262,10994736874783114616842),(263,10994736881380184383498),(270,8633913992795529773222),(276,4103505916690493054526937070523963172245274690),(278,15504023778),(282,101167352111263),(285,129206173704365),(286,27808651550415037894230041),(288,1941645),(289,14351864159359312584731),(292,129205167054911),(294,120406858768467),(295,423372453121941519),(296,170161290407195015609613930756355599433762),(316,708167594684214036332414230550),(320,103916399476766),(324,911193387461893028814661664816),(326,170157800717126471842226497721177003540511),(328,111227005084636562187337745),(329,93694038682141518159069203),(332,480499473734250616438069772547065448251421),(335,127008022913113),(337,37783212016547850399481918),(343,6862873393145009618976),(344,127243722429311588778786836),(346,114855996206814692429742140),(348,102816753819818),(351,279807093823638639888784769041),(363,108861315989585),(364,124829228241638177446223953),(365,8486344547653704228958),(369,571997213821474767381214765201),(377,8486047261144258166840),(378,111229809516679467396104208),(383,1053959970750283865),(386,129205167055009),(388,97317450596494),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,100063947694134),(396,423370803921633306),(397,837755302798942264),(398,129207784317098),(400,1058472918575866025),(417,963872585039945786),(421,36574286102333437243555865),(422,129207784276138),(423,36573843321928873058443281),(427,1801474489188728862),(428,128108541436054),(439,14499591248083033849922),(448,555396320233986056471557229193251877568522),(449,120409073991837),(451,1468220762757857351),(452,1468229558850879559),(453,12550660253),(454,968388282987126926),(456,1540281106246066198),(467,11812593815),(472,8412701699742960402574),(474,4192710258614144095408718211193115768867061794),(476,15638077608),(477,15638143161),(479,6789217066325919375504),(481,247615514018881117783834509330),(486,12175256455500821782538),(487,12175328513094859710474),(488,12175328519691929477130),(500,1414163272303042586),(504,129207784546474),(505,126452159619177),(509,129207784677578),(510,1022604365326905025394376908822),(517,1040432681274704047),(521,12987016785231180177425),(522,1040450824827379878),(538,15975159617400802197518),(539,810742502202245148),(540,1067482319471222954),(541,1585329197416046624),(542,34714767393885933500583382057903757640672481845282),(544,10738720922),(548,4746653356196596535683904586063920),(553,12470404365078758055954),(566,423371354281533466),(571,846779546699481258),(573,117660227149882),(581,8412692696942356586638),(585,37783101309056862575353898),(596,37782916756028488824365081),(607,13909408043660011692074),(608,819754100107386934),(609,119854888558682),(615,27808651527897041032445978),(620,14832787611),(625,986403780672307293),(635,15052993575241854238749),(637,28413114347620815381717014),(640,1026942225773822109),(641,127008090284191),(643,163425616602537183590800834570),(644,12987016786332369551377),(645,121510196510876),(646,563013731203137596),(647,12987435655186334015520),(648,1693466716569002062),(649,2914864804417272758289),(650,128650981580906),(651,12765628834750780792858),(652,12765628834200420605963),(653,12322888959833724805134),(654,26296202859679909463449614),(655,2535581001504915419743010295242766),(656,118211460325521),(662,101716369547318),(666,26599578125317124093378585),(669,194620672491619),(670,579425458483203368195159744560),(671,1884387),(672,1917155),(681,581901339594800790330132906042),(685,423371354281426970),(687,2535548816574497813501294384840738),(690,842274297200484497),(698,10551929453568162258958),(702,13282160193960348811304),(703,13282196222757367775272),(704,127008760971415),(705,15638003880),(707,1058470169931112623),(708,1860045476888920106),(725,277331515939597768003812868140),(726,307042076882487431396084695084),(727,117656066662489),(728,15906472108),(731,963856092365529116),(737,62265435778903226459029566),(738,1819518574713471015),(745,129205167063215),(750,990912328102273181),(754,112443752373287389384835154),(755,703177750965524787600633831443),(757,12987070839973459787793),(766,170161290326065380217764492931660857475101),(769,517249969260297448407461202620828797698114),(771,100067236323391),(772,28454928446),(773,1751936541212688394),(774,1666395640982986802),(775,1769950939722170378),(776,1787965338231652362),(777,14315123789751604543522),(778,1823994135250616330),(779,1842008533760098314),(780,15089887040847405711394),(781,1058470171944501402),(782,14832845011),(783,1914089222441615402),(784,3514655),(785,3547451),(786,120410886193306),(787,247605237042488134778759692312),(788,711652309847171095),(791,3547409),(793,3468267134875634810894),(795,3514649),(796,3547417),(797,205517995937372218446829543434),(798,3468397757407911215133),(799,3547421),(800,3383583),(803,2744607),(804,1396148323769171990),(805,11437526291494759424041),(806,14351976762546283888650),(807,14794739135668052885538),(808,1842006885835063326),(809,1058470171944599757),(810,28991799358),(811,229255959691314),(814,3350823),(815,3186987),(818,127008761110703),(819,927828394320977935),(820,12322906976431257542726),(821,1058470169796755610),(822,16624574905800796888285198),(823,3547439),(825,8412557571909225947281),(826,932333094467453073),(827,21377026284856295565355146919105398289281902174230),(828,61479147827040502342054075154961858594),(829,932356186829086879),(830,118207567044679),(831,11585118278274758623261),(832,113811266068646),(834,3547447),(835,11142315338119512449038),(837,3350841),(838,1418702610219368508),(839,15503999119),(840,1585333594590093344),(841,13577312602188029493265),(842,6288294709540321106910483858055195),(843,1062978719844098255),(845,247606446115881701997610811420),(848,3187015),(849,3219787),(850,1540281106246066246),(851,10551929453568162258970),(852,14942313105852063088706),(853,247613398103517356855681761290),(854,842274297200484505),(855,396364600662482975),(856,7896044177063005339680),(857,15052993570294320398402),(858,2535581001504915419744659562684430),(861,247606446115881703097323814922),(862,225331384312137681361747558431),(865,2535581007247460636867287574519822),(866,12416393279),(867,117570471175457090184601610),(868,3481935),(869,3514703),(871,3187027),(874,3383639),(876,3394610785512998567958),(877,3514711),(878,3383643),(879,3416411),(881,3514715),(882,2515266406971510306941989988876316),(884,100949254004974105169363023),(889,3023201),(890,37783396497475194570645529),(892,247607957310063223079140941863),(895,1585333595462557769),(896,8043492043707663343646),(897,3449191),(898,3948026603128125538351),(899,972895729361543318),(903,968375087236645023),(904,8634112150071769694254),(905,3416427),(906,12349530255),(907,3481963),(908,511845831598309714870363812961930837426223),(909,1058448728514674830),(910,3468397755758845100058),(911,1053945129088696474),(913,1035907085977919535),(914,113647513356791551018082360),(915,3481969),(916,103915594293390),(917,127008761110696),(918,4169450606598625550368),(919,819743103312715800),(920,3416435),(921,118209245339802),(922,67133518578305132504567109716080394274),(923,122406174417886809864421391),(924,7896026205551489368087),(926,37783101309054662612598832),(929,26296202859679909463449626),(930,37783396384898398495891481),(931,11585037196439035723823),(933,896335087443214807461178212459),(934,1040456873416532166),(936,810742502202212376),(937,4612208495364099768382),(938,3800452647788931833870),(940,100948774286038799349047313),(941,747786514375139103323181146126),(942,3383667),(943,6789122479188201341073),(944,28186492990),(945,13577348635934461657136),(946,3800439155134609088574),(947,36574286156393677350109216),(960,810742502202146832),(974,3948067154217476276266),(977,355810211233259542),(990,106695747064019287477518399),(1003,118208171548814),(1008,120407194837134),(1018,27716730939),(1030,1396148323836420118),(1042,85770028097564),(1053,118761684787223),(1064,11437373169657520209951),(1071,981863891188031569),(1082,14630715485),(1087,127005875364009),(1104,100616991899742),(1115,1504246261309063238),(1116,1504264403250921542),(1117,8486213906425501646878),(1118,1414234198319259698),(1119,125359158403281),(1120,1053941280395296874),(1121,91276186993368266130579473),(1122,3383655),(1123,1666460520423489586),(1124,126454038577241),(1125,8486186887577791701081),(1126,1053962723690922138),(1127,1058459725644046478),(1128,3449209),(1129,127005942538390),(1130,963869287847886937),(1131,1026940026482163865),(1132,26599319789814406535397398),(1133,14362214489),(1134,125357010673832),(1135,36574286111354382004453408),(1136,13872496542763753201752),(1137,8486484160886587252763),(1138,4464580491881910616120),(1139,34156102417216048789192733),(1140,120409073909919),(1141,3088695),(1142,67962582269071984779177599206112215050),(1143,4464634535077439062072),(1144,4612095889978104741919),(1145,1053944579131293735),(1146,423386748853665824),(1147,118761685827751),(1148,126453501706321),(1149,86871082934302),(1150,3481959),(1151,3948067154217207840806),(1153,1058466873409683663),(1154,3039575),(1155,114363102445719),(1156,1026940026280878283),(1157,8412692695292820635790),(1160,1026937277300465809),(1161,3547423),(1162,91277699689437103546294314),(1163,96218408820878),(1164,28723363902),(1165,106393515834328600525127712),(1166,8670739917045080899614),(1167,111229809129357253850562576),(1168,127007485984943),(1169,15705366671),(1170,12617969311018801094687),(1171,10551947470165694996494),(1172,1396148323836420134),(1174,104576695564619044209549341),(1175,127558852591791),(1177,14020088512500382261301),(1179,1026938926433427615),(1181,8523422700980246069390),(1182,127007553347729),(1183,37782916756028488824389661),(1184,968361891486441614),(1185,932341340871843994),(1186,47524322924691855586246767918727815190),(1187,3514721),(1188,3449143),(1189,1292584776276508704),(1191,2892123),(1192,3416379),(1193,2580767),(1194,3121499),(1195,33853022344527157685223464),(1196,1040449725382910154),(1197,3481903),(1198,62871706577752443885592712),(1199,12987070829527897997341),(1200,3383607),(1201,2810167),(1202,10588710352276196474902),(1203,3449175),(1205,2547999),(1207,11437260581316103290902),(1208,117659958714422),(1209,2892119),(1210,3416445),(1211,297135834677144667480610062360),(1212,125356406612143),(1213,98967590600824),(1214,932341891634380959),(1215,963869287847886934),(1216,14315123807345938333762),(1217,98967590600828),(1218,36574286102342783025283097),(1219,423388947876921376),(1220,103366442352689),(1222,711647909250457630),(1223,1062978718233223343),(1224,932341340804694166),(1225,1504264403250921486),(1226,119861197062287),(1227,936862535503691847),(1228,103366642786331),(1230,3383631),(1231,2892111),(1232,2842967),(1234,15089733922307694649371),(1235,1044962120432017583),(1236,8486430115490425069607),(1237,1035947767908458579),(1238,13208413754460270542886),(1239,1589820702147141654),(1240,8412701700842472407194),(1242,1053929181136314398),(1243,8634058125027915120782),(1245,8634058125027579388063),(1246,3468267126628559273998),(1247,981886981669904411),(1248,102266259095598),(1249,117659421843502),(1250,15906513068),(1251,14295900304),(1252,27506014208585616442236954),(1253,1035947768244101210),(1254,3383659),(1255,37783396483988588098945098),(1256,119310770569368),(1257,127007553347726),(1258,86871888756769),(1259,101717040799896),(1260,37783396384898949862441016),(1261,837768498281513018),(1262,3449203),(1263,96218006151318),(1264,8633787863964255625246),(1265,968361341596418201),(1267,1711436585998450748),(1268,102266795712559),(1269,1657386792259026961),(1270,8486484158686758821927),(1272,96218006151321),(1273,113812742193233),(1274,102816753819802),(1275,102266258841655),(1277,1657386792527913033),(1278,3652689537967054798858),(1279,264949393987766175309473579026),(1280,6862832853051513225232),(1281,1693419988129865753),(1282,10604159006),(1284,102266796490815),(1285,96768767647783),(1286,91277847263391892178780174),(1287,100067236364351),(1288,8670987648019868377263),(1289,114363102060686),(1290,1666400589724663858),(1291,810742502202261534),(1292,1053944579131490446),(1294,1040450275608486038),(1295,56523923687580202316316702),(1296,963870386016215063),(1297,1670904189352116284),(1298,37783396497494438440304690),(1299,5829855740959857762334),(1300,66196326350660617758793871),(1301,127005405601934),(1302,37783396389398149295505433),(1303,87421510336535),(1304,13208332681418425950255),(1305,14020088509751536091181),(1306,113810192195734),(1307,1711436585663037469),(1308,842269349196808334),(1309,1058466322848465038),(1310,13825605713),(1311,990912328639144093),(1312,102260017848378),(1314,13872496541113814548536),(1315,118208238706830),(1316,96218408665131),(1317,96216797241383),(1318,1040432681274695830),(1319,27808540869951695685419030),(1321,1666385743700254775),(1322,1711436585662898236),(1323,8523179475807733686318),(1324,85772108242972),(1325,96218677321870),(1326,12765709898994048819229),(1327,119856968712281),(1328,1058470170803519662),(1329,1711471770639212636),(1330,102264782659642),(1331,91819959640206),(1332,20771641885506027637153819976041472017),(1333,113257818792014),(1334,1058466323049865370),(1335,14020088508102268911676),(1336,819750799357239312),(1337,113810661957786),(1338,13577366650333239574576),(1339,1044962121573064870),(1340,14430126247),(1341,1026942225639637192),(1342,37783101309060161110409278),(1343,936862535503962271),(1344,120410617782426),(1345,837748699420827695),(1346,1040455773166624934),(1348,13872514559909296537625),(1349,1026938926232289433),(1350,1058466322915647686),(1351,6715398548333900587023),(1352,4612231005665252327480),(1353,423388948413792288),(1354,3468402267056396288026),(1355,3948017612972844769342),(1356,562999986703908926),(1358,118209916428351),(1359,916185040805901156987932467227),(1360,13356005721448725102666),(1361,3247018814125625311254),(1362,10551947470165694996502),(1363,120960976576539),(1366,1040449725517127830),(1367,1558314196654440474),(1368,27918057534),(1370,32039412254177977467813898),(1371,716156463458951310),(1372,119857371389982),(1373,788217906391629969),(1374,986376289995956366),(1375,113811198918822),(1376,1657386792527921231),(1378,232749654376493142173167067150),(1380,4612109405175033364509),(1381,562999987106463776),(1382,1855551773738893372),(1384,8670987648569691291822),(1385,3468267139824309649430),(1386,14497276114),(1387,13960339658),(1388,113813011087511),(1389,56826228947475102713512088),(1391,117655865303126),(1392,37783101309060160976257103),(1393,4169450606598021529670),(1394,15975159621249294188566),(1395,36574286196931022201487422),(1397,6863008549519725232191),(1398,86446239720618523787264014),(1399,3468267126628559306774),(1400,8671010157771131052174),(1401,13208413754460270772294),(1402,8633913996085943459883),(1404,118761685925911),(1405,127008761307302),(1406,85772108693537),(1407,12765561280205473407007),(1409,102816283861146),(1410,4169432585602442068000),(1411,34155991750267352478122001),(1412,232760535631337505000222089233),(1414,13651113082135461191735),(1415,981886983817895994),(1416,8707921672962785788108),(1417,7600878300365559554063),(1418,544755279439118145865691332752),(1419,12322934004626561294410),(1420,1040450275608510671),(1422,86441110967250403264249873),(1423,711654509138894875),(1424,227808473537925018619830550550),(1425,14942272563556993196059),(1427,118761685827743),(1428,129207784538314),(1430,1715923141249400864),(1431,14020088505352482938909),(1433,1058470171944542317),(1434,36574175471425635465281592),(1435,87971601760401),(1436,990912328102273183),(1437,1058466873409667279),(1438,95665632747566),(1439,2535581007851665260734022372622370),(1440,837753099548024890),(1441,13577366650333239771215),(1442,252563344724350999822212415498),(1443,1058470171944542412),(1444,118761684885527),(1445,101166680875153),(1446,14430126223),(1447,981902930495455382),(1448,1765467134794203207),(1449,833266548055834670),(1450,127558852821031),(1451,101166882226237),(1452,508957341333971006),(1453,123617129618052973334986786),(1454,113652604392412726822567977),(1455,127008761258150),(1456,14020088512500718198876),(1457,1035889492785487943),(1459,118761684885575),(1460,981903480452710598),(1461,203424885801010),(1462,13355924648408021327914),(1463,127008090284185),(1464,12322848430735546228806),(1465,8296332500252484433236495423520786),(1466,990912328102043805),(1467,6862891406993494630427),(1468,87971601793169),(1469,940945655644502052921225642029),(1470,1630361895557636173),(1471,113643639274789055085912152),(1472,30226318708691662164000839),(1473,127008090284182),(1474,222108463186019),(1475,3724368744495445259213762556098501381221564482),(1476,12685066419),(1477,102816552403098),(1479,846820508149536202532567310382),(1480,129205167038618),(1481,1657393389933232205),(1482,111833755868137315900825716),(1483,120960977158219),(1484,13652184952591946137682),(1486,106391412666798571898257438),(1488,164713282643592123120496281013406914592793),(1489,102816485294234),(1490,102266863665302),(1491,127006076756127),(1492,968375087236792473),(1495,193138595101796551330933891082),(1497,846779546498138282),(1500,522471439153643582),(1501,127008761233513),(1502,87971601760283),(1503,3468267135425726201894),(1504,53199119357155448965939336),(1505,1058470171944599759),(1507,932333094467485841),(1508,1058466323519676623),(1509,125908511481958),(1510,118761685909711),(1511,262473514573395310948597170186),(1512,114363102478481),(1513,1035926881885814886),(1515,34156139324219942154534929),(1516,8412701696994047139994),(1517,1666400588180938805),(1518,6937391252185562137352696987500616),(1519,129207314809039),(1520,1914089222441812010),(1521,127007486197935),(1522,2535600817311215543840439949131810),(1523,111611974123661),(1524,1666395640378908759),(1526,8412701705241055862938),(1527,104575551798932480008347677),(1528,10201276503),(1529,986391685037899933),(1532,1035927977906790439),(1533,3357703783264471457818),(1534,127006881423459),(1535,96768768655505),(1536,1693422187488665625),(1537,2535600816102142132265419658395682),(1539,819717261635674166),(1540,4169450606598893985824),(1541,28454928443),(1542,1026938926433222798),(1543,96218408689806),(1544,1693422187489067096),(1545,12214255646),(1546,100061799997494),(1547,100059182276625),(1548,32039412254177977467813903),(1549,109413152407694),(1550,936862535235526815),(1551,2454451367623817491130021256298518),(1552,28413151371729298268962848),(1553,12215279789),(1554,103365905481785),(1555,819741997224173593),(1556,851280396406726710),(1557,7708187196958688130282974318657616),(1558,14362542169),(1559,6715425585332479049791),(1560,11812593834),(1561,13872496542763753201720),(1563,13060772240176380764199),(1564,1053910488633172043),(1566,118209245347999),(1567,851272699154243614),(1568,1058472369826775214),(1570,981903480452710550),(1571,14631010397),(1573,79172958330896),(1576,86871619870750),(1577,119855156953181),(1578,100066228953135),(1579,101167352111254),(1580,7600878270131204579382),(1581,1035927977034801206),(1583,53199082463666751791022216),(1584,3357703786013250527258),(1585,119856431865872),(1587,206716307021912),(1588,846820508149031752095234646038),(1590,87971601793167),(1591,113261912137782),(1592,66498484158208914712928410),(1593,65288783476248604570755208),(1594,8043744286519219970071),(1595,69823878775441777262977166),(1596,837769597994262591),(1597,86871888592929),(1599,1612347497450889254),(1600,8670996655768945770638),(1601,113259362353233),(1602,927827294809628700),(1604,96768767614991),(1605,129207985979598),(1606,6715024718779040317472),(1607,1035941172315086919),(1609,127008760987814),(1611,124806986391724),(1612,1876085),(1613,6752292044732422135854),(1614,8707921672960638042284),(1615,98967590600821),(1616,124806650757288),(1617,8412557571359201657000),(1618,8121131120),(1619,819742004069523484),(1620,10603716655),(1622,109412398870107956040917039),(1623,56826413437437686773571754),(1624,927841589534507071),(1626,6863008500583537827867),(1627,14942425704639981224002),(1630,129207784399023),(1631,55617266144289887205113992),(1632,1053955570891857998),(1633,13651032017342168522807),(1634,6126025544605040431963892701560870),(1635,15053106169082238533698),(1636,128657491050589),(1637,3383358),(1638,127005942538393),(1639,7018496128474099116123375454617626),(1640,963886329271361685),(1642,1396207697665654839),(1643,2028456387020017684960776139456522),(1644,1040455770481934478),(1646,1026919682966642856),(1647,837755296490463263),(1648,13208350699117684908079),(1649,13872987473606244515896),(1650,7600896314764337471503),(1651,837748699420696607),(1654,99517682008208),(1655,927820693310414895),(1659,65893172346838456392400928),(1660,6641625096038660710431),(1662,86871888822305),(1663,98967590600816),(1664,113259898937422),(1665,4169387547407145222176),(1666,981886981401468955),(1667,981883686357368922),(1668,106393072869272050215911456),(1669,10201563225),(1670,10469965917),(1671,113260167405646),(1673,10469900381),(1675,117657945735257),(1676,12987435652983955357728),(1677,86871619411985),(1678,86871620321313),(1680,128656685768782),(1683,981868291314917409),(1684,85772108431393),(1688,1026938926433222801),(1689,47524322875161557932398246693529968662),(1690,61147023406922231373257586619848196130),(1692,981888633891168346),(1693,1000289707586574404256400736290),(1695,85768148754511),(1699,127008962789574),(1703,1049452525919731854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514916 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c2cec0db11a5 0x203a0edc2db03b6 0x23a42958b8f05b2 0x142216cc6d51936) (w 0x5fc2fe42db830a 0xa940ef86ba8bfb 0x17342ac858d0066 0x167c29c89cf0c02)) (q (w 0x15b44088711102e 0x1cfc3ae89cd118a 0x2054470874112ea 0x77e40c881b0baa) (w 0x13b44058b3b101d 0x14bc20f842909ce 0x19cc35647118ece 0x19ce0c1879305fa))) (q (q (w 0x17f43d981df0e22 0xb643e882db0ee2 0x238439f8749128e 0x76c18388150ada) (w 0x204c40889c30196 0x5c440c88090fda 0x2284013881b0baa 0x1d7409e8b9885b3)) (q (w 0x1bf437586ed0896 0x23a4328852b101e 0xb040ab8c9b14ae 0x5c440c80cb1142) (w 0xb944c4413d8aaa 0x61421988df17ae 0xb8c17d872a8ca3 0x205c2cf86510ee2)))) (q (q (q (w 0xcfc2ea88130a82 0x202440c85fd0f66 0x206c0b888110fda 0x12142218c028e57) (w 0x1e4a221c0bb05e2 0xb9436a8443199a 0x194446f87670dd6 0x1fb40c2843305b6)) (q (w 0x110e2ea88191012 0x1cfc05d812707f9 0x2d4c2f987931722 0x1dc417182e505fa) (w 0x1ecc19f872b0886 0xb6409e87d10bfa 0x1fb440488190baa 0x206c0b888111026))) (q (q (w 0x228406580271386 0x2a7438740bb83b6 0x1c443398770827b 0x1d243d9894705b6) (w 0xc1c2f781df0bfa 0x20243f688131022 0x20542b685d502e2 0x1c1a0efc81b1032)) (q (w 0x12dc3c980d305fa 0x4f43e881df093e 0x2284013881b02e2 0x203a069c0bb03b6) (w 0x1d7427384ed172a 0x1e4c39f81830696 0x167417282fd0be6 0x20442fe87b3067e))))) (q (q (q (q (w 0x175440c88090fda 0x5c409e87d11142 0x34c013881b053e 0x270205dc1db0176) (w 0x2bca013c0bb004e 0x129445d40bb86fa 0x5b2069c7e9140a 0x227209ec36106be)) (q (w 0x9fc16e8ca30892 0xe9c0ea826d04fa 0x77e18e836283b7 0x4f40ed8587042e) (w 0x9c62b80270a7e 0x260c25f8724827b 0x25ec67f88c117a6 0x174c65781fb0422))) (q (q (w 0xbe41ae82fb06b6 0x4f6013813d05ca 0xb74205829b12f1 0x84465741d783ae) (w 0x75c1ae835b192e 0x9c09e86650a9a 0x4fc29e8848827b 0x129416d82f483af)) (q (w 0x22b42cf813a83b7 0x8d4069413b916a 0x1c9c463813b03b6 0x2ac430489470e62) (w 0xa0c13681d71232 0x8d6065813d004e 0xa6e0c18d1b0ed1 0x30b416b813f11ea)))) (q (q (q (w 0x34c06780130aa6 0x8d418e825f01aa 0x14fc09e80270506 0x4ea067c28b0196) (w 0x1cc439388c703b6 0x24645588609128e 0x5dc1a680d303ae 0x9b4170826104ba)) (q (w 0x9c141827d06c2 0xa2c067853f027a 0xb5c47a40cf8196 0x121c3c3837d030a) (w 0x251c36d84a503b6 0x76e30487271232 0x34a09dc13b1161 0x1c9c09d81db01aa))) (q (q (w 0x9741a681d70c12 0xb7c16e80b304c2 0x9f413680cb019e 0x14fc09e80270506) (w 0x314450288ba819f 0x15b44f5891e81a7 0x22a414488a281ab 0x4ee09d81db81aa)) (q (w 0x18243988727118e 0xb8211ac1d71562 0x8d418e825d01b6 0x98629f826d0516) (w 0x694393813b0ced 0xd340eb82350c12 0x34c14d81bf04ba 0xb7c5d482dd0166)))))) (q (q (q (q (q (w 0x33c23e870f04c2 0xd84136813d0a7e 0x33e013828304fa 0x33e067816d004d) (w 0x34e1a383450f01 0x1d9c62586931949 0x4ee29986f10e4e 0x4ec4588b070f11)) (q (w 0x106437788d10a22 0xb5c299856b0772 0x30b406589a715e2 0x1c5406d80131a3a) (w 0x21fc09e8ba7199a 0x29342a0828304da 0x33c01386650816 0x36e214851a819f))) (q (q (w 0x9c0ea83a71749 0x9e067835d027a 0x33e04481450109 0x2cfa09dc41f132d) (w 0x2cfa09ec7fd10ae 0x18c55b41458552 0x13b45968a5482db 0x8d627786d883af)) (q (w 0x127c25284970195 0x98624f8af884bb 0xa6e0d281a70ba1 0x335a14fc53916d9) (w 0x26c454642d7889e 0x7540b442d987b2 0xb76535860c83ab 0x1d3216fc53915e5)))) (q (q (q (w 0x10fc50a42e19a8e 0xbd6314873885c7 0x4f217cc8eb1019 0x35c59b413d8b3e) (w 0xbf6006856685f7 0x28d21a5c4ab0f35 0x284072435b8192 0xff61cc8b2686bf)) (q (w 0x1652205c06b02f1 0xad4443441987ee 0x3c005849a856b 0x1126027878a8887) (w 0xdce1b883730a09 0x21bc64187590f15 0x71431944bf8092 0x252c58e45118092))) (q (q (w 0x29f229ec0490856 0x10a45ac82a30bd2 0xdf45fe45538092 0x1c9c334858b1686) (w 0x1d3c3ab899d139a 0xf14537859f0852 0x29bc4aa85168b0f 0x174e4f087e68b3b)) (q (w 0x17a643084291111 0x8b22fec3951515 0x25940b0422d8a9a 0x4143ec460d8092) (w 0x18a602b8510820b 0x18ce3c181c50ee5 0x18ea328c42b1611 0x103426685170052))))) (q (q (q (q (w 0x14c4375899d0dba 0x18ee02483c50856 0x2ffa328c0490ca1 0x48c4f1466583b2) (w 0x19de1ce892e8ce7 0x21bc4348cc10b19 0xe740ec85688d27 0x19460c286508e0f)) (q (w 0x1c3e45281c51061 0x229441886290fcd 0x1c4625689568c53 0x1f9238ac0491529) (w 0x29ac43647018e02 0x1a3634683128e4b 0x5920b0c04902c1 0x12424141658092))) (q (q (w 0x14ce02485328907 0x58a297c0490a5d 0x1240b341638092 0x134e02484d282cf) (w 0x1332268c04909a1 0x12429844cd8092 0x14ae024852a8a63 0x1222243c049090d)) (q (w 0x12424244898092 0x135602484d4890b 0x103a206c0490819 0x124208440f8092) (w 0x1cae02489bc8823 0x142239cc0491525 0x12454845098092 0x1d360248ad28e83)))) (q (q (q (w 0x19523abc04911dd 0x1243b046558092 0x1d860248ab08eb3 0x18223b3c0491231) (w 0x1245b946098092 0xc6602483188ee3 0x2dc23c0c04915dd 0x1245c347d18092)) (q (w 0x1fd602487f49017 0x2f5a0b8c04902e1 0x1245ee480f8092 0x205e02488f4902b) (w 0x29f243fc04917dd 0x12447f48a18092 0x23160248bb89177 0x261a469c04911bd))) (q (q (w 0x12457348df8092 0x23be0248b9c91d7 0x27023a9c0490ea5 0x12409648f58092) (w 0x23fe0248c0a825b 0x1c12249c0490925 0x12439e47058092 0xa36024828c8e7b)) (q (w 0x18f2480c0491855 0x1243ce463d8092 0x24360248bbe8f3b 0x93a3aac0490ea9) (w 0x12438e424f8092 0x156e024855a8e3b 0x3462487c0491a11 0x12456249198092))))))) (q (q (q (q (q (q (w 0x11b6024846c923f 0x2cd2179c04905e5 0x124151492b8092 0x24c60248c688547) (w 0x34ca13cc04904f1 0x1244af49358092 0x246e024891a9273 0x2512472c04911c9)) (q (w 0x12456449458092 0x170e02485c29297 0x75a013c049004d 0x12468141d78092) (w 0x13ee02484fa929b 0x308216dc04905b5 0x12404d49558092 0x26e37187668093))) (q (q (w 0x1f4a4afc6db090d 0x122217aca2105ea 0x2a945bb4965870a 0x13c0b2496982c2) (w 0x25e6005899492db 0x1aca41dc83b081d 0x16fa257c4af096a 0x1bac390853107d6)) (q (w 0x13ac29844b5885e 0x41c0b149878842 0x331c01886169313 0x14ca4c5c531081a) (w 0x26435549958dd6 0x267c298499788c6 0x39404781609337 0x251c295408f816a)))) (q (q (q (w 0x267e2528767016b 0x268e07c88bf0115 0x5524d3c37d090d 0x244c32a49b380fa) (w 0x9424dec1671373 0xfdc2cc42518aee 0x27064ba87608b33 0x5ca4e1c2050631)) (q (w 0xecc54649cf832e 0x9cc46143b3876e 0x125a461c1571952 0x26dc20e461d8c3a) (w 0x24e44b98486936f 0x136424a49e1894e 0x278e225871489b3 0x58a4f2c44b09a9))) (q (q (w 0xc52366c6cd1226 0x2c724f5c22b044a 0x1032323c40d0c8e 0x1340b146cd8d9a) (w 0x210c3aa881e93df 0x112c268475b8eb6 0xc564a9831493f3 0x9e613c89691079)) (q (w 0x17344a9c9dd0eb1 0x281e273853092d3 0x170450dcccb0e41 0x205622588149443) (w 0x1d82521c0c50f01 0x293622586578cae 0x29460d181a70b21 0x122252bc05702cd))))) (q (q (q (q (w 0x59e26a81670812 0x29ba535c53f1421 0x187c30449c19382 0x29f6276852e8c3f) (w 0x1942543c00b01f1 0xcfc1934651878a 0x84413e8c309517 0x2a4638b86088423)) (q (w 0x2a4e2cf8ccb1599 0x14ca54ac4330a61 0x13bc2694a9b8852 0x2aa60ec8abe954b) (w 0x106a555c6cb0ecd 0xf1430f4ab180ca 0x40e08181628c3f 0x207a559c4ed11bd))) (q (q (w 0x2a0a55bc13f030e 0x74612c825b03a2 0x254230802d0d55 0x1b8c38e887f15fe) (w 0x1e043b3862102c6 0x237c39c83a9020e 0xf361f083cc820f 0x21fe25084a30d65)) (q (w 0x1ba2323c04f0c8d 0x108c35946e99556 0x26bc2994423884e 0x13f446f4427894e) (w 0x2a960878aa4935f 0xe144afc95f0ecd 0x2b162ea87529587 0x2b1e19983350c25)))) (q (q (q (w 0x21ac51e83c50c8d 0x1d9a323c7871156 0x2a442c84ac98db6 0x121c63a87dc9523) (w 0x25844064acd8d4a 0x222408c884692c3 0x2b4e5728654959f 0xc6256ec5d50b99)) (q (w 0x258c4064ae5852a 0x162c42b4963890e 0xe1a573c36706d6 0xd4c01a4ae98746) (w 0x2bde02b899295df 0x85c13381eb0e35 0x3ec1de8a7a95f3 0x1fc4d943bd81ee))) (q (q (w 0x26ce0cf808a80ff 0x139253dc99310dd 0x1cf2285c4e10a16 0x2d0c3f54b018852) (w 0x2c1e3f287d90fce 0x259c39c824d0909 0xfb42cc4b098eb2 0x2c2e55c88de8b33)) (q (w 0x249a58dc2170b2d 0x4fc27d49279372 0x27740ed88c689f7 0x76e30487590e4e) (w 0x2c761d083a50b75 0x26f60ab8aef1379 0x14d24f0c0bd13c1 0x5ec0cb87970686)))))) (q (q (q (q (q (w 0xe6400980cb146a 0x142a29ac37d027e 0x14d459c812907ea 0x1f8453f841f0cf6) (w 0x4c0bb453580de 0x2cae33d806f164b 0x129c596c0bd090d 0x2cc41cc80ca9663)) (q (w 0x1e5c29886eb0daa 0x5ec0c98197161e 0x19ec1be813f1656 0xd429a8a7f083e) (w 0x1bc00a89168a6b 0xd416081870cf6 0xd841d345358a6a 0x1e7c4f0888c874f))) (q (q (w 0xe9c0c3467b8f7e 0x104c3d443a78582 0x1bac598878d0ed2 0x134c37086dd12ce) (w 0xe640658c470cf6 0x61c0bd83c106fa 0x26da33dc1010582 0x5e4094867b060a)) (q (w 0x6640c98197074e 0xc1603782c1030e 0x4409781931469 0x1221d3c3d914e6) (w 0x28641a180ad15e2 0x4449b89f10026 0x1bc1b0884902ee 0x126141813f1082)))) (q (q (q (w 0x13f429885890dd5 0x64c20f87b71096 0x28d44218c1d02f6 0x21140088921002a) (w 0x9a41e0813f074e 0x1bc024826703f6 0x12601a8535060a 0x5ae0b581d90e35)) (q (w 0x21344318a6910dd 0x21b443587bb0fe6 0x6643bc81931a02 0x1241608cb1032e) (w 0x2cf437a4049806a 0x181c3c9881b05de 0x1ecc1a8881d0582 0x4fc40381870326))) (q (q (w 0xa62182c3510582 0xc1214cc81b096e 0x9c01b80350092 0x9c0574049806a) (w 0x1260248157060b 0xe9e20e83ed0835 0x86a29ac1990ce9 0x129429745899846)) (q (w 0x19ee25285328ceb 0x67c143830306c5 0x1bd61a889148dc3 0x1223b4c13f1311) (w 0xdc42fe434f869e 0xafe15f80488bfb 0x122361c6c30091 0xd5449a4807983e))))) (q (q (q (q (w 0x24560ab894486ab 0x183229ec1850a79 0xda44cb460d86a6 0x40e1a98102926b) (w 0xb5a1a9c47d1599 0x4fc08342d786d2 0xdd61ba85fc820f 0x19aa288c3510a21)) (q (w 0x32a431445fd842e 0x161e27685868c53 0x6f231dc6510c75 0x63a328c3030602) (w 0x1b46a7418f824a 0xe6c497892103ea 0x19ae06289648737 0xb86281839d05c1))) (q (q (w 0x1a3c1cb8c7711ed 0xcbc5194503950a 0x13542e48b6c9243 0x25962258a14928b) (w 0x16da224c4490fd5 0x16de40b8d17135e 0x1ce24c4cccb0dd5 0x1e7a043c817010e)) (q (w 0x14c42538d1709da 0x2c424cbc47d0a66 0x2e441349e18b62 0xbbc3ab4a338f3e) (w 0x218408c883894d3 0x84c6184a738fb2 0x2b360578b0a8427 0x22cc53d8c391119)))) (q (q (q (w 0x6144784a7b90de 0x1de63ec88610ef2 0x23443ab88cb0be1 0x30cc3f448cb8eb2) (w 0x13bc0834af18fc6 0x2c2e4a688b0820f 0x21ba48cc9891231 0x15c435498989da)) (q (w 0x4c40a74b0f8fce 0x26264c488609623 0x3482595c3850905 0x2cd62e085bd0852) (w 0xf8401884031569 0x13342688a150126 0x1b5436e875d090a 0xf8625284ed0896))) (q (q (w 0x12c425c82f11741 0x12cc0a28a548807 0x2d8c4354145895a 0x20b406287e28963) (w 0x1214241892518b2 0x331a241c48302a6 0x12e62978533084a 0x33f236ac2810dc1)) (q (w 0x1754549475d867e 0x1f9c49587e894ab 0x5ec1b18c5105ca 0x19943f1875d006a) (w 0xc0450f475d8506 0xcf450b4a1f86c6 0xa0c36a8a1f0676 0x2f0236ac17b0eba)))))))) (q (q (q (q (q (q (q (w 0x287e02f875d803a 0xb7a549c3c50819 0xaec07c42df870a 0x8142ad42bb81fa) (w 0x2cde65a8826956b 0x1f243e588eb0f89 0x21c416f88849673 0x195a16fc88b110e)) (q (w 0x21c622589e31332 0x1ed24cccb810aad 0x21b259dc2ef004e 0x6646424b0b9616) (w 0x2cec3c64b3d8326 0x884125820a9677 0x163c53a810d0216 0x1b744e687270a2e))) (q (q (w 0x167c21d86eb0de2 0x10043bb8787147a 0x237a3bbc3c509fa 0x2d4e27e8401147a) (w 0x1bac3bb899d1525 0x1e1c51e843b11ce 0x1dde0bd84fd0802 0x5cc0668afd16a5)) (q (w 0x4043bb844b0ef6 0x1b8c49685170eda 0x13cc0998767152e 0x1dde0138777030e) (w 0xcc4087859d0f0d 0x43e27987770eea 0x210a061c0c30525 0x20ba149c8450a72)))) (q (q (q (w 0x129440b44f398b6 0x1dde00a89b68b3b 0xdea3bdc2050de9 0x10421d9cbc90766) (w 0x198c10748e78d96 0x24b62b68ce0841f 0x267a586c5d51619 0xcc40964b5389da)) (q (w 0x10ac0c688168663 0x4946368abc96c7 0x112c08c84d496cb 0x26e64dc816296e3) (w 0x17442e6844b0985 0x22045f488728987 0x1e2a439c54b0a8a 0x25963be878912ca))) (q (q (w 0x1f9a5b9ca0515e1 0x229a5bbc787009a 0x165243bc8770cf6 0x2b5a5c3cbe70482) (w 0x12121f7c3f507de 0x2c50943f58db6 0x81c49e87ba9427 0x24f63e4841f0852)) (q (w 0x2d62244cac90911 0x2c725c6c4f5095a 0x1bfc259857716fe 0x2c7656a80ca8dff) (w 0x33625bfc0110b01 0x329a5c7c68f03b2 0x1edc0138187032e 0x129458e4b95827e))))) (q (q (q (q (w 0x13e44054b1d893e 0x23c43b388df0d96 0x1f5c3e688a10f5e 0x10a43dc87c1172a) (w 0x1f243dd87cb0ada 0x110c5c183990f8a 0x32c068849b06fa 0x129452c84ad0966)) (q (w 0x2cfa405c49f0f96 0x1c8439f82a516ba 0x332c0968ac50cae 0x32c0688497087e) (w 0x12b425985290a4a 0x1f3441287c9094a 0x1f2c3dc87b114b2 0x2962152c80b093e))) (q (q (w 0x61a152c2a5172a 0x4fc3db817b004e 0x209459e88d29017 0x2cec0138187194e) (w 0x4fc3db82a50f96 0x2e5440580490802 0x300c5bd8b5a9017 0x10a45ac8b8d198e)) (q (w 0x15dc3a7872105d2 0x2cee665873f0bde 0x1bac29585b31589 0x24f42df4b7b9996) (w 0x300c5ad8601044e 0x15dc5bd84f5198e 0x1c8439f874f0bde 0x2ce43a08ccb05d2)))) (q (q (q (w 0x1ed43e688250f92 0x1f2c152880b004e 0xa963dc87b10f82 0x134221cc4390b2d) (w 0x22843f347c19342 0x3344e7480b8fd6 0x22860088c0c904b 0x6ba49ec94f0999)) (q (w 0x15bc2b886b30bc6 0x61c4fb8ab68adf 0x23d64f488f48bc7 0x253e0138c550609) (w 0x10ac29882991031 0x311c024819914e2 0x2024408817b098a 0x1ecc30387930fda))) (q (q (w 0x9c2f18193129e 0x2f45274299860a 0x21223f6c189094e 0x1b5c09a897513ce) (w 0x112c1c882351642 0x318211ac13f09da 0x5b43ba818b177a 0x65c14c82350166)) (q (w 0x207c22587ed0f2e 0xc1409f84ed004e 0x5b623e813f08f6 0x322c46e816b064d) (w 0x5b40c382170642 0x1242008305098a 0x1fb20b5c299004e 0x61c0cb87a51356)))))) (q (q (q (q (q (w 0x13140b5882d1086 0x13b40138305027e 0x5b6124829882d7 0x5ec0cb89850f2d) (w 0xc6a11ac027103e 0x212440f872f05de 0x31e43eb4249827e 0x10a411a82490637)) (q (w 0x12442488470baa 0x4fc1828133004e 0x32c0b684ed0532 0x8f43c6416b82d6) (w 0x64c0cb8b3d0f6a 0x1004182818702f6 0x285211ec0270092 0xb241618391120a))) (q (q (w 0xf8405a42498896 0x17cc4ec873f0e92 0x212423d85d50492 0x207c3f880cb09da) (w 0x8f405ac13f004e 0x5ac27685850196 0x64c63c8a46847b 0x5ac11e816d0f6e)) (q (w 0xa640138305027e 0x5e40c9812e82d7 0x31e4097c0d702ee 0xa6418284c5004e) (w 0x5b42c280b482db 0x13140b5855514d6 0x2d614c80490802 0x2c9a0b5c7450f2d)))) (q (q (q (w 0x2b8c24f847b06fa 0xf1418284ed15c2 0x2d4422859f0092 0x175411a416d827e) (w 0x210c2c3832b06c6 0x5b42b684ed0852 0x21144248049060a 0x9aa0b6c13f016a)) (q (w 0x1140fd836114ce 0xa0c3ba86c3057e 0xc142cf816d04da 0x4fc05a88450532) (w 0x207a0b6c13f108e 0xc1454e80cb02d6 0x9c362813f1092 0x28c355416b82da))) (q (q (w 0x39c074804b016e 0x151c00c857b00ee 0x1de25b88ac8097 0x47c0f383330d75) (w 0x16fc302802b0132 0x13345288ae70b1e 0x1c9c4ba8a930a2e 0x1bb44ce86dd139a)) (q (w 0x55c09f86eb0de2 0x311c05a8299048a 0x66451e84c50326 0x9c0b581870802) (w 0x1241e28547060a 0x47e21d80a38b3e 0x5ec05a804900ee 0x5ac0c38193188e))))) (q (q (q (q (w 0x5b62628305004e 0x311c0bd859f1811 0x61c02484c50326 0x8d6182802702d6) (w 0x5b60b680b500ee 0x1e9c29880a30469 0x311c0cb817b016a 0x66451e84c50326)) (q (w 0x5ac0c380490802 0x122051c305004e 0x64c623817b023e 0xc14013816b030e) (w 0x434305411f898a 0x8f64e489550132 0x19345fd810b0c15 0x79c309823d078e))) (q (q (w 0x24fc40783350666 0x1242008a3d02f6 0x1ff42a380a302da 0x6643c287c710ae) (w 0x64c62380b5023e 0xc14013816b030e 0xebc2bf423d898a 0x75c074856f0bc2)) (q (w 0x184c56382e70142 0x182c30a86170e16 0x2cfa074c5470c1e 0xccc0718447075e) (w 0x179c04f80b709a2 0x28c0b6817b0216 0x18e442b87fd105e 0x1bac36e86f70c7e)))) (q (q (q (w 0x6643c287c70826 0x64c62380b5023e 0xc14013816b030e 0x272204fc23d098a) (w 0x38e02483c7021a 0x20bc0b6809f01d1 0x16a431c88570ffa 0x104c37b823d0b4e)) (q (w 0x28c3c284c5188e 0x64c08f87c701c6 0x10040cc8a3d016a 0x61c0bd83050092) (w 0x12a04fc02702d6 0x169c2da809f05d6 0x1bdc3178639047a 0x215c3e387850826))) (q (q (w 0x2d408f882f0ffa 0x13140c98c4702f6 0x1242008199147a 0xc14013816b030e) (w 0x1d2025c0a302da 0x182c3098ac70142 0x22b200dc01b016e 0x18e431f801b05de)) (q (w 0x1bdc2d485a704ee 0x104c39680e3160a 0x215c44987c70f0a 0x12c11a882f0ffa) (w 0x100451e80a302da 0x6640bd80b50092 0x5ac0c38193188e 0x6e2628305004e))))))) (q (q (q (q (q (q (w 0x184c51782e706bd 0x225c56384a90b4a 0x114080810b0c16 0x38c4558a930a2e) (w 0x64c62380b50092 0x18e400d84c5060a 0x1bac36e899d0dee 0x5ac0c3817b14fa)) (q (w 0x43c3c2404b804e 0x61c0cc80b50092 0x1d6182802702d6 0x10ac00d804b1061) (w 0x12e013804900ea 0xf143348b670999 0x127c25380cb00ee 0x1bac36e899d0092))) (q (q (w 0x9c0c3817b0a62 0x1d4215804b013f 0x61c0c98c470092 0x2d40b584c5004e) (w 0x2db43fe404b860a 0x215a050c1a3034e 0x12c051c3650cd2 0x1bac4ce89cd0142)) (q (w 0x12403a842b0a62 0x64c623817b016a 0xc14013816b030e 0x18ec3e3404b898a) (w 0x2de3d887b90ed6 0xd5c51782eb01cd 0x114080810b0002 0x55c0248a930a2e)))) (q (q (q (w 0x6412288ab0352 0x4fc0cc80b701c6 0x1b744ce86f70c72 0x12421585310dd6) (w 0x13141828193188e 0x28c013818702f6 0x14c404f86eb133a 0x2dc03a804b0856)) (q (w 0x2d414c8049027e 0x64c623819902f6 0xc14013816b030e 0x65c3d4801b098a) (w 0xc14013816b030e 0x286c69a40198036 0x12e25289388037 0x4ba03ac1271605))) (q (q (w 0x269c2b3409f80d6 0x28ea051c56b0bda 0x2e5c4c940b58026 0x1352071c4e7016f) (w 0x1b8c0898781012a 0x266c20640e78ece 0x139426f83c109ce 0x1bac50384dc81d3)) (q (w 0x58c36686410782 0x1c6a074c0e90202 0x26ba085c0110016 0x12ac596410d8852) (w 0x11340608166821f 0xe64036841c823f 0x7ac2b3416787b2 0x4d44f3416b83ea))))) (q (q (q (q (w 0x643cf4135826e 0x2aac33441378f5a 0x13c41d896c82db 0x11b426386568353) (w 0x75e2ea8295025a 0x8d64948a0b0621 0x8f627484eb1301 0xa54124c2050519)) (q (w 0x2b94553865684ef 0x2bdc3cd4299852a 0x14dc5308ad10782 0x1d6436589dd0b9a) (w 0x2b6a15fc7930ece 0xb0e013817b19f2 0x14942568c031201 0x17543a085f10a52))) (q (q (w 0x332c3a7873f0dd6 0xc1c14a82be8593 0x8ac327869d066e 0xa8c09687530f4e) (w 0x1e5409987a10f22 0x6a15fc5d5004e 0xa0c15f852709ea 0xb94176836304da)) (q (w 0x1cbc3cc87910592 0x1e540bd87a90f5a 0xbec3c787ab004e 0x158a00dc2a102f6) (w 0x277414782bf96d6 0x17543ac82c91196 0xd8c17281ed03ee 0x6c3d582c3050e)))) (q (q (q (w 0x1e543cc87910f52 0x1e3c3d680270e5e 0x93200dc17b05f6 0x11b409685cf0202) (w 0x1d644ee85d5052a 0xcac19f87970f56 0x9c39787950036 0x347200dc17b0f5a)) (q (w 0x6e0bd801b16ca 0x6c67e82fb15f9 0xbec67e401b82f6 0x7144b741ed82f6) (w 0x93608c846c83ef 0xb0e3c4804f10d9 0x1e22175c035102d 0x2eca190c7e9030a))) (q (q (w 0x9c5d9433783f6 0x85c3ce88ac86af 0x100402488a703f6 0xe64036841d0782) (w 0xd7c4508abe86bf 0x4c21afc06d113a 0x1b444e8a3b126e 0x17e445a43af8732)) (q (w 0x277438b858b0b9a 0x14e423687590c12 0x22b40ea8833052a 0x4042008049114e) (w 0xe64036841d0782 0x7561af83af1092 0x20ca1afc17f0f95 0x12408080271486)))))) (q (q (q (q (q (w 0x2aa40ea887d0802 0xf1e0368a5a875f 0xc9c4bd806d0e51 0xeba1f0c3c71746) (w 0x8dc4bd834106be 0x1e2211bcc31078e 0x1eac0c083418506 0x5ec008800701ee)) (q (w 0x25ec15982b7075e 0xc8c55f8c31078e 0x60610883e1046e 0x5ec277844b099d) (w 0x21f451a83c1083e 0x1f2c20e841b1116 0x2aa40ea8011002a 0x1b4091812904d6))) (q (q (w 0xf8408081810fd2 0xc9c0138b888303 0x15c4dc41d58652 0x6940d0866c846f) (w 0x175446242b38346 0x13c42d387528653 0x47e089811e86bf 0x2b9414a825315a5)) (q (w 0x1444d443af86a2 0x1a409743c78c66 0x104e0fd8ae487c3 0x5447b819114f1) (w 0x25120c8c7330252 0x64448b4447878a 0x64603480d702ee 0x113641380191069)))) (q (q (q (w 0x11b2254c10115c9 0x14e45f044ab8202 0x219c43484cf8c12 0x272c2c644d18092) (w 0x137630487170c3e 0x210a277c4a51115 0x16fa278c8451176 0x1c8228bc7e711f6)) (q (w 0x4c40a845298fea 0x15ee2b68c7e8adf 0x20e22bfc04513e5 0x1f922c3c847129a) (w 0x270a2c6c7c702fe 0x6244a545e7852a 0x2be01b80ae8bf3 0x18be057849f0e71))) (q (q (w 0x1ed431784fd1069 0x1f4c17d87728c5f 0x18bc0bd817f0316 0xdc44e8462f8f6a) (w 0x18e64a6883086e3 0x209a198c4fd0661 0x278c40f87d311d2 0xcc40bd817f026a)) (q (w 0x1ed424f894b09fa 0x2bc41a8ccb0e9e 0x4d6419862f0196 0x28fa317cac90721) (w 0x17bc21f8b7b09ce 0xa2c18b8a151062 0x127c4198075106a 0x2774665873f026a))))) (q (q (q (q (w 0x279231dcab70eb2 0x2dec2f7463f805a 0x305441a83170c9b 0x20cc55b849f1062) (w 0x209c55b8ccb0e7e 0xcb4313463b8c76 0x4b42f781e9065e 0x1fbc41483170e82)) (q (w 0x60c41a8833093e 0x332c39f849f0e72 0x16a4418464f956e 0x1acc30c832f0c02) (w 0x60c17888170756 0x1d3c41087ef1052 0x332c39f85ef03d2 0x1a2c0d642f1893e))) (q (q (w 0x23ac2bb86b30d52 0x17bc0f482f11062 0xc5c3a084f909ea 0x1fbc414864f106a) (w 0x1cfc419849f1042 0x1d644ee8ccb0e9e 0x18ec40f87d3156e 0xdc0bf87d2835b)) (q (w 0x11e41de41e98f6a 0x2c4c35a42f186ee 0x20c44028a131046 0x235c06480cb0506) (w 0x20ac07f80f7093e 0x9b441a817b156e 0x11e605384c0877b 0x20c044803d077a)))) (q (q (q (w 0xd8a041c1e902f6 0x2260f4817b028e 0x209c1b1814317d9 0x20cc1bd8b5308de) (w 0x3fc46b83b70196 0x5ec55b882b0112 0x7a41fc841f106a 0xd14260408980fa)) (q (w 0x20ac07f88bf00fe 0x20423c81e902f6 0x7a40bd80830112 0x2c0d680fc80ff) (w 0x1fe03f805d02f6 0x130461489a302a9 0x5ec41583010606 0xec07980ed03d2))) (q (q (w 0x20e03f81e90a5a 0x1fc0f4803b0a59 0x130400580808113 0x22403f817b0602) (w 0x9c427c825081db 0x2e344cf88e50eae 0x1fbc414881f0a3e 0x20d40bd8ab71042)) (q (w 0x20bc273855284a3 0x9440938b9102a2 0x32c4b88b53104e 0x2adc50f8443100a) (w 0x30a441982e5106a 0x1fc296821f0606 0x20c40408045083e 0x130404589111046))))))))) (q (q (q (q (q (q (q (q (w 0x2a441580890576 0x20c0bd80ed01f2 0x1dca03fc01d03d2 0x309a03fc07f182e) (w 0xde03f8795006e 0x1fe0598a1d05e9 0x1d52041c3d70bb9 0x71c1674089809a)) (q (w 0x209c49387d281db 0x7407f41e9903e 0x1294495421f8ca2 0xbd61d789bc84a3) (w 0x2f43a680e10c5d 0x112c3e0839081c3 0xfe60bf87be877b 0x184c0e0827104b1))) (q (q (w 0x95a23cc15d0d8e 0xc341548339044e 0x14ec2e285cc8983 0xc4438281fd0a3f) (w 0x185437d869f0982 0x4540ad8111038a 0xa5417a874d05aa 0x195431186850cde)) (q (w 0x1732260c75913ba 0xab4494852d986e 0x185423c86fb0552 0x11b457281fd0406) (w 0x130405f81591386 0x1d64337868513ba 0x12ba0acc2950caa 0x113464644af8c2e)))) (q (q (q (w 0x130601b849f104e 0x6743b984331061 0x127c40b8135035a 0x18e441141ad806e) (w 0x6b40c98b648c73 0x2be05784c1026a 0xc940a782b70539 0x6b61a8844c826b)) (q (w 0x1d02260c0370c71 0x18bc446888b05de 0xb1c32b4639817a 0x112c31785d50e82) (w 0x1e543cf87ad0f56 0x193e5118b0c8c77 0x14ca11ac2950469 0x8407b466992e6))) (q (q (w 0x15040ec85808043 0xd840bb810b02ee 0xd8a1b0c0691456 0x24ba23bc02708ee) (w 0xd3c551856b06fa 0x1243ba80ad0856 0x1e5c17780bd1682 0xd3e09f881f1092)) (q (w 0x32c1a782830cc9 0x16062cf84ce869f 0x19962a8854d0d2d 0x19b63598b5b0e31) (w 0x1a2e44184ed16c1 0x6e40da8b611305 0x332c3a7889d0376 0x1f0c19f874a8d2f))))) (q (q (q (q (w 0x1c4c34b84e709fa 0x6d44c1859f0ec2 0x260c34581bb0372 0x22740dd81b9036a) (w 0x1aca345cccb0e9e 0x185c29584450966 0x106c04c8029083e 0x27842768a99155e)) (q (w 0x150c1bc854d1106 0x6d44c188530ff2 0x26602281bb0372 0x10a45c686ff0cd9) (w 0xdf404c866510ca 0x7141378b93135a 0x2f4c28886f50ada 0x5c411681fb0782))) (q (q (w 0x225458d85970b2a 0x19bc38186df0d16 0x1d8437587210e7e 0x153466586550eb2) (w 0x214c3fc85510a86 0x6d44c180271056 0x226444e81bb0372 0x4a41ee850a8133)) (q (w 0x204c44181931636 0xd4400c81870802 0xde42a68049185e 0x260c013882b0aa2) (w 0x2640dd81b9036a 0x14e464f85cc8033 0x210441582951796 0x64575875913ba)))) (q (q (q (w 0x6d40dd80270372 0x2d6c2bb8cc68133 0x1d045b089210bde 0x150c44e88d51932) (w 0x260c41588530ff2 0x6d40dd81b915d6 0x21043fa874f0e7e 0x8b601380191132)) (q (w 0x24cc2bb89210abd 0x150c44e8c990aa6 0x79c3a788530ff2 0x21945608aeb1602) (w 0x1fd4390822d0132 0x167c01380191082 0x6ec0dc81b51306 0xbb40a240999132))) (q (q (w 0x2b1439f874f0be2 0x2f2c3fa856d11d6 0x226441588530ff2 0x326444e8aeb1082) (w 0x220c27680270032 0xde404c8895168e 0x6e40da89830a9a 0x29344bf422d8376)) (q (w 0x15345a38883045a 0x6ec0dc8aeb06f2 0x21044158295036a 0x6464c8099112a) (w 0x2cec3a04099804e 0x20ac42987f90a86 0x6ec0dc8aeb1306 0x6464c889d036a)))))) (q (q (q (q (q (w 0x226404c8865004e 0x17b459f8ac0845b 0x20ac42987f905d2 0x6e45758983171a) (w 0x1cfc5ae81b50376 0x326442087f50e42 0x219421480270032 0x8b425988990132)) (q (w 0x2d544484099913a 0x1a1404c8c331252 0x32643fa86550e7e 0x644208aeb113a) (w 0x6d42a681bb1132 0x9c415854f0372 0x22613980888033 0x14c204ccac90909))) (q (q (w 0x13439541b5927a 0x15a451d85408373 0x162438f41bb8016 0x16bc45a422d9716) (w 0x1294334848484e7 0x1246654379915a 0x5c21eec6eb0802 0x124395804d02d2)) (q (w 0x8cc020404d8802 0x2a2c19f819b02a2 0x1e24298804d1a1a 0x129404c404d8fd2) (w 0x100402483dd009a 0x374065843f0166 0x107c1d38a3b0022 0x107426b84db1426)))) (q (q (q (w 0x136013800b0026 0x5ec4ea8cd10299 0x136c1d380dd009a 0x2c009841d09ae) (w 0x844116404d804e 0x203423d8019043e 0x25c40bd80ff05ca 0xa545c586b08133)) (q (w 0x1e7429c81fb0ba2 0x25c404c837910ee 0x1b6c34289dd090a 0x1d9c32a87590dd6) (w 0x244423784731996 0x2cc2008049009a 0x1406e80cb087e 0xf04509841f1476))) (q (q (w 0x2c009841d09b6 0x440dd8019004e 0x11c40a640058026 0x10cc405404d86ee) (w 0x2663f2876d0fce 0x107420f83c10369 0x37600580131426 0x1df2002c00508b9)) (q (w 0x2ae406e414d830a 0x271c5e640dd8fba 0x14246849116d2 0x6d6068800482d3) (w 0x10040248a5f102d 0x200c44f84ae8377 0x23c427587ad10ba 0x6ec07384cd102e))))) (q (q (q (q (w 0x1cac3c086e30052 0x2cc20080490ece 0xf040b48521083e 0x374248800b083a) (w 0x37621f8005036a 0x5a63ea81830f2d 0xf041268a990fd5 0x1f740c1879e8377)) (q (w 0x6ec1958b10845b 0x8b467e817b060e 0x40404d84d48377 0x6ec0b4833f029e) (w 0x10040248cfd045a 0x10741e0817b08e6 0xdc23881b50016 0x12445b480dd004e))) (q (q (w 0x26e21f8005091a 0x124404d800b1475 0x124456c409b800a 0xa443f140dd800a) (w 0x1e220b4c76d0fce 0x1c0c04487850af6 0x5920dac1c50eb2 0x5963c38b77030a)) (q (w 0x6e63c181850371 0x6d468e8a8f0e55 0x5c40dc816501a2 0x5963b386210166) (w 0xa415380970a0d 0x1e0446285d1153e 0xdc41784f30e56 0x1d644ee87ef1042)))) (q (q (q (w 0x164204bc7610e26 0x13dc54a41b59492 0x1e1445581210c2e 0xa5c14a81b510ae) (w 0x23142e8854b034a 0x1d644ee8ccb0dd6 0x1e9a0d2c7610e26 0x14e4464407780ee)) (q (w 0xa40d2853300ee 0x34468e872b0f02 0x2a1466586eb0166 0x25c20080490a82) (w 0x2c0b2841b083e 0x10fc05984010092 0xe7c1e084c50922 0x2a1422a83d306f6))) (q (q (w 0x26c2a080dd0022 0x25e00c8005004e 0x124404b8911120d 0x25e00c800508aa) (w 0xa540fd8b8b0fa9 0x277438985d10b22 0x1f8c3ac8761136a 0x2a1404b87d30fca)) (q (w 0x3741e084db0022 0x10fc20080490a82 0x25e04d8005004e 0x37655c82a30fd5) (w 0x25c248800b136d 0x7ba002c09b000a 0xf6422e40978a82 0x29d437985ea8137))))))) (q (q (q (q (q (q (w 0xddc1e9845682cb 0x1ac4e3841a834b 0x66422c8013000a 0x26c1ef84db02ea) (w 0x35c00281a500d6 0x641d8809b800a 0xa5450a41a58016 0x5bc04d841c836b)) (q (w 0x32a04dc1a5000a 0x26c1be84910912 0x10fc05984010092 0x26c06b845c8137) (w 0x10cc0b24005800a 0x123c25d890a8137 0xa5467341658032 0xd5401b81c505aa))) (q (q (w 0x25243b386210372 0x7dc3ea416f8eb2 0x25240b787e30fa6 0x26a412c416f8eb2) (w 0x1954365866f081e 0xf1c21a41a58ece 0x20d20dcc90d0caa 0x18ec31c803719ee)) (q (w 0x641bd41ad835a 0x7de00c890a8377 0x235a116c0191211 0x640de42338032) (w 0x93600c88be837b 0x3032148c0190a01 0x6449d42a78032 0xde600c89b086ab)))) (q (q (q (w 0x122a1bdc0190761 0x6401c439f8032 0xe9e00c8bd88073 0x337216cc01905b1) (w 0x6448843b18032 0xf4e00c8d30878f 0x19421eec0190a05 0x6464043df8032)) (q (w 0x115e00c88dc886b 0xbc21d9c0190765 0x6410f42f18032 0x87e053814a8033) (w 0x14dc502828b12d1 0x1f9448e8cbd0646 0xd412287eb0e7a 0x285c3ea833b0fce))) (q (q (w 0x9fc141827d11f6 0x1450e403584da 0xdac52944599632 0xdac194445d86d2) (w 0x13f43f6432986d2 0x213c42e87990f72 0x2bbc0c881970326 0xca442d436986d2)) (q (w 0xca6404885d06a2 0xa9a22ec95308b9 0x2bcc42d447180da 0xdac1b287590e06) (w 0x2154200804910b2 0x20dc09f845c88e7 0x16cc38d8ae688bb 0x104445b81bf008a))))) (q (q (q (q (w 0x1b2438b85570aba 0xd943ac86090e06 0x2154194836b06ce 0x1174239884d10b2) (w 0xb041b4818688e7 0x117423982c18652 0x4fc160883686d3 0x2aa2239c7670583)) (q (w 0x2a8442e448b842e 0x122c42b86090e2e 0xb0442c836b06ce 0xb0622e832906d2) (w 0xd9416088b91099 0x11cc365885906ce 0xb0401388208583 0x116412689588583))) (q (q (w 0x15408b81628653 0xdf421f849886cb 0x2f7a1b3c5570ba2 0xda65a383d90832) (w 0x5e606b805d02f1 0xdae206899d1329 0xe2095c12b09c1 0x2e8c0de403989ae)) (q (w 0x106610b8af91472 0x18e456f82fb1895 0xda22ec4b714d2 0x5ec0c6845d004e) (w 0xbb40a2864c88bb 0x9c19680370592 0x1ea42ea812d158a 0x1e5c3cf87ad0f22)))) (q (q (q (w 0x332c39f874f08ba 0xbec06541458582 0x9c01b829501c2 0x21243d5818d0f12) (w 0x3860bd81451116 0x12120a2c31502c1 0x217c4594315926a 0x1bac2998acb0e72)) (q (w 0x1abc065445d9996 0x1faa239c37d072e 0x2cc1aa448b8306 0x2c8c0b0448d8196) (w 0x44c5a2448f8582 0x1e0424484a30052 0xb04225862f0e56 0x162c112820a8923))) (q (q (w 0x1c4c29c84cb1522 0xb0408981170ec2 0x155c1d185ee8933 0xd443ca44af8ae6) (w 0x206a1a8c6070f26 0x1ecc40e84fd145a 0x5ec1a88c55100a 0x1242008a3d0326)) (q (w 0x9c50785e30332 0xd440c8830486a3 0x9c18d8a088997 0x5ec17d80ac8637) (w 0x29942ea82ef11a6 0xc6c3cb88490852 0x211c40f8a091096 0x12409f83510996)))))) (q (q (q (q (q (w 0xd3c47a431b804e 0x211c1a188071086 0x1e5c05e884905de 0x9c40f831b0196) (w 0x65c4f8413f827e 0xc1401388f5027e 0x12420088cc827f 0xc6c182813f0252)) (q (w 0xd0c03484188687 0xd4409f83050252 0x109c3de89968687 0x4dc62380bd094e) (w 0x64c51e8343089a 0x61c0bd8199032e 0xc6c18280cb027e 0x12601380490802))) (q (q (w 0x4de024859d0fd1 0x195209fc0490ecd 0x129c29941878092 0xc6e0248816860b) (w 0x10941b286c70479 0x1d9c40b87390c42 0x5b21a1c0490582 0x124291823d0746)) (q (w 0x10945a8434f8582 0x1b2c20684110c1e 0xd4602482c10ece 0x124168896b02c1) (w 0x1f9c33987c88823 0x222220cc1850316 0x1e1c20c849f08ba 0x31c41d344198092)))) (q (q (q (w 0x66c20c81270522 0x106611984bd067e 0x34422182a710d5 0x19cc3f381010a7a) (w 0xaec14e44278092 0x2c0c068849b0012 0xaee20c80270336 0xaec0938c53084d)) (q (w 0xaee20c87871166 0x10663e4817f0fcd 0x1244af8407102d 0xb5430a85c4884f) (w 0x12416080c510a2 0x132e0248760889b 0x22c446d8ca50be5 0x22cc0e985f889af))) (q (q (w 0x22aa0e9c0490f52 0xcac18844eb8a72 0x99445e83628a03 0x329405185ee8a07) (w 0x28e43d88b111b6 0x1ce2285c0491995 0x1244f145218092 0x96602482588a47)) (q (w 0x95212bc04904ad 0x12412d42558092 0x586024816084b7 0xb420b1c04902c5) (w 0x12416942d18092 0xb3e02482ce85a7 0x1caa16ac04905a9 0xb044ff453d8092))))) (q (q (q (q (w 0x15360248a988a87 0x2b2a2a7c0490e81 0x1243a645518092 0x157e02488d88aaf) (w 0x1d5a2b9c0490d79 0x1245ac45898092 0x16be02487588b23 0x2a5a2d9c0490c11)) (q (w 0xb0430845e38092 0x616080008bdb 0x185a2f9c2c10c29 0xb0447646078582) (w 0xb0411446098092 0x184616086e48453 0x260230ac2c10d51 0xb0435946178582))) (q (q (w 0xdbe160836e8c77 0x183a305c2c10c15 0xb043b8460f8582 0x194602487808c9b) (w 0x1d9232ac2c1167d 0x1240b846658092 0x19a61608c0282e3 0x2f92336c2c11645)) (q (w 0xb044d246738582 0x82e160820a8d17 0x10f234bc0491175 0x12446f443d8582) (w 0x1a7e02488ea8d3b 0x16aa354c0491989 0xb041da45ab8582 0x1aae1608cb6876b)))) (q (q (q (w 0x331a096c0490259 0x12439e46b18582 0xe0616083808d67 0x1cda146c2c10519) (w 0xb0436346b58582 0x90e16082428d77 0x1e72289c0490a25 0xb042d646bd8092)) (q (w 0x1b0e16086f88b5b 0x1432362c0491219 0xb0427b450d8092 0x486160812089ef) (w 0x93a301c2c10c05 0x12438e424f8092 0xbce02482f28d8f 0xa8a366c0491255))) (q (q (w 0x12447242a38092 0x1b7e024894a8daf 0x25322e1c0490b85 0x12438a46e58092) (w 0x154e02485528ddb 0x25b213cc04904f1 0x1244cf46f18092 0x1bde160898a8de7)) (q (w 0x742047c049011d 0x12432341d18092 0x40e16081028c8f 0x2b0a37cc0491589) (w 0xb0443f46ff8092 0x108e16084228e17 0x187a38ac0491521 0xb04083461f8092)))))))) (q (q (q (q (q (q (q (w 0x1c6602489ae820f 0x2c22374c0490dd1 0x1244af471d8092 0x1cae1608bae8e53) (w 0x21a2dbc0490b6d 0x12432b40878092 0x76e02481da8caf 0x1de2396c0491615)) (q (w 0x12448c472f8092 0x100e16084028e67 0x30a39bc04914d1 0x12449340c38092) (w 0x12e616084b88e73 0x21c2157c049055d 0x1245bd473d8092 0x1d1602489ee8e83))) (q (q (w 0x28823a4c04916a5 0xb0459d474b8092 0xb04283474d8092 0x1d4e0248b628a0f) (w 0x39a074c04901d1 0x12408640e78092 0x9de1608276821b 0xd7a0ebc04903ad)) (q (w 0x12411b435f8092 0x8f6160823c846f 0x5b214cc0490531 0x1242ce416d8092) (w 0x6a602481a88b3b 0xb2208fc049023d 0x2952164c2c10092 0xb0412447578092)))) (q (q (q (w 0x26602480988493 0x6e20b7c04902dd 0x1240d241b98092 0xcc60248330834b) (w 0x1602128c04904a1 0x12406e45818092 0x7a602481e881bb 0x12222fcc0490bf1)) (q (w 0x12431744898092 0x161e02485868c5f 0x295a3acc0491565 0x1244e047618092) (w 0x133e02484ce8ecb 0x283226ec04909b9 0x12427847678092 0xb04024847889e3))) (q (q (w 0x3b602480ec88f3 0x18e2260c0490981 0x1240ac46398092 0x1241b241598582) (w 0x38602480e08583 0x11720a2c0490289 0x12464643658092 0x1dc60248a4c88bb)) (q (w 0x1242247c049091d 0x12424c44918092 0xf860c883e08093 0x95a083c17f020d) (w 0x107c3594499861a 0x1e0620f869c8ef3 0x1e4e3d787190fd5 0x32fa3cac60b0c2d))))) (q (q (q (q (w 0xa1c142898307be 0x1e2c00e803d0102 0x1fac0bd8c7b030a 0x29ec365813e8f33) (w 0xdf40418b4e8f3b 0x56420784e71096 0x200c44f84290b22 0x16cc364805706ee)) (q (w 0x19f4207408382fe 0x31ec45984290106 0x16cc36487eb00ae 0xdde20982668107) (w 0x1fac0c187990f59 0x20c0b8805f0cfb 0x20e3f581850f16 0x248c454892d1165))) (q (q (w 0x1e2c33e805f02e2 0x16bc38188af030a 0x1fac01388350106 0x19f202fc8b510de) (w 0x1fac0c2878b00c2 0xe540dd405f80be 0x2407c40838152 0x5ec63d849b0106)) (q (w 0x122c3d6805f0466 0x20e112820a80bf 0xfd2028c05106d5 0x1cdc2ab813f0b8e) (w 0x24d2112c2ef017a 0xd6a1b5c3a107ca 0xbc1894395832e 0x27ac30243f58622)))) (q (q (q (w 0xbbc3cd467d865e 0x16443d4479990da 0x1ec63cf87ad09da 0x1f823d9c60b0c25) (w 0xa0c68e8afd00d2 0x1e1c0c287e68f73 0x3a621480e88f0f 0xe443dec5250a45)) (q (w 0xf0a3e0c15d02b6 0x47c2b984a30942 0x18841c286650896 0x47e09f86e30db6) (w 0xf0e1c288e7027d 0x43e3d484b1021d 0x6fc2b1856b0dad 0x61a258c54105a6))) (q (q (w 0xbbc25885738d0a 0x158c66a884a8963 0x1b5c3f5856b0322 0x12c405c85730a9e) (w 0x89406582ef0a82 0x11641b883b2844b 0xbbc05c841086e3 0x1a4435d823c8963)) (q (w 0x227c31089470582 0x181a3e1c4ed1006 0x134c228863b0796 0x1b8c08486ed0d8e) (w 0xf8c34e43cb827e 0x4fc3658421081a 0xe8c305823c88a3 0xb0408984c9116e)))))) (q (q (q (q (q (w 0x1f2e27686f88993 0x1fb630b84ad0a41 0x1aec1a184ad0c2d 0xd0e09f86210582) (w 0x1fa23fcccdf0fa9 0x122a402c7ab0306 0x9c01b82ef0a9e 0x122e0c1880518a2)) (q (w 0x312c402c4b70e6d 0x175439b48078f12 0x5ec17d88068e6f 0x122c0c68027006e) (w 0xcb41018478831b 0x61c2368ae50cde 0x9c01b815905ea 0x11e4197846c88f3))) (q (q (w 0x11e6013803702b2 0x275c5a5448b8232 0x13b43464807804e 0x1e5c3d68119052a) (w 0x1cd2404c32b067e 0x12cc2568c330c2a 0x1cfc4ee85a9051e 0x1f2c164835f0a9e)) (q (w 0x1754151850b0b5e 0xb943d487ad09da 0x1e7c3d587910f42 0x77401380370036) (w 0x63467e88070ea2 0x1d4414383631a3a 0x202468e880702f6 0x1e7c67e878f0f56)))) (q (q (q (w 0x9c01b818d0036 0xbb42d4869a86bf 0x13b4164812d0f96 0x4cc3c887a10f5a) (w 0x9c01b8cfd0f52 0xa0c3d481710916 0x1e443d0817b06c6 0x1e3c40481331a3a)) (q (w 0x122e013803719fa 0x1eb234dc39b02e1 0x122c17287910592 0x6c3cf87ab0542) (w 0xd7e0c687a906be 0x3820f6c1ed15f9 0xbec00d8d270716 0xd7c0c681ed02f6))) (q (q (w 0x182c2a586128037 0xa540fe82030b9a 0x6364fe80e18346 0xa3412181fd0c25) (w 0xdc0ac829508f2 0x183c35b4159804e 0xbd467289bc83db 0xfb41bc897886bf)) (q (w 0x8cc01e80810116 0x26f21bcc025097a 0xde407e43ed8d76 0xc0c06880f70282) (w 0x6c14386e1004a 0xec4c1437982f6 0x5461b181510602 0x11e61a283471305))))) (q (q (q (q (w 0xde423c813102a1 0x15ba0a8c17b0036 0xd8c1808d070076 0x6c0a884ed1a72) (w 0x546273837902f6 0xec0aa80f30885 0x15be1b183df0917 0x15bc3ae83df0035)) (q (w 0x6c0bd836309ce 0xa5464f86568adf 0x12ac26f4751887e 0xd141a389db0ea2) (w 0x139c0a8856f0656 0x5461bc8027006e 0xd1c23c812d12f5 0x5441bc832b068a))) (q (q (w 0x195c24f8b488957 0xa542ea85890aae 0xdc4bd898313b6 0xc041728379004e) (w 0x6c0bd84ab06c6 0x2f04148848a8adf 0x15bc245c01d06ea 0x5ec25583630036)) (q (w 0x15be30e8b108957 0x8cc07a824d12b9 0x31122b7cb110ade 0xd8c2b780a901e6) (w 0x12ac0bd801b01a2 0xa54346897a8adf 0x34e423c89db0232 0xcac1a28347187e)))) (q (q (q (w 0xdc0a884ab0ade 0x2f020a8c379004e 0x6f4245801d12f2 0x544356833f0602) (w 0x5461bc817b0036 0x1d7a23cc2850379 0x11e418080a701a2 0x6c0a8837902f6)) (q (w 0x10dc0bf8a1682a3 0x153c130880c86f3 0x10de0bf82a484c3 0xccc096447982a2) (w 0x31ec27e82c90667 0x1ebc3e782e50fce 0x11e414283630fd2 0x6c370837902f6))) (q (q (w 0x2814512437982a2 0x165c3f244798fd2 0x1f9c23c87650a6e 0x31ec3fc84fd052a) (w 0xdc19e8231047e 0x1ebc1bc832b004e 0xa041a4423f82a2 0x10dc11f837902a2)) (q (w 0x13f437c423f82a2 0x1f5419887e8867b 0x5fc0a88c7b054a 0x14b2198c151054a) (w 0x1bf432f86a9058a 0xcd41768b5b0c26 0x175409682c916c2 0x16bc3a7866f13ba))))))) (q (q (q (q (q (w 0x1fa427e850b030e 0x9c01b87df0f9e 0x9b463d83070542 0xd8c1418171054a) (w 0xcc420c817b0676 0x54400d823f0602 0x8fe3258678825b 0x544152817f0259)) (q (w 0x184c12183ec825b 0x96410181fd0382 0x5460c3866f04ae 0x27540bd8301077d) (w 0x1162162c01b025a 0x12720b2c35502ca 0xbc4148845b0012 0xb26068837501ee))) (q (q (w 0xd435981850f09 0x9b418382bb131e 0x11c451e805f06c6 0x5541ff8be701a2) (w 0xc0416282c9162a 0x5ec0db801b014e 0xaee09689d5068a 0xaec50c853f170d)) (q (w 0x55400380030cee 0xdd416480f70b06 0x29c1a282c501a2 0x5ec0d981b70602) (w 0x6ce09689d50036 0x3441ef80210379 0x26004849a8043 0x8401f823301f2)))) (q (q (q (w 0x6c0bd815501a2 0xfe0d9812d13aa 0x275401f83470041 0x5ec00d81b3025a) (w 0x12f40688022807f 0x275400d817b0522 0x4c2011c03f025a 0x8e41d8814b1766)) (q (w 0xd1c0d88023004e 0x27540bd81b30042 0x125207cc01b025a 0x8cc28284d9009a) (w 0x136068839907de 0x2bc461981850f05 0x142c24f873f1706 0x28f43c3872f0b22))) (q (q (w 0x1342ea82e509ce 0x34401f805f0046 0xd1c07c83630642 0x5ec4ea81b30042) (w 0x6ea010c12d0036 0x6143f540238726 0x34400d403f8f16 0x5ec00480fc809b)) (q (w 0xac2004c04d0036 0x8ea02fc5e1065a 0x159c038875b07aa 0x19bc12c81bf002e) (w 0x199c0d24071830e 0xdf41ce8399147a 0x3e60b88027025a 0x6f41d8834706ad))))) (q (w 0x4c609681b313aa 0x1c402281f70ccd 0x9c05480f90262 0x160c0788233009a) (w 0x5c41368009097a 0xd1c0bd836304fa 0x27540d98021037a 0x38c01b025a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(2,14161666199),(4,118761685712929),(12,7969768146949633114257),(13,14429650977),(16,118208104398881),(17,1040449725651321031),(19,183),(26,797233351915683870),(27,12214255649),(28,8154447287109207810198),(31,86871083286561),(33,111611974221965),(36,264950301604607707602795880475),(37,12987070844371237863453),(38,14429642785),(40,26599319866398691018670097),(47,1042383296474530957632381272084),(56,968375086229995553),(58,120409074057373),(59,128653061865561),(63,69823436008529866393845783),(65,4021651442138723008522),(67,927827294809686048),(68,4169428061659701960721),(70,1558295504352665629),(71,708186330525489717430808944659),(75,128658364358863),(76,1053929183887818782),(77,37783101309053011197427729),(79,981902930159812767),(80,1630431714076123171),(81,931034281223542641159630692374),(86,837753103238774817),(87,14564114486),(90,1058466322848080014),(91,100953423491586956664102926),(93,13208765039629923311714),(97,11437373171306787553299),(99,14462634693044667080722),(101,1753174),(103,62871116281940435107168392),(105,851272699087028240),(106,111229809129357254522101808),(108,13577839586020957044783),(109,12322934004626561294350),(110,8043492048657747632158),(112,7504734207432503206771273614295058),(113,100953386305342292135370766),(115,409868250168680467),(116,66196436765362096076742670),(117,537328847096122237376208683148),(118,767611684168065468537604784168),(129,1012721392360838498943123038222),(130,113260301525022),(131,3689758674745876013085),(133,129205167054999),(134,563012081130143773),(135,846820507706571121248212541495),(143,31133529613766843307409439),(144,27202970916779489044348938),(149,8117553791813754798236),(150,118208104374305),(151,981902928750305422),(154,66497856896849516015362202),(155,711616575249317918),(157,932356183070220359),(158,579393721486876025016562384936),(159,428),(162,18136064199188913963876374),(166,981863889644036127),(168,2028387053914451414550603089829902),(169,8486430102296889712670),(172,18777373827514944277312637676661497884),(176,1288047087694594070),(177,1288047087694594062),(178,1040449725315358862),(179,1058466323385409711),(180,13577839553035607859230),(181,127006882013353),(182,481935193277063238),(183,569518311391452461166835916822),(184,1425454),(188,118208171557009),(190,86446239594516636052193327),(192,932347938948333688),(195,432),(198,61477991603408096661595034798453309450),(199,986375740105891990),(200,118210050777247),(202,10671562897),(210,569514684465960249142689521678),(212,6775032974612055878588697816588305),(214,8043600154838335938607),(215,14905419600110310195234),(217,118209647984673),(218,13651153631024446398519),(220,69520835506133846121111594),(221,14228750536),(222,12081004712),(225,13208413748962376736809),(227,1324114368627277863),(228,1324114369164222503),(229,120410617364555),(231,127005338452137),(232,91282533294879697443012622),(233,117657945636893),(234,12550750362),(235,4612231004014105813047),(237,8634112133583323152432),(239,8670987631525717426336),(244,65893320177534707198853134),(246,179772432990218),(247,127008761372879),(248,8375664084311025746090),(249,7933032294136094572686),(251,977397681265098894),(259,85771571306524),(261,2140029502325308669962),(262,10994736874783114616842),(263,14905446625006609326090),(264,12550791341),(265,129204428857517),(270,8633913992795529773222),(271,56826191963904516446953612),(274,70730683631414321682505753),(276,500916249596007452945182747866694723174472),(278,119311240405195),(281,119311441690777),(282,777520042916281023267550462007),(283,355810211233259546),(286,1747451637243011144),(287,33800682143498843775908235369592869467923790790690),(288,1941645),(289,1751932692922097691),(292,2535566149850188328264132368547871),(294,14832836817),(295,3288653839),(296,544997684231725112),(298,1360113478899417126),(299,1360113478899417102),(300,1360113478899384334),(301,1360112928808026126),(302,115458788237401),(304,767587811867935584191443828791),(313,14362312793),(315,309517352276634317414853787679),(316,86446239720617418101612566),(320,103916399476766),(324,911193387461893028814661664816),(326,2535548806298001085418097323819039),(328,121510733349021),(329,1053968769124950074),(332,8117553744526231134250),(333,24830951459),(335,13355924651156800397354),(337,563013732679901276),(338,1277980),(339,118211392749710),(343,837753099749113888),(345,247723820377620494),(346,114856586921469712085499964),(348,102816753819818),(351,13651635576663352180786),(352,10551947481160811274251),(353,927820696128839695),(359,1396146674501828646),(360,1396146674501828630),(361,1396146674501730326),(362,1396146124410372118),(363,30226355597675110175358986),(364,8670956116774760267930),(365,1585329197147217937),(366,111833238917905952692355122),(367,886435798775263908914981978191),(368,127008761372831),(369,1666447868993413170),(373,711617125005131806),(377,126451958087736),(378,2176963524517836308502),(380,1697889498870243350),(381,118208238706833),(382,127558852591759),(383,1053959970750283865),(386,1585314902959194137),(388,97317450596494),(392,1414163272303001642),(393,1414163272303001626),(394,465522895184273126349768142905644115214346),(395,100063947694134),(396,32438948806682),(397,5906235424),(398,129207784317098),(400,86871083253793),(404,1040453024387555530),(409,563016480049242141),(411,846779546498138155),(414,68727597793309),(416,97318524092432),(417,164713282785576419195440857789105092943895),(421,7600743172038122463310),(422,129207784276138),(423,117269752556261899925921871),(424,252565762834258139318117842954),(425,103371201177208931308200006),(426,1040449725315334286),(428,128108541436054),(429,113810192195737),(431,510087517065607604627390545942),(432,127006143799455),(434,981863889711595552),(435,7505377983709173423876106913333298),(436,129207784661199),(437,247616118444906441948684050442),(439,1769969634775760968),(440,8671010166568365187224),(441,14832845001),(443,6494042121949837451290),(445,986402131404865678),(448,67797402372312751034125638329254379530),(449,120409073991837),(451,1468220762757857351),(452,1468229558850879559),(453,12550660253),(454,968388282987126926),(456,1540281106246066198),(458,13892837529),(461,15503843503),(463,977399330801049742),(467,986399382491603098),(471,2176963524517500731407),(473,1058466323519627468),(474,511805451490984386646572047264783700131874),(476,15638077608),(477,15638143161),(478,3394610785512998518806),(481,463918595677175822),(483,116562259992721),(485,17780452912392088357414299801762390045),(486,12175256457150223441930),(487,12175328513094859710474),(488,12175328519691929477130),(489,118211392749713),(494,1040455773166665935),(496,119861197267103),(500,1414163272303042586),(504,129207784546474),(505,126452159619177),(506,1414163272303001611),(508,981870486713802783),(509,129207784677578),(510,118761685901471),(513,299611715936415142285970522137),(517,113810125045910),(518,1504246261309063182),(519,1504246261309030414),(520,16926990841650492131721238),(521,94012204048410),(522,1040450824827379878),(529,15053052125886106181711),(531,3247018813573319278607),(538,1058466322848104590),(539,10469253151),(540,129207784415402),(541,1585329197416046624),(542,4237642504136466491770432380115204790121078818),(544,10738720922),(545,14497276047),(547,896373164474025087224644976666),(548,711647914283884559),(550,51509958094007308731010578846201298954),(552,43435876941838),(553,12470404365078758055954),(555,12685107368),(556,127008090284239),(558,819705165866516512),(566,32989308706842),(569,8523328116583991533599),(571,846779546095403168),(573,117660227149882),(577,846820507706706249576388157522),(578,1540279456911474710),(579,1540279456911376406),(580,47834259308566),(582,1040445322906222615),(583,122414291183437625738649622),(584,252567274286698577183388196886),(585,4612194984015730008106),(588,91276150149420264703877134),(596,85216111026218),(599,113652235457531251960594505),(600,36572035410388216220696601),(602,1855545174051389472),(604,123323420671525002253295648),(607,12323352861934378106927),(608,113261912195126),(609,13651572465790865825842),(612,3724613747799608054975243769990684050920300571),(613,416),(614,1558296054712647754),(615,59380809392170),(616,8634112167667311427626),(617,1558296054712582170),(618,1558295504352788506),(619,206722548236344),(622,8486484118005969707050),(625,986403780672307293),(629,128650377486435),(631,119852807954519),(632,8634112156669644849190),(633,1053968768856514614),(635,1837523629790265373),(637,409860003831472150),(640,1414234190802993194),(641,777481961752963220729441509426),(643,17531416866987304116437002),(644,1585329197147226129),(645,413),(646,68727262109756),(647,12987435655186334015520),(648,463901001343385614),(649,355801964828901393),(650,128650981580906),(651,13577515286163439878174),(652,12765628834200420605963),(653,12322888959833724805134),(654,26296202859679909463449614),(655,8195009662498192237714924686901287),(656,6174736416),(657,50583642497050),(660,3022907),(661,193520221225040),(663,193520221224992),(664,193520221159456),(665,193519952724000),(666,113810125013137),(669,194620672491619),(670,17594266599438),(671,1884387),(672,1917155),(673,32342455257719094366240786),(678,68725584314442),(679,68727597629496),(680,68725584363552),(681,4612231016111888105551),(683,30790016974870),(685,32989308600346),(687,3246987262537337356310),(690,842274297200484497),(697,311),(698,10551929453568162258958),(701,13208413754460539248678),(702,13282160193960348811304),(703,113812741693455),(704,563012083009773610),(705,15638003880),(707,927843783725760544),(710,1053929184693141537),(712,62128581705807),(716,129206643695786),(718,66526292607008),(725,33853944816845430664527916),(726,37480722275694266527842348),(727,420),(728,15906472108),(729,424),(731,963856092365455392),(737,927827295346589784),(738,1819518574713471015),(745,1053929182612791326),(750,990912328102273181),(753,481935743771099215),(754,112443752373287389384835154),(755,481917599413035034),(756,119860592590929),(757,12987070839973459787793),(758,218255339962378),(761,222653386473482),(764,68725382553625),(766,1058470169796796570),(769,63140865388219903370051416335550390344),(771,224852409729034),(772,1012721393541430119660534218762),(773,213857293451274),(774,16926990787607296603275286),(775,216056316706826),(776,307039356319764441765379637276),(777,14315123789751604543522),(778,1824012830304206920),(779,1747451636638908488),(780,15089887040847405711394),(781,1058470171944501402),(783,486447589735653418),(784,3514655),(785,3547451),(786,120410886193306),(787,247605237042488134778759692312),(788,69519949954314326900072490),(791,50033685356566),(793,8486322008206566809616),(795,3514649),(796,981833103117312025),(797,1837523629186318408),(798,409871550515511325),(799,12765556774403601195019),(800,3383583),(803,579418203378434868471830667290),(804,1396148323769171990),(805,11437526291494759424041),(806,123624987840968476691021842),(807,309521583221999196218746953783),(808,17594266632214),(809,1058470171944599757),(810,309519165997517732022256468002),(811,7785300018),(814,3350823),(818,463920795304517711),(819,927828394320977935),(820,309521583996843522005055995938),(821,103366957998188231465033759),(822,1824007879146070043),(823,3547439),(825,309521584144435491191459741730),(826,1585333595462623264),(829,1585333595127021600),(830,114859537981668596111482906),(831,11585118278274758623261),(832,113811266068646),(834,3547447),(835,11142315338119512449038),(837,1842004685469507611),(839,15503999119),(840,1585333594590093344),(841,13356496664934795034666),(842,6288294709540321106910483858055195),(843,58830784872486),(845,15503843374),(846,6174670880),(847,544999334170386520),(848,3187015),(849,3219787),(850,1540281106246066246),(851,10551929453568162258970),(853,1824026575273435208),(854,842274297200484505),(855,396364600662482975),(856,1837537374155546696),(858,14942074387581001416719),(861,14351814606019314769930),(862,58830784905258),(865,30225322453892447301099559),(866,26391433527334),(867,50032946708506),(868,3481935),(869,3514703),(870,544997684231733304),(871,3187027),(874,6899870500373311791134),(875,66527433523256),(876,3394610785512998567958),(877,3514711),(878,3383643),(879,68725382578205),(880,103365435662481),(881,3514715),(882,62128313196576),(884,3948067152569081397327),(886,50583642456090),(888,10551893412126692392977),(889,66526628208720),(890,11142297321521979711530),(891,3925385792954811919891434392708540014956527630),(892,68727597793372),(895,463919145969901590),(896,8634058098081557733406),(897,3449191),(898,481918149437308975),(899,127008761372847),(901,1837523629521952844),(903,1035927977369919527),(904,299615342713873994420368801832),(905,3416427),(906,58830449360938),(907,3481963),(908,68724845707293),(909,1058448728514674830),(910,8080367507011749019670),(911,1053945129088696474),(913,1035907085977919535),(914,13825384526),(915,3481969),(916,48384350666774),(917,23575750736072334194630666),(918,113257751445536),(920,3416435),(921,113259898961952),(922,67133518578305132504567109716080394274),(923,563016479780823065),(924,409860003831472142),(926,6936818008622958862423),(928,4612231016111753887832),(929,26296202859679909463449626),(930,10551749296938616569873),(931,11585037196439035723823),(932,563016479982411856),(933,62129386946608),(934,20771641892937597324600794928722141218),(937,48383813427217),(938,463901001410535438),(939,563016481458970684),(940,68725584298016),(943,6789122479188201341073),(944,10551893420373029634070),(945,13577348635934461657136),(947,11142315338119445266446),(948,10551803340134145040398),(952,63777782030386),(955,1053962173465026702),(956,941321049181347888),(957,91277847448039477437923375),(960,14026506272),(963,86871083188257),(969,711654508400476190),(970,30226244885683268952932362),(972,927825091356991543),(974,1053962173397565454),(977,355810211233259542),(984,981868287556706328),(985,30225064149929771279728650),(988,986385636918493217),(990,409876500196892698),(992,12617982821814394675215),(993,8701453329566956643176049119846423),(997,68727597793371),(1000,1504253408134668358),(1003,118208171548814),(1008,120407194837134),(1014,117270269065095413030780960),(1018,3383355),(1026,66528238559257),(1030,1396148323836420118),(1034,846849518089044367295929499720),(1042,118208171557017),(1064,11437373169657520209951),(1081,203424282624101),(1082,14630715485),(1083,12987543773460409483296),(1115,1504246261309063238),(1116,1504264403250921542),(1120,1053941280395296874),(1121,11142342353119804121105),(1123,1666460520423489586),(1126,1053962723690922138),(1127,1058459725644046478),(1128,3449209),(1133,14362214489),(1136,13872496542763753201752),(1137,8486484160886587252763),(1143,12987232991552560046110),(1145,1053944579131293735),(1148,126453501706321),(1149,86871082934302),(1150,3481959),(1151,3473467),(1153,1058466873409683663),(1159,12987435652987310800928),(1161,3547423),(1162,708167596529302768272017711126),(1165,12987489725870190493728),(1167,16926990841650492131713038),(1168,14020088509751536082989),(1170,12617969311018801094687),(1172,1396148323836420134),(1176,103371644061157803948630038),(1177,14020088512500382261301),(1178,247616118444883924500303011850),(1180,1585335794216992797),(1184,968361891486441614),(1185,932341340871843994),(1187,3514721),(1188,3449143),(1192,3416379),(1195,33853022344527157685223464),(1197,3481903),(1200,1860019085455581206),(1201,26599578080275080573018134),(1202,13651572478434511044624),(1203,3449175),(1208,117659958714422),(1210,3416445),(1211,297135834677144667480610062360),(1212,14631493775),(1214,932341891634380959),(1219,1585317101915709472),(1220,119860592615502),(1222,711647909250457630),(1224,932341340804694166),(1225,1504264403250921486),(1228,59485062437019639940397353020015870024),(1236,8486430115490425069607),(1237,1035947767908458579),(1238,13208413754460270542886),(1241,7674638252319962136712),(1242,1053929181136314398),(1243,1053962173465280654),(1245,8634058125027579388063),(1246,247715023680618510),(1247,981886981669904411),(1250,15906513068),(1257,127007553347726),(1258,86871888756769),(1259,101717040799896),(1262,3449203),(1263,96218006151318),(1266,1558295504688332826),(1267,1711436585998450748),(1270,8486484158686758821927),(1272,96218006151321),(1273,113812742193233),(1274,102816753819802),(1276,1558296054712688666),(1277,1657386792527913033),(1278,3652689537967054798858),(1280,6862832853051513225232),(1281,1693419988129865753),(1282,10604159006),(1288,8670987648019868377263),(1289,13960339607),(1290,1666400589724663858),(1292,1053944579131490446),(1299,5829855740959857762334),(1300,66196326350660617758793871),(1304,13208332681418425950255),(1305,8043600154838469697559),(1306,113810192195734),(1307,1711436585663037469),(1309,1058466322848465038),(1310,13825605713),(1312,102260017848378),(1314,13872496541113814548536),(1317,96216797241383),(1324,85772108242972),(1325,96218677321870),(1326,12765709898994048819229),(1328,1058470170803519662),(1329,1711471770639212636),(1330,102264782659642),(1331,91819959640206),(1334,1058466323049865370),(1335,14020088508102268911676),(1337,8043708259925788049435),(1339,1044962121573064870),(1342,1585335794418778144),(1343,936862535503962271),(1344,120410617782426),(1345,837748699420827695),(1347,7969714099905478385800),(1348,13872514559909296537625),(1349,102815746990234),(1350,1058466322915647686),(1354,1585329197415661585),(1357,1585329197147611168),(1360,13356005721448725102666),(1362,1558295503815794717),(1366,1040449725517127830),(1367,1558314196654440474),(1368,936862535235395729),(1370,481918149437284378),(1372,119857371389982),(1373,788217906391629969),(1374,986376289995956366),(1376,1657386792527921231),(1382,8043600158136333500446),(1383,981886980864598043),(1384,8670987648569691291822),(1386,14497276114),(1387,13960339658),(1390,1666400589724794930),(1394,32439284351002),(1396,1468222412562219079),(1398,86446239720618523787264014),(1401,13208413754460270772294),(1402,8633913996085943459883),(1405,127008761307302),(1406,85772108693537),(1407,12765561280205473407007),(1409,102816283861146),(1411,13577857593823336398878),(1415,927828392173494287),(1417,7600878300365559554063),(1419,12322934004626561294410),(1422,14093852761),(1423,711654509138894875),(1426,109412145684622),(1428,129207784538314),(1429,12618036865563303231567),(1431,14020088505352482938909),(1432,1540278906014588953),(1433,1058470171944542317),(1434,13577857593820316500016),(1435,8043618185727237677083),(1441,13577366650333239771215),(1443,1058470171944542412),(1444,118761684885527),(1445,101166680875153),(1446,14430126223),(1451,101166882226237),(1453,123617129618052973334986786),(1455,127008761258150),(1456,14020088512500718198876),(1458,120407261962397),(1463,127008090284185),(1464,12765556774406822780959),(1465,13872987458212880384030),(1466,990912328102043805),(1468,87971601793169),(1470,1630361895557636173),(1471,15503999127),(1472,30226318708691662164000839),(1473,127008090284182),(1474,222108463186019),(1477,102816552403098),(1479,15503999151),(1481,1657393389933232205),(1489,102816485294234),(1497,846779546498138282),(1501,127008761233513),(1504,53199119357155448965939336),(1505,1058470171944599759),(1507,932333094467485841),(1510,118761685909711),(1511,262473514573395310948597170186),(1512,114363102478481),(1517,1666400588180938805),(1519,129207314809039),(1521,127007486197935),(1528,10201276503),(1529,986391685037899933),(1532,1035927977906790439),(1536,1693422187488665625),(1539,819717261635674166),(1543,96218408689806),(1544,1693422187489067096),(1545,12214255646),(1548,32039412254177977467813903),(1549,109413152407694),(1554,103365905481785),(1558,14362542169),(1560,11812593834),(1561,13872496542763753201720),(1566,118209245347999),(1568,1058472369826775214),(1571,14631010397),(1576,86871619870750),(1583,53199082463666751791022216),(1585,119856431865872),(1587,206716307021912),(1591,113261912137782),(1593,65288783476248604570755208),(1594,8043744286519219970071),(1599,1612347497450889254),(1601,113259362353233),(1604,96768767614991),(1607,1035941172315086919),(1609,127008760987814),(1614,8707921672960638042284),(1616,124806650757288),(1618,8121131120),(1622,109412398870107956040917039),(1630,129207784399023),(1633,13651032017342168522807),(1636,128657491050589),(1639,7018496128474099116123375454617626),(1648,13208350699117684908079),(1649,13872987473606244515896),(1650,7600896314764337471503),(1654,99517682008208),(1655,927820693310414895),(1666,981886981401468955),(1669,10201563225),(1670,10469965917),(1671,113260167405646),(1673,10469900381),(1678,86871620321313),(1680,128656685768782),(1684,85772108431393),(1693,1000289707586574404256400736290),(1695,85768148754511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514916 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5740ad83af0ee9 0x199c53b8169030a 0x1b0c174805e81f3 0x16bc3b6877502a2) (w 0x19bc12b81a304b2 0x17dc15f405f830e 0x1f8c28b852b0d86 0x17c0c284330faa)) (q (w 0x3e43aa825704b2 0x19bc4ee8c670f0e 0x16bc37587210e7e 0x7d40f5850b030e) (w 0x3e624f832104da 0x10cc0fc856b0e95 0x319c12c805f037e 0x142c0c3873f0cde))) (q (q (w 0x17e01380370f0e 0x1814098c6ab035d 0x30442bb85b51266 0x1dfc3b7873f0e9e) (w 0x1e1c0c2850b04de 0x11415386668297 0x26340a58a8282a3 0xd8c195815100be)) (q (w 0xc8404e817b01f2 0x127c0268027006e 0x6c00480f1025a 0x17e03881dd0042) (w 0x61c337833704ad 0x275419f80270366 0x7cc333409d825a 0x9b404e40f9808a)))) (q (q (q (w 0x1c402f86ad01f2 0x4b44ea801b009a 0x25e42c983a680bf 0x99413483590d1e) (w 0x73410e89d503f2 0x9fc1b186ad0282 0x1c40d8805f02e2 0x5ec00484bd01e2)) (q (w 0x4b44ea801b0042 0x110c1344009809a 0x1b2c2078cee80bf 0x28f4333813f034a) (w 0x4b40138b830732 0x24079849b06fa 0x5c4026801b0042 0x6c01080f300be))) (q (q (w 0x126c00a800906ba 0x8400480f3009a 0x26096803f0036 0x33b407b82bd06c5) (w 0x2fe40e840218602 0x159c29f82f314c2 0x2c407b82e50776 0x136c0c3866f0042)) (q (w 0x127c25d8129024a 0x110c4bc8b4d02e2 0x1a4001800d001e 0x114066802705f6) (w 0x5ec010c8251282 0x5c2004c01b0012 0x98c0b8401b8bce 0x17e0f08976809b))))) (q (q (q (q (w 0x1272034c06702e1 0x1812038c49b073e 0x16f40d78527044e 0x2e4c33986150b76) (w 0x17dc2dd409d8bbe 0x17bc04e84310de6 0x1c8439f82ed05d2 0x132c28586d712ea)) (q (w 0x33242c8409d894a 0x8b443488ab09c2 0x9340548141078e 0x2c07e80f7093e) (w 0xa1c01280810116 0xd1c1a288c10606 0x3324327408182f6 0x6ec23784df110e))) (q (q (w 0x32c00580cf076e 0xcac013882f0012 0xa1c457833f108a 0x22b41a383451182) (w 0x50c01e80ff01ee 0x940408149028e 0xd141a388c10606 0x7dc434402582f6)) (q (w 0x127c27384750b22 0x20620d8868807b 0xf40a781010ec2 0x121c1be80c90fca) (w 0x127c05986210db6 0x22ac63980f7027e 0x1f403c807b02e2 0xc0405383630506)))) (q (q (q (w 0x32c0bd803b1182 0xee01286e10012 0x2e3af800b01d5 0x2a00ccb4b0031) (w 0x29c0aa8019049a 0x1b840bd8b4b1182 0x26ca005c03b004a 0x2f0200cc24d01ea)) (q (w 0x55400c801d150e 0x2304142803b02f6 0x94370800b0602 0x103c1be82fc8033) (w 0x94409f88a30d96 0xf1c43488ab0772 0x2f040458045083e 0xa1400c80a901de))) (q (q (w 0xb9418088ad1182 0x24065817b0016 0x2e01d80250dc2 0x1f945b2862f110d) (w 0x20bc05e817b0306 0x2417f80cb004e 0x3322005c00b0f4e 0x22ac219852b16ca)) (q (w 0x6143f2813f128e 0x2e005878502f6 0x2c00cc4a51159 0x1e9a005c0090196) (w 0x62c3c28189032a 0x2e00587c70b1a 0x2c18d84331155 0x21e200ec1950f0a)))))) (q (q (q (q (q (w 0x110c4a040258032 0x65c45684a510f2 0x1bb200ec01d093e 0x22ba01dc6511692) (w 0x2b5421f803d942a 0x211414a84cb0e62 0x1e64568027105e 0x10fc26587310079)) (q (w 0xc421d8bce807b 0x12b41f3822b0b56 0x17fc2a6803b0966 0x17542a887590a1a) (w 0x1d444388af1992 0x2b5421f803d0516 0x743f2800b1126 0x142c3a786eb115a))) (q (q (w 0xbb42f8403d80f2 0x180c09e866900f3 0x28dc27e84b3095a 0x1ff42ea86df0e32) (w 0x1d3c39f800b1126 0x10fc32b407b8a16 0x13f4199807a80fb 0x20bc01e87c7115e)) (q (w 0x21a201ec8ad004e 0x2c45581ef0dca 0x1ee01e849f0a82 0x228c45585150d3d) (w 0xf424f88ad00f6 0x1ee214869c807b 0x2c66480190db1 0x1f94013882f018a)))) (q (q (q (w 0xf443c8887003a 0x19d4196805e814f 0x1bac1f4867d05aa 0x19044a889751292) (w 0x1a9c3a186430c8a 0x1d3a02fc295018a 0xcbc3d940a98a16 0x22b417682e913ce)) (q (w 0x17c08881150152 0x21e442288af01be 0x20bc00e87e5007a 0x1ff4449800b004e) (w 0x251c33a88ac80bf 0x2c02f88510d06 0x9c4178845052a 0xf443c801d0fca))) (q (q (w 0x14cc1d0893480bf 0x3144b189250153 0x1b6c3a1851d0052 0xa544288683128e) (w 0x2c44987fd0032 0x1f94013882f108a 0x13e401e8879003a 0x9200cc8af00be)) (q (w 0x107c0404025807a 0x121c299837d080e 0x191432089670dd6 0x121a040c0450016) (w 0x1b6c4a389250152 0x2043538115027e 0x21e4062800b004a 0x1ff400e87e5007a))))) (q (q (q (q (w 0x9c41788451126 0x96457805f09f2 0x1c2c24383a10a65 0x1862040c4f90d62) (w 0x1a2c1f4832f065a 0x1bac16a81e10102 0x19044a8894912ce 0x942ba86430c8a)) (q (w 0xa54457805f0032 0x2c44987fd108a 0x20bc01e8879018a 0x6600e87e5004e) (w 0x22b409a84e70ce9 0x2c0cd833f024e 0x6401e8879004e 0x12c4564025814e))) (q (q (w 0x190437580250f8e 0x20bc43c800b0d4e 0x22bc00e87e5004e 0x1294290401d807a) (w 0x22b401e88790016 0x66c19f8134804b 0x9427384fd0f8e 0x64457801d0202)) (q (w 0x23cc16a4019804e 0x61c29e8685008a 0x9600c8076803b 0x22ac36682251145) (w 0x1e9c45682ef004a 0x96013882f0032 0xf60058551115d 0xf202fc117179d)))) (q (q (q (w 0x643d388ad096e 0xf942fd8610807b 0x17d4297846b0756 0x51446886eb1406) (w 0x58436186450c82 0xbbc2af84110c1a 0x22b203bc0b9096e 0x1e9c013882f100a)) (q (w 0x142c31a40818032 0x90c31880a501ca 0x12dc177800b0ffa 0x9c41780b9115a) (w 0x177c08880190f4e 0x1dc45780810bc2 0x22b40128171007a 0x9c41787e51126))) (q (q (w 0x9600580190f4e 0x18dc310808f0241 0xb4448f86830052 0x211403a828b0962) (w 0x1ff43f280b9004a 0x9c41782ef0016 0x643d388ad096e 0x9601e88870f8e)) (q (w 0x21144b0873f1801 0x5cc05988af0716 0x221c0128193024a 0x9c41782ef007a) (w 0x1f1c00c87a7115a 0x2c36f88ae804b 0x1e9c01288ad096e 0x44c32840198032))))))) (q (q (q (q (q (q (w 0xbc0188714804b 0x7940f08254807b 0x304240864c80ef 0x23e10881708103) (w 0x5c2052c4270a79 0x1d342a740a7971e 0xa41f283148153 0x14f429086db0742)) (q (w 0xc6c09f87290ca2 0x2c631787f71102 0xc6c43187f306d5 0x14f401480a50a42) (w 0x4fc36d84850ca2 0x2f609f86db090e 0xe8440a86a10479 0x148418d86db0d4a))) (q (q (w 0x19943ee40cf827e 0x37e3ed87e30fb2 0x2f605e81530e51 0x396317893110c1) (w 0x84a075c4091541 0xc41e140ef84fa 0x2cac16b805502c6 0x259c36487d1084a)) (q (w 0x16cc290831b1226 0x3c61c281870b5e 0x3ce0e385f30cb5 0x1b1c4f28c1902c5) (w 0x3d609f86e30c42 0x183c02a81151379 0xb5417681c70cb2 0x61c3428295101a)))) (q (q (q (w 0x3f6062864881f3 0x11ec07fc5511095 0x12942a84113907a 0x1c2c0608606825b) (w 0x33e06784910d8e 0x3143f780f11045 0x2292078c0c51052 0x2f209ec8670dca)) (q (w 0x10c418d40bd81e2 0x68c0d0825a81e3 0x33c31f87388283 0x4fc371881f166e) (w 0x112c26587310536 0x33c0628490819f 0x132c39888730536 0x1302067c0cb0896))) (q (q (w 0x11ec2c3414392e2 0x13bc284877c828b 0x15b404e41479112 0x22b421486e88293) (w 0x21b444588b1114e 0x53e2f1886c8297 0x54621d867510d9 0x1bf2040c0810e15)) (q (w 0x319c44d41538c0e 0x1a7420284d282ab 0x207c348834282bb 0x251c4c3883f1092) (w 0x1f0c41a4169827e 0x19440ae887509da 0x57609f862102c6 0x29f20c1c49f0351))))) (q (q (q (q (w 0x116423d41a588f6 0x13e429841a9893e 0x17cc33141b38842 0x1b2c0c141cd841a) (w 0x61c09f831b1226 0x17440a9853a8307 0x161427384df087e 0x1a2c0d9870a83a3)) (q (w 0x29428586510dd6 0x20e403d8846814b 0x19d40a888b080f7 0x60e215818282a3) (w 0x7762a385491581 0x1a4431d84ad0971 0x78c07641eb8366 0x19745ad85f11252))) (q (q (w 0x1754490824903d6 0x6fc2b441e3852a 0x40438e41f381fa 0x1a2c32841f58ca2) (w 0x7dc05f860683ef 0x84626e84d083f3 0x17242e384af1331 0x2bfc26a831909d2)) (q (w 0x142c39f802d0056 0x16bc381813f0dc6 0x18ac35183ce8427 0x876395805b01ce) (w 0x2dc406083e31831 0x1540b142258a46 0x12b425982288457 0x142c03d86e50e42)))) (q (q (q (w 0x211c41c8429107e 0x1b8c08c815c80f7 0xb8c26f415d827e 0x1be430084e70616) (w 0x10ea116c1010baa 0x6ea11cc4290992 0x22c20ddc3c7071a 0x107c5ef40e981d2)) (q (w 0xea126c67b0477 0xee2768551093e 0x8a61b683e50451 0x772128c6471111) (w 0x1d6442542558a52 0x290441c4263907a 0x39c160860a84fb 0x1a741e28621069e))) (q (q (w 0x9f4422813f0636 0xa1641f87f11072 0x69c3fe84931005 0x6cc04041a78346) (w 0x20d42608c6f014a 0x208c414881f0fde 0x4fc365850b0dd6 0x7840d080f28103)) (q (w 0x14cc53e85e8814b 0x7e4345822a81e7 0x1fdc440888d03d6 0x142c375815d1116) (w 0x3e2115c13f0c42 0x341453981110fee 0x55c32884fb122a 0x8aa158c13f0c42)))))) (q (q (q (q (q (w 0x179c07642bb804e 0xce40d582e90e6a 0x21b443181070076 0x17cc34c86590576) (w 0x88c01586bb0c1e 0x1ce4572846d0346 0x27744a485550232 0x3b605f82950b5e)) (q (w 0x32c076822b10c1 0x155401382b1018a 0x182c11e87ec81db 0x261c1608169004a) (w 0x212441e88390d22 0x1884076883f0fe2 0x9c285813f0dd6 0x208c0ae882681db))) (q (q (w 0x3b40aec027103e 0x11243bf81e281db 0x1984141820d0586 0xac02285ed04ce) (w 0x58c0d181fb0446 0x2fc0ab8ae508da 0x1fd43a7873f0dd6 0x16bc4a4813f0c42)) (q (w 0x176c45a416982e2 0x152c21286170bae 0xa6c2e7840f0486 0x125c24d843f06fa) (w 0x16bc4ee813f0d96 0x173c2eb88b48357 0x1a2c49a86b10c76 0x14840aa84250ffe)))) (q (q (q (w 0x6ac24f86e50636 0x5a408a815f08a2 0x60c14a80b30aaa 0x16bc4ee87f50e7e) (w 0x10ec23384fe82d3 0x9ec12a82770dca 0x1d9c34381c1044e 0x19c41a883d10e0a)) (q (w 0x90c08a86c10dce 0x8dc22887690d16 0x19bc0b480570282 0x61c0c186eb0c42) (w 0x155414a87f5027e 0x5a605f80c5098a 0x1540b1827d0ded 0x20fc42581eb0c0e))) (q (q (w 0x188436586910fe2 0x2fc285813f0dd6 0x31406581691092 0x115401140ed81da) (w 0xd02011c4970936 0x6fc0d0826901f2 0x13c088817105aa 0x19443d18949008a)) (q (w 0x155414a85af0a7a 0x181c0f5884a81f3 0x9a40df82d5052e 0x13c0b887750506) (w 0x1bac4a4804500aa 0x142c2d7853d0f46 0x3e442487f1107e 0x14dc383404f81da))))) (q (q (q (q (w 0x20e414a87250b9a 0x54a076c5af13ba 0xa342e6853b0406 0x218c43787250492) (w 0x16bc4ee82950fe6 0x32c076817101f3 0x20e42aa80c5017e 0x3e40e340ed809e)) (q (w 0x444176860f0cb2 0x19442ab82d50052 0x16bc4a480ed0a7a 0x21b441c87f3052a) (w 0x7d2027c555009e 0x29416a40ed894a 0x29614a880d0222 0x2cc01380af1705))) (q (q (w 0x13c01380f98286 0x7dc0f588348287 0x20cc28586eb0286 0x1fbc40f88291046) (w 0x2bb2027c027009e 0xf7429b85cb0baa 0x18844ee81631a0a 0x10fc0ab813f0b5e)) (q (w 0x11422c8aad08de 0x2cc06280cb06aa 0x6c45144143809e 0xb64194812b0b32) (w 0xf6454683b30b06 0x342a08a77082a 0xe5c1aa81430d1e 0x2cc06280cb08b2)))) (q (q (q (w 0xc6a0a1c04f02ae 0xe5c24f841b083e 0x1294058415388b2 0x11468281530196) (w 0x50c027853d0ca2 0x11451d809682a7 0xc6a04bc53d072e 0x13a0b4c53d0afe)) (q (w 0x11cc0b44097812e 0x7414a81a90307 0x19440228101086a 0x50c0a9804f0a7a) (w 0xaa434482f68357 0x200438280770d6a 0xa544068111040a 0x32c23d84a5094e))) (q (q (w 0x40421a80190306 0x19444a4866f008a 0x13c2d781870a7a 0x5c40a18153012e) (w 0x33c41340978356 0x1144e940cf804e 0x7243b34143883e 0xb6c41841538d0e)) (q (w 0x54c0b880670ee6 0x454307865913a6 0x107c417814302c6 0x33c4b8859d049a) (w 0x1fbc20085550182 0x188440f87f50dd6 0x32c0c3866f027e 0x20cc02780af08b2)))))))) (q (q (q (q (q (q (q (w 0x5a2067c097004e 0x33c4b8872906fa 0x13c05784590196 0x21b2027c027012e) (w 0x8cc01140978696 0x33e0598b828047 0x173444685d51115 0x54e1be83528287)) (q (w 0x175417782f91405 0x28cc445879f111a 0x6ae343800a82d3 0x150407e81bf15f5) (w 0x2406585af1292 0x71e013804f006e 0x212c2398bbb0139 0x1fc442481a9108e))) (q (q (w 0x2406581c7107e 0x1504013804f006e 0x122422584ee838f 0x726062837d08e6) (w 0x78e41e81a90c5d 0xaac53680e10951 0x17340e0843f089e 0x25244ee80fd0ba2)) (q (w 0x31414a85af0aae 0x7de0308a3a83eb 0x6a40c2877508e6 0x2406581f5006e) (w 0x9c5688537006e 0x71e0e38171009e 0x32c2d7894903e5 0x9c02780370012)))) (q (q (q (w 0xaac0bf815883e7 0x14dc66185cd1112 0x20340d081c103e6 0x2524062829501fa) (w 0x32c2d789dd10e6 0x9c02780370012 0xdc06281c903c6 0x13c00480cb004e)) (q (w 0x5661cd8171038e 0x71e2a083d917c5 0x3820a1ccc30285 0x277412b86870a76) (w 0x7260c3866f0b5e 0x9b4123850106c5 0x14ec15585cc83c7 0x1bf40f186870392))) (q (q (w 0xacc07e81c10d16 0x2774337862305ca 0x155c0ad81111292 0xa541af85af030e) (w 0x3140bd855502ae 0x240658027006e 0x24d20e4c159009e 0x16441bf892507c6)) (q (w 0xc409f86db0d5e 0x4fc365899308f6 0x20e44238ce506be 0x55c0e4883f0fe2) (w 0x32c0138037018a 0x7260ac804f0012 0xc8401f853715b9 0x140c13f82831926))))) (q (q (q (q (w 0x188c17280fd037e 0x61c2ab894913ba 0x5ec0ab82950b5e 0x32c0138037018a) (w 0x1754054403f8012 0x211c424847b1096 0xfc41f87f11072 0x9c02780370012)) (q (w 0xfe0e4817102b2 0x7f42f986fd0a3d 0xfd418881110d16 0x277414a846d0e8e) (w 0x6840c386230b5e 0xbd40ad8498809f 0x19bc0bd81e3009e 0x155c17281870c46))) (q (q (w 0x252407e8295018a 0xdc00480cb0b5e 0x4640a6404f804e 0xb940df85028153) (w 0x16bc4a4855705aa 0x2d5a0a6c1870c46 0x124c41a415985ca 0x13cc417883115ea)) (q (w 0x223c12488a882b7 0x179c34a81a1038a 0x2524102815b052a 0xfc0c3866f0b5e) (w 0x3f20adc019004e 0x32c01b804f038a 0xb4a027c0270012 0x1dec0e2826d184a)))) (q (q (q (w 0x56e0ad81708393 0x1744537843f09c5 0x2a84187830d0782 0x40441684f30b02) (w 0x142c3a788310032 0x132c38985af13ba 0x7ce0138835007e 0x2d0a0facc1b0839)) (q (w 0xf040fa8823180e 0x13cc2c08aa103f6 0x20c4416815b0032 0x1c4c2858721004e) (w 0x7d6022803f0996 0x188441a81f302c6 0x1eca0f9c027027e 0xd9c04a82ad0ae2))) (q (q (w 0x1c0c18985d10b9a 0x61c31185af13ba 0x7d441a42038166 0x9c0f9815703d2) (w 0x167c11688a683d3 0x1d3c01f88a903e7 0x7d62d789dd0a16 0x17442e6846508a5)) (q (w 0x1b4c0fa8539041b 0x16bc4ee80c50d16 0x69c14a81110232 0x168410084ce83eb) (w 0x29429c85cd0b8a 0x7d440682d50be6 0x27744a48245034e 0xa5408881150b5e)))))) (q (q (q (q (q (w 0x16bc4ee8295118e 0x7a40ad8019007e 0xc341e6858e814b 0x1ac415a869d0876) (w 0x142c3a786eb0d82 0x167c44084cb0e26 0x1fdc2cf89fb0d16 0x2944718acf137e)) (q (w 0x1c8400c8119022a 0x1e2052c03f0a16 0x184c45385d50af2 0x229444788a9065a) (w 0x4368820d0a72 0x88c0d182090c16 0x1314236829515ca 0x16bc4ee850b0e7e))) (q (q (w 0x221401d88a880f3 0x70c43a852083eb 0xab41018613093e 0x8242e686bb0a96) (w 0xa5457285390446 0x16bc4ee870308da 0x2a5402d42038ca2 0x181c31686b10876)) (q (w 0x69c101405b8bda 0xec44441a78032 0x1e40fa81a71166 0x1a9c32880cb017e) (w 0x4fc3108019014a 0x229203cc03f03d2 0x6444288a903e6 0x16bc4ee850b0e9e)))) (q (q (q (w 0x1af2052c119007e 0x113427282010782 0x17442e681a1087e 0x32c14a853901fa) (w 0x40401380370012 0x252400c8111022a 0x29403c85af13ba 0x22040a48d04834f)) (q (w 0x69c56789bf0fee 0x2401b80cb014a 0x29608c802700f2 0x25245728a4b01f9) (w 0x3144de80450b5e 0x32c01b80a5034f 0x9c0ad80790012 0x219c0e8843a80f3))) (q (q (w 0x14fc14a861b07b2 0x1fec08881150202 0x277428586eb114a 0x238c013882d0b5e) (w 0xa62052c079007e 0x57c01c89930e4a 0xf0409f86cb0166 0x28f43b182c28073)) (q (w 0x1140df824f181e 0x1c8401c853d05aa 0xa542d789490fea 0x128c02d403983f6) (w 0x684437886302b7 0x15d407e8b17017a 0x9140ab80390196 0x1bac0528111022a))))) (q (q (q (q (w 0x4fc36586210fea 0xd3401385af1292 0xf5c1ec83c101de 0xfc29f81010c36) (w 0x7ac458403980f2 0x225c459886b03f2 0x186c1ec80390ffe 0x14fc08a810100f2)) (q (w 0xe601f87f50dd6 0x34421f825d0bdd 0x5a42b68a150baa 0x1fd439f80a51a0a) (w 0xa5401385af13ba 0x46401c89bf159e 0x2c40ad8574814b 0x220405280cb18ea))) (q (q (w 0xe456789bf0fee 0x44408a8119048a 0x4fc31087f50dd6 0xe8c02d4039804e) (w 0x208c26089931172 0x20d430d83c107b2 0x20a43f78831166e 0x4fc37586cb0072)) (q (w 0xfc013853f0fea 0x4540808079048a 0x8a434e40398222 0x88c0e6405b885e) (w 0x2b9405f81a30056 0xdbc063402b88da 0x2e4c25684030966 0xc5c2b685ef1866)))) (q (q (q (w 0x9c3f788291066 0x11f45e18080814b 0x156c049832f014a 0xd3441a81fb0632) (w 0x1cfc390853f01de 0xac418882d0fea 0x194409f862102c6 0x16141228039007e)) (q (w 0x16b2040c02700f2 0x16ec27484b304ea 0x17ac54a82db0b82 0x1004109821d0866) (w 0x1bac419815d0ada 0x20a441687f50e42 0xac41386c70fde 0x194409f862102c6))) (q (q (w 0x9c2c28245007e 0x30408f80f4814b 0x1fbc4188827014a 0x58c015882d1052) (w 0x9c09f86510c42 0x91403c8585007e 0xb52015c0810072 0x3a201cc7a31352)) (q (w 0xba4155886d00fa 0x24a40fe81e513fa 0x14ec0e285110eaa 0x1a2c37e86d3041a) (w 0x454088815f0282 0x61c33789dd0b0a 0x2b4401c80c5098a 0x252414a80790a7e))))))) (q (q (q (q (q (q (w 0xfc01581710b5e 0x192c436407d804e 0x1aec49482a90c26 0x218c4d4805303fa) (w 0x58c2368ae50fe6 0x2b4401c807d046e 0x18840b88079004e 0xac2d78949027e)) (q (w 0xe614a803f0a7e 0x1d54136843906c5 0x28cc0fd82e5033e 0x1a54494877d02be) (w 0x2b3c4f6808905aa 0x5c4013811911c6 0x61c33785af1292 0x1f614a803f0a7e))) (q (q (w 0x12d408383cf199d 0x206458889b1116 0xaa4040864b0319 0x17b449486990d7e) (w 0x7f4129824b0c16 0x2b9405f80530346 0x8dc328816308da 0x161414a803900fa)) (q (w 0x1884285817100f2 0x27744a4813f0dc6 0x10ea01cc02b0b5e 0x2b444118b1301c6) (w 0x5c40ab8101166e 0x20625980f080fb 0x18ec5e780e70c0d 0x6ec22f88330102)))) (q (q (q (w 0x209c36382250196 0x11402988cf15a2 0x19440b188230ee6 0x1b8c03e82370e8a) (w 0x4fc37586210d96 0x5c42c2853f0fea 0x20c43f78829007e 0xac03c8039004e)) (q (w 0x6f4020821e8057 0xa0c3dc89d501a6 0x5ec0a6817b04fe 0xe60778027006e) (w 0x194c01c8101034d 0x2406580c502ae 0xdc14a853f030a 0x15cc0274039804e))) (q (q (w 0xfc03c803902e2 0xa0c05440398056 0x13c0b881a7029a 0x32c062817b052a) (w 0x16bc4a48039006e 0xae013802b0012 0x6fc2ad815905a5 0x2524133826903f6)) (q (w 0x52406540398b5e 0x322416a40418012 0x13e2d789490a7a 0x48420783a309ed) (w 0xa1413e85870876 0x142c375883f1072 0x57c423813f0d96 0xf440f80bf0c0e))))) (q (q (q (q (w 0x1e63f888450526 0x13c463f83a5070d 0x83203ec8451086 0x1f416685d10092) (w 0x1b4435b80790802 0x31405f80010c1e 0x1c0c40f88430fe2 0xa4c01e85af13ba)) (q (w 0xa5c0414001908a 0xf042e887150b16 0x139c26f84e1087e 0x20e4142843b107a) (w 0x277428586eb103e 0x211c26587130b5e 0xac42280270526 0xe9427b4049807e))) (q (q (w 0x4842788c7f152a 0xa5c0df872b0c0e 0x20fc262801d1432 0x1c0c28586eb0fe2) (w 0xa4c01e82450b5e 0x210c422853d008a 0x12cc2f2401d8802 0x17ac26384e9047a)) (q (w 0x1cac30582db152a 0x20f433680250e76 0x14f40248401003a 0x20fc149803d0002) (w 0x1bac422881f0fe2 0x9c2d789dd0a16 0x9140158847007e 0x1a4442440018202)))) (q (q (q (w 0x119c5be86bb0c2e 0x20e42c3843b00aa 0x1bac42287f1107e 0x211c26587130a16) (w 0x194409f862102c6 0xa4c013881f0002 0x1c200ec02b007e 0x23cc278804986fa)) (q (w 0x32c32880b3003a 0x58c022881f0d4e 0xac09f86210002 0xe1a000c03f004e) (w 0x7606280bf03da 0x1c0c422857b1091 0x9c40f81c50b5e 0x40b8803f1086))) (q (q (w 0x212a000c02b108e 0x1e642480718082 0x1fc441f88470002 0xac013881f1086) (w 0x17cc1074001807e 0x14443aa802f0442 0x185a017c0bf02be 0x117c36388490102)) (q (w 0x1aec56881bb107a 0x1140298ce5119e 0x2243ba802f02c6 0x1fc441f8157048a) (w 0x14fc00085851086 0xfc09f8621108e 0x9c40f80c50196 0x744d6407d8056)))))) (q (q (q (q (q (w 0x20e2d787030102 0x22608b81671079 0x1fc420088490106 0x32c423803f1086) (w 0xac013881f018a 0x20e000807d02e2 0x119c01886070701 0x10ec4c984510472)) (q (w 0x57c04188390b0e 0x161442187f1107e 0x142c37588470002 0xfc09f86cb0c42) (w 0x9c015881f017e 0x212402489ac8107 0x16bc38188471086 0x207c06280cb0166))) (q (q (w 0x18840418163008a 0xfc013802b027e 0x21240f5807a8093 0x20e402a807b8c0e) (w 0x20fc04181630092 0x42c288430fe2 0x4fc310850b0dd6 0x9c40f80bf007e)) (q (w 0x1c8402d40498056 0xa0c3ba405b8a16 0x114023808384d2 0x185c35d808902c6) (w 0x1b3423485d500b6 0x20fc4248ce30102 0x211c2c288430fe2 0x4fc310850b0e7e)))) (q (q (q (w 0x5c406280cb007e 0xb2c0df800100fa 0x9c015881f0092 0x58c0188992808f) (w 0x11441e8403180aa 0x1bac0af82391326 0x188436580310a16 0x1140414055827e)) (q (w 0x1afc02a81630a26 0x20e42c380310bda 0x5c402481bf008e 0x1fc441f80bf00fa) (w 0x211c0008585103e 0xac09f86cb0c42 0x17ac3954047804e 0x91437587f11096))) (q (q (w 0x40421a883d004a 0xa42008001008a 0x211c285853d0ca2 0x3272024c0470056) (w 0x233c1728b4b0b62 0x5c40e2816f05a6 0x55c21a82790092 0x14fc000881f1086)) (q (w 0x16bc4a4813f0c42 0x194429e80450202 0xfc013802b008e 0x13c14b807a8093) (w 0x1bc40b887750506 0xa4024883919ca 0x55c02386510a7a 0x207c42187f1107e))))) (q (q (q (q (w 0x142c37580010b0a 0x9c015813f0c42 0x20fc03c4001807e 0x210c013881f0fe2) (w 0xac000803f108e 0x1e6404b8a448003 0xa6435886710da 0xf6421a80671881)) (q (w 0x164307862a8057 0x1f545008174807f 0xb940f140478002 0x1260c386230aae) (w 0xca4065404f852a 0xf64015824d09c2 0x107c5e680ca8057 0x29f43ac8675093e))) (q (q (w 0x40401587dd1572 0x8b2015c7eb0fd2 0x16bc4ee850b0e9e 0x10bc3ca40558fd2) (w 0x46c08e87590bbe 0x174c02a87dd01ba 0x1fac040802b0fca 0x1f7c3e787e90fce)) (q (w 0x40808047178e 0x1cc09f89470802 0x11e12687e88057 0x28c43f183970196) (w 0x251c0b88ad10a6e 0x42d78703027e 0x54134405586fa 0x7dc02a80670506)))) (q (q (q (w 0x14d403280b4802b 0x107c5e84015802a 0x1fac55787590782 0x4fc37180010fba) (w 0xaba02ac0150056 0x212c27681a50fae 0xb940ef4059907a 0x2b94406832b03f6)) (q (w 0xe202dc53f08da 0x16c02c40398506 0x61c342813f128e 0x2cc03280150056) (w 0x3fa02dc0550a6a 0x32a03cc83d0352 0x1744070809f089e 0x7841b1831d0a6e))) (q (q (w 0xb540fd82e50552 0x2b9440681710656 0x1e401c846d052a 0x14d403280b300b6) (w 0x61c342801500aa 0x5601585af13ba 0x1f54033828306ed 0x43ea801b0002)) (q (w 0x15600a80190056 0x21244258b1d0dbd 0x6e01c801a80b7 0x143f082a500b6) (w 0x15429a80650166 0x1600a80190056 0x1f9c02aca0501b9 0x4fc4a3805880b7))))))))) (q (q (q (q (q (q (q (q (w 0x14d403280b30036 0x5400c800500b6 0x1a72002c0010056 0x10fc48184e711f6) (w 0x7ec2cd85370ba2 0x16bc4ee829515ca 0x286200ac3d90faa 0xc1200dc06f14ce)) (q (w 0x35c3cb80cb13e6 0xd6c51a806b0026 0x32a015c13f128e 0x17ac3c44059894e) (w 0xd9413988db094a 0x19e623878080b7 0x4fc4a3805b028d 0x212c2f5884680b7))) (q (q (w 0x2cca03cc83d0eea 0x266404c85bb0a6e 0x32c22c87e30ada 0x20424f84ad09f2) (w 0x1fac175869d0b3a 0x1f7c3f488fb0fce 0x1c0c28587210802 0x1ac05a407b8b5e)) (q (w 0x124343407d946a 0x5d4059804505aa 0xa542f3810102e6 0x61c342866f0056) (w 0x22ca015c01b02e2 0x1263c582730a12 0x1ec03e802b0031 0x1faa015c0050002)))) (q (q (q (w 0x1f743b687e70bd6 0x409f8947013e 0x1ec02d80ca80f7 0x304a002c02b000a) (w 0x9c002802b8002 0x16e013802a800b 0xba417686551581 0x1fa45b986910ada)) (q (w 0x1cfc34e84670fd6 0x41437286eb0e42 0x1f643f187e70fea 0x1ee00087cf0faa) (w 0xa9451e8719097d 0x29841e08b6505f6 0x20e0b8813f0d96 0x5dc043849f0885))) (q (q (w 0x2265b280d705f6 0x1b92041cc3d0105 0x34346878d13094a 0x20c065815116ca) (w 0x4fc4a3807b0a7e 0x414566407b800a 0x25e0008083804e 0x303a04fca650b0d)) (q (w 0x844eb40a580c6 0x864117823106c6 0xf8453083db07e2 0x1ec04b853f004e) (w 0x9f41314021800a 0x17a4332813c812f 0x262443a859d094a 0x32c09f894702a2))))) (q (q (q (q (w 0x86002807b0042 0x28143558b850b99 0x20434e89dd0fd6 0x1f9c08282950b5e) (w 0x43ef87d50fd2 0x63c152407b8aaa 0x27c0a2810d019a 0x2a641c884b108e)) (q (w 0x5dc092805d0a1d 0x30b454d405d82e6 0x28c5b280c91a1e 0x2cc2ab82d5037e) (w 0x224065815100ba 0x1b6c4a386850e7e 0xa5409f81870a16 0x842c2807b0152))) (q (q (w 0x41409b4021800a 0x20c4bc812e80bb 0x1ee0108001000a 0x129407986e51165) (w 0x2260a8898910ea 0x44c04487f50dd5 0x14010807b0196 0x1bf45ad82608043)) (q (w 0xcbc21f80cb0a76 0x75c50a87710b9a 0x1a1414a85550baa 0x1ee2d789dd030e) (w 0x1482051c2950285 0x1bec355861508c2 0x281450a85cd0a76 0x27743ef87e90d22)))) (q (q (q (w 0x251c3f581b30b5e 0x168430c40a9827e 0x119c560863b0bb2 0x2040e18b7d0b9a) (w 0x26d4372843b0ada 0x1f8c3f387e9052a 0x1f7c3e787d50fb2 0x142c390813f128e)) (q (w 0x1c4c2d789dd0e06 0x277c0b840b58996 0x27c2bd80cd038a 0x2f642188471092) (w 0x30643382dd10d9 0x5c42f381010881 0x1c0c05e80c7987a 0x400c80b50b5e))) (q (q (w 0x343402287e0817b 0x10a425288770a36 0xa5446380c10dca 0x2f4065814502a2) (w 0x277409f89470d96 0x400c80b50b5e 0x25c06380ca817b 0x405a80bd0112)) (q (w 0x1409f89470032 0x127c5b740978042 0x27e2c3809f028a 0x1b9424f8b6f18a1) (w 0x417087d90fce 0x1401080970a82 0x5445b28d0e816b 0x343434787e0817b)))))) (q (q (q (q (q (w 0x255a063c6e5094a 0x1a440d984f51242 0x22cc17682e9194a 0x2f406384d71162) (w 0x32c02e81510112 0x64000809f016a 0x1cfc09f89470a82 0x84002850b0e9e)) (q (w 0x1a3c0bb4005812e 0x14015402196fe 0x1d644134005804e 0x4040ce80148057) (w 0xf6400084e10256 0x1e3c1948058802b 0xfec47785210a7e 0x4fc00a894709ce))) (q (q (w 0x43f583d90fce 0x11145e74015800a 0x2b9436384310066 0x2c7c31e8aa5011a) (w 0x4fc37187df0f5e 0x1db462885088067 0x251c019819b033a 0x16142008005027e)) (q (w 0x43ee87e70faa 0x1b7c0244015802a 0xce09f8947185a 0x16545a383f714fd) (w 0xa92024c3d915a2 0x12429f83710066 0x540c98199032e 0x19fc3be4033800a)))) (q (q (q (w 0x19fc44440498f16 0xa5402484331166 0x251c311820700f2 0x311c09f81870d3a) (w 0x540c981990066 0x13f45974015800a 0xcb417382348067 0x9d435881710c32)) (q (w 0xeb4136898d03ce 0x26428b8a950a12 0xcc3d7819d0eda 0x1fac2e988ef0f1e) (w 0x1a1431187210e9e 0x4fc0c3850b128e 0x1f7c3e787d50fce 0x12600a80050002))) (q (q (w 0x1c62019c59f0065 0x212c3ba87b70866 0x13f43c54059908e 0xc6c2908509040e) (w 0x4fc4a383fd093e 0x17e424f83fc80bb 0x1743d487c91166 0x10cc019878a80bb)) (q (w 0x1742db820703a6 0x64285874f00b2 0x64c0cc8197002a 0x314200ac0050092) (w 0x251c00287eb11de 0x1f643f386e5027e 0x342a024c0150002 0x343c68982a5021a))))) (q (q (q (q (w 0x64c0cb80870d3a 0x140248199147a 0x1c646854005802a 0x314439b40158636) (w 0x311a024c78f0fd2 0x251c297831b0476 0x72c38a4059827e 0x16bc4ee85d1087e)) (q (w 0x29643a987ba80bb 0x243a03cc78d0ed6 0x21c03c8d0b09fa 0x21e4d6810e80f3) (w 0x229c4d581b51151 0xa0c0b8408d9086 0x2234216816c812f 0x22cc3c5886f191e))) (q (q (w 0x27e10b81708133 0x5c2036c06d02e1 0x9940b840b583b2 0x31e122821a817b) (w 0x5c2066c26b02e1 0x1bc0b8406380c6 0x34612f817080df 0x2982069ca5b02e1)) (q (w 0x26ec0b840dd848a 0x38e4f8817081c3 0x5c2074ca1102e1 0x26440b840ef8e36) (w 0x3ce0f8817081e3 0x1c7a07acc3102e1 0x2aec0b840fd848a 0x41e2fe817081ff)))) (q (q (q (w 0x5c2087c97d02e1 0x1b540b841119286 0x45665e81708227 0x5c208bc68102e1) (w 0x6040b8410b8216 0x46e0c881708233 0x5c208ec36102e1 0x73c0b84035806a)) (q (w 0x4ae0e38170823f 0x5c2052c0a502e1 0xe40b8401b8036 0x4be00480ca8073) (w 0x1f7c3e780410fd5 0x43f487e30fce 0x104c0564137800a 0xd6c00880a5019a))) (q (q (w 0x1bc08881770202 0x4609b800502f6 0x1fc44248071108d 0xb540598a3480e3) (w 0x5ec4398071052a 0x27740c386850012 0x4f60e280050b5e 0x4f2038c83f00e1)) (q (w 0x440bd813700fa 0x4c29a4011800a 0x1d2420f88f91562 0x4445388851152) (w 0x14097817b00fa 0x3245f84011826e 0x1140bb80b30dfe 0x4f6097817b0a36))))))) (q (q (q (q (q (q (w 0x296052806314cd 0x1cfc365813d0051 0x38c097850b027e 0x1f12014ca3d02f6) (w 0x12942c884fd16ca 0x229c45288a910ce 0x1fcc020886e827b 0x50e431886b10da)) (q (w 0x22a443384290e91 0x51645388a5110a 0xe1459880870f55 0x16bc0a189670e06) (w 0x65405281c5025e 0x4409b800502f6 0x22dc1e080dc810f 0x50c36583850a7e))) (q (q (w 0xa451e812f027e 0x4409b8005010e 0x4bc0bd813d0053 0x21e0088137000a) (w 0x4404380290289 0x1e5a008c005025e 0x11459881770192 0x211c41c80db070a)) (q (w 0x2cc01c40299086 0x3fc031810102ee 0x5ec0718afc8073 0x18c09288cc80c7) (w 0x1b2c36d80290072 0x6c0978009027e 0x140bd81370022 0x221402088888053)))) (q (q (q (w 0x26451e87490fee 0x52c2528155014a 0x6c014850b0e7e 0x4dc002812f02f6) (w 0xa22014c0110032 0x6243cb40398e46 0x18e0bd87b706b6 0x21e0bd835b0159)) (q (w 0x722038c0711085 0x4040598ab50656 0x1444022817502ee 0x8140c386850cde) (w 0x19455e808c8133 0x22142738b74811b 0x2962cf861f0aa6 0x294433808d0071))) (q (q (w 0xcc2c782a50782 0x229c45488a50b3e 0x1c4c03882050132 0x132c390874f13ba) (w 0x64014850b0b5e 0x4bc0bd81370022 0x1ec43cd4011800a 0x7f419783108053)) (q (w 0x188c4ee82e9047e 0x61c2d7854f0d0a 0x1bcc3c44039852a 0x236253863880e3) (w 0x17545e180390255 0x1f3c2aa80090032 0x4bc25287eb0fbe 0x9d409886f28073))))) (q (q (q (q (w 0x1f3c3b688fb0a2e 0xfa04cc7e70fbe 0x6fc3b380c3005a 0x81429b858f0ac6) (w 0x1c5c4ad859f195a 0x1a6c0c3868511fe 0x1d3c499809900e6 0x1c9c2b585770af2)) (q (w 0x167c47f809d0a16 0x1f7c3e784010072 0x4bc3f487eb0fce 0x14ec14a8adc8073) (w 0x2814490403f8aaa 0xfc2cf8933035e 0x1d3c4ee86ab0df6 0x142c2d785770af2))) (q (q (w 0x1f3c3ec8591013a 0x12943f587e70fbe 0x1f5201fc12f0fd2 0x1543ef87cf00f6) (w 0x1fac01f80390fba 0x43ea87e70fd2 0xa92000c011000a 0x20e42c884fd16ca)) (q (w 0xe6425884700fa 0x21c0328abd00c5 0xfe000800502f6 0x2af40928045016d) (w 0x154c27384fd054a 0x4fc365803f1072 0x40bd80390032 0x2124002800908f6)))) (q (q (q (w 0xef201cc84b108e 0x2f1c29a81010166 0x13b42c88839010e 0x211c4258039107a) (w 0x4bc004817b08f6 0x13a01cc001000a 0x5cc0d587670166 0xe455e8125008a)) (q (w 0x61c337801b0032 0x140bd800100fa 0xfe1ca87ac8037 0xfc019835b1a51) (w 0x6c152817b0312 0x1f400c850b0e9e 0xe4000800502f6 0xce0bd8b648037))) (q (q (w 0xfe3d681950f15 0x1c2027cc2d0b85 0x13f40278195147a 0xa940c4818b007e) (w 0x1409780090066 0x8200dc01b0002 0x96a010c0a30a6e 0x2774010403383f6)) (q (w 0x14097817b0b5e 0x6c01c80010022 0x15142e6400180b6 0xf6431240058a96) (w 0x6e27588a48023 0xa9a010cc470d39 0x255a01cc06b01ae 0xac41a403f8b4a)))))) (q (q (q (q (q (w 0x4fc36d80e48057 0x16e1838000809f 0x18e000853f0229 0x10ec204810309ed) (w 0x139c1e085dc80cb 0x22a42cf86f90b1e 0x231c02e8539114e 0x1c5c09380750516)) (q (w 0x42d789dd0b66 0xdf4036841c80d7 0x14e438a8af30782 0x1c60fd85b311fa) (w 0x1c4454859f0679 0x229c2c088b480e3 0x1c60fd807100e7 0x168c2d284af0e21))) (q (q (w 0x329449c81c3051e 0x22cc00d88c7099e 0x1c441888a51162 0x1bac00c806b054a) (w 0x16cc47e850b0e7e 0x1c60fd85af13ba 0xa9403dc17f0225 0x1c4005806b13aa)) (q (w 0x192038c00103f6 0x152441a87eb1006 0x1604349871515e6 0x142c3758539099e) (w 0x1c5c47e81871226 0x219a032c0810b66 0x19403ec8a9021a 0x1c54202810280cb)))) (q (q (q (w 0x22cc00d81eb0e32 0x1ffc44b886b0fce 0x142c37580651062 0x22c2032c1871226) (w 0x1ec4ea408780e6 0xa94043806500f7 0x1c40fd801900d6 0x9b406a406b8002)) (q (w 0x6fc06680bd00d2 0x2fcc15240698af6 0x17543ab8a370656 0x46403488a90b3e) (w 0x115c19140718002 0x231c036828b01a6 0x142c3a7872100e2 0x16bc4ee85b311fa))) (q (q (w 0xe0c00040718002 0x24401e820a8133 0x13402281630a7a 0x2cd40df826d0442) (w 0x14e42b6857b160e 0x61c489850b0e42 0x1f402d85b311fa 0x1ec000403d80ca)) (q (w 0x28dc256803e809b 0x1a4449c81c3051e 0x6c4638ca50366 0x20c443588a51166) (w 0x142c3a786eb007a 0x16bc4ee85b311fa 0x22c4686843a807b 0xa94026803d10da))))) (q (q (q (q (w 0x1bac00c80710132 0xfe031806b0a16 0x2035c5810fd5 0x85400040718676) (w 0x1f604f800080f7 0x2048c1270001 0x48c000409f8252 0x29619f80008147)) (q (w 0x2056c3230001 0xc9400040b7864e 0x30e18f8000817b 0x2064c1d50001) (w 0x3bc00040d381d2 0x36e4fa800081af 0x206ec2b90001 0x3cc00040e58502))) (q (q (w 0x3be02d812081d3 0x2079c5650001 0x3f400040ff8716 0x40e2ee800081fb) (w 0x2089cbb30001 0x2a2c0004107820e 0x48e58180008243 0x2047c08f0001)) (q (w 0x1cf400041259716 0x4a602d8506824f 0x208ac1150001 0x42c000407580ea) (w 0x4ae5d180008217 0x208cc1190001 0x4d4000413188ee 0x46e08d8000826b)))) (q (q (q (w 0xd2000c11d0001 0x16c017403580b6 0x25427985d0805f 0x1ed202dc0bf0126) (w 0x12e41988350096 0xfa026c1330099 0x19ac436403f804e 0x25c425287e9114e)) (q (w 0x45a049c0cb0906 0xf2a04ac06d0eee 0x223444f84b3095a 0xa944f385211006) (w 0xcac07280a5188e 0x25208bc50b0e9e 0x76a08ec53f022a 0xa2c08e826d012e))) (q (q (w 0x640438117017a 0x14fc08a81fb007e 0x318c5b0878a822f 0x221404d88a8823b) (w 0x1f2a04dc0d5023a 0x35644288a90b3e 0x47641685811069 0x26dc06880a506c5)) (q (w 0xbcc1a982e506fa 0x13404382a5094a 0x45c0bd812f0016 0x7ec01f813f0db6) (w 0x22a2068c53f022a 0xfac2cf8611053e 0x10ec04084dd095a 0x231c00280c10dca)))))))) (q (q (q (q (w 0x16cc38b850b0dd6 0x30604385af13ba 0x45e0cd819d1235 0x294060828b0179) (w 0x14fc08a8065054a 0x31d40274137810e 0x24c252844b01be 0x21c09b8009025e)) (q (w 0x45409f86db0032 0xfc0fd80d10a7e 0x1a603480d4809f 0x322068c1210549) (w 0x774431404f809e 0xae637802a81ab 0x11429c80bb136d 0x61c489816303ea))) (q (q (w 0x2ee06585b311fa 0x2ec4db84a502a5 0x244c02a8163008a 0x2ee09f86db030e) (w 0x22cc2a8803b11b5 0x21c05d87e71112 0xfc03e81fb0032 0x13ba01dc04f0202)) (q (w 0x26dc1be83530f7a 0x1b6c080803f00da 0xec097807d027e 0x11845c0403b809e) (w 0x172c166855d0aa2 0x194436386a7095e 0x3294463801b1166 0x22943f388891062)))) (q (q (q (w 0x40400c8069112e 0x4640c389130802 0x23f4285873f0e42 0x18c2d789dd0b66) (w 0x18e01f804f0076 0x23f404b80690f0d 0x142c2d981310e42 0x4541528019014a)) (q (w 0x464026817b0a7e 0xee01f803b00c6 0xb34223857b1111 0x32c69080c103ea) (w 0x224108865100ca 0x6404180870056 0x142c375804f0202 0x1c5c47e813f0dc6))) (q (w 0x7ec01d803f0b66 0x26c128402b80fa 0x45c098826d012e 0x1bac01e82a5014a) (w 0xf6285874f0e42 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503450158),(2,24831107122),(4,1761313),(5,15704342561),(8,1058466323318300826),(10,83568252682269),(12,1917034),(13,128658296406115),(14,193140409412957761349448032266),(16,119857237065760),(17,8523382168583398432918),(18,409845160357314579),(19,183),(20,981897978665697304),(21,8486322023057422925856),(23,262474420197709230964178378775),(24,100955857984381888701390859),(25,1360181098864492558),(26,97317382635550),(27,12214255649),(28,14430101663),(29,1035941725963796526),(30,21377026328422741468159464244862439642351892946970),(31,126458535329838),(32,309521583996816497656566399009),(33,111611974221965),(35,871580820129416309267904069662),(36,711652312397307934),(37,12987327568791451648032),(39,1035927980457803822),(40,26599319866398691018670097),(42,981871587769540638),(44,1058459722355245088),(45,111834272426507666664382483),(46,8080367517457847828522),(47,17614299410440977953203345825040949275),(51,119860794458144),(53,5829680092880895819806),(55,113810124955694),(56,1548469),(57,1035893892577058858),(58,14698299549),(59,1360118426701742121),(60,12987435655186871353376),(61,15772000427),(62,15771983918),(63,69823436008529866393845783),(64,66528037380128),(65,981897979067891742),(67,126451891134506),(68,1585386929426980896),(70,119852606349337),(71,1417262),(72,14698127515),(73,103371644043208283001176146),(74,1053962173465100334),(75,11879456814),(76,14698234013),(78,2535600816101957642308332955123745),(79,14698143899),(80,1630431714076123171),(81,10671595675),(82,1548445),(83,15503999022),(84,47756481043932074882629662),(86,12617924778),(87,14564114486),(88,8043176780735476654102),(90,15503515694),(91,12617859226),(94,12617924762),(97,12684976283),(99,128654404575279),(100,1392794),(101,1753174),(102,93469629595694),(103,127008090284055),(104,11409768476),(105,1058470171877425198),(106,202323964862565),(107,129203757498414),(108,13577839586020957044783),(109,12416622746),(110,12416622762),(112,8634058125027579256878),(113,87971601784878),(114,12684869662),(115,409868250168680467),(116,1022418831782789166),(117,896306371543924375888534757391),(118,8080218887670598983702),(119,3320567071050024763402),(120,932332544376094766),(121,101166882201745),(122,11812552750),(124,1040444775834501143),(126,128654807089199),(127,1302685),(129,120960977551517),(130,113260301525022),(131,129207784128558),(133,15771820078),(134,563012081130143773),(135,932341891298746414),(136,932333094467485742),(137,103366308298922),(138,15772434478),(141,14429708334),(142,8486321991168163233834),(143,127005002899502),(145,11946664090),(146,12215206042),(147,846740507794825303),(148,1992482575181083197450),(149,12148097178),(150,563016479982411808),(151,704545),(154,8117414169228445196442),(157,932356183070220359),(159,428),(160,166029410197518),(161,927798153322094625),(167,7600599049153666572370),(176,1288047087694594070),(177,1288047087694594062),(178,1040449725315358862),(181,127006882013353),(188,118208171557009),(190,86446239594516636052193327),(193,69823103431138356519755798),(195,432),(202,10671562897),(214,8043600154838335938607),(215,14905419600110310195234),(220,69520835506133846121111594),(221,7933054828629254611086),(222,12081004712),(225,13208413748962376736809),(246,179772432990218),(247,127008761372879),(251,1058466322848465041),(281,119311441690777),(283,355810211233259546),(287,33800682143498843775908235369592869467923790790690),(288,1941645),(294,106394143082204136831901728),(299,1360113478899417102),(300,1360113478899384334),(301,1360112928808026126),(313,14362312793),(328,121510733349021),(333,24830951459),(337,563013732679901276),(338,1277980),(339,118211392749710),(359,1396146674501828646),(362,1396146124410372118),(363,30226355597675110175358986),(367,886435798775263908914981978191),(381,118208238706833),(388,97317450596494),(395,100063947694134),(397,5906235424),(398,129207784317098),(422,129207784276138),(425,103371201177208931308200006),(436,129207784661199),(441,14832845001),(445,986402131404865678),(452,1468229558850879559),(456,1540281106246066198),(458,13892837529),(474,511805451490984386646572047264783700131874),(476,15638077608),(489,118211392749713),(505,126452159619177),(508,981870486713802783),(513,299611715936415142285970522137),(517,113810125045910),(518,1504246261309063182),(529,15053052125886106181711),(538,1058466322848104590),(539,10469253151),(540,129207784415402),(541,1585329197416046624),(542,4237642504136466491770432380115204790121078818),(544,10738720922),(553,12470404365078758055954),(556,127008090284239),(558,819705165866516512),(580,47834259308566),(582,1040445322906222615),(583,122414291183437625738649622),(584,252567274286698577183388196886),(609,13651572465790865825842),(612,3724613747799608054975243769990684050920300571),(613,416),(614,1558296054712647754),(615,59380809392170),(616,8634112167667311427626),(631,119852807954519),(633,1053968768856514614),(645,413),(648,463901001343385614),(652,12765628834200420605963),(657,50583642497050),(661,193520221225040),(663,193520221224992),(664,193520221159456),(669,194620672491619),(670,17594266599438),(671,1884387),(672,1917155),(673,32342455257719094366240786),(679,68727597629496),(680,68725584363552),(683,30790016974870),(698,10551929453568162258958),(701,13208413754460539248678),(702,13282160193960348811304),(704,563012083009773610),(705,15638003880),(727,420),(729,424),(745,1053929182612791326),(771,224852409729034),(772,1012721393541430119660534218762),(778,1824012830304206920),(780,15089887040847405711394),(781,1058470171944501402),(784,3514655),(786,120410886193306),(787,247605237042488134778759692312),(788,69519949954314326900072490),(793,8486322008206566809616),(808,17594266632214),(810,309519165997517732022256468002),(811,7785300018),(819,927828394320977935),(822,1824007879146070043),(823,3547439),(826,1585333595462623264),(834,3547447),(843,58830784872486),(846,6174670880),(847,544999334170386520),(851,10551929453568162258970),(853,1824026575273435208),(856,1837537374155546696),(858,14942074387581001416719),(866,26391433527334),(869,3514703),(871,3187027),(877,3514711),(878,3383643),(880,103365435662481),(881,3514715),(882,62128313196576),(890,11142297321521979711530),(892,68727597793372),(896,8634058098081557733406),(897,3449191),(901,1837523629521952844),(903,1035927977369919527),(905,3416427),(906,58830449360938),(907,3481963),(908,68724845707293),(910,8080367507011749019670),(914,13825384526),(918,113257751445536),(921,113259898961952),(928,4612231016111753887832),(930,10551749296938616569873),(938,463901001410535438),(939,563016481458970684),(940,68725584298016),(944,10551893420373029634070),(956,941321049181347888),(969,711654508400476190),(974,1053962173397565454),(977,355810211233259542),(985,30225064149929771279728650),(992,12617982821814394675215),(997,68727597793371),(1042,118208171557017),(1081,203424282624101),(1082,14630715485),(1121,11142342353119804121105),(1123,1666460520423489586),(1126,1053962723690922138),(1127,1058459725644046478),(1128,3449209),(1133,14362214489),(1136,13872496542763753201752),(1143,12987232991552560046110),(1149,86871082934302),(1150,3481959),(1161,3547423),(1170,12617969311018801094687),(1187,3514721),(1188,3449143),(1197,3481903),(1202,13651572478434511044624),(1208,117659958714422),(1220,119860592615502),(1222,711647909250457630),(1225,1504264403250921486),(1236,8486430115490425069607),(1238,13208413754460270542886),(1241,7674638252319962136712),(1242,1053929181136314398),(1246,247715023680618510),(1250,15906513068),(1257,127007553347726),(1262,3449203),(1266,1558295504688332826),(1276,1558296054712688666),(1278,3652689537967054798858),(1282,10604159006),(1289,13960339607),(1290,1666400589724663858),(1299,5829855740959857762334),(1304,13208332681418425950255),(1307,1711436585663037469),(1310,13825605713),(1326,12765709898994048819229),(1329,1711471770639212636),(1344,120410617782426),(1348,13872514559909296537625),(1357,1585329197147611168),(1360,13356005721448725102666),(1366,1040449725517127830),(1367,1558314196654440474),(1372,119857371389982),(1387,13960339658),(1396,1468222412562219079),(1415,927828392173494287),(1426,109412145684622),(1428,129207784538314),(1455,127008761258150),(1456,14020088512500718198876),(1465,13872987458212880384030),(1468,87971601793169),(1473,127008090284182),(1517,1666400588180938805),(1558,14362542169),(1561,13872496542763753201720),(1571,14631010397),(1583,53199082463666751791022216),(1601,113259362353233),(1616,124806650757288),(1618,8121131120),(1648,13208350699117684908079),(1671,113260167405646),(1678,86871620321313),(1680,128656685768782),(1693,1000289707586574404256400736290),(1695,85768148754511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514916 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x22c443688750875 0x40400c8083007a 0x34c015850b0dd6 0xfc027803b0a7e) (w 0x218416f88888057 0x24c29f844b01a6 0x16cc47e813f0db6 0xec0158009025e)) (q (w 0x37407b402b807e 0x132201dc07d0216 0x10a4372843b0142 0x142c37581871226) (w 0x16cc38b813f0d96 0xf6285872101aa 0x34a01fcd2109a1 0x9c015404d8a7e))) (q (q (w 0x14640af86088057 0x41a027c5230e16 0x65c6164063813e 0x444059809f0e3a) (w 0x46c04f80cb01e2 0x18c04f88cd0056 0x196015853f0236 0x1940bd81111199)) (q (w 0x46c29f809f00c6 0xc7408740638056 0x13629f807d009a 0x38404a80130611) (w 0xac031804d00de 0x1bac04480ca8027 0x18c009811b0a16 0x2c9407040138056)))) (q (q (q (w 0x38c014406580de 0x1940658037011a 0xa608d804d02f6 0x1294292844b029d) (w 0x2c065802909de 0x134009817b00ca 0x9c01580630236 0x1f8c03587e48017)) (q (w 0x22342c088868027 0x20c2014c889110a 0x1f9a015c82f023a 0x1d5c41840138026) (w 0x136419882f106a 0xe001800701ad 0x22b2003c32b0179 0x314244406380e6))) (q (q (w 0xd4c27789710896 0x19609f86db0196 0x1a62a080a70015 0x1b6092806b80fa) (w 0x2cc0b18045002d 0x5e09f86510c42 0xd2037c16b0b05 0xc066800f002e)) (q (w 0x40400580f5016a 0x3282007c06b00da 0x1a200bc08f00e2 0xc01d400f801e) (w 0x2b404b82b71a3a 0x3284074801706c6 0x2c08f808f022a 0x1a4007806b02f6))))) (q (q (q (q (w 0x40054003804e 0x230c31940018006 0x6e412d898d0e1e 0xe2d9895b0cce) (w 0x7c03082870109 0x3640848aae8017 0xf04021800b02fa 0x5fc34e841f15ae)) (q (w 0x188415280e5188e 0x142c390813f0dc6 0xda409180bd037a 0xa74000853f00f6) (w 0x2e000829d01fa 0x96a007c6550879 0x107c022840d1352 0x10c1e0808b18be))) (q (q (w 0x5469f8d0e802f 0x256c00b819f0e66 0xa9409f85b30d96 0x311c4d98732802b) (w 0x165430d8241138a 0x14fc072817f002a 0x4143801f054a 0x1ec0de800b03f6)) (q (w 0x2c00180bd0246 0xe14e800103f6 0x228c45480070ead 0x18a402b80630a22) (w 0xc0158013007e 0x2c0fd8001053a 0x22bc1f98ce08007 0xc09240079152)))) (q (q (q (w 0x1e00388348007 0x58a005c25305a9 0x34ea00ac53d005e 0x144436280770d6a) (w 0x5e0e285b312b6 0x4fc31081410029 0xb3a00ac5b312b6 0x114a00fc28f05d2)) (q (w 0x1c2438686cf0cda 0x195c23083ad0afa 0xb2c166854f0be2 0x1754285873f0382) (w 0xbb40f385f0805f 0x7c12c825b0a86 0xb43d9401f805e 0x144426787150b4a))) (q (q (w 0x1fcc00b402d8a86 0x31406582a710d6 0xb3c16a80b3017e 0x540e2804500ae) (w 0x185200ac5af1292 0x1bec2bb846307ca 0x14ec2df85bd0df2 0x8fc2e6826f0b52)) (q (w 0x142c39085d5142a 0x16bc4ee80051292 0x229445488a7002f 0xa8400a80358ff6) (w 0x162d789dd000a 0x26341b1819f0091 0x1f8c3f586f504da 0x2f40fd828b000a)))))) (q (q (q (q (q (w 0xc038812b01b6 0x161400085b312b6 0x560fd812a800b 0x169c2d484030c4d) (w 0x1a7c03b8461087a 0xc5c2b68a151866 0xee41487ef1066 0x2f40fd828b106a)) (q (w 0x1c8415080710256 0x256c285874f0e7e 0x20c42d789dd0b66 0x40018005105a) (w 0x542c08018800b 0xfe2d988fd000e 0x231c0e182970059 0x22c4459801b1156))) (q (q (w 0xa8401f87ff112e 0x16bc4ee85b311fa 0x13843e58028805b 0x16cc38b858f0782) (w 0x228c5b084e70b3e 0x142c3a788a51152 0x5601688a7002a 0x2da014c3a50039)) (q (w 0x54038802b03f6 0x160018001000a 0x95a00ac1c50d89 0xd2016c5b312b6) (w 0xd8c145826d002a 0xa8403880db017a 0xc09581fb0b0a 0x4002803702f6)))) (q (q (q (w 0x6dc063812a800b 0xe00080050006 0x67c11980ab01f5 0x1e9446781bb0602) (w 0xa9a002c8670f06 0xe8c00e4035808a 0x21b43f9869f135a 0x71401a8b0f0e4a)) (q (w 0x1a9c05c80cb000a 0x1d1411b85b311fa 0x14c02286510166 0x40409f862102c6) (w 0xea002c0010006 0x7ec1e080e70252 0x233c1a688271652 0x208c3b9883106d2))) (q (q (w 0x143f7882d106a 0x1d140b1804500a6 0xc080853f046e 0x4fc31082a1036e) (w 0x142c3a7873f0e42 0x16bc4ee85b312b6 0x12b400740058002 0x26b4176869f0746)) (q (w 0x1fa45028b730ada 0x1f4c3f587e7038a 0x143e787df0fc6 0x1c8439f874f11fa) (w 0xa84000850b0b66 0x2ca41e08aae800b 0xda44678885001f 0x7645488670f06))))) (q (q (q (q (w 0x21b44708ae91359 0x1fcc30386b90e4a 0x740e28035161e 0x14fc35380bf0196) (w 0x142c39f86e3046e 0x194405985b311fa 0x58c02980450e8a 0xc080813f0c42)) (q (w 0x3c413401d8002 0x208c3b98369119e 0x58c022801d106a 0x8dc31086e30e8a) (w 0xc080853f027e 0x10e4089400f8002 0x1fa45138b72803b 0x540de898d0dc2))) (q (q (w 0x1f8c0fd80c300f6 0x74285873f0fce 0x4002800f0fa6 0x1e0a002c0030a7e) (w 0x1d1411b886707a6 0x1a9c06586510166 0x404000813f0c42 0x28c40148558801f)) (q (w 0x16cc47e87ff0036 0x15c42a14015838a 0x15ec0438bdb0a8e 0x1c00c853919c2) (w 0x8dc2d988fd002a 0x19442d789dd00b6 0x4fc310816300a6 0x1400781c50202)))) (q (q (q (w 0x14c2003c0010006 0x251c3aa85b90d56 0x71434b83a5027e 0x1f7c00981ff035e) (w 0x27743f589b517b6 0x1f9c2b887cf0b5e 0x16cc47e87e519c2 0x400387e3000a)) (q (w 0x92c3bc8416801f 0x2a841e0800f008a 0x16cc38b87e70026 0x1a5c1be87eb136a) (w 0x1f8c0e280050fca 0x3a009c001000e 0x4c3ec87e701d6 0x1fac4da85b30e2e))) (q (q (w 0x71400287e50d2e 0x1e00080070fc6 0x16fc1e0813b0ab9 0x167c55082530496) (w 0x142c39088310056 0x132c38985af0e06 0x114417882d09e6 0x8dc0b18823106a)) (q (w 0x61c48980070fa6 0x400180050202 0x1944353848c800b 0x14f2003c1871226) (w 0x5a007c0cb018a 0x4e2a782e9058e 0x251c0098a9b10dd 0xcc0644015827e))))))) (q (q (q (q (q (q (w 0x1cb400a88b3005e 0x58c0808b83093e 0x244c05980bf0282 0x11f40c3853d0cde) (w 0x3c00085850aaa 0xa2c0914015800a 0x1e4c14580748037 0x1f6404181050152)) (q (w 0x16142aa8015003b 0x343c5314015800a 0xa64378123017a 0xa2c2ab82e9002d) (w 0x16140b081010052 0x1d3c09f86210fe6 0x33a00bc86f0a16 0x155400b8013093e))) (q (q (w 0x15c43787f30b0a 0x32c06280168027 0x142aa8b0f0026 0x54000805710da) (w 0x16142aa801c8027 0x1032009c013000a 0x18644fe84230792 0x17432b85d90bae)) (q (w 0x96c138826f059a 0x2a040fd843f005a 0x4fc36580230192 0x40c3866f0282) (w 0x22d43d6879d0166 0x2fc457889f1166 0xc407740158172 0x1b2c310810d007a)))) (q (q (q (w 0x61c3378141027e 0x18840b1853d017e 0x7a00bc001027e 0x225c45588b1194a) (w 0x1cfc3428015002e 0x19bc0a085550a16 0x32c29e80bf030e 0x18840b181010aea)) (q (w 0x4d200ac001027e 0xcac3dd80178336 0x1be430084e70272 0x3484392886d0f36) (w 0x2e4080801510de 0x4fc310853d02c6 0x4d200ac50b0e9e 0x40409c87bb033a))) (q (q (w 0xcac27380010cce 0x181c04086b0803b 0x14c00e8651017e 0x18043f98863161e) (w 0x1be4285874f0e4a 0x15c437886d1a42 0x40098005002a 0x763808992802b)) (q (w 0x264c3c983c10205 0x4fc365801d020a 0xa8c27387d90fce 0x4c3f287e7140a) (w 0x4d2009c0150fd6 0x2940ce801d8122 0x10ec041879309ce 0x251c3f387d9020a))))) (q (q (q (q (w 0x540098667027e 0x6c02c40138002 0x10fc29b849f0ba2 0x40455681ef08b2) (w 0x15d40b180b30196 0x277409f86210a7a 0x5943d640158b5e 0x155c26180cb05de)) (q (w 0x14ec09188b50516 0x42424787cd0df6 0x4040af8435111a 0x161400a8045000e) (w 0x4fc31088030aaa 0x223200dc5af13ba 0x31445a80ed0922 0x6c2a081ef0196))) (q (q (w 0x6e20085551006 0x542a081ef001d 0x116424f8182801f 0xe2414d81ec802b) (w 0x13bc1d1847f004a 0x16bc4ee80b100ca 0x10d400a801f8196 0x1554003810102be)) (q (w 0x3c02980450802 0x5600280010026 0xf04145800b0b1d 0x114000837b01fa) (w 0x132c38981870d0a 0x10042aa859f003e 0x57c00c810100a6 0x15040f78045000e)))) (q (q (q (w 0x4c00d800f002a 0x60a005c001000a 0x1c0af800b11b6 0x11400a854103de) (w 0x1e0028013001e 0x2e44682730721 0xc6c3ee81f711f5 0xe5c22c849f0aa2)) (q (w 0x4fc4a38046801f 0x4c3f5800f0fb6 0x1fa200ac007000a 0x1f6c00a87dd025a) (w 0x143f58013001e 0x743d7400f800e 0x3940248a3711de 0x281415184e70027))) (q (q (w 0x1fac285874f0dd6 0x1f943f385d300aa 0x1e00387eb001e 0x441180f90f45) (w 0x3e00387d3000a 0x4fc4a3824d1065 0x128402f84cc802b 0x112c1d4842f0a46)) (q (w 0x209c3ac84ed0aa2 0x100441487d3002a 0x1164065813f0dc6 0x20d40578005001e) (w 0x5a00ac585000e 0x19d4048807f09ce 0x20cc025832b01da 0x4fc4a387d3009a)))))) (q (q (q (q (q (w 0x5e05784590196 0x112c248842f009d 0x209c3ac845d09da 0x1fbc3e98555002e) (w 0x1b8c31084011052 0x11640658831027e 0x544178835015e 0x1c002800f1062)) (q (w 0x164c3124005804e 0xb5414881bf16be 0x264052828b026a 0x240bd809100ea) (w 0xdc0628437006e 0x1409781870d0a 0xfe452e82a4800f 0xb94079400f825e))) (q (q (w 0xb42ab896504da 0x34409181fb0516 0x31402b87610202 0x16bc4ee813f0c42) (w 0x560c28133025e 0x1c944308989024d 0x3c052812f002a 0x1b6c01b80c50016)) (q (w 0x24097813f0dc6 0x40028007001f 0x10dc04888cc800f 0x3c00280070012) (w 0x219a003c001000a 0x3144de80570286 0x4002812f006e 0x9c00380030202)))) (q (q (q (w 0x3e21b8004800f 0x24400280090021 0x341dc89d2802b 0x31c5af85610362) (w 0xa441c780150a82 0x24404c80a5026a 0x140bd8001001e 0x10da006c007004e)) (q (w 0x9c00680030122 0x424291400d800a 0x4bc1fc8c47054a 0xd8c0378566801f) (w 0x155c16a82e5037e 0x48c09a828b06e6 0x294013803702f6 0xb5a00ac1870d0a))) (q (q (w 0x2494295857709f2 0x2224277888b013a 0x107c1e089e50fee 0x11402989d3083a) (w 0x400a8101137a 0x1b6c00589470dc6 0x9c01b80c5027e 0x4bc2d789dd10e6)) (q (w 0x1c032837d0012 0x34004800f004e 0x1044454007800a 0x1f043fb88851112) (w 0x21cc09f86db0016 0x26f400485af13ba 0x4bc0138037018a 0x1c01380030202))))) (q (q (q (q (w 0x4a001c005001a 0x139c55c84f5076a 0x153c3a0857905d2 0x251c39f874f013a) (w 0x1f7c3e7813f0a16 0x28143f58027006e 0x1f9c09787e9094a 0x31a001c0050006)) (q (w 0x3f4092829d036e 0x1e2c6418050800b 0x6b2003c27310de 0x1a72005c0cb185a) (w 0x28f4010400d947a 0x4fc4a38078801f 0xc41280ff02f2 0x560cc8b788027))) (q (q (w 0x18941e08719000d 0x9c51e82a50016 0x11040cb801301fe 0x1e0018001002a) (w 0x3a009c19905f5 0x4c003809f0146 0x654006400f8006 0x28c0078c470016)) (q (w 0xc0008007013e 0xc01c8007804e 0x440338a12801b 0x1c00180ff0816) (w 0x14000400f801a 0x2a22002c027001e 0x22343cf888b05de 0x1b7446889f9104e)))) (q (q (w 0x30b429786eb0dde 0xe5462380270196 0x14080809f0146 0x160018007001a) (w 0xa003c0270015 0x2e002817b0882 0x148c3df818b0ef9 0x4040038195025e)) (q (w 0x2404f80a3188e 0x400180050016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h57 h59 h61 h67 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514916 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4013 u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1032,Z1958,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,Z1214,Z2179,Z3577⟩,⟨Z618,(R u96 Z1432 96),Z2362,Z3786⟩,⟨Z782,Z1752,(R (R Z2694 u120 120) u124 124),Z3911⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4036,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1077 18),(R u48 Z2013 48),Z3337⟩,⟨⟨Z471,(R Z4152 u126 126),Z471,Z471⟩,Z1288,(R u48 Z2224 48),Z3609⟩,⟨Z643,Z1490,(R u48 Z2440 48),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2757,Z3932⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4058,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1121 82),Z2065,Z3460⟩,⟨Z525,Z1341,(R (R Z2274 u112 112) u124 124),Z3670⟩,⟨Z703,Z1532,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3859⟩,⟨Z922,Z1852,(R (R Z2884 u55 55) u64 64),Z3953⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4104,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1161,(R u34 Z2119 34),Z3521⟩,⟨Z584,(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z747,(R u128 (R u96 Z1652 96) 128),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2978,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4020,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1043,Z1971,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z404,(R Z4129 u120 120),Z404,Z404⟩,(R Z1231 u120 120),(R Z2196 u59 59),Z3586⟩,⟨Z622,Z1448,(R (R Z2379 u112 112) u126 126),Z3793⟩,⟨(R u48 Z790 48),(R Z1769 u3 3),Z2707,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4042,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u48 Z2019 48),Z3380⟩,⟨⟨Z498,(R Z4157 u126 126),Z498,Z498⟩,(R u18 Z1299 18),Z2231,Z3620⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),(R u48 Z2453 48),Z3830⟩,⟨(R u18 Z885 18),(R u34 Z1810 34),Z2768,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z303,(R Z4063 u124 124),Z303,Z303⟩,Z1131,(R u57 Z2074 57),Z3465⟩,⟨(R u67 Z543 67),Z1347,Z2285,Z3684⟩,⟨Z717,(R Z1551 u126 126),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨(R Z941 u3 3),Z1868,(R u57 Z2932 57),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4109,(R u67 Z343 67),(R u67 Z343 67)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3538⟩,⟨Z591,Z1398,(R u48 Z2330 48),Z3756⟩,⟨Z751,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),Z3085,(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4026,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1051,(R Z1984 u55 55),Z3321⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),Z2211,Z3593⟩,⟨Z630,(R Z1469 u61 61),(R u63 (R u48 Z2390 48) 63),Z3801⟩,⟨Z805,(R u67 Z1779 67),(R (R Z2726 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4046 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u48 Z2028 48),Z3412⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z4163 u120 120) u124 124),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1311,Z2239,Z3639⟩,⟨(R (R Z670 u69 69) u73 73),Z1510,(R (R u48 Z2459 48) u64 64),Z3835⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2805 u120 120) u126 126),Z3941⟩⟩,⟨⟨⟨Z310,Z4083,Z310,Z310⟩,Z1137,(R u57 Z2083 57),Z3491⟩,⟨(R u67 Z547 67),(R Z1364 u59 59),(R Z2299 u61 61),Z3703⟩,⟨Z721,(R u63 Z1571 63),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u67 Z951 67),Z1877,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4114,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1189,(R u98 Z2148 98),Z3545⟩,⟨Z606,Z1410,Z2337,Z3761⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),Z2654,Z3900⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4030 u120 120),Z158,Z158⟩,(R (R Z1070 u69 69) u81 81),(R (R Z2008 u111 111) u119 119),Z3328⟩,⟨⟨(R u1 Z424 1),(R Z4146 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,(R Z2220 u123 123),Z3598⟩,⟨Z634,(R Z1473 u61 61),(R u63 Z2398 63),Z3808⟩,⟨(R u96 Z811 96),(R u67 Z1790 67),(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4053,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1114 82),(R (R Z2061 u112 112) u120 120),Z3439⟩,⟨Z518,(R u82 Z1325 82),Z2243,Z3651⟩,⟨Z681,(R Z1526 u32 32),(R u57 Z2499 57),Z3841⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),Z2878,Z3947⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z4095 u120 120),(R Z322 u3 3),(R Z322 u3 3)⟩,(R Z1154 u55 55),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3500⟩,⟨Z557,Z1370,Z2309,Z3719⟩,⟨Z725,(R u96 Z1644 96),(R (R Z2616 u55 55) u59 59),Z3878⟩,⟨(R u67 Z962 67),Z1892,(R u57 Z2969 57),Z3969⟩⟩,⟨⟨⟨Z382,Z4119,Z382,Z382⟩,(R Z1203 u32 32),(R u98 Z2161 98),Z3566⟩,⟨Z613,(R u96 Z1421 96),(R u48 Z2343 48),Z3765⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),Z2665,Z3906⟩,⟨Z1021,(R u98 Z1944 98),Z3195,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4015 u126 126),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1037,Z1959,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R u96 Z1216 96),(R Z2191 u59 59),Z3578⟩,⟨Z619,(R u96 Z1437 96),Z2364,Z3787⟩,⟨(R u48 Z784 48),Z1754,(R (R Z2699 u120 120) u124 124),Z3912⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4038,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u18 Z1081 18),Z2014,Z3339⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,(R u18 Z1290 18),(R u48 Z2228 48),Z3610⟩,⟨Z647,(R (R Z1495 u95 95) u125 125),(R u48 Z2446 48),Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2761,Z3933⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4059,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1126,(R u57 Z2067 57),Z3462⟩,⟨Z528,Z1342,(R (R Z2275 u112 112) u124 124),Z3680⟩,⟨Z705,Z1534,Z2541,Z3860⟩,⟨Z926,Z1854,(R Z2885 u64 64),Z3954⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3524⟩,⟨Z587,(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3739⟩,⟨Z748,(R u96 (R Z1653 u95 95) 96),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z2984,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4022,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1044,(R Z1979 u55 55),Z3317⟩,⟨⟨Z405,(R Z4131 u124 124),Z405,Z405⟩,Z1235,Z2198,Z3587⟩,⟨Z625,Z1453,(R (R Z2381 u112 112) u126 126),Z3794⟩,⟨(R u48 Z792 48),(R Z1770 u3 3),(R (R Z2721 u55 55) u61 61),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4043,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u48 Z2020 48),Z3384⟩,⟨⟨Z501,(R Z4158 u120 120),Z501,Z501⟩,(R u18 Z1303 18),Z2233,Z3632⟩,⟨(R (R Z665 u69 69) u73 73),Z1500,(R (R u48 Z2456 48) u64 64),Z3831⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),Z2776,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z304,(R Z4064 u126 126),Z304,Z304⟩,Z1132,(R u57 Z2076 57),Z3467⟩,⟨Z544,Z1349,Z2294,Z3686⟩,⟨Z718,(R u63 Z1566 63),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z948,Z1872,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z4110 u120 120),(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3539⟩,⟨Z600,Z1402,(R u48 Z2331 48),Z3758⟩,⟨Z752,(R u34 (R u1 Z1669 1) 34),Z2647,Z3896⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z3086,(R Z3980 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4027,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1053,Z1985,Z3323⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨Z631,(R Z1470 u61 61),(R u63 (R u48 Z2392 48) 63),Z3803⟩,⟨(R u96 Z806 96),Z1780,Z2745,Z3922⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4048 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R u48 Z2031 48),Z3424⟩,⟨⟨Z512,(R (R Z4164 u120 120) u126 126),Z512,Z512⟩,(R u82 Z1316 82),(R u48 Z2240 48),Z3641⟩,⟨Z671,Z1519,(R (R u48 Z2460 48) u64 64),Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2871,Z3943⟩⟩,⟨⟨⟨Z314,Z4088,Z314,Z314⟩,Z1141,Z2086,Z3493⟩,⟨Z548,(R Z1366 u59 59),(R Z2300 u61 61),Z3706⟩,⟨Z722,(R u63 Z1572 63),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z952,Z1880,Z2965,Z3964⟩⟩,⟨⟨⟨Z353,Z4116,Z353,Z353⟩,Z1192,(R u98 Z2152 98),Z3546⟩,⟨Z607,Z1414,Z2339,Z3762⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),Z2655,Z3901⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4032 u124 124),Z159,Z159⟩,(R (R Z1072 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),Z3331⟩,⟨⟨(R u1 Z426 1),(R Z4149 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3601⟩,⟨Z637,Z1478,(R u63 Z2399 63),Z3813⟩,⟨(R u96 Z815 96),(R u67 Z1791 67),(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u82 Z1115 82),(R (R Z2062 u112 112) u120 120),Z3445⟩,⟨Z519,(R u82 Z1328 82),Z2253,Z3661⟩,⟨Z694,(R u96 Z1527 96),Z2511,Z3848⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4099 u124 124),(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1155 u55 55),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3505⟩,⟨(R u67 Z558 67),Z1381,Z2320,Z3722⟩,⟨Z726,(R u128 (R u96 Z1645 96) 128),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u67 Z963 67),(R (R Z1900 u69 69) u97 97),(R u57 Z2971 57),Z3970⟩⟩,⟨⟨⟨Z391,(R Z4120 u120 120),Z391,Z391⟩,(R Z1208 u32 32),Z2166,Z3572⟩,⟨Z614,(R u96 Z1425 96),(R u48 Z2344 48),Z3773⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2666,Z3907⟩,⟨Z1023,(R u98 Z1948 98),Z3196,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4017,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1038,Z1962,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R u96 Z1222 96),(R Z2193 u59 59),Z3579⟩,⟨Z620,(R Z1444 u124 124),(R (R Z2376 u112 112) u126 126),Z3789⟩,⟨(R u48 Z786 48),Z1763,Z2700,Z3913⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u18 Z1083 18),(R u48 Z2016 48),Z3341⟩,⟨⟨(R Z484 u2 2),(R Z4154 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1293 18),(R u48 Z2229 48),Z3612⟩,⟨Z648,(R (R Z1496 u95 95) u125 125),(R u48 Z2448 48),Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2762,Z3934⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,Z1129,(R u57 Z2070 57),Z3463⟩,⟨Z531,Z1343,Z2276,Z3682⟩,⟨Z711,(R u96 Z1538 96),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z935,Z1866,(R u57 Z2920 57),Z3955⟩⟩,⟨⟨⟨Z335,Z4107,Z335,Z335⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3525⟩,⟨Z588,Z1394,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨Z749,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3885⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2991,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4023,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1046,(R Z1982 u55 55),Z3318⟩,⟨⟨(R u1 Z408 1),(R Z4132 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,Z2200,Z3589⟩,⟨Z627,Z1455,(R u63 (R u48 Z2385 48) 63),Z3799⟩,⟨(R u48 Z795 48),Z1777,(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),Z2021,Z3385⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z4160 u124 124),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u18 Z1306 18),(R u48 Z2235 48),Z3633⟩,⟨(R (R Z666 u69 69) u73 73),Z1507,(R u48 Z2457 48),Z3832⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),Z2778,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z308,Z4079,Z308,Z308⟩,Z1134,Z2077,Z3488⟩,⟨Z545,Z1355,(R Z2297 u61 61),Z3688⟩,⟨Z719,(R u63 Z1568 63),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u67 Z949 67),Z1874,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z4112 u124 124),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1182,(R u34 Z2137 34),Z3540⟩,⟨Z601,Z1403,(R u48 Z2332 48),Z3759⟩,⟨Z755,(R u34 Z1719 34),Z2652,Z3897⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z3091,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4028,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1058,(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1248 57),(R Z2218 u111 111),Z3595⟩,⟨Z632,(R Z1471 u61 61),(R u63 Z2394 63),Z3805⟩,⟨Z808,(R u67 Z1781 67),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z218,(R Z4049 u126 126),Z218,Z218⟩,(R u82 Z1109 82),Z2041,Z3432⟩,⟨⟨Z513,(R (R Z4167 u124 124) u126 126),Z513,Z513⟩,(R u82 Z1319 82),(R u48 Z2241 48),Z3642⟩,⟨Z674,Z1520,(R (R u48 Z2461 48) u64 64),Z3839⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2872,Z3944⟩⟩,⟨⟨⟨Z315,Z4091,Z315,Z315⟩,(R Z1151 u55 55),Z2091,Z3495⟩,⟨(R u67 Z555 67),(R Z1367 u59 59),(R Z2302 u61 61),Z3716⟩,⟨Z723,(R u63 Z1573 63),Z2594,Z3876⟩,⟨(R u67 Z960 67),Z1881,(R u57 Z2966 57),Z3965⟩⟩,⟨⟨⟨Z365,Z4117,Z365,Z365⟩,Z1198,(R u98 Z2154 98),Z3553⟩,⟨Z611,(R Z1415 u32 32),(R u48 Z2341 48),Z3763⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1737 98),Z2656,Z3902⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4033 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1074 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3333⟩,⟨⟨Z459,(R Z4150 u124 124),Z459,Z459⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z638,Z1479,(R u63 Z2401 63),Z3816⟩,⟨(R u96 Z817 96),(R u67 Z1792 67),Z2753,Z3929⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u82 Z1119 82),(R (R Z2063 u112 112) u120 120),Z3456⟩,⟨Z522,(R u82 Z1331 82),Z2258,Z3663⟩,⟨Z695,(R u96 Z1528 96),(R (R Z2537 u81 81) u97 97),Z3854⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4101 u126 126),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1156,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3506⟩,⟨(R Z561 u73 73),(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z729,(R u128 (R u96 Z1650 96) 128),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z970,(R (R Z1901 u69 69) u97 97),(R u57 Z2972 57),Z3971⟩⟩,⟨⟨⟨Z395,(R Z4122 u124 124),Z395,Z395⟩,(R u96 Z1210 96),Z2170,Z3574⟩,⟨Z616,(R u96 Z1426 96),(R u48 Z2345 48),Z3774⟩,⟨Z779,Z1746,Z2670,Z3908⟩,⟨Z1025,(R u98 Z1949 98),Z3197,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4018,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1039,Z1965,(R u63 Z3246 63)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u96 Z1225 96),(R Z2195 u59 59),Z3582⟩,⟨Z621,Z1447,(R (R Z2378 u112 112) u126 126),Z3791⟩,⟨Z788,(R Z1768 u3 3),Z2706,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),Z2017,Z3368⟩,⟨⟨Z497,(R Z4156 u124 124),Z497,Z497⟩,(R u18 Z1297 18),(R u48 Z2230 48),Z3613⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R u48 Z2450 48),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1803 34),Z2767,Z3935⟩⟩,⟨⟨⟨Z302,(R Z4061 u120 120),Z302,Z302⟩,Z1130,Z2071,Z3464⟩,⟨(R Z536 u3 3),Z1344,Z2283,Z3683⟩,⟨Z714,(R u96 Z1540 96),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R Z940 u3 3),Z1867,(R u57 Z2922 57),Z3956⟩⟩,⟨⟨⟨Z336,Z4108,Z336,Z336⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3536⟩,⟨Z590,Z1397,Z2329,Z3749⟩,⟨Z750,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R (R (R Z3013 u121 121) u124 124) u126 126),(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4024,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1048,(R Z1983 u55 55),Z3319⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),Z2205,Z3591⟩,⟨Z628,Z1464,(R u63 (R u48 Z2388 48) 63),Z3800⟩,⟨Z804,Z1778,(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u48 Z2025 48),Z3399⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4161 u126 126),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1308 18),(R u48 Z2236 48),Z3635⟩,⟨(R (R Z669 u69 69) u73 73),Z1509,(R (R u48 Z2458 48) u64 64),Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z2789,Z3940⟩⟩,⟨⟨⟨Z309,Z4081,Z309,Z309⟩,Z1135,(R u57 Z2080 57),Z3489⟩,⟨(R u67 Z546 67),(R Z1363 u59 59),Z2298,Z3697⟩,⟨Z720,(R u63 Z1569 63),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z950,Z1875,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z346,(R Z4113 u126 126),Z346,Z346⟩,Z1186,(R u98 Z2145 98),Z3543⟩,⟨Z605,Z1404,(R u48 Z2333 48),Z3760⟩,⟨Z761,(R u34 (R Z1729 u2 2) 34),Z2653,Z3898⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4029,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1064,(R Z2006 u111 111),Z3327⟩,⟨⟨(R u1 Z423 1),(R Z4145 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u57 Z1251 57),(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z633,(R Z1472 u61 61),(R u63 Z2396 63),Z3806⟩,⟨(R u96 Z809 96),Z1789,(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z249,Z4051,Z249,Z249⟩,(R u82 Z1113 82),Z2044,Z3437⟩,⟨Z515,(R u82 Z1322 82),(R u48 Z2242 48),Z3644⟩,⟨Z675,(R Z1521 u32 32),Z2488,Z3840⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z2875,Z3945⟩⟩,⟨⟨⟨Z320,Z4093,Z320,Z320⟩,(R Z1153 u55 55),(R (R Z2112 u73 73) u97 97),Z3496⟩,⟨(R u67 Z556 67),Z1369,Z2307,Z3718⟩,⟨Z724,(R Z1574 u32 32),(R (R Z2615 u55 55) u59 59),Z3877⟩,⟨Z961,Z1886,(R u57 Z2968 57),Z3967⟩⟩,⟨⟨⟨Z378,Z4118,Z378,Z378⟩,Z1201,(R u98 Z2158 98),Z3559⟩,⟨Z612,(R Z1420 u32 32),(R u48 Z2342 48),Z3764⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),Z2664,Z3904⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3194,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4034,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1076,Z2011,Z3335⟩,⟨⟨Z460,(R Z4151 u126 126),Z460,Z460⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),Z2223,Z3603⟩,⟨Z639,Z1481,(R u63 Z2402 63),Z3823⟩,⟨(R u96 Z820 96),Z1799,Z2755,Z3930⟩⟩,⟨⟨⟨Z293,Z4057,Z293,Z293⟩,(R u82 Z1120 82),Z2064,Z3458⟩,⟨Z524,Z1337,(R (R Z2272 u112 112) u124 124),Z3665⟩,⟨Z697,(R u96 Z1529 96),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3858⟩,⟨Z917,Z1850,(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4103,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1158,Z2117,Z3517⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z735,(R u128 (R u96 Z1651 96) 128),Z2636,Z3882⟩,⟨(R u18 Z971 18),(R (R Z1903 u69 69) u97 97),Z2977,Z3973⟩⟩,⟨⟨⟨Z399,(R Z4123 u126 126),Z399,Z399⟩,(R u96 Z1213 96),Z2172,Z3575⟩,⟨Z617,Z1428,Z2354,Z3784⟩,⟨(R u48 Z781 48),Z1751,Z2671,Z3910⟩,⟨Z1027,(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),(R Z4009 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
