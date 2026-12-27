import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 548875) (lf 3020251149) (lf 66526963769417) (lf 3178861)) (node (lf 113810124955787) (lf 31339772698647) (lf 127558852821190) (lf 138548666662936)) (node (lf 119307280507017) (lf 1581231) (lf 8389599349) (lf 13825851470)) (node (lf 35736342732825) (lf 1504245711217672206) (lf 3260709) (lf 138552290541646))) (node (node (lf 11208351879) (lf 11879702695) (lf 123709622395033) (lf 3342709)) (node (lf 1812127763) (lf 66524816023593) (lf 1117024664621220008) (lf 136349911810076)) (node (lf 50031738707987) (lf 869298094524989600) (lf 1693419988130136120) (lf 123157516910646)) (node (lf 319523) (lf 131956429357200) (lf 3391803) (lf 15033213024))) (node (node (lf 5033385995) (lf 132503030849705) (lf 16980336797) (lf 3383707)) (node (lf 954862087519248530) (lf 33539064487979) (lf 68727060930637) (lf 131951999451166)) (node (lf 33537319477275) (lf 127008023109831) (lf 16980484285) (lf 131953878499386)) (node (lf 56628540153895) (lf 14564368595) (lf 3162443) (lf 136355146301546))) (node (node (lf 17043571204107) (lf 1482805) (lf 15436898466) (lf 136349106503696)) (node (lf 118208171548823) (lf 68723839311917) (lf 1648379043383132238) (lf 14631067738)) (node (lf 10671579287) (lf 14564270217) (lf 3244303) (lf 14630469699)) (node (lf 11879653543) (lf 119311441748119) (lf 3539291) (lf 11879653543)))) (node (node (node (lf 1335431) (lf 7315267629) (lf 136903762043093) (lf 3162479)) (node (lf 113811198828687) (lf 1396146124410372118) (lf 1908841) (lf 11678220316)) (node (lf 7969822186296669536392) (lf 1532063) (lf 68727597867093) (lf 1425509)) (node (lf 53330676293661) (lf 16174932169) (lf 3244331) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 792729753094504590) (lf 1794139) (lf 3424633)) (node (lf 12013707411) (lf 106115288719513) (lf 7181459531) (lf 11678236702)) (node (lf 87421711769739) (lf 811075) (lf 136905574121688) (lf 131953610063926)) (node (lf 1368227) (lf 5839151123) (lf 3350935) (lf 136354475212896))) (node (node (lf 13624270987) (lf 132504104607917) (lf 16980287645) (lf 11678122000)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 132507057873069) (lf 1425571)) (node (lf 12684894365) (lf 963883583378350214) (lf 3195139) (lf 113262583201856)) (node (lf 127005875364007) (lf 1777877) (lf 3342675) (lf 138555109113976))) (node (node (lf 43432789811215) (lf 7852204085) (lf 893029) (lf 11678187544)) (node (lf 118209782145171) (lf 139100906021021) (lf 7584161841) (lf 15436374118)) (node (lf 1318945) (lf 58829979607051) (lf 3522841) (lf 15704342595)) (node (lf 12416524425) (lf 118761685926038) (lf 3440993) (lf 12416524425)))) (node (node (node (lf 89070240874630) (lf 12684992683) (lf 123709622509721) (lf 3309935)) (node (lf 10035244966473436872712) (lf 35737953558581) (lf 132506789404841) (lf 10469531676)) (node (lf 32437673631771) (lf 1581121) (lf 139104933028021) (lf 16644423800)) (node (lf 53330676293649) (lf 16174932113) (lf 3309875) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 1558295504352788506) (lf 3219847)) (node (lf 14161207443) (lf 136902151184565) (lf 130307900334251) (lf 10603749406)) (node (lf 120407060603019) (lf 1745097) (lf 1121530463204868280) (lf 12482797626)) (node (lf 368681) (lf 118211795902611) (lf 3506497) (lf 16107044965))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 1843297) (lf 9664225296)) (node (lf 30238650327047) (lf 35738222026805) (lf 138554371817644) (lf 12483584058)) (node (lf 1302559) (lf 7047028807) (lf 3350935) (lf 12885729344)) (node (lf 1384489) (lf 16443416725) (lf 3490135) (lf 1384489))) (node (node (lf 87420906365067) (lf 16443154611) (lf 7047274535) (lf 113259898847256)) (node (lf 7896026205551422750854) (lf 139101174472877) (lf 16175177905) (lf 16107462768)) (node (lf 53328528793629) (lf 129206509461643) (lf 3359007) (lf 117661569302606)) (node (lf 58827831877675) (lf 1777753) (lf 3162467) (lf 58827831877675)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 136904298930389) (lf 3424627)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 136905372803241) (lf 123155772080156)) (node (lf 50029859659795) (lf 1441187618913452064) (lf 2039929) (lf 12214362166)) (node (lf 106113677893785) (lf 16175079569) (lf 3506487) (lf 128657491050586))) (node (node (lf 2885787659) (lf 106114751783085) (lf 16980386011) (lf 3441021)) (node (lf 86321931657363) (lf 136902151184537) (lf 129758144315562) (lf 123155906297886)) (node (lf 120407194820747) (lf 118211393167559) (lf 208915598835772) (lf 123157785346106)) (node (lf 1482921) (lf 119861130453138) (lf 3195205) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 3959873587) (lf 193520556769312) (lf 123154966773776)) (node (lf 87421443301523) (lf 68723570860085) (lf 925775) (lf 13825761358)) (node (lf 1288047087694594062) (lf 1777865) (lf 3514795) (lf 136352327729216)) (node (lf 3825606697) (lf 1540279456911474758) (lf 3391835) (lf 3825606697))) (node (node (lf 96216999387271) (lf 12685058197) (lf 128108608643271) (lf 126454038577176)) (node (lf 84628054252200188107210760) (lf 7084401006900703232156) (lf 203417436569650) (lf 12215238710)) (node (lf 35736342749201) (lf 1695823) (lf 3522847) (lf 126457662455886)) (node (lf 129204361715851) (lf 53332287348761) (lf 3342691) (lf 129204361715851))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315234859) (lf 66526963769369) (lf 3244397)) (node (lf 113811198697611) (lf 1396146674501828646) (lf 127558852821158) (lf 86871887822876)) (node (lf 6789122479188201341064) (lf 1581215) (lf 8121131061) (lf 14362722390)) (node (lf 53328528777241) (lf 13893198023) (lf 3309861) (lf 119861129461846))) (node (node (lf 11208417415) (lf 11745452199) (lf 136904298930329) (lf 3252619)) (node (lf 3422740499) (lf 66524816023577) (lf 1925227) (lf 138548935098396)) (node (lf 50031738707979) (lf 581699) (lf 1693419987324829752) (lf 12214640694)) (node (lf 352291) (lf 1728595) (lf 3440955) (lf 126458870415456))) (node (node (lf 5033517067) (lf 106114751783057) (lf 16980386005) (lf 83572547584016)) (node (lf 1237015) (lf 33539064487963) (lf 68726792233005) (lf 136350046027806)) (node (lf 10478020867438799962132) (lf 118211393151111) (lf 139104597409980) (lf 136351925076026)) (node (lf 56628540137479) (lf 1745107) (lf 3342667) (lf 138554169589866))) (node (node (lf 43431850270731) (lf 3825639475) (lf 15705333922) (lf 138548129792016)) (node (lf 118207768879239) (lf 68723839311901) (lf 1974385) (lf 15033172003)) (node (lf 10671579279) (lf 1663051) (lf 3522833) (lf 15033172035)) (node (lf 12416524455) (lf 118211661586583) (lf 3318163) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 119311441764505) (lf 3211631)) (node (lf 6420178585566483398790) (lf 12416639143) (lf 108807456308923179341512744) (lf 100066027552796)) (node (lf 7969822190145161576584) (lf 1499311) (lf 68727597867061) (lf 15436464230)) (node (lf 35736342700049) (lf 13893181585) (lf 3309867) (lf 128657222615126))) (node (node (lf 9740205152083657170950) (lf 1450033) (lf 190221619183690) (lf 3449251)) (node (lf 14161191059) (lf 136902151184567) (lf 7181459499) (lf 100066161770526)) (node (lf 102814874558611) (lf 630857) (lf 136905574121656) (lf 136351656640566)) (node (lf 1400995) (lf 6107586579) (lf 3375425) (lf 138553498501216))) (node (node (lf 11476885643) (lf 132503030833297) (lf 138553499271380) (lf 100065222246416)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 139104127639725) (lf 12214255651)) (node (lf 12684861589) (lf 1035941177416278150) (lf 3227907) (lf 117660629778496)) (node (lf 127005338427527) (lf 16443449557) (lf 3359063) (lf 127005338427527))) (node (node (lf 43432789794827) (lf 4094074901) (lf 958565) (lf 100065759117336)) (node (lf 118208171532423) (lf 106115557138589) (lf 62129722695729) (lf 15704342563)) (node (lf 18144022470681) (lf 99740291179273090748661770) (lf 3244315) (lf 16107044931)) (node (lf 15637881001) (lf 972895731106496662) (lf 3490145) (lf 15637881001)))) (node (node (node (lf 1006706695) (lf 15906218155) (lf 136903762043081) (lf 3457393)) (node (lf 9731956873) (lf 66524279136309) (lf 136904835915977) (lf 113260167282716)) (node (lf 50029859676187) (lf 35738222010417) (lf 136905641074869) (lf 16912859260)) (node (lf 88521357631641) (lf 16175079625) (lf 3359031) (lf 123159932829786))) (node (node (lf 900812294115631238) (lf 62126769446953) (lf 14698569931) (lf 3375485)) (node (lf 14161240211) (lf 136901614280857) (lf 129758144512202) (lf 113260301500446)) (node (lf 102815008776339) (lf 1736904) (lf 2072701) (lf 113262180548666)) (node (lf 10773348927599370633250) (lf 120410819158163) (lf 3522881) (lf 16643981413))) (node (node (lf 24740957921293) (lf 7084346957107568115856) (lf 23623114840) (lf 113259361976336)) (node (lf 47830836371463) (lf 35738222026797) (lf 138554573168812) (lf 12885426211)) (node (lf 18144022454287) (lf 1646791) (lf 3416479) (lf 126456722931776)) (node (lf 3288670247) (lf 1761367) (lf 3539287) (lf 3288670247))) (node (node (lf 96216999387275) (lf 12685090997) (lf 6913024071) (lf 117657945423896)) (node (lf 1253401) (lf 139101174472861) (lf 132506990739632) (lf 16643981347)) (node (lf 18144022437905) (lf 129207314768011) (lf 3408159) (lf 119860592590926)) (node (lf 58827831861259) (lf 53332287348821) (lf 3195235) (lf 58827831861259)))) (node (node (node (lf 4764917767) (lf 8707709976289488486540) (lf 123709622493337) (lf 3506547)) (node (lf 1204243) (lf 66524279136297) (lf 136904835670185) (lf 126454307012636)) (node (lf 32437673615371) (lf 1441187618913386528) (lf 66528305946681) (lf 113261912113206)) (node (lf 123705863938201) (lf 131956429406408) (lf 3522871) (lf 131956025983066))) (node (node (lf 2885804043) (lf 97318524526737) (lf 15101288605) (lf 3473789)) (node (lf 117108257235091) (lf 136901614182553) (lf 129207784521898) (lf 10604027934)) (node (lf 120409073868947) (lf 127007486189767) (lf 208915598770236) (lf 12483076154)) (node (lf 1482925) (lf 1744981) (lf 3293509) (lf 136354877866086))) (node (node (lf 94567664820362) (lf 92484965266054652776169490) (lf 193520556769312) (lf 126453501706256)) (node (lf 118207768879251) (lf 68723570860077) (lf 876647) (lf 14362001443)) (node (lf 1288047087694561294) (lf 1908937) (lf 3547567) (lf 138551351017536)) (node (lf 3288670217) (lf 1540279456911474710) (lf 3440987) (lf 3288670217))) (node (node (lf 113809185431687) (lf 16443220149) (lf 128108608643239) (lf 128653061865496)) (node (lf 84122774184073) (lf 9298023808194401697964) (lf 203417436438578) (lf 12483674170)) (node (lf 53328528793617) (lf 5302214727) (lf 3178789) (lf 128656685744206)) (node (lf 6862972516324592599178) (lf 66526426882121) (lf 3178857) (lf 6862972516324592599178))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 103972048106303450790821912) (lf 3309933)) (node (lf 113810124955783) (lf 1396146674501828630) (lf 127558852591782) (lf 10469269532)) (node (lf 7969714099905612644488) (lf 1532087) (lf 8389566549) (lf 14631157850)) (node (lf 35736342732817) (lf 113813011087502) (lf 3326245) (lf 123159664394326))) (node (node (lf 13355901063) (lf 11745452175) (lf 136903761928345) (lf 3375481)) (node (lf 5570224147) (lf 94300641436780481642561560) (lf 7315742819) (lf 10603487262)) (node (lf 85231410240267290920763402) (lf 614467) (lf 136905641238745) (lf 126456051843126)) (node (lf 417827) (lf 6107603027) (lf 3506491) (lf 128657893703776))) (node (node (lf 10403045515) (lf 132503030849681) (lf 15101239453) (lf 85771570872336)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 110016382146554406048989228) (lf 138549069316126)) (node (lf 10478020867438799962124) (lf 127007486173319) (lf 3162371) (lf 138550948364346)) (node (lf 10847144904496058220550) (lf 16443416787) (lf 3490127) (lf 136355548954736))) (node (node (lf 17043571204103) (lf 7852171315) (lf 827491) (lf 85772107743256)) (node (lf 118209782161559) (lf 139100906021045) (lf 7584194665) (lf 15033720928)) (node (lf 10671546511) (lf 50033081294923) (lf 3211543) (lf 827459)) (node (lf 15637749927) (lf 118761685926086) (lf 3375457) (lf 15637749927)))) (node (node (node (lf 1335435) (lf 7315234829) (lf 123709622509769) (lf 3244399)) (node (lf 1187857) (lf 12282290327) (lf 136905372803303) (lf 102265050841116)) (node (lf 7969822190145161560200) (lf 1499295) (lf 112434676557187076642734132) (lf 15704899690)) (node (lf 53328528744465) (lf 16175079631) (lf 3326251) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 35737416605713) (lf 190221619183642) (lf 3506553)) (node (lf 10403111059) (lf 136901614297241) (lf 7181262891) (lf 102265185058846)) (node (lf 120407060603027) (lf 696397) (lf 136905573990584) (lf 138550679928886)) (node (lf 1466531) (lf 102157552558725185994768402) (lf 3408193) (lf 15435874405))) (node (node (lf 13624369291) (lf 106114751733905) (lf 123159933780124) (lf 102264245534736)) (node (lf 30238650327059) (lf 12685107371) (lf 139104396091565) (lf 12215148598)) (node (lf 12684861581) (lf 1035945575462789254) (lf 3293443) (lf 119859653066816)) (node (lf 6715398561535624495238) (lf 2007253) (lf 3408215) (lf 6715398561535624495238))) (node (node (lf 43432789794823) (lf 12416622771) (lf 1892455) (lf 102264782405656)) (node (lf 118209782210711) (lf 139101174472885) (lf 1657386792527921200) (lf 15704809578)) (node (lf 18144022470673) (lf 129207314800843) (lf 3391773) (lf 16643981379)) (node (lf 15637749897) (lf 118761685827734) (lf 3514795) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 119311441666201) (lf 3359091)) (node (lf 11879456911) (lf 35737953558569) (lf 136904835915945) (lf 117658213859356)) (node (lf 50031738724379) (lf 35738221944865) (lf 136355885252788) (lf 102266795671606)) (node (lf 106113677910169) (lf 15101141137) (lf 3408183) (lf 14630559834))) (node (node (lf 1138699) (lf 62126769446929) (lf 120410617757850) (lf 3391869)) (node (lf 14161436819) (lf 106115288604825) (lf 129758144512170) (lf 117658348077086)) (node (lf 120407194820755) (lf 1630279) (lf 208915598835820) (lf 117660227125306)) (node (lf 1417379) (lf 120410953375891) (lf 3547567) (lf 16912449637))) (node (node (lf 42333143965709) (lf 8855301943827497320616) (lf 193520556769312) (lf 117657408552976)) (node (lf 47832447049751) (lf 35738222026781) (lf 925803) (lf 12886237248)) (node (lf 17044242358287) (lf 14564270279) (lf 3449251) (lf 128655746220096)) (node (lf 3825541159) (lf 48934106587159) (lf 3293529) (lf 3825541159))) (node (node (lf 113809185431691) (lf 12416622741) (lf 6913024039) (lf 119856968712216)) (node (lf 48932092911641) (lf 139100905971869) (lf 7852417075) (lf 16912449571)) (node (lf 35736342749209) (lf 119860593516682) (lf 3440927) (lf 123159127523406)) (node (lf 10994736873683535806474) (lf 53332287348809) (lf 3228003) (lf 10994736873683535806474)))) (node (node (node (lf 4765048839) (lf 97318524510375) (lf 136903762026649) (lf 3539315)) (node (lf 1543675923) (lf 66524279136281) (lf 1080992019110232232) (lf 128653330300956)) (node (lf 50029859659787) (lf 1441187618644951072) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 106113677861009) (lf 123159128375440) (lf 3211577) (lf 136354072559706))) (node (node (lf 5033287691) (lf 132503030849709) (lf 16980336853) (lf 3506557)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 1941613) (lf 126454441230366)) (node (lf 120409073868939) (lf 127008023060679) (lf 16980549869) (lf 126456320278586)) (node (lf 98967590600866) (lf 7852433491) (lf 3211591) (lf 138553901154406))) (node (node (lf 94568470126730) (lf 837769598330101922) (lf 1859683) (lf 128652524994576)) (node (lf 87421443301511) (lf 68723570860061) (lf 876623) (lf 14362632278)) (node (lf 1288046537603203086) (lf 1646729) (lf 3383707) (lf 13825065027)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3473755) (lf 7046832169))) (node (node (lf 113810124972175) (lf 9002857885867424759956) (lf 128108608413863) (lf 131951596797976)) (node (lf 101715094462613) (lf 1581243) (lf 203416228479026) (lf 12886327360)) (node (lf 53330676293663) (lf 5302214671) (lf 3195173) (lf 131955220676686)) (node (lf 1417261) (lf 66526426882073) (lf 3211625) (lf 1417261))))) (node (node (node (node (lf 1204359) (lf 3288702989) (lf 123709622509781) (lf 3342701)) (node (lf 113811198697607) (lf 1396146674501730326) (lf 127008761233574) (lf 10940022812)) (node (lf 7969822190145161576596) (lf 1532079) (lf 8389566517) (lf 15033811040)) (node (lf 53328528777233) (lf 15101190345) (lf 3309863) (lf 14362124374))) (node (node (lf 13356032135) (lf 11745419407) (lf 9150593986187708924056) (lf 3408249)) (node (lf 5570453523) (lf 136901614297269) (lf 7315742763) (lf 10940039198)) (node (lf 87421711769747) (lf 680003) (lf 136905641238713) (lf 128655075131446)) (node (lf 811043) (lf 6107619411) (lf 3522875) (lf 131956428636256))) (node (node (lf 11476787339) (lf 106114751766673) (lf 16980385949) (lf 86871082516496)) (node (lf 30238650343447) (lf 1414163272303001626) (lf 139104396091627) (lf 1425443)) (node (lf 86322065875085) (lf 127008023044231) (lf 3187075) (lf 12885450816)) (node (lf 127005338443943) (lf 14295916693) (lf 3293523) (lf 138554572243056))) (node (node (lf 43431850270727) (lf 4094107701) (lf 860261) (lf 86871619387416)) (node (lf 118208171532435) (lf 139100906021037) (lf 7584194609) (lf 15435874339)) (node (lf 720663361889681550) (lf 50033081278475) (lf 3490073) (lf 15435874371)) (node (lf 12416589993) (lf 972895731106496662) (lf 3408225) (lf 12416589993)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 136904298930391) (lf 3285391)) (node (lf 10035244966473436872716) (lf 1515577) (lf 132506789404873) (lf 105563585773596)) (node (lf 1269787) (lf 1433759) (lf 139104933028053) (lf 16107552880)) (node (lf 53330676293657) (lf 15101190289) (lf 3211569) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 190221619118106) (lf 3187075)) (node (lf 12013723795) (lf 106115288703129) (lf 130307900334283) (lf 105563719991326)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 136904768684216) (lf 105565599039546)) (node (lf 1859747) (lf 120410953392339) (lf 3440961) (lf 15704342629))) (node (node (lf 13624500363) (lf 132504104607913) (lf 138553499222172) (lf 105562780467216)) (node (lf 47830836371475) (lf 1548349) (lf 131957302050988) (lf 12482723875)) (node (lf 6936696433977169445004) (lf 1646665) (lf 3326211) (lf 123158187999296)) (node (lf 8486322021408760414342) (lf 1745045) (lf 3424599) (lf 8486322021408760414342))) (node (node (lf 9961593089371192508422) (lf 12685058227) (lf 57731273482311) (lf 105563317338136)) (node (lf 118209782145159) (lf 106115557073053) (lf 16175177961) (lf 16107044899)) (node (lf 35736342749213) (lf 120410416439435) (lf 3490077) (lf 16912449603)) (node (lf 1400875) (lf 118211594469526) (lf 3539297) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 136903762043033) (lf 3391859)) (node (lf 11879587985) (lf 35737953558553) (lf 136905372803273) (lf 119857237147676)) (node (lf 32437673615379) (lf 1441187618913452080) (lf 138554908508340) (lf 105565330604086)) (node (lf 88521223381137) (lf 16174882961) (lf 3424567) (lf 126458467762266))) (node (node (lf 1006739467) (lf 11216124826914660876304) (lf 15101288661) (lf 3416479)) (node (lf 7748434236364146507923) (lf 136902151184553) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 102815008776331) (lf 98531217785703672605851654) (lf 1711436585663037500) (lf 119859250413626)) (node (lf 1417385) (lf 119860996235410) (lf 3178821) (lf 128658296356966))) (node (node (lf 86321394720907) (lf 1466419) (lf 23623114784) (lf 119856431841296)) (node (lf 84023517546404981246148614) (lf 68723839311931) (lf 925799) (lf 13825064995)) (node (lf 1288047087694594070) (lf 15638012103) (lf 3482023) (lf 131954281152576)) (node (lf 7046766631) (lf 47834326425623) (lf 3359067) (lf 7046766631))) (node (node (lf 87420906365063) (lf 16443187381) (lf 6912794663) (lf 123155503644696)) (node (lf 84628054252200188107210772) (lf 139100905906333) (lf 203417436569682) (lf 16912769148)) (node (lf 53328528793625) (lf 7315497035) (lf 3490079) (lf 13825253454)) (node (lf 129204361732267) (lf 66526963769431) (lf 3309923) (lf 129204361732267)))) (node (node (node (lf 10134610055) (lf 11879702699) (lf 136904298930377) (lf 3277173)) (node (lf 1812111379) (lf 66524816023605) (lf 1117020816129196200) (lf 131951865233436)) (node (lf 50031738740763) (lf 12953559225) (lf 1693419988130267192) (lf 119858981978166)) (node (lf 8265006124671624773776) (lf 131955221397648) (lf 3359035) (lf 138553095848026))) (node (node (lf 2885902347) (lf 97318524493969) (lf 14698586269) (lf 3539325)) (node (lf 117108525703317) (lf 1531963) (lf 68727060930667) (lf 128653464518686)) (node (lf 8043618172539877081226) (lf 118210990497927) (lf 16980549821) (lf 128655343566906)) (node (lf 1368103) (lf 7852466261) (lf 3342663) (lf 131957099724906))) (node (node (lf 1171471) (lf 837769598262853778) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 100615985504407) (lf 68723839311925) (lf 843855) (lf 14630469667)) (node (lf 10805829783) (lf 15638143177) (lf 3326217) (lf 14362001475)) (node (lf 7046897705) (lf 1540278906820018198) (lf 3490139) (lf 7046897705))) (node (node (lf 113811198713999) (lf 1499191) (lf 127008828350631) (lf 136349643374616)) (node (lf 101715094462601) (lf 1581239) (lf 2007157) (lf 1425475)) (node (lf 18143888220177) (lf 5302181903) (lf 3227941) (lf 136353267253326)) (node (lf 3288703019) (lf 66526963769429) (lf 3342697) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de23e5c2350df9 0xcca3e6c4d709b2 0xd4c1c247cf86b2 0x1c2c26b870e8fa3) (w 0x15c632085708fa7 0x1f5e0ab87d58b56 0x55a3ecc4030cf1 0x11c04547db823e)) (q (w 0x16ce2ad85b28fbb 0x1f663dd87d90f45 0x15dc18e85590b61 0x1f8631586288fbf) (w 0x47c39c47e38b5e 0x109e1ac84268fcb 0x17a23f3c4150665 0x1164314c6290c56))) (q (q (w 0x5f422c47e98a42 0x1e5c08f873c8fd7 0x1fbe2b885e48fdb 0x190431247f182b6) (w 0x1fd6320859e8fe7 0x12823f9c7f30b25 0xe2c19947f783ca 0x15e62ad85788ff3)) (q (w 0x1f6a3fdc3350709 0x1ffe0be87fd81aa 0xfb2400c2d50d3d 0x136c3dc480381c6) (w 0x47c0ac480589aa 0x5f40bc8658900f 0x202e14c82829013 0xfb2406c2d7062d)))) (q (q (q (w 0x56a407c35306b2 0x150a408c177018e 0x16aa409c2110426 0x205e16288158fea) (w 0x20660be82d70632 0x1a5c349836d0d39 0x20761e087ce9037 0x12ca0e4c1c90905)) (q (w 0x18dc2f3481f898e 0xc0435448218c6a 0x157431948238606 0x17ae2f685ea904b) (w 0x20a622b88278b62 0x165a2e2c5ed0b89 0x1fbc22b45558aaa 0x18d431b85ac8b2f))) (q (q (w 0x20b632085d69057 0x15642d2482f8bca 0x168631b85a09063 0x20c42ef48338ae6) (w 0x1b8637080109063 0x1eaa41ac82d0c65 0x20a418d48378882 0x1bde37b80109073)) (q (w 0x4236ac6d50021 0x1b4400846e58dca 0x20ee1c383328da3 0x106c199483d8886) (w 0x110c199441b8842 0x1f9e20587e6907f 0x164a420c8270635 0x1f8c29048438c82))))) (q (q (q (q (w 0x211e42185aa908b 0x173a424c5590b31 0x212e2ba85cf8c56 0x19042e5484d87ba) (w 0x15d2427c6250b97 0x1b3400848518aaa 0x1c7414c878e8d9b 0x96414448538e96)) (q (w 0x1c741fb872a90ab 0x172c2f248578e42 0x216e31b863490b3 0x1ea22acc5590aed) (w 0x15de390874f0532 0x6cc2ce86310af9 0x1b7636e81bc8b3b 0x1aca42ec5b7065d))) (q (q (w 0x1d2242fc6c109b2 0x218e3ab886189b2 0x15460d985510b09 0xa2416385a10b29) (w 0x219612c82c68b0b 0x1762433c393107d 0x21ae2e688698c6e 0x21b63c6848d0f11)) (q (w 0x9e41e7814b0181 0x1b0426a86be8297 0x1af426f86b284f3 0x21c61d3879690df) (w 0x21ce35984dd0d7d 0x21d616b82d50d45 0x21de34482e30e25 0x1e2243cc6c90021)))) (q (q (q (w 0x4243dc77109be 0x44c3c946d98db2 0xec41f4487d8d32 0xd6c24f487f8816) (w 0x135c3df449f89e6 0x44434d488189b6 0x184a441c73d0d7a 0x135438645578aae)) (q (w 0xfdc38846138e1e 0xcc41d048858e06 0x18663158618910f 0x190430a462b8b46) (w 0x13ca444c5ab0c83 0x140429c488b897a 0x154e2a98635111b 0x14e431ac82b0631))) (q (q (w 0x22464158538911f 0x185c449c6370b29 0x18564128614912b 0x39e07580e70021) (w 0xb1a412c8430c65 0x96418c8897902a 0x226e31785449133 0x22760d980030af6)) (q (w 0x1b0a44fc4890a3d 0x18dc30b48a18a02 0x228e1b080328c2f 0x22963e082990ea9) (w 0xa450c8a10d89 0xd322a2c5470a8a 0x100c22d434d86a6 0x151e28084fa88b7)))))) (q (q (q (q (q (w 0x229e14387f30a45 0x21921a6c34d0709 0x167e2d5855d0b3e 0xa12227c3c3089d) (w 0x15742c988a984b2 0xa6433f45938b56 0x205416448ab852e 0x1be414c86fc915b)) (q (w 0x22c61c48332915f 0x169a459c2590595 0x6bc230455b8ab6 0x169e3fa863288c3) (w 0x13425d48b5858e 0x22d429c404d8096 0x22de1b68384916b 0x22e6279835b0739))) (q (q (w 0x11e02380490975 0x13e2024c4c70969 0xa6435748bb89fe 0x22fe12c84fc917b) (w 0xf9a460c43d0665 0x1702461c7e701b6 0x14043c045c18c5e 0x231e21b883a918b)) (q (w 0x216042808910f1 0x14ea044c36d0869 0xa743ac44bf897e 0x232e1a083849193) (w 0xcca466c2dd0d1d 0x203c1f488cf8792 0x1404294875891a3 0x20741f648d389fe)))) (q (q (q (w 0x101c2068332903b 0x23561a183ee881b 0xcca20fc41f0665 0x224c2ec48d786aa) (w 0x23661e183329127 0x14a429782770a2d 0x237621b833291b7 0x14a429681eb0939)) (q (w 0x1574319853a91bf 0xc44d85b68abb 0xf0c1f445b7865e 0x23861c983329137) (w 0x200a420c84108a9 0x7ac29648e38fce 0xb342a141eb8a52 0x239642583da859b))) (q (q (w 0x55a473c7ef08a9 0x11fc23048e98192 0x23b631b857291d7 0x5e4163883302b1) (w 0x224c14248ef85ae 0x224e1d38259085a 0xd9e1b283670b6d 0x16de1ad83530909)) (q (w 0x56a478c40f07d1 0xc62479c28510a2 0x211418c48f585c6 0x10ac2ae85d6908b) (w 0x93e12784f28abb 0xf742ebc85908b1 0x176647685d891ef 0x56220fc419083d))))) (q (q (q (q (w 0x23e603488ed91ce 0xdd247dc11102ad 0x199247ec333075e 0xfba47fc64302da) (w 0x20bc22a49018682 0x7a40194903885a 0x153c2d485c2920b 0x14ea483c00306d6)) (q (w 0x174218ac457062a 0xa12424c2851092 0x242e0ab890990a2 0x55a486c8e702ad) (w 0x243e06a884d909a 0x1a22488c1770cd1 0x41c33442e985d2 0x245607286689227))) (q (q (w 0x14a2415c82b0a75 0xb5c37d491789de 0x17b42e849198dfa 0x166e2da859a8ba3) (w 0x246e1f2802507d1 0x246248ec28f0a3d 0x246635488230612 0xf9248fc2dd058d)) (q (w 0x1aa2490c91b0696 0x56203ec64900fa 0x237a3f7c4570fde 0x20bc22b4923881e) (w 0x249606a8156905f 0x249e2f485cf07b5 0x125424181e30a5d 0x120c01383489253)))) (q (q (q (w 0xd14243492b8902 0x12043fb8486925b 0x24be24685288fef 0x36c488c9110d51) (w 0x39e364801101ce 0x5ec364c8230df9 0x24ce32489318322 0x14e249ac8770df9)) (q (w 0x13fc29a493789fe 0x24ee08f842e9273 0x24f61ee885908a5 0x14722ddc5bb065d) (w 0x150c27f84530c52 0x25062078920927f 0x1f60be819100f9 0x100c1f480db0cd1))) (q (q (w 0xba437d494387e2 0x1922174c11f0226 0x5f40bd86fd04a2 0x177e2f685de928b) (w 0x251e37d83090d51 0x1b224a4c0d50509 0x251a364c177031e 0xdd24a5c113022a)) (q (w 0x253625a84b3009e 0x1bf445782a31229 0x1f8e3f18318922b 0x12ca4a7c0d50df1) (w 0x1224279495186c6 0xf924aac22b12a7 0x169c29c49578682 0x256e034815892b3))))))) (q (q (q (q (q (q (w 0x118a0e6c1a90399 0x6ac0fd4463835e 0x73e0d481ce83f7 0x97212fc1ad04bd) (w 0x204042425d835a 0x2160d181f48103 0xdaa0fac4670915 0x11ac286436b864a)) (q (w 0x96e0d2825a8917 0xeb2234c4690989 0x6840e243ad864e 0xcde1918336838b) (w 0x21fa0d3c1a708bd 0xc94483445f81b6 0xd9e1928366898b 0xa286c54d0005))) (q (q (w 0x1524001454d8a9e 0xe2a580028a93 0x6ca2a5c57b0365 0x15fc0d9454f8afa) (w 0x15f62c081b28af7 0xcba0d9c5830365 0x1834270432f8b72 0x160630584e08aff)) (q (w 0x13822c1c61109c1 0x18dc2b644e18c12 0x159e2f685668adb 0x158a2b7c5ed0add) (w 0x16d42b445638b6a 0x16d631785f08ad3 0x17ca270c62f09c1 0x18c42a445b98c62)))) (q (q (q (w 0x153e318854e8a93 0x17d2197c631065d 0x188c00145ed8c46 0x15ee311857a8007) (w 0x171a2bec60f0af9 0x178c2ea45c78bc6 0x14362f1850c8bab 0x157a2ddc5e30b75)) (q (w 0x16a42c6455f8b52 0x15362d4854c8b1b 0x420d4c1a90021 0x6ac00841af835e) (w 0x6b60d680108357 0x420dac1b50021 0x1ba400845a98d4e 0x17c637880108bc7))) (q (q (w 0x422f9c6870021 0x240de40118dda 0x3600681bc8013 0x69a007c00f0379) (w 0x23e20d3c4650652 0x168416341bd82f6 0x182608a891e8beb 0xc6a305c2d50631)) (q (w 0x17640ac460d8b66 0x17d62fa85728c1f 0x1aa2308c1131249 0x2443c462382b2) (w 0x253a317c00d001e 0x14e2318c82305fe 0xeac1b3463790b6 0x1c021b3c42d085e))))) (q (q (q (q (w 0x1c2c3e9838d09be 0x1a9e41a842c8d0f 0x14e2374c94b0859 0x20b416e86ed8c66) (w 0x252c17e842d0df6 0x255c26c87008de3 0x23e61d3887f8e06 0x23e437446f18de2)) (q (w 0x21dc29c8633105a 0x1a2438986f10dfa 0x1c141e184450792 0x1c4c3888501086e) (w 0x1c3c34383330886 0x1ba644888f48d0f 0x14d422e84bd1299 0x20b430c863309ee))) (q (q (w 0x15ca378c42d0bb6 0x55c16e86378c6e 0x208c17e816d0df6 0x21dc0c286e891eb) (w 0x30c47a86fd122a 0x1bc41d3870307d2 0x1a244a584dd0e1a 0x1c0438985010e0a)) (q (w 0x1a1c1c683990c92 0x110c1e183c90e22 0x1a1e1998437088a 0xccc1e683c911bd) (w 0x224c37d46e98d0e 0x1be4065894b05fa 0xa3c15c82ab0cd2 0x23d6273853a8de3)))) (q (q (q (w 0x20b42d98633062e 0x21dc4a5842d0bc2 0x1c4c1d386f10dfa 0x14b443f828f0d12) (w 0xf0c22183c90dd2 0x10dc3828445079a 0x1ba638786870666 0x2534378c4db0e19)) (q (w 0x1c2c21b838d122e 0xf241e6892f08c2 0x1a1e34386e90666 0x1ba615882b70c5d) (w 0x14e243fc5d90859 0x1a9e16e81150d4e 0x23e6354830d0df1 0x241e1c2833507bd))) (q (q (w 0x134a48fc2591215 0x253e25984bb0426 0xa3c48a82a31225 0x32c1ed49138dfa) (w 0x257e12c884892bb 0x11744b0c4ff09ed 0x259626e870c92c7 0x56a4b3c4c71299)) (q (w 0x17f40fa496980d2 0x11cc27b45fd8a9e 0x13d4290496b87b2 0x38c43c496d850a) (w 0xddc262496f9186 0x25ce42d853692e3 0x1bea4bac4d90e1d 0xdb44a7497785fa)))))) (q (q (q (q (q (w 0x25e61d183e8929f 0x25ee14784ff0a59 0x176a4bec1130859 0x179c229497f8c32) (w 0x21641ec498190d2 0x2604215837b08a6 0x1c1c3818983874e 0x6fc24149858e02)) (q (w 0x964291880b0912 0x1be445786fd0df6 0x1aa418688230612 0x26260ef81f4930f) (w 0xc3437d82590df1 0xba435482cd1317 0x13dc27e84ff0a86 0x114c22e85e50c82))) (q (q (w 0x10b41b184b30972 0x263626e870d0856 0x244a127c24f0c5d 0xccc1ce83cf04a2) (w 0x1474290848909e6 0xa12489c4c70e22 0x208c06186f9122a 0xba435483e9061a)) (q (w 0x244c27f84f50a86 0x17bc2f4859b0fc2 0xba61d184c70e22 0x7bc16582cd0df5) (w 0xd8c27f84f50972 0x156c3f0842f1226 0x114c2f785e905d2 0x1c342638981131a)))) (q (q (q (w 0x261426c870f09ba 0x1c1438987010e0e 0x244e07083e885d3 0x1a2448ac4490665) (w 0x13ca4c2c1711303 0x12cc0b38479012a 0x10ac2168363021e 0x13f422e894c812b)) (q (w 0x192404a85db0c32 0x1bf437d819104b2 0xc3441183090df2 0x38448983ed0746) (w 0x131c38289850d52 0x26060898980812b 0x263e217837d02b1 0x20b42f785791302))) (q (q (w 0x117427e49918bca 0x1bec1b182590966 0xc34184842b0df2 0x264435489130746) (w 0x131c2f2882d0c82 0x136438784dd0e1a 0x1c3404a84571327 0x136426e870b0e1e)) (q (w 0x2214382870109be 0xba438884030cd2 0x18ba04ac7130e0e 0x233c04a42e98496) (w 0x26560c78668812b 0xeda4cbc85b0a69 0x26661f683e50162 0x122448e499b867a))))) (q (q (q (q (w 0x251437e84f30642 0x82c234491d82fa 0xd9a4cec5350a72 0x12021b3c159002a) (w 0x266a4cfc33d091e 0xde404a899b8662 0x22141f8842908a2 0x94c0dd85149343)) (q (w 0x7840a481990a86 0x13cc242844d012e 0x264c198833d091e 0x11444d0816908ae) (w 0x1c2c44283f10852 0x1c44201866909be 0x13743868713098e 0x25da04bc4d90e1e))) (q (q (w 0x5f437c86fd04b2 0x244c1f486a901ca 0x52627b84f90746 0x1aa419a81530701) (w 0x10ac1d1891307ca 0x17dc2dd8365085e 0x1bfc3848149034e 0x18cc32085df0b8a)) (q (w 0x54e25e85350293 0x13e20a4c5010291 0x1be44a6825908ba 0xbf417f86410df6) (w 0x5f448e86fd0c4a 0xd9616785011232 0xde40a981490a72 0x526280870d0852)))) (q (q (q (w 0x14d429c84bd06c9 0x10a41bc81490c7a 0xc720a4c5010e1a 0xc14457851f12aa) (w 0x54e37e82d70df6 0xd9608f83670fb5 0xd9437d82fd02a5 0x140436387091232)) (q (w 0x1f8429a8539097a 0x16cc2bc882d10b6 0x17bc2f285e70bd2 0x137c26e814908ae) (w 0x65449a41498a02 0x6640a941958326 0x1aa44c781130d12 0x14d429c84bd032a))) (q (q (w 0x15e4416885b0fc2 0x17942f385e90b66 0x5240b484570bde 0x1c3c04b85330a02) (w 0xffc20083f109b2 0x1c442018669110a 0x52607281cc812f 0x16dc1f581e10046)) (q (w 0x13cc4a28993067a 0x1aa426e870d098e 0x54e26f870b1226 0x54c24789851325) (w 0x137c38589130d52 0x20b44c683a30fce 0x136438784c70bca 0x1c4c26e870d012e)))))))) (q (q (q (q (q (q (q (w 0x137c4cd870a82a7 0x1aa40af83e8832b 0xde40ca80951322 0x109a04ac7130852) (w 0x19a436480950792 0x20b44c683a302a6 0x131c04b84510bca 0x1c3426c870f0e26)) (q (w 0x260c381845309ba 0xcac4ce4095812e 0x15442ff860703ea 0x148410581df04ce) (w 0x1f8429a85390a3a 0x114c2f385e910b6 0x1c2404a81538a02 0x137c26c87110d8e))) (q (q (w 0x120204ac09709ba 0xd6c2794097867a 0x6561a3880282bf 0x14820fac33d0909) (w 0x12021b2c51d1312 0xeb21b3c4f708ba 0x29e27c84f7014e 0x39c07580e31221)) (q (w 0x2674195836481cf 0x137426f81528703 0xffe2f5845282a7 0x210437e82ed049d) (w 0x93e11582cf042a 0x23c03380630a99 0x15441b380530752 0xd9413081df0bfe)))) (q (q (q (w 0x150c27f85150a42 0x19043f0824f127e 0x17942f481870ac6 0xe5c22986490bde) (w 0xd4c0af86890456 0x2304220834f091e 0x1c3438984c7087a 0x137c26e81530e16)) (q (w 0x1c4436386ff0e12 0x1c3c38180950e0a 0xcb4053405389b2 0x16d430181a7133a) (w 0x6cc2a5857b0b8e 0x148410581df04ce 0x1f8429c85350a3a 0x179c2f4864110b6))) (q (q (w 0x1c2428084530bca 0x137c26e83d30d8e 0xa3401181cc80c7 0x123c24281e1101e) (w 0x131c460815f067a 0x1c2c38680630e26 0x1c1438884df09ba 0x25402984d90e1e)) (q (w 0x18e413845480a7 0x1bec16e82591169 0x43c098813d0d12 0x3941b986f9086a) (w 0x250c1f4891b10f2 0x1404201866907e2 0xe5c0bd864880cf 0x17ac07084570d52))))) (q (q (q (q (w 0x11741f684f70c36 0xebc199899f067a 0x1c141f880670746 0x259428084030cd2) (w 0x23e26f870a80cf 0x14c04a888500ce 0x7840a440678e22 0x57c47183ed090a)) (q (w 0x131c460833d091e 0xd4c4b783e6814f 0x12cc1b984331182 0x259426380a708c2) (w 0x100c334888507e2 0x254382871100a6 0x14e4ba80670e26 0x1152033c5870389))) (q (q (w 0xd1c1f64095924e 0x54e2cb8156814f 0x77e07180db10f1 0xcc402988e10e0d) (w 0x14c343870683c3 0x96408f88f880a7 0x25d40f08052849f 0x7861c9868680a7)) (q (w 0x99e19883531331 0x13da146c0c312f1 0x7844ba432d834e 0xa36146842c83c3) (w 0x222a1b2c5eb08ad 0x216c18d853b0456 0x115c2f785e70b66 0x208c37e891906cf)))) (q (q (q (w 0xa3c18c45c5891a 0x208c29686fd1232 0x14c2e2808e8b8f 0x109446d45c592ea) (w 0x19a4344843f0666 0x208c37e86c90312 0x10fc19945ff891a 0x14c2ff808e8c07)) (q (w 0x236a2e2c7130b8a 0x1a2421f86030926 0x208c37e81890bff 0x1c1c2e289748c0f) (w 0x15ec2c480848b8b 0xd9e24683668af7 0x1be412c82d5058d 0xc2418686fd0df6))) (q (q (w 0x8ac41c45898606 0xb544ba84c702be 0x1bf418481890df6 0x110434486a91046) (w 0x1c1438385c51182 0x115c410853a8b8b 0x203e01381cc9007 0x1202410c3091315)) (q (w 0x19a2407c483101e 0x210629786fd0572 0x222e19e841307d9 0x2592457c3f10a59) (w 0x131c4a845c58b8a 0x14bc145880e916b 0xe7247cc4831252 0xba627981e705d2)))))) (q (q (q (q (q (w 0xcca488c2b90df9 0x247620989138812 0x25a493c4930901 0x3bc05340978926) (w 0x24fe1f98452926b 0x1076212841d0665 0x24bc4a1c3cd11b5 0xf243e74945891a)) (q (w 0x14c4a8c9450f9f 0xcc424b88da92ab 0x25564aa808e92df 0xc622ffc1710bfd) (w 0x25de16b853912f6 0xbfc18286fd0df6 0x1bee4aa8974860b 0x1bf24aac2b90a5d))) (q (q (w 0x79c18e862f0492 0x25e6147815f0456 0x14bc288853d12ea 0x14c46084930a52) (w 0x17bc2d987cf011e 0x1104344817108ae 0x171438387050df6 0x1bee16b83188b8b)) (q (w 0x236a4bdc2d70635 0x17124c2c33106b6 0x132431745c583c2 0x14bc28982e90576) (w 0x1234497896f11b6 0x137c26c870b0e1e 0x19a4029898986f2 0x1c1c2e2898307f2)))) (q (q (q (w 0x262e1b2863c9307 0x144c17484bd0a6a 0x1b2446d852f09fe 0x19a44cd848d125e) (w 0x13644c4870b0e1e 0x1c4c383837909be 0x171421489830e06 0xa340ab45c580a6)) (q (w 0x9ee13d8516851b 0x25e24b0c1a712c1 0x1bf40c88457104e 0x18bc1cb82490c92) (w 0x14bc28881e705d2 0x131c246892f09e6 0x25d4029870706f2 0x79c29740538b8a))) (q (q (w 0xba6263849909e6 0x23a2e2c9950df9 0xcc4343405380a6 0x1a1e23084b2811f) (w 0x127624e81b90a2d 0x1f3c4b281e100a5 0x786364845480a7 0x1bf24b2c929101d)) (q (w 0x31c0ab49758312 0xfe40c7845892f3 0xab415586690dfa 0x26262f284529307) (w 0x18bc37482b30b89 0x1ba602c80988b8b 0x1c2a4c6c4cd0a85 0x1c3426d8613091a))))) (q (q (q (q (w 0x43c0b18622931f 0x172c1ec83a3086a 0x11542f785e50af2 0xd04240462380be) (w 0x16fc19583369323 0xcae050854d098a 0x10ac216801b0082 0x20b44c9c3db07b2)) (q (w 0x265622985e50b96 0xb2a4cec21303f5 0x153c2c749a18086 0x143c46f4237846e) (w 0x2644385458f8662 0x1c34231898f09b6 0x269613383329347 0x1d603d807510f1))) (q (q (w 0xdc421580e7105d 0x221c03a838506c6 0xfb41e283b1125e 0x255c1a083a31332) (w 0x1f7203dc4290e0e 0xe1425b801f0102 0xe8c1d8842b06c6 0x12ca040c3e507da)) (q (w 0x20b4040c0810706 0x14c38084570bca 0x1924277893101cf 0x12de02987010722) (w 0x39c2f384bd132d 0x64442040e788ae 0x14a427f80e70d92 0xe443248333096e)))) (q (q (q (w 0x99c03d84610fa6 0x10a438380530e02 0xc7c17c44b78f9e 0x204c22482cd04e6) (w 0x143c25a85430a5a 0x1f4c38989a5098e 0x268c03d84b708c2 0x14c38087cf0852)) (q (w 0x21742e0836a80f7 0x64402c8648859b 0x171405f86fd029e 0x14b40f586890572) (w 0xccc27f82cf0282 0x1c4c4c285350a76 0x122a0a0c169021e 0x99627b84fd04ca))) (q (q (w 0x251a17cc50f0665 0x1be437e825902fa 0x13fc29689830572 0x14b218fc4f709fa) (w 0x13b427f83151222 0x123438784c10a6a 0x24e429443158912 0x16ec18a85810982)) (q (w 0xc7c0d385f70b72 0x20b42ab86190c66 0x1bfc38485dd0bb6 0xfd422b893f08da) (w 0xc5622983f90cd2 0x25820f0c3f903c1 0x1c3c2c0892f0b72 0x1f437e442988da))))))) (q (q (q (q (q (q (w 0xf6c00d832a80fb 0x53a195c04107b2 0x21dc05f819700b2 0xacc15c862f0dfa) (w 0x13fc167852d03d6 0xccc1d085350a76 0xfe4166866906ee 0x138c19583f507e6)) (q (w 0x10b4214810f0082 0x20b4320885b0856 0x1c242f285e70b96 0xe9c38386c70dfe) (w 0x13ea1f9c71308da 0x1aa42a888210a0e 0x1bf40fe817d0466 0x1b1c38482b90b8a))) (q (q (w 0x30c0498906896f 0x14b41e88107021a 0x203c24484ec87a3 0x17e41e88983096e) (w 0x11740d383a11252 0x155c214831f09c6 0x18cc31d85cb0c82 0xb341bb83330282)) (q (w 0x10b433483630082 0x5a41fa83f90856 0x24fc22b8453062a 0x1c24389898507e6) (w 0xe9c38087070dfe 0x258c47c414188da 0x112419984930a52 0x1904216894b0d12)))) (q (q (q (w 0x1f218ac3a7105a 0xcec249838512aa 0x252c34484490666 0x1c04215842d06c6) (w 0x1a2415c897480fb 0xccc28784490a5a 0xc7c22e88f906b6 0x19a403e85db0c32)) (q (w 0xc542f2845703c2 0x1ec38183a70282 0x128c38387cf00a6 0x13fc48b84b280fb) (w 0xd8c23984f70283 0xddc0a0853483c3 0x7841ec83f5059a 0x10ac21683630082))) (q (q (w 0x172c416864110b6 0x1bfc38485e50bce 0xccc1dd84a3074e 0x10aa0a0c7010712) (w 0x5044168713116a 0x192449884570bca 0x1c2c23087d30722 0x1ec38183a700fa)) (q (w 0x1c1c3e780530e02 0x63c2eb83d880fb 0xaac33486fd07f2 0x12044b28335055a) (w 0x263c26d852f0e16 0xe9c03e870d08c6 0x1f3c383807b0e06 0x5ec3f8845680f7))))) (q (q (q (q (w 0x1d40b286490d52 0x1c041b6838500be 0x268c03ec0c300a6 0x255c1a083b507da) (w 0x50602987010e06 0x1a2449285890d51 0xdb421a8603021e 0x7861fc895c82cb)) (q (w 0x16cc2e38919126d 0xaae2f3885b0bde 0xab61ef805f0ff5 0xe8c15580d502b6) (w 0xdb418286f902ca 0x15e42d980530e02 0x17942e585ef0ab6 0x181a0b2c5e710b6))) (q (q (w 0x26140b282ab8bfe 0x1c1438381410e26 0x7320a0c7cf00f6 0x14bc01081e30516) (w 0xcec2db8493070a 0x504155845682cb 0x1c041b681651182 0x1f3c03d870500a6)) (q (w 0x124c46041418e0e 0x118c4c788f882cb 0xcca0a0c7cf0282 0xa2e4c28917079a) (w 0xd6c29442ab89a6 0x84c15588c10a7a 0x11841b684b30976 0x1c140a0870b0de2)))) (q (q (q (w 0x1f3c029870100f6 0xf6400d833680f7 0x139429a414187b6 0x264a155c5010a3a) (w 0xf0c4cc42cd874e 0xc564ab8341060b 0x1c0c44283a71329 0x1bfc23687cf062a)) (q (w 0x1c1c02987010d8e 0x1f4c38284a300f6 0xc7e2808380862b 0xd043e7830512ad) (w 0x26621c0c0530e02 0x39a1ddc3310672 0x131c04040e78a02 0x179441680e70e26))) (q (q (w 0x1924199893108ae 0x11843e783bb0722 0x14c38087110702 0x19044b540818e0a) (w 0xe9c28089890b96 0x19042dc832c81cf 0x140407389890b02 0x1a1a073c3a709c6)) (q (w 0x10ac195836308da 0x24c42e5882d1206 0xe4422986490bca 0xe9c0738713098e) (w 0xc540408703110a 0x1c1c36386ff0e0a 0x1c04251807b0e22 0xed403e408180a6)))))) (q (q (q (q (q (w 0x1c041a0895707da 0x1f3c3e9807d80a6 0x216c3f082aa81cf 0xaae22985e70bd2) (w 0x58c35443158e1e 0xe8c1eb843502b6 0xa84015416380be 0xc74048855f0546)) (q (w 0xcdc37e87cb0b7e 0x58c1ed801b0c62 0x192402f89310c46 0xd3c19d838b070a) (w 0x15e42b185cb1182 0x114c2f785e50b66 0x1c4c381870f08da 0x1c041b68885062a))) (q (q (w 0x1c1c03d871100a6 0x20438380e70fa6 0xf243f384268057 0x115a03ec70700fa) (w 0x18f42f583911266 0x131c38985010a6a 0x1f423084b3097a 0xdb403d87110e0e)) (q (w 0xac02987010102 0x246460871280fb 0x13842fd8601063e 0x179c2f4885b0fc2) (w 0x128c236838908a6 0x39e27180530e02 0x140429a83ff0c79 0x12cc25e84c70e26)))) (q (q (q (w 0x1f444280e708c2 0x1c1c040836d0056 0x14c380807b0e22 0xfb40ef86688057) (w 0xc7203ec3f10806 0xa32040c52309d2 0x261c1e489311302 0x122428e85010e26)) (q (w 0x1f8402987011322 0x17a42bc859b105a 0x1c1c22985ef0bca 0xe4432487050e22) (w 0x1ec1a087f70666 0xac231899106b6 0x522073c0530e02 0x1f41f68669000a))) (q (q (w 0x255a03ec3f10806 0xd6c19983af0792 0x121c0f2807d01ce 0x1c4438383411322) (w 0x1c04015846300f6 0x93c12d407d80a6 0x140c2c881cd04fe 0x13f428681e50042)) (q (w 0x121c240838509ee 0xd8c25483690142 0x10ac21683350036 0x20b432083d907b6) (w 0xe9c22985e50b96 0x1c3436386ff0e0a 0x242010c0530e02 0x246244851d0a02))))) (q (q (q (q (w 0x180c38988771119 0x24f431886fd1182 0xe240488481066a 0x17a442d87e10c26) (w 0x221401084530bce 0x1c44383807d0e06 0x1c04015846300f6 0x136c385402180a6)) (q (w 0x8601580210e1a 0x1542015c3310899 0x56a03dc22f0466 0x20b4166407d81aa) (w 0x24622a85e50b96 0x1162050c3450709 0x2c44ab40e78bd6 0x186a0a4c34107da))) (q (q (w 0xaec29741638ba2 0x249a127c49503bf 0xe9c1ed428d8676 0xc561d383d8859b) (w 0xb2218fc5011089 0x23c41d432b9062 0x8602987010042 0x14a2029c5110a59)) (q (w 0x154c2f3408f8f9e 0xf2c28b432d88aa 0xf2e08a842c8703 0x8e01180b10351) (w 0xf4639384dd0e35 0x1caa1ebc1270d99 0x38433543d98546 0x114439588570806)))) (q (q (q (w 0x23541a1881c87e7 0xf5e09483d687eb 0x1caa1ffc82b12f5 0x46c2a644278a02) (w 0xb7c18c4429822e 0x9a429c44a9853e 0x1432134c2df0632 0xcca25bc119023a)) (q (w 0x3436644e1888a 0x1c6a276c009001e 0xb5c446450789be 0x155e18786f88a2f) (w 0x157e1d388e50fb5 0x1faa2b1c0830709 0xc0c38b45818bca 0x21643f545898d56))) (q (q (w 0x16ee25385368b73 0x23822dfc3030d55 0x71c24145c18832 0x171e16b831e8b8b) (w 0x177617782eb09d9 0x13b20e7c1e5039d 0x5622fdc2af056a 0x190427e45ff8226)) (q (w 0x61e0c386828c03 0x13e2303c9430a51 0x127446f462384b2 0x2254143449d91b6) (w 0x14bc27f828f09ee 0x8c1f646318a52 0x6fc453463b87ca 0x18f624084870912))))))))) (q (q (q (q (q (q (q (q (w 0x127e0db823d093d 0x6b2324c8ad0635 0x236421a40af815e 0x3ae07583f4835b) (w 0x210c343c2590505 0xb540c2831a8d53 0x23541e083ec8d8f 0x267425943c18686)) (q (w 0xd7c24246c98976 0x1c161a084868de3 0x1c1e1c283530359 0x13f2384c36d0975) (w 0x1c1db470b8746 0x13ea1e0c8d50782 0x2074480470d84b2 0xe0c1f7470f8682))) (q (q (w 0xd5c1f64713886a 0x14fc13d435786be 0xfa419e88ce84f7 0x1234241435f87de) (w 0x14fe222883a87df 0x193a3e5c0d507b5 0x1f763a786af02f6 0x1ccc35981110d25)) (q (w 0x1b04088869e8fe3 0x132425a47f78e82 0x204e06a88f28ff7 0x3c00680090da1) (w 0x2400685a8903b 0xf3428a4821801e 0x1b52420c5430a2b 0x2116004800d001e)))) (q (q (q (w 0x1b52268c4d109e5 0x12d2099c133026e 0x199209bc1f70996 0x13ca42cc6a10806) (w 0x175c166485d898e 0x17602e80988baf 0xcca267c4cf0a85 0x13bc1cd4877872a)) (q (w 0x8f4410487986b6 0x230422648858482 0x11361e68915107e 0x13ca3fdc1f70ff5) (w 0xc4082488783ce 0x11362268542914f 0x22c2456c48d09e5 0xb942a148b5887a))) (q (q (w 0x136c35f48d58a22 0x13bc04748d98d7a 0x221a277c51111aa 0x12640f5852f0a7a) (w 0xbf4357453d8f9e 0x120c458886e91bf 0x14bc28781e308c6 0x2082472c2e903d6)) (q (w 0x2392277c4ef0a7a 0x143c0f5453d8932 0x23e6288852891cb 0x1a0c16a81151131) (w 0x63c46089150d6e 0x199c355883f0d72 0xac415982a70d5e 0x150a44cc497051e))))) (q (q (q (q (w 0x22642964911898e 0x14f4410851111f2 0x13be3e784ef0d5a 0x173229ec3970665) (w 0x1254241489990b6 0x12861ad84a091f3 0xff61fb83fd0ced 0xff433f83f90f51)) (q (w 0x1e14201867287fb 0x1dc248cc3fd0f1e 0x14da493c67107f2 0x58c27e49318c2a) (w 0x25e2499c3a7059a 0x16342e1493982d6 0x191c0c886b88b1b 0x93427645c39012))) (q (q (w 0x101c41d4809848e 0x24fe05e810c927b 0x20e24a1c3010df1 0x53a4a3c2d50312) (w 0x24fc082827302c2 0x37436640bd817a 0xf3413d40d981b2 0x9ee17f894282c3)) (q (w 0x17ea03ac07f00e9 0x170c3ee42a98552 0x36606f80d88b87 0x2f206fc35904cd) (w 0x104c1dd40bd8326 0xc2b0806e84cf 0x15861b6870680df 0x9e013847d039d)))) (q (q (q (w 0x22320e7c1830d1d 0x13c0fd447d906a 0x2232027c4b50966 0x134c25a41fb85ba) (w 0x1e4c16687848bf7 0x24fe28087908fbb 0x20d64be88350a71 0x26324a1c3a709ed)) (q (w 0x3c0d7494b8a2a 0x6a24aac009001a 0x14043e3495d801e 0xf1c1e2827c92c3) (w 0x28604380a084fb 0x14b24b1c3710975 0x199a4b2c50f0792 0x185c27c40e581ca))) (q (q (w 0x185630a888c92d7 0x42498c93109f1 0x25d6007800d0012 0x25e600780090355) (w 0x3c00680090db1 0x260e3e7852e9303 0x260c24b89650665 0x260e088869692cb)) (q (w 0x18ba407c48d101d 0x18642ba462f8602 0x260e08f8982930f 0xadc15884cd0c5d) (w 0xac4317498992ca 0x2632158c965056e 0x9244b284f30a4e 0x9264c482b105e2)))))) (q (q (q (q (q (w 0xac606a80c70ce5 0x3400780090dc9 0x45408f8682856f 0x18be089868c8a4f) (w 0xac433580c90e39 0x5cc0bb865892cb 0x3c00485e29313 0x354143498d801a)) (q (w 0x24e60888938931f 0x264e14b81750631 0xb14163803f0109 0x265e26a87a6932b) (w 0xe9c38649998f4a 0x13e432086ec8e1b 0x13fc457499d85ae 0x79e0f38254915f))) (q (q (w 0x10ba12ac2e31069 0x1814234432b8656 0x18161b984ba88d3 0x71241ac1cb1259) (w 0x1a1c00c89950362 0x1fd442188a904b2 0x71600c81c48363 0x188a496c057029d)) (q (w 0xd942d24995927e 0x269608d85449347 0x1faa4d3c48d0a55 0x2064429852d07e2) (w 0xb5c16285a50bd6 0x22343c749a98e96 0x26b6211852c9357 0x26a247cc1c711f1)))) (q (q (q (w 0x1fd41478633126e 0x1c7412c82c51032 0x26a60f7874b05ae 0x26be4d582b31359) (w 0x18cc4d5842303d5 0x1fd42d589930ce6 0x1d2c16b8259058a 0x26bc36e49ab8e3a)) (q (w 0x264c33986331356 0x96416287f50b56 0x24dc38e874b05ae 0x96416287f50c66) (w 0xb5c38e89a90f0a 0x7dc0f786b50e96 0x84c26846dd8f16 0x11b43c6886d115a))) (q (q (w 0x24fc2528536926f 0xb5c299878f132a 0x120a252c71d0e96 0x1e244368937043a) (w 0x1354251853309b6 0x1fd430c8633094a 0x118c12c82c50b46 0x1c740f786dd0946)) (q (w 0x87639a874b05ae 0xd8c1b6893b0f05 0xb1c2d285df094b 0x12ec1b68783023e) (w 0x96416b846110f6 0x69c21485f88dbb 0x22a416389950032 0x210c3fa86411016))))) (q (q (q (q (w 0xb5c29986db0ebe 0x18cc446487b84b2 0x1e3c429887b126f 0x1e3e38e874b05ae) (w 0x21ee16b817d06cd 0x13fc495845d1339 0x1704497896f071a 0x14cc246887b0f0a)) (q (w 0x162c0d8487b84b2 0x33401f850d0b0e 0x22a416282c70032 0x96442187f50506) (w 0x18cc47a880c8363 0x21ec3c681b10b56 0x11b416b86db0ebe 0x10d20d8c78b0dba))) (q (q (w 0x12ec3c1845d0e16 0xb1c252810f023e 0x12963fa882d0c82 0x139c3f588af0a6d) (w 0x16ac2f286330636 0x1e3426c8771094a 0xd9e16b817d06ce 0x47c1d180890f05)) (q (w 0x190416384fb021e 0x13643b886ed0fea 0x14bc296886d09fe 0x19cc1b387850846) (w 0x1e3c0d8828f052e 0x1d2c16b86dd08da 0x1ad438e82590f16 0x5f41c687848363)))) (q (q (q (w 0x1296222887686cf 0x1e2236ec6550d2a 0x14141d646ed89b6 0x10a427c84fd0b92) (w 0x33406884ab023e 0x190445482c5058e 0xc642d588430fea 0x13421d6c25905ae)) (q (w 0x120c1c081bb0442 0x214c43689a70a5e 0x1dc41b383ad051e 0x1d7c26a84dd0f1a) (w 0x1c743a585330db6 0x1bb423684a308c6 0x1ad439a821d0362 0x5bc36e87848363))) (q (q (w 0x6c210ec17d02f2 0x15120d8c301061e 0x268c163436781a2 0xeb616e81110703) (w 0x2172255c11f02a5 0x57c46044918922 0xef61de848a89a3 0x1cd2245c5f9034d)) (q (w 0x24e2282c71d04b2 0xe022e4c1110bea 0x111c3c18785023e 0x225a1c0c6b50882) (w 0xdc2a245f58222 0x23ec0ac80cd01a2 0x514103854b0222 0xb1c2d2856f0ab2))))))) (q (q (q (q (q (q (w 0xc6c18c82950522 0x1c7436d87870ebe 0x1a542fa81110e96 0x24ea01bc6b50702) (w 0xec01e82cb1062 0x56406680d10a8a 0x1012103c11f02ae 0x17942168455074a)) (q (w 0x81c2b9857110d2 0xa542a581b30baa 0x1b6c3c3875f0532 0x47c1a780f30e3a) (w 0xe5c3c6434f8e96 0x152c11882330caa 0x1b6c3c3875f040e 0x20a41a7831d0b2e))) (q (q (w 0x245422387830f0a 0xb5416886950882 0x1d2c38e803705a6 0x12ac3c240378d6a) (w 0x81e22084470f06 0x81c34a82d50b91 0x141401b867312ca 0x6c43c8871d0e6a)) (q (w 0x1ad410e86b50e96 0x219201bc30f0e96 0xe820d8c5ef0ab6 0xc0401b42078fa2) (w 0xd3e27f8622806f 0xd9a1c0c1171349 0xef427e4367819a 0xe8631081a709f2)))) (q (q (q (w 0xe962a585510b6a 0x6cc0d3850309f1 0xdc38143bd8bee 0xe862fc83a0806f) (w 0x1c1a202c9650d69 0x11e25d80470096 0x85e10782170971 0x140e01b830b0e05)) (q (w 0x9ce13b82730a85 0x133a282c0310211 0xe5c48a45518a22 0x16d622288e08adf) (w 0x1eda2e4c35d0209 0x1a2a2eac8051102 0xe9c27d45f58532 0x17e6280888e8bef))) (q (q (w 0xc8e191832707bd 0xa54310c2310639 0x35448489248c47 0x86410a88ac8cab) (w 0x19ce1d3897c8433 0x1df236dc4d50f35 0x121236ec4dd09aa 0xf6433546ed892a)) (q (w 0x232433743d99156 0x32c333470b9156 0x25e238ec3d312ca 0xacc2964771801a) (w 0x239c30847858a22 0xb9c17282b68c23 0x1e2e2de833685cb 0x192a3c7c3350629))))) (q (q (q (q (w 0x1e6a3c8c6610532 0x14ba3f5c69f0226 0x12342974805851e 0x1e0c06a871e901b) (w 0x214e08f87148f07 0x35a436c50f0a59 0x131c46a40d78aca 0xc2b581248acb)) (q (w 0xf241e781048007 0x15ae2fa86a0824b 0x17d638d82990efd 0x34004800f0be1) (w 0x9641d384fc90f7 0x23263fa89369157 0x143210dc0590435 0xa92090c1210246))) (q (q (w 0x5c434741238b3a 0x16761f8878e854b 0x1dc23c7c12f0da9 0xbc44a5420f841e) (w 0x5c40bd864491cf 0x6ec17684ce91eb 0x23d40c38646899f 0x23d60b888fa830f)) (q (w 0x12fa484c16d0d31 0x5c430844bf8c66 0x5f40bb866e8c23 0x5f40c786669257) (w 0x3400486e0926f 0x5c43324939801e 0x60c341493f82ee 0x199a0c1c93f0cce)))) (q (q (q (w 0x190a0c6c17b031a 0x6360c6864702ee 0x239a364c36d0d91 0x131c02748e78376) (w 0x1d1408f879e809f 0x12862508990927f 0x25724bcc34107d9 0x1a5a4aec00d0012)) (q (w 0x1e324cac8fb0fb6 0x1cd24cec67d07f2 0x1c724d2c66d07f2 0x924473471d84fe) (w 0x252e0dd894a91cf 0x26121d6c1710759 0x84c3b8498586b2 0x240e08a89028427))) (q (q (w 0x23824d3c4df0ee9 0x5cc32249a9886e 0x23fe47f86669357 0x26ae47f816b1355) (w 0x26be34d81150f2d 0x1cd639a83f70e71 0x1f343dc84df0ef9 0x1f0c26d87bc8f9b)) (q (w 0x269e4d387a29363 0xca4d9c4df0f01 0x137c32d403386ba 0x242435c49b580d2) (w 0x1cf20c3c1870cb2 0x1e62484c73f09b6 0x1a624dbc79709b6 0x216434c49b982d6)))))) (q (q (q (q (q (w 0x1c140f284a090b3 0x44416341e59322 0x226a4ddc2dd0943 0x1de244dc877081a) (w 0x26cc3de477989ba 0x1a0c0bf86469367 0x1cf247fc9ab11fe 0x1e8a4d5c74109ae)) (q (w 0x1e9a4dec7a709ae 0x26fe3e2878d07ee 0x1ada4e0c7350e85 0x11624e1c5271306) (w 0x135c3dd49c582f6 0x24dc35749c78f8a 0x63c33649c99256 0x135c2f149cb8e5e))) (q (q (w 0xc2c3e949cd8be2 0x24b60cb892c939f 0x5c4347812b0f1d 0x252099c1330d5e) (w 0x1aba04ac4350746 0x258c3e642a5854a 0xbc006478f8baa 0x18160fc860492c7)) (q (w 0x2024e8c197029d 0x17bc2f485b30fc2 0x5f4341408188b2 0x1aca152c2a50312) (w 0x1af24e9c74902fa 0x40a4eac75302fa 0x16a2451c1071146 0x4cc09589d782fa)))) (q (q (q (w 0x275c36a4133854a 0x276622086a093af 0x1d4c4edc4db0ea9 0x178c26d801093bb) (w 0x188615086208bc7 0x13c02482111295 0x8461858020809f 0x1cca268c54109a1)) (q (w 0x41a39ec73d09be 0x1de43db49df832e 0x136c26f877a8ef3 0x13a3bcc77913c3) (w 0x5f442249e38616 0xa94097813293cb 0xf1e1e381048267 0x52431d81af0e09))) (q (q (w 0x18d429b41498682 0x18ae31588648c6b 0x190a202c71d0809 0x62c322463b830a) (w 0x18ec332471d8302 0x279e17185f88c77 0x3024f4c33f07cd 0x306082810b04ea)) (q (w 0xc5a13ac71d0c75 0x1c5a31dc875112e 0x13643df470b8e16 0x5bc322471d8dba) (w 0x47c216464582f2 0x27ae0348662912f 0x27b63ed85d9112d 0x63433b89890d71))))) (q (q (q (q (w 0x26264e98774831b 0x274e3d2817d0ea9 0x27be35b817d0e99 0x1a5a4f8c9d30d7d) (w 0x1aba4f9c6b702de 0x5ae347866f02d6 0x1f5a4fac1750cc9 0x1d523ebc993018e)) (q (w 0x1dca4fbc74909ba 0x1e4a4fcc79909ba 0x165c4ad49fb93de 0x1d2426f875293fb) (w 0x1dcc26f879693ff 0x280e24c89389403 0x1b7438ec71d0ef5 0x1dee03880108dbb))) (q (q (w 0x28160be882f1275 0x194a4fac16f13e9 0x194e3a486b302f2 0x1ae219fc33f11c5) (w 0xa943a7869902de 0x1dd426e87a4940f 0x2e406d81049413 0x2836263815e9417)) (q (w 0x275a507c29f0a95 0x20043ab4a1180e6 0x199c0c086829003 0x1bb20b5c16b13ea) (w 0x72c24346ed838e 0x61432349f5868e 0x5f43614a138d06 0x5f43554a158f52)))) (q (q (q (w 0x131c2264a178e42 0x19163228a129433 0x1f02462c8c50efd 0x1f0a509c77f09ba) (w 0x182250dc78109ba 0x266a50ec1fb0b4e 0xb1a50fc4e1081a 0xdf43f748c99192)) (q (w 0x1fbc417842e8fdf 0x17c0df82288fdf 0xc740ad82870456 0x20be2d985790b36) (w 0x10164b284050d55 0xcaa424c84907b5 0x212c1ef4965822a 0x288641883ca9097))) (q (q (w 0x18be0ab87db0c5d 0xda511c3630855 0xc040104a2585fe 0x28a61148020944f) (w 0xaf250fc43b143d 0x1f5437d42bd84ee 0x1f540ac4a2b900e 0x562516c1110d8e)) (q (w 0xed44804a2f8222 0x28c6287892e9203 0x55a519c4c91159 0x27e06280f7013e) (w 0x1d32062c7cf0219 0x18042f24a35859a 0x28de425815c8c03 0x96451cc1110ca9)))))))) (q (q (q (q (q (q (q (w 0x28f612c86549477 0x1c320b1c16307bd 0x13bc361462b8c56 0x29061208020947f) (w 0x822ecc5d90861 0x9643a04a43861e 0x96408f8654948b 0x19bc0658716948f)) (q (w 0x82c10182c89493 0x82e1ec870a8407 0x21222e6c96b0b99 0xc2c394470b84b2) (w 0x25ae10887169093 0x245a525c46112cd 0xba42314a4d8a1e 0x8f438042e99252))) (q (q (w 0xba44c084cd115a 0x28c4458892f0a22 0x28c61d3842c9253 0x8423087fb13b5) (w 0x13124edc8450ea6 0x18402a809d09b6 0x5140a1893b002a 0x21f439c862f0bfe)) (q (w 0x1e8c34c86b90cb2 0x115c37182e50f26 0x15c4416856d0bd6 0xc642d585ad0b62) (w 0x230416785c313b6 0x24a41c8838d0712 0xadc4148318813b 0xb3c04e82f7108a)))) (q (q (q (w 0x2761c683910b86 0x274147886d1161 0x1ce43058698813b 0x293445841438e9e) (w 0x2452172c389089a 0x274172444d8712 0x27447288b0813b 0x26543178736813b)) (q (w 0xb9448b88d485cb 0x115c2f785790a22 0x30c468840485cb 0x1e942b287388bff) (w 0x21f43eb84db05aa 0x1e8c34c87210cee 0xa9c2ff82e50e9e 0x230429683c30566))) (q (q (w 0x144427788b1089a 0x170c1c4809d0376 0x2764948391071a 0xa9e24c88870a61) (w 0x272172c4db0f49 0x1fec380409d9486 0x24a423045658ef2 0x9cc24b85308bff)) (q (w 0xa9c1ba89811182 0x2172139c4c70966 0x14444c084990482 0x159402481f904e6) (w 0x2743bc87010bfe 0x5d43eb409d9252 0xa9e2fa874884e7 0xdae1b5858d0109))))) (q (q (q (q (w 0x13f430d85df112d 0x14c60b78692892f 0x1ad22b2c3070041 0x87610e85030612) (w 0x8743a582fd1449 0x163600f8104843b 0xc722fac0c302a5 0x11e429445ff9052)) (q (w 0x14a415e852e8dc7 0x1c061ca883e857b 0x1c0a2a8c1bb0aa1 0x17f201bc037060e) (w 0x146c38645fd83ba 0x166c06a87cb1152 0x176c30c85cf0bc2 0xfe42eb4703874e))) (q (q (w 0x1a9e28086a68faf 0x4c102826b1139 0xc7404f80f703b6 0x283a009c15b01f2) (w 0xc6c18c822d0462 0x3de0b7860a813f 0x96c0a0846f09f9 0x12dc2a485910b7a)) (q (w 0x34c3e5811f023a 0xd441d383db019e 0x4c18c40f9862a 0x3a407785f08027) (w 0x3be16b832a81d3 0x1ada0a0c9f30e99 0x76e18a83dd0f06 0x8163a182990e5d)))) (q (q (q (w 0x96e3cd811f0e81 0xb12135c92b0e9d 0xcae2d0885b0b76 0xf72237c8331375) (w 0x1f3c04e44b792be 0x22a442386fa8b23 0x21f61bf83dc8b77 0x12ea443c2d10365)) (q (w 0xc6244ec37103f2 0x74c0ec82830582 0x11e1b680468583 0x1f42453c197114d) (w 0x239602f88d586da 0x40c0838361119d 0x4ae095814e86c3 0x14ba210c421107d))) (q (q (w 0x233e295850f11ae 0x10d246bc4151335 0x5d41354435889e 0x272433b86b904d7) (w 0x2246448831a889f 0x1e9a3a5ca350e95 0x10644364929933a 0xd6e1ad839a8833)) (q (w 0x23ea436c5df0859 0x13d429c446f88de 0x216c16384f5912e 0x47c2b985a110d2) (w 0x126c0ef492b900e 0x126e1fb845483bf 0xc824afc441140d 0x193a4cac24d056a)))))) (q (q (q (q (q (w 0x191434786af02da 0x276124809c933b 0x2652135c0f304d5 0x5ec4fe4995833a) (w 0x68e0d1857a9393 0x17f22bdc16f1459 0x9242c8446788ce 0x76e1e981da8b23)) (q (w 0x2615a82af0011 0x1aaa2fec3f70fd1 0x209c24d48bd917a 0x1ae44edc319104f) (w 0x1f4419949f38d5e 0x283e08a869893fb 0x151a512c3a713d9 0x27ac3624a2d874e))) (q (q (w 0x272e4e5873893d7 0x26e60c189b90ced 0x116e35c845b0d85 0x1d0a307c60f0859) (w 0x1cca51ac66d0546 0x1ace3598773023e 0x1d6209fc04d027d 0x22f43614a15942a)) (q (w 0x8161028714949b 0x1ca43ab82990f89 0x29462ac8158949f 0x1d12529c2990df5) (w 0x21d643a868d05c6 0x29563bf84df0f75 0x13121ffc2d707fd 0x131600d80a30082)))) (q (q (q (w 0x84e25982130975 0x96421888310595 0x135c3a94a57874e 0x135c3de4a598eae) (w 0x1af252ec7c714b7 0x14ba52fc72501aa 0x105c1f44a61883e 0xfc0ff81a294c7)) (q (w 0x39201fc2c7058a 0x8fc41040e581da 0x2e409540ed8476 0x19141cc86c08257) (w 0x147c18b831909d2 0x29961e1883a89d3 0x2192533c40f12ad 0xb7429383cb1062))) (q (q (w 0x1ad42b283a70d5a 0x287216ec68314ce 0x159435646b584b2 0x299416e86c30d6a) (w 0x138434188dd0d6e 0x20fc36282110d56 0xb8e17188de85bb 0x237a16ec2dd10bd)) (q (w 0x1ad435688a109d2 0x138434182110d56 0x18fc2d988dd0d6e 0x1b0c44686390fc2) (w 0x20fc36282dd12a2 0x18e617e8a4c89d3 0x1ab431c82e309d1 0xb744a886c30d6a))))) (q (q (q (q (w 0x237435b82110d56 0x1384341883f0d8a 0x1b041c6886e85bb 0xb74171c6bd09ae) (w 0x1af426b86c085bb 0x18e641e87cc89d3 0x19c246fc3071211 0x292c3bc4a1d89be)) (q (w 0x18e41c684391497 0x1d0426a873e8c73 0x299e0b7831c94cb 0x29a608985270d19) (w 0x55a4c1c9830e6e 0xb543a4487f90fe 0xa5c3a64a6b8d26 0x214c38f4a6d8cea))) (q (q (w 0x1246120849090a7 0x1a6a537c3991339 0x1a7a538c69f09ae 0x1152539c6c102de) (w 0x7243454a7587e2 0x13dc2a3845d04b2 0x1a2c17f868e94ef 0x160253cc29d0546)) (q (w 0x21ac1e545818ae2 0x19921e5c3a7059a 0x15ec39c486b94f2 0x29e634c86b90e9e) (w 0x1ae253dc1810d31 0x1cba53ec7210caa 0x17bc22c4a7f860e 0x166c4548a7e9503)))) (q (q (q (w 0x1d642018a81018e 0x1144135820b0e2e 0x1b52135c0210cde 0xb22201c0db01c6) (w 0xe5446e495992b2 0x197c0bc86c094ff 0x1c0c44b4a818eae 0xdc42b14a83874e)) (q (w 0x2a1e0a48341150b 0x17c08785610e99 0x35403e81570fb6 0x2a2e280870c9513) (w 0x1aba544ca890e5d 0x3740b3426b84d6 0x47c218407780ee 0x1e544a18786951b))) (q (q (w 0x198a232c46b08ca 0x11ae32b8661145a 0x1e1e05880ad0111 0x250e4ce838f140d) (w 0x281c322838f0d25 0x136434946458622 0x1a6c5438692945b 0x135426b84d90d3a)) (q (w 0xc5c2758536951f 0x25e40718a8e862f 0x135c34486930d36 0xfdc34a84eb89b2) (w 0x1a6435083f110b2 0x216635086990556 0xa275c41109d5 0x104051801b01f2))))))) (q (q (q (q (q (q (w 0xc54131842d14ee 0x17dc1d3842b059a 0x13ac34a88c70d2e 0x18cc2e5882d0c82) (w 0x139434486930a6a 0x1474435848909b2 0x140434886850a42 0xc54262842c8007)) (q (w 0x17dc1d3842b059a 0x1a1434a88c70d2e 0x24f44ab401b8d26 0x79422e84f70746) (w 0x14d434984c10036 0x20b4320885b09b2 0xc31286270b96 0x135442c84e314e2))) (q (q (w 0x21fa001c6a10a02 0x1a0c47f881b14d2 0xe8c1c788cb060e 0x255c061801f01d6) (w 0x1a242758979151e 0x135c34d84d90d26 0x14e443a868e8037 0x20b4345863305fe)) (q (w 0x14cc34688970e06 0x1a5434483070a02 0x216426a83f10036 0x10634b80030d42) (w 0x1a0a051c28f1125 0x20ec21b8041061e 0x216426c86930d12 0xe9c46386968083)))) (q (q (q (w 0x1a4c00d86950082 0xfc426a885909b2 0x139c40140038006 0x1061d3870a8037) (w 0x3ae4ae895507dd 0xf9207cc1ef0595 0x177c21542638dc6 0x1c4418786c287df)) (q (w 0x130626a87c0886f 0x56c0ab80650701 0x139e14e8286898b 0x13ae4dd8833145d) (w 0x80401c805506d5 0x21a40a282c9085e 0x286201cc56d0b42 0x21c1c24055941a))) (q (q (w 0xdae1b682018686 0x125a031c06312f5 0xc2c37e451d874e 0x45434745f785fe) (w 0x19c426c867c8c4f 0x1a2641d88e10d0b 0x1a22371c3070cd9 0xe3450e4407880e)) (q (w 0x61447d46898cf2 0x19ac2bc85f701ca 0x30c0fd86b50c7e 0x19941f480210dc6) (w 0x101c33f84450786 0x1a041cc864311c2 0x3962038689128a 0xe4c07288dd0ce9))))) (q (q (q (q (w 0x2a1c33840e590ce 0x136433d86790042 0x19a2332c4d509ae 0x96424b4689861e) (w 0xe8c335845d0cea 0x246c49a89f506d6 0x19ec33c80210ce2 0x135426b84d90cca)) (q (w 0x199c072867d080e 0xb22072c66d0d12 0xc1c33444078346 0xf5421640e581ca) (w 0x199622e88aa87ab 0x19a633b8689126d 0x1a2632580690e35 0x1b8e33080690efd))) (q (q (w 0x1bf633e80cb0e51 0x172c33385e508b5 0x1afa22dc3dd121e 0x31c072470b8606) (w 0x9c6138825c8e23 0x572401c3a311e1 0x35408f88ab130e 0xac638882b082bb)) (q (w 0x1d54388c4d50ead 0x1d241c7899c9037 0x281a42cca0709b2 0x21643ab486994de) (w 0x14c43a4485990d2 0xb761c982dc8a63 0x15e42e5887d00f9 0x21a606a85ef0bca)))) (q (q (q (w 0x21ae06586691491 0x3b2334c6690cdd 0x3b611d823f13ca 0x8fe32d81790ea5) (w 0x190e32381750c85 0x190c0c581790ccd 0x47c16b82c68c87 0x964148803e90fb)) (q (w 0xdfc47b403f83b2 0x3241fc858102b6 0x224e2cb89688b03 0x1d023c8c7910c9d) (w 0x1094282490f9002 0xedc13e895c884b 0x141614c89e684fb 0x24d636e848d0ef1))) (q (q (w 0x1e72304ca210c11 0x14da49bc79307ee 0x1e624a2c2c50b4e 0x135439446db8db6) (w 0x136439949bb8e4e 0x1afa4f3c74113cb 0x16fa50ec69d02e2 0x1c043254a2182e2)) (q (w 0x9ee13d87169493 0x29a60bb818f0b11 0x614524ca490e41 0x5b45244a6f8312) (w 0x29bc38b85bf02e2 0x9ee50b827a9493 0x292434584470aae 0x292626c87288aaf)))))) (q (q (q (q (q (w 0x2fc3fc871b0a7a 0x29c626f872494df 0x28863458a210e41 0xe64524ca490e35) (w 0x5b453bc64b071e 0xc0c355868b1442 0x1c840c28a769443 0x1a2c51087170312)) (q (w 0x29bc0b480c4830b 0x7c3664189830a 0x79a022c045015a 0x1b320f3c0990a7a) (w 0x41405c814700ee 0x15c3e7816901b2 0x129450b4077830a 0x164154871700ee))) (q (q (w 0x61203bc189030a 0x85417d4147888a 0x26418480bd13a2 0x285c06c80710252) (w 0x155c0b48311028e 0x3f403b87cf030a 0x1140a740718312 0xad440485dd0132)) (q (w 0x3f40c28169055e 0x36443b8a16808b 0x1dc022871700e2 0x1cc37c40bd8312) (w 0x8540f34073817a 0x3741eb830f13a2 0x1cc04c8877142e 0x3f4022871700e2)))) (q (q (q (w 0x1dc0c4818502d2 0x1145378104808b 0x1160c287cf02d2 0x12940c240718126) (w 0x223444c82cc80e7 0x584296872b07e6 0x38401b86030e3e 0x59c061810101fe)) (q (w 0x177438b8a1707ae 0x155c3968169059e 0xbc0168031030a 0x1cc3908071008a) (w 0x3ec49680d880ef 0x6140b483d702ce 0x1dc0388045005a 0x1c6a022c07304f6))) (q (q (w 0x1384394838709b2 0x64439080718b6a 0x11432581850e2e 0x1c840bd85be80e7) (w 0x61452485b500ef 0x24e03980450c96 0x24c29f80770c95 0x1160398045030a)) (q (w 0x192c0b9818b0b11 0x19ac0c284e1072a 0x29a43904073808a 0x116022866b00e6) (w 0x1ce06189790809 0x1de39284d70e51 0x82049c2cf00a9 0x23040af80bd847a))))) (q (q (q (q (w 0x149404e40d9899a 0x3763bc84f306f2 0x3644a582f70055 0x3ee5218a0681c3) (w 0x219c47380e1122a 0x3f617b894a81c3 0x4060dd82e71081 0x3ea0a3c47b1451)) (q (w 0x3ee43382f105ee 0x2f4456805501b9 0x38407d84cd0a86 0x3ee52185c281bb) (w 0x6dc456823d101d 0x2741bc8a4a82c3 0x734002837482cf 0x8f423185b7042e))) (q (q (w 0x59c4568161122a 0x6dc13f809d06f2 0x3f43e784cd01b2 0x1cd430886ac81fb) (w 0xdc34687370e72 0x1fec46f416784fe 0x127a0c2c4610042 0x133426f80210b22)) (q (w 0x62e1e488b08313 0x128c26e809d126a 0x8ac1d287bb09e6 0xc6c14882950532) (w 0x1fd430c85ab0c16 0x1eb416a88650b46 0x26bc34d87530dce 0x13340fe85330312)))) (q (q (q (w 0x36447380fd01ba 0x1d320c2c18504b2 0xe4c01541898c4e 0x58410c84631432) (w 0x115c39c402b899a 0xc642d885eb10ce 0x1e4a0b0c2050e5e 0x17ac4328457141e)) (q (w 0x6de2d585b10fea 0x1a3c22b81150361 0x6dc18c81430e9a 0xa6408a879c8287) (w 0x156c43281890ad6 0x50c2bb84570bde 0xb3c0b0886704fe 0x3f401581011296))) (q (q (w 0x374473818501b2 0x147a015c27f099a 0x1dfc3a480d98fc6 0xa6406c40dd854e) (w 0x41c482812481b3 0x130c29d40fd879e 0x16f4197854f05b6 0x75c1a8801d066e)) (q (w 0xa140e282828203 0x1e8c18789d4822b 0x1e5a0a1c311071a 0x1c9406587d71182) (w 0x19e43c487a30616 0xd6420e891d083e 0x2743bc80210286 0x9243a987b709ba)))))))))) (q (q (w 0x136c39241438baa 0x21cc26e89d282c3 0x14f42e141859312 0x3a0d8c4490313) (w 0x3e1b082af056a 0x16c05c814f015a 0xbcc070853d031a 0x5a422481b10492)) (w 0x5b8016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1116978477884383260),(4,869296444452053127),(6,98967590600843),(7,58337017197027276851675283),(8,1053922586415644778),(9,239478555724302879372056982676053456799775627191435274),(13,4612194978515621650464),(16,174),(17,116009685147786),(19,128106460790951),(21,139104395567159),(25,92368641532038),(27,14362787926),(28,69288159441035390369472595543590125585),(31,6368939089060496851081444188414001),(32,27506309415035393538449430),(34,12214255649),(35,1058470171944542347),(36,1139543212648317098),(38,129207784136843),(39,76473708761182573218447534),(41,1139547609419415733),(42,1139543212648005808),(45,76473450430162011790925857),(46,435806883542358030672054009992),(49,37782510927659966658904096),(51,1819510327235371014),(55,193138594659002634868287946758),(56,123707273224246),(57,69823436008529866393845783),(58,113809252556943),(59,131956831862838),(61,123616834470152191827386402),(62,10551929453568162258958),(64,36574175444400737622622240),(66,1342130966025822218),(68,1058466323049865370),(71,16712106216),(72,17614339990117581717137505338345668640),(73,1139543212647907389),(74,542278793642921171429886263318),(75,1121523315976626377),(78,1139547611097399374),(79,7870367244415686452791706793541649),(80,1040445326933483655),(81,55916176856443621334007830),(83,1040450275608019079),(87,98416425255046),(94,16174686381),(96,534854175943384603354314457224),(98,828750302635262088),(107,118477903405421912725274630),(108,36574286156377732552253472),(110,5030547671036954320631944035401760),(111,14631493833),(112,1139547061341233185),(114,123709487775768),(115,235851754438688),(116,8855405529915917942896),(117,9187564043223227007144),(118,475423383278404302773246763041),(119,37782289503680687361048602),(123,11806208973589243486237),(124,1414224295198343194),(125,123158188392481),(126,534854479650597047306881728646),(128,34712057826119396263473230959840824595442078900258),(138,93702598165047054264844328),(144,122407096840672632358789126),(145,2434136759790973803798492227059736),(146,959354691829022856),(149,56826413324833400894414988),(153,58035339135439730027274273),(155,1139539913509036205),(159,71032730812567764683939986),(160,8043645194137707954209),(161,1139547610627752038),(163,8597223194668955943054),(164,8523368657784717525126),(165,12684796050),(169,436866758121570326),(174,29622040279825436784189454),(175,132506990485680),(176,126456051884086),(177,1670883296013762582),(178,1139547610560651483),(179,4543799557759496850596632258363447),(181,864778000343957537),(193,711654513232846881),(194,8634085146075185004577),(195,1008893188419747873),(196,8892339566405653610529),(197,16175014095),(198,1008893188151312417),(202,1040450275608043655),(209,32040223802813787805122570),(211,194620672491619),(212,91819019944070),(213,94018043199622),(214,120410080870554),(215,124804368777350),(217,14905419600110310195234),(218,95117554827398),(222,3579064710499651502097),(228,1044962122311065775),(231,7084252339176946802713),(237,103371201177208931308200006),(239,1121515067961319577),(240,12618009843415447429145),(242,9150666051479267893455),(245,136905573990569),(250,1044962121573015718),(253,1711436585998180381),(256,968387732895555719),(257,1414190210337841178),(258,9150449853955188408377),(259,8855446075510126411918),(261,1116998272919207993),(263,98967926169768),(264,183),(265,1058470170803470504),(267,129206173704365),(269,71333560125763489681875089),(270,14362001441),(283,277328793864097631546246447120),(287,8486367044206531452959),(292,139104932995265),(295,1121523315305160857),(298,37783211917454912755327005),(301,8855419042361449373723),(302,102266796671155),(303,102266796662930),(305,75264635322574959376261330),(306,112443752373287389384835154),(307,1121516168412782793),(308,14020966716623857033248),(309,74960485185573317100970048),(312,134702658142387),(313,2398346975798534291481),(314,702645114417717281),(316,131957100101662),(318,4422087761118945308338507484553362),(325,1135044011470201048),(326,1121523315976560841),(338,864778000343506977),(339,9150512907648506642489),(341,563016481458888792),(342,103370795438872269179502607),(344,1013393482733314071),(347,1008905284121591904),(350,75264192533143952200892568),(352,6491138615640113003696900110884896),(358,1540281106246066198),(366,132506251935774),(369,126458937983006),(370,128657893679200),(372,9335174030110903435433),(380,139104933028040),(386,981903480452702406),(394,1540281106246066246),(395,7708107968795989421022639869624376),(399,37783396371375504784556064),(401,188022327369750),(405,126035128903319903525101618),(406,4612231007314519752736),(415,118210990121095),(422,8486466158039661658246),(423,1666466558878638135),(427,128107534688406),(429,131957033533646),(431,127008023134358),(432,828750302635278484),(434,28790497312),(435,117570471175457090184601610),(437,8670956121173276352647),(448,117570471193471488694116358),(464,1010270902270517678032560750642),(466,503638508511075218679651362702857299361826),(470,4612122900030191558685),(477,981903480452669641),(478,67133518578305132504567109716080394274),(480,981902930159517831),(483,65289853522512868277403784),(485,3357703786015062466582),(488,128656686366774),(490,12765556775507206553623),(492,1116992773347090489),(503,235851351736394),(506,118211392749703),(510,1117015863091470423),(511,4612172442925231636512),(513,7932964726946336424000),(514,963870386419859479),(515,52174349017582079009859652012376014858),(518,15101272279),(524,1139547610023633080),(525,15101272217),(526,16711884953),(527,16711950553),(528,139103322185881),(530,75263048690874751508447377),(531,1116992771535577142),(532,123615100291544634567647238),(538,9298167939876225515674),(539,16643981342),(550,139104395845789),(551,1008911880251703329),(557,337597329574450011148593680030116891279382),(559,118211795427475),(560,1884387),(561,1917155),(562,203424282624101),(563,277330306866150144393750085666),(564,14905473674646081077292),(565,916151800548384049512738865168),(567,37781108803955435071840278),(574,190773657018428),(581,224307486441571),(584,9335137998015349252265),(587,3615971711097099403295),(589,1585333595798167584),(590,76171514195260714266558664),(592,11584825526706189361181),(594,15100780689),(596,11806479223652350337056),(597,3579078210303484485654),(603,26599578080275080573018134),(607,1855551773537558588),(608,136355146301553),(610,7890565457472423925014783756255249),(615,9335151511563211907253),(616,1139543211574272176),(624,15101132957),(627,11437526291493953937430),(628,131956831666206),(629,37781108803955435071840270),(630,819754099772031030),(631,9335174030106943537182),(634,940939006552381553329733787679),(641,14362820694),(642,4612230989720118886429),(643,113261912318006),(646,14942159955973048975366),(650,16645005492),(651,1711436585998229563),(654,3615971713845878472735),(659,711654509138894875),(664,7600923335263932129311),(670,16174973073),(671,15101190301),(674,14351864145614343323654),(675,1666400589724663858),(676,14499438098204019736582),(677,14315123789751604543522),(678,15089733908562725388294),(680,9335174029561348718773),(681,229256563990588),(682,3449143),(683,139100435169313),(684,3514655),(685,3547451),(686,4612172457220426514492),(687,27506309415035391927640086),(688,1058466322848104590),(689,932356186829086859),(690,187),(691,3514649),(692,3547417),(694,3416349),(695,139104395436177),(696,3383583),(699,9150593972441799458873),(700,3547423),(701,19647221500728248306376718),(702,14794739135668052885538),(703,1783487032204247118),(704,29319661214943689786515481),(705,1819515829223211086),(706,18136064257745605194104854),(710,65287897906425678936473735),(711,9335174029561080512725),(712,139104932995150),(713,1445687919737495574),(715,19261038624),(717,3547447),(718,1540350382927732823),(719,1445688469694636058),(720,3416379),(723,3121467),(724,711649014735487006),(729,3547457),(730,16175079581),(731,15503794342),(732,1544788004408139807),(733,37781330205429911982964758),(736,136905372737753),(737,1008911880251637793),(738,1044962122311000233),(739,37783396371375504717447200),(740,7969898751338826875028),(741,3383639),(742,188574029594674),(743,3449175),(744,3514711),(746,16108044518),(747,3579078226250094084118),(748,1292583126337929242),(751,3514715),(753,1053968766440915078),(757,3514721),(758,3252579),(760,1080944184179867760),(761,702641815480746012),(762,680096872194629658),(763,1499200),(764,4612230989720454627360),(765,9298240006267967209642),(766,4464634536726639345696),(767,436884901741330464),(768,194070379642930),(769,14698479773),(770,1058470171944280203),(771,138555177107672),(772,4612095891077415190557),(773,11806208973589243494429),(774,1950094376806252576),(775,3357676734178849406990),(777,16108044462),(778,203967796551740),(779,3416435),(780,3449203),(784,11806461178465904492561),(785,11806208971389213605905),(788,3088737),(789,35062206468091818094813210),(791,86445058993852977741291542),(792,616564265231091863081573466134),(794,37783211994006760236449824),(795,157788308144188),(796,16980426977),(797,623968930305139101836910133274),(798,571996609764109550677930729494),(800,3383667),(801,711652313672458273),(802,5829873731719403937820),(804,19647258443765338347929626),(809,7600923336367873310753),(810,26296202859679909463449626),(818,13651612981694099316791),(820,1008911879848075288),(825,1558295504687980573),(834,131955221004312),(835,1396148323836420134),(836,7600878292668978028559),(851,4612231004015582208029),(852,1860019085455581222),(857,8043708259925788049435),(858,4612231004014038671389),(867,11806208973588706598929),(868,71032730817082911062605962),(870,819735405792378934),(872,837749804301860922),(874,864771402066083904),(876,927821796849270862),(877,131957100593242),(878,16108044494),(880,981864992377716826),(881,9150512881256066441231),(882,1008886590141939808),(884,53199119357155448965939336),(886,1121523314097250473),(888,1040450824424702118),(891,1134987379708313724),(893,11806479192865622130720),(894,8855256894083166822423),(896,16980385937),(897,104878779373510317423648799),(898,1040455773166624934),(899,986402131404865678),(900,1058470171944542378),(901,128655813328926),(902,13651113082135461191735),(903,127008023109782),(904,131954281111616),(905,8080642293667281977494),(910,131957100494954),(926,126457663143994),(933,103371201321342811081539606),(952,98967590625448),(956,15705358542),(957,70728027169676516144496746),(961,8043744286519219970071),(962,1139547609419391129),(963,1058466322848080019),(965,14462706763836066160646),(967,1080990369574109323),(968,9150449851753615007760),(997,12617969311018801094687),(998,16108011726),(999,217),(1000,113813011112078),(1001,16108011694),(1002,2629919),(1004,9150621011629736509529),(1005,10551947470165694996502),(1006,103371422700298189270614038),(1007,1292568830941724704),(1008,3449209),(1010,8264979067335235330075),(1011,14564384921),(1012,4464634536726706454560),(1013,8855419025868774957083),(1014,8486484160886587252763),(1015,3579078221298600763418),(1016,7600896314770914394139),(1017,3088695),(1018,3383611),(1019,8855274911783164182555),(1020,14228775057),(1021,1085496717980590253),(1022,86441553801713007995387935),(1023,708131022280062442320593084447),(1024,8855301932278463569979),(1025,1121520016703012947),(1026,136904768684089),(1027,10551947470165694996494),(1029,11437526296992653131814),(1030,1121528813870317752),(1032,10551974489564368805902),(1033,26296202859679909463449614),(1034,2629947),(1035,1445688469694595114),(1036,309514328670813196232205615135),(1037,131957100380224),(1038,837768498281513018),(1039,1139543212648317130),(1040,810742502202261534),(1041,1581086),(1042,3121463),(1043,1445722007349682208),(1044,21542740000),(1045,176480005750844),(1046,3383643),(1047,8782716688776668839248514517295126),(1048,2842939),(1049,2580767),(1050,1040455772629491847),(1051,1008926723591340128),(1052,436884902009765920),(1053,15101231311),(1054,16980385999),(1055,16980385992),(1057,3383607),(1058,864790096045736000),(1059,2629943),(1060,131953140301878),(1061,1292580927314640918),(1062,26599578080260235488083990),(1063,3088727),(1064,2547999),(1065,8043618185727237677083),(1066,1396148323769171990),(1067,9150593984536427307062),(1068,864778000343236641),(1069,3416445),(1070,1139543212648366256),(1071,131955221053470),(1072,113262583488576),(1073,131955221332032),(1074,1414163272303042586),(1075,16980517089),(1076,106690950599804599530684447),(1077,554655172754491303161277718551),(1078,235851351736346),(1079,126457662914590),(1080,1035947767908458579),(1081,128656686170142),(1082,1135009371148263485),(1083,15101231249),(1084,130307766091982),(1085,1080962878159519856),(1086,94905288935630121780789279),(1087,3357676734178849406998),(1088,16108044391),(1089,8486340030308973068315),(1090,8892141388779454971934),(1091,1000285777286429109445917474850),(1092,3039553),(1093,1121523315238314134),(1094,208915598876732),(1095,4612208471722317774880),(1096,4612208471722317709344),(1097,3579024152264481882129),(1098,3039543),(1099,1558295504352665631),(1101,123709487759505),(1102,1058470171138973835),(1103,1693481561117065272),(1104,1135043456143368222),(1105,455612715245090992391564951686),(1106,9150639008432972570679),(1107,65289410557456870878118033),(1108,1396148323836420118),(1109,13651032017342168522807),(1110,1121528814205984944),(1111,136901546647641),(1112,16174973135),(1113,1414162722278686746),(1114,139104395944143),(1115,1058466322848465038),(1116,8892393616199191494800),(1117,203426093613106),(1118,7084369466306188484638),(1119,1666385743700254775),(1120,16980336840),(1121,968389381894381715),(1122,1135043459364593742),(1123,15101288655),(1124,4612230986971608399898),(1125,1040449725315760270),(1126,7084252354570109820987),(1127,1139547610493280440),(1128,14430126230),(1129,8560262133282249809984),(1130,1058466322848489614),(1131,1040451375120064665),(1132,128658296782878),(1133,1135044010866049236),(1134,15101288648),(1136,16175079636),(1137,118210788794503),(1138,1058466322848489487),(1140,10551929440923711389721),(1141,15235342503),(1142,3579064684661128249358),(1143,309504657042854804172140847118),(1144,1121520016703504534),(1145,16926990841650492131688462),(1146,10551974491763392094230),(1147,3579064714900315308054),(1148,1121523315976298665),(1149,10551803340134145040406),(1150,7933050324479804768394),(1151,711654513233231905),(1152,8523382168583599734931),(1153,29319808829438023770046493),(1155,103370795438902506085302294),(1156,128658297012282),(1157,16926990841650492131721238),(1158,3579064684661128249366),(1159,8855301948774091194429),(1160,1139544862318485692),(1161,136903762043080),(1162,16980181149),(1163,1121530463809020120),(1164,1117015867252736089),(1165,118761685926023),(1166,16711885015),(1167,17833722122367609568706582),(1168,8486475169637500305608),(1169,75264635363109005894017224),(1170,10551929453568162258970),(1171,7896134288640320413774),(1172,8855446079355061403737),(1173,37782289440626992230948878),(1175,1121530463808970968),(1176,4612208495364367941682),(1177,3615971714397513334806),(1179,9150593986729276547159),(1180,981883686357368922),(1181,1558295503815794719),(1182,123709622509775),(1183,9298140900131283918875),(1184,75264118786712700272099528),(1185,932350686586437665),(1186,37783211994004011390222378),(1187,436884901942657053),(1188,11437373169657520209951),(1189,1139547061341356205),(1190,1062978719844090062),(1191,9298240006267967594703),(1192,138555177181415),(1193,132506990280809),(1194,124806650757288),(1195,1040450275608510671),(1196,4612208468973471481882),(1197,10551893412126692425745),(1198,98967590600871),(1199,9335061428022973546529),(1200,1135039055613829232),(1201,6641602569793717756041),(1202,3357640720776872411165),(1203,9335137998015014060238),(1204,10551893412126692392977),(1205,12885426230),(1206,931024605758134528723592339478),(1207,1135044011470029001),(1208,269902967976462551764787347462),(1209,1878069771875745852),(1210,1053941280395296874),(1211,940931153109909574208018931744),(1212,1040450275608486038),(1213,11806479192865622065184),(1214,1558295504352436253),(1215,3039579),(1216,927840490828922958),(1217,8043618172539943247899),(1218,16913473737),(1219,3039519),(1220,8265069192108837552161),(1221,25569271840),(1222,1035926881885814886),(1223,11437373169657520111647),(1224,1044962122311327951),(1225,11806208974138932191257),(1226,869298093518168209),(1227,131956428595296),(1228,131957100642400),(1229,1040451375187288265),(1230,864778000343892001),(1231,1085494518957662409),(1232,11584893080700599877643),(1233,21140086816),(1234,7896044216647773003834),(1235,126458871267424),(1236,16175079643),(1237,131956831895610),(1238,1121530462734844057),(1240,138554170458236),(1241,138553901826172),(1242,1035907084434268175),(1243,128658297274458),(1244,8264852999535111446559),(1245,131957100298294),(1246,131956832206944),(1247,9150666047630171045977),(1248,9150593984536695742522),(1249,981871590654828571),(1250,1585320401054195729),(1251,136355549855864),(1252,436892596644823057),(1253,8265006138415116664865),(1254,1080990364205138054),(1255,16108011703),(1256,56825306493165181198278796),(1258,8486367051903113371681),(1259,58034269170230913495998497),(1260,1139547059864403996),(1261,36573585103541737924001824),(1262,128658297061440),(1263,65288783368158364753363089),(1264,15705161831),(1265,76473708761182573218447543),(1266,113262180835386),(1267,131955221282874),(1268,7969961829224621981831),(1269,9297870661063897899023),(1270,3357676749022323531798),(1271,8043645194133748531233),(1272,8634085138376321482785),(1273,4543735167950094139679592352579614),(1274,1040455773166362759),(1275,128656686448704),(1276,128657491869786),(1277,8265123235304366096417),(1278,116562125734030),(1279,126457663193152),(1280,126458468614234),(1281,75264524651112766155096154),(1282,3579078218552036515871),(1283,1008911880251736097),(1284,128657894522976),(1285,65289927079803932852248712),(1286,1139543212648112304),(1288,3894655970672827581642032573849633),(1289,136355147006072),(1290,9150593972440189042721),(1293,138554170261628),(1294,8633787881006215995425),(1295,127008694263965),(1297,190229135450194),(1298,3357699267020460384278),(1299,193),(1300,96768433111182),(1301,309512515282083774287235506190),(1302,113260167569436),(1303,10551803340134145040398),(1304,190221619224602),(1305,9187564045425672847533),(1306,9150422813657874776121),(1307,26297162157915291007500302),(1308,215419400557778545337688121373),(1309,26296313544650700127199261),(1310,26296313544650700127199258),(1311,9335137963375833579550),(1312,16174686377),(1313,159),(1314,1080966172666945587),(1315,27506272395444807218233375),(1316,131955221250102),(1318,9150449851754554531870),(1319,9150666030035837517881),(1320,1932061834408574990),(1321,96718677800160054364004384),(1322,136354878570616),(1323,27506272463000450896314394),(1324,131956831944768),(1325,138553901154417),(1326,138554573111420),(1327,8486322015906839584791),(1328,136904768757944),(1329,1121514518809354390),(1330,131957100331066),(1331,11806208971939439173661),(1333,7600923335263932358715),(1334,8043645190834743615543),(1336,126456051654710),(1337,8855148809891133005857),(1338,193528609906720),(1340,4543735176413940246811616043212814),(1341,8264843959344669401113),(1342,4543710409148386094868209466605594),(1343,15101288593),(1344,8855301933380123099169),(1345,4464521941236517888031),(1346,1058459725174530187),(1348,47524667728132812164930309793295630367),(1349,111830250545357214578073655),(1350,12765556771658043711519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5417e8a830d19 0x6c612486a101b6 0x1a5c0d880bb001d 0x59a0d8c53d087a) (w 0x36c10e82fd1506 0x10f43c987a9001e 0x6c429e81710176 0x3840b481871372)) (q (w 0x281c17f85570492 0xfdc1e541b180b6 0x36c10e82fd02ce 0x10f400786b70186) (w 0x1a0c0c1853d0176 0x3840d88a3f0d72 0x61c17f82490aae 0x3e0b4805b140e))) (q (q (w 0x26004802d0219 0x16e15782b50019 0xc8408682ed12c5 0xf3c00485a900b6) (w 0x1ae40c1853d0792 0x5a40c38251001e 0x26503824901c2 0x13cc00681ed0219)) (q (w 0x15040a582ed0f9e 0x17ca02dc05b0642 0x17205dc6e502e2 0xb429e8125003e) (w 0x244dc805b0176 0x61c124825101c2 0x260078169140e 0x242248a270311)))) (q (q (q (w 0x3e1aa86f08013 0x5444dc839511fd 0x16e0a889b9107e 0x16c2238a27089d) (w 0xc0c334405b82a2 0x16c411405d8cce 0x1d4c24984828177 0x24cc199845d08ea)) (q (w 0x29b410580f5037e 0x9fc4548289052e 0x63c3ee40e184b2 0xa343ba40f58e96) (w 0x1174239837b0f46 0xe9c45583df0856 0xfe448c87930666 0x17442ef861701ea))) (q (q (w 0x21ac07085990b2a 0x112070c21d04fe 0x1744e580e1061a 0x113c02d84490882) (w 0x113a02dc4470176 0x111c02d80bb0612 0x16c06f833280b7 0x29ea02dc4490882)) (q (w 0x73c3a7405d831e 0x193a02ec66900ba 0x19bc41f817f072a 0x38602d805d0d1e) (w 0x38413a887700b9 0x2ec02d805d0886 0x290c513899c80b7 0x289c503405d8e02))))) (q (q (q (q (w 0x10e44af405d80ba 0x386137825c8177 0x1ccc40684d90e81 0x96414782050e7a) (w 0x249a07ac289050e 0x2254455410d89b2 0x1854545414b8d0e 0x28241fb8a1282cf)) (q (w 0x24bc13b80ea82ff 0x60e120823d101a 0xc620c3c2e90579 0x6c3d241b18532) (w 0x227a0dbc4d50f86 0x23343ad41bb8a02 0x18cc4bb41c590ea 0x6c20e7c5b3039b))) (q (q (w 0x72401041d7904e 0xa641fb80808393 0x7b64eb86e483cf 0x8561ed884f0a45) (w 0x8663ed811f0bb1 0x1d5a11ec2e50f45 0xd8c10c424182fa 0x71443a872e8493)) (q (w 0x942198384838b 0x84405880f1003e 0x1e6c26b879684df 0x9de2dc83da84eb) (w 0x9be058826f0771 0xc1213dca850041 0xa0e13783e107c6 0x9ec0d581af0975)))) (q (q (q (w 0xa0c45b836d003e 0x6be13783e30162 0x9ee01187050ba9 0xebc45881af08c6) (w 0x158c309428784de 0xebc1f188b1050e 0x1cc2143c1af04de 0xdbc13d42a9860e)) (q (w 0x9bc0d78463050e 0xa0c13783af1162 0x32c27341af9486 0x3dc3ea88fa8197) (w 0x25e2137c16f01aa 0x1d720d7c957035e 0x24740d7427b89ba 0xa1e18786b08507))) (q (q (w 0x186c2e8832301aa 0xc9c194825909fa 0x2494161831885cb 0x1a442da876302fa) (w 0xb0e3a3826f1292 0x159401082e50e61 0xb9e3f381ae85cb 0x1d7c176c7cf035d)) (q (w 0x9ee13d82e585ca 0xb541168291080d 0x1d1c363862301ee 0x15c418085a10b56) (w 0x1cc40888a2f0ae6 0x1d94034816d060e 0xe6432840018002 0x9ec2da86910002)))))) (q (q (q (q (q (w 0xbc618087468003 0xb5c37d803f12f5 0x16cc2ad83010e8e 0xca412c84fd0c3a) (w 0xc1c39883270eca 0x3c1ce42f384f6 0x22b412282210306 0x8ac049400f898e)) (q (w 0x24e14c831d0362 0x22fa17dca0d1229 0x1db404985ab0c82 0x1dbc1808747001e) (w 0xca4183873105e6 0xde413d8769064e 0x5f4178400f8002 0x60008763001e))) (q (q (w 0xa3c14c880d0ed9 0x16cc2bc859b0586 0x1d7c06a83230ba6 0x1d740c58747035e) (w 0x618082a90002 0x3e1938329117d 0x9ee19383251519 0x1bfa0c5c18b035d)) (q (w 0xc3c37f40018002 0x2342000c0010d62 0x9ec14342a98bea 0x12ec08780f884f7) (w 0x9ec3b0836d035a 0x177c26f875d0712 0x3c30e861b0ab6 0x1184183873104b2)))) (q (q (q (w 0x3e37f80010ece 0x1d9c00784db0ed1 0x103c0d740018002 0x1dac26b8766801f) (w 0x1d7207cc2e50002 0x43b580f909b2 0x3e653a89768003 0x180a0d6c2d50941)) (q (w 0xc2c37f427b8712 0xaf2000c0010e32 0x12fc3ad42878926 0x18ec3fa87570eaa) (w 0x4740ac42c3858e 0x1f5418c42e580d6 0x1f7c0ac42f182ae 0xbf6289833285e7))) (q (q (w 0x8c47e848f0909 0x8e48d8347014e 0x2342182c3af0665 0x2342191c44b0786) (w 0x5cc3574305860a 0xc96321866f0c9e 0x182a193c1910bfd 0x294c3a041818302)) (q (w 0x1f1c3ab87290f8a 0x86e17b821a8653 0x1ef435e83ad0d35 0x21a442f42f78f46) (w 0x24a404a432f88b2 0xcde3d383d30dfa 0x7920fac35703e9 0x41a1a3c1af082e))))) (q (q (q (q (w 0x10440cd8a0b03d2 0x143423441e98172 0x541bb803d041a 0x10bc0a2853b014a) (w 0x15b442d815712fa 0x16ac2d68571105a 0x243c13940a58002 0x51636083010eae)) (q (w 0x3dc3c68a63149d 0x1fd42ac85ab124a 0x1d5c53981ad0b4a 0x43c0a2867d0602) (w 0x4d436080b3015a 0x1d0412c812d0d3e 0x1e32059c7290276 0x29fc32f40f7924a))) (q (q (w 0xc2c05941358f4e 0x5b409a40b38042 0x4d634f86c102e2 0x1e9c14e81770fd1) (w 0xfc4209840d0f8a 0x5dc21d87a68277 0x4020b8c6c1026a 0x32c1ee852308ee)) (q (w 0x166c2e5885b0fc2 0x17a443485090a16 0x17f42f785e50bce 0x1bbc0b8829d0936) (w 0x436080d50f62 0x75c220890e8197 0x16cc39487570652 0x4063e2849b0bde)))) (q (q (q (w 0x5c64a487f30a41 0x5f43c685810cf9 0x27243d3420d8f4e 0x1a427587c70872) (w 0x1a7c18786c10fee 0x5a432f877d0e82 0x1e9c06a889284e7 0x9cc0c9819b0d82)) (q (w 0x1c32f88a302d2 0x1a7a0c9c7290efa 0x9ce0b4819708de 0xca634f813508dd) (w 0x9cc08180310c06 0x2c05780a904ae 0x402139c6c1000e 0x4d43d38361033a))) (q (q (w 0x23042208701084a 0x1b0406a82730f8e 0x2a412b8193061e 0x1d04003800b015e) (w 0x97413681b90e52 0x64e3c682110042 0x10ec3d3892908a5 0x17ac2d581810d3e)) (q (w 0xa5c14285991086 0x1bf401083010eae 0x1e343a082570e52 0x8418581930cfa) (w 0x2c05788d08303 0x6020c9c0b5000e 0x1c00580af11a2 0x2242ea4181816a))))))) (q (q (q (q (q (q (w 0x184a0cec0b3016a 0x243a139c0890616 0xd82142c441099e 0x1f14065867d0332) (w 0x10ec14687a7137e 0x1b02065c78d0c06 0x5f408041998652 0x32c14687a70eae)) (q (w 0x1d040cc86030876 0x9cc39486c101aa 0x293c17840cb8f1a 0xa1405d87f70eae) (w 0x1f1c2208551099e 0xc3c36080d50196 0x38412e826d0042 0x95c0ce82730e52))) (q (q (w 0x1c00580af0152 0x2cc0c0808908c6 0x2a60c9878d016a 0x1e9a057c3391185) (w 0x1d5a05ac83b08ae 0x197c04581910606 0x20ec1c580b50f4e 0xecc199800b000e)) (q (w 0x2ee05984330e0e 0x2cc065c0890c25 0x117430040e18616 0x22436483a30176) (w 0x964059800b0c26 0xd7408440bb8e82 0x204c19b87cf051e 0x1e9c03f865f02f6)))) (q (q (q (w 0x10cc301843b0e0e 0x40613f830f0d82 0x1f42b885e50169 0x1e340558101026a) (w 0x2c418786c1076a 0x1c1a058c0b30766 0x2cc058805f0866 0xc1c3a040b19092)) (q (w 0xc2c3948259016b 0x25843e240b18162 0x22c2b086128203 0x2c4059800b000e) (w 0xecc3fc41098612 0x2ec39441098212 0x22c08480b1061a 0x2c00386130ac2))) (q (q (w 0xecc3fc80b10166 0x2c605980cb0117 0xa3430140bb861e 0x32e45485d5149e) (w 0x22423185a30aaa 0x1d0413f80b30116 0x165406541098186 0x2cc045808908c6)) (q (w 0x32e061874104fe 0x1d5c16b84a70a75 0x2243df84410f8e 0xb14065885b0e82) (w 0x1d5c16b82590212 0x2cc04584410f8e 0x5d42dd40cb8e82 0x9c40544109818e))))) (q (q (q (q (w 0x42614b81088153 0x32c05b80b90cfa 0x2ec36087410eae 0x11043e3827f0152) (w 0x2c418080b30116 0x2de3fb81448153 0x16941a3855901ed 0xc043ab81ad0baa)) (q (w 0x4d43fb80b70cfa 0x2ec36080a90d3e 0x22c044846304b2 0x2a605887410166) (w 0x22c05480e10e51 0x2c606d88d08153 0x22430983070151 0x1f1a045c0b30116))) (q (q (w 0x1d0421d81990872 0x1ca412c80d50aca 0x1b042b287410422 0xcbc39440a98f1a) (w 0x24a40bb875705fe 0x1b043be867d041a 0x236a059c7a70f1a 0x180c19884930882)) (q (w 0x6b205dc08b0f9a 0x1a7a065c8f51066 0xc043ab80cb0176 0x9643d383f1137e) (w 0x1e3406a85650e82 0x5f419740bb8042 0x384180875681c3 0x1e34360877d0176)))) (q (q (q (w 0x22c01080a90f4e 0x2a410887288153 0x104c080813a8153 0x1104301833d07ca) (w 0x3a433e8729016e 0x1f34010835f0162 0x22c00580a9076a 0x182a054c6c10aca)) (q (w 0x290c05440b18b26 0x2ee41486fa816f 0x2a02070c6170e19 0xe9c25289ed144e) (w 0x84439480d50f36 0x290c36085650e82 0x7a401940e9816e 0x3a43c680db1416))) (q (q (w 0x1c0cd84a50836 0x14fc50f87cc8067 0x27b42b2874081d3 0x5cc10887290562) (w 0x1b04019867d0cbe 0x3a43c683a71486 0xce25280b70f36 0x3a63a0825b123d)) (q (w 0x1d04180880110c9 0x1b0401987eb060e 0x15cc2d080b71486 0xcc3f5815701ef) (w 0x8452186c1016e 0x29cc51387568203 0x40652180330202 0x3543c680c31135)))))) (q (q (q (q (q (w 0x4d652186c10202 0x5b44ad80f70041 0x1a7c3be81350cbe 0x1b0405b80330fd6) (w 0x52431c40f79486 0x2c158841101ee 0x1c08080d50f1a 0x1f1209aca430d82)) (q (w 0x96435a86091006 0x30c3cd87c7016a 0x1f4c09a80d50f1a 0x52405b80330d3e) (w 0x2c158841101ee 0x1b0408080d50f1a 0xbc2019c0071486 0x1d5c3948a4f01aa))) (q (q (w 0x3de06d83e8816b 0x1532080c0010a19 0x42a241358002 0x51600085488277) (w 0x10a2048c0010121 0x41b341498002 0x5ce000838082db 0x4a090c0010241)) (q (w 0x403740138002 0x600084c480df 0x140a0bac0830be1 0x5444c14181857e) (w 0x64e0bd88928323 0x66e2e185b51339 0xe341d782a90479 0x11c3c788d91162)))) (q (q (q (w 0xc044a1810f08c2 0x20c1b788cb0096 0xdbc38381310272 0x1f4446e419d8106) (w 0xb0a0f4c36f0106 0x8ac53289bb04b2 0x14b4013828f0452 0x43c3e783cd0c0e)) (q (w 0x4f409881c50096 0x83626a8726804f 0x95e06a884b1249 0x158c3e880270665) (w 0xc041b780830422 0x20c0ce834d12a2 0x1f44460836f000a 0x1ae2013c36f0106))) (q (q (w 0x1f44460425d909a 0x1c82136c36f0106 0x10141fe88f708b6 0x22c40cf87cf01fa) (w 0x158c19a87d10722 0x3c4087836f0106 0x4e44a180050016 0x67401b802703d2)) (q (w 0x1618081310422 0x1afa005c8f704b9 0x1354452875505e2 0xdc0058857137e) (w 0x29344f986c28017 0x2d406a820c81fb 0x1401b800b01fa 0x7a4013826d038a))))) (q (q (q (q (w 0x6741b78563066a 0x250c09e810f0422 0x1609881390602 0x13c410b88c109a5) (w 0x11c25c88eb0452 0x20c2b187d1000a 0x26ea002c04b06de 0x1a72005c27901aa)) (q (w 0x14383402789aa 0x1c82002c36f0106 0x165c03e404788ae 0x1600280208097) (w 0x1b140be8a270eb5 0x2d614c896c8107 0x4c6340887d0ce9 0x4e644184df0fe1))) (q (q (w 0x4f64ff873d0c92 0x1e9a0cec81712f5 0x29cc540817d094a 0xcca0cfc7570d82) (w 0x1e14287887b03be 0x2e401685f083bf 0x41e0cb81070216 0xb2c16882d30345)) (q (w 0x5642b985a110ca 0x167c18d410b84b2 0xa5c06380e8832f 0x168425682ca83d3) (w 0x140a106c5730432 0x195410bc0c30e1e 0x96c3a0825901d2 0x9b601d81a284bb)))) (q (q (q (w 0x4dc20e81df0a59 0xb5c3e381df88c2 0xa3c0f4867d0e82 0x9c6188827f149e) (w 0xccc01a83b10be1 0x99c1fa806f07d2 0x140c06180cd082e 0x5644928157002a)) (q (w 0x9c443285a50ab2 0xde412d87410dde 0x293c04681e90cfa 0x1ee4440831104fe) (w 0x4d407783a084e3 0x96426f82e506fa 0x55c0668159002a 0x1df43878270802b))) (q (q (w 0x7fc116865f002a 0x168c30c879b0dde 0x30c49285030362 0x16ac18c829102ae) (w 0x16942ac80210fea 0x96c3a0819710ca 0x3be030816c802b 0xa4400a854b046e)) (q (w 0x5640ab8319052a 0x16943fa85590b56 0x1bbc3d88865032e 0x197a00ac25b0e82) (w 0x105c01a8061020e 0x55c28180c302da 0x41e3778159124a 0x11b433e81df0fa5)))))))) (q (q (q (q (q (q (q (w 0x41c2b98617074a 0xa5452782990a96 0x9fc37787b1051e 0x7a433e825b04b2) (w 0xc4448782d305a2 0x128c00a82d70f8e 0x80c29d41078e82 0x39c2cc413585b6)) (q (w 0x77e26c87c481cf 0x113a101c13b0a95 0x3cc228830f0602 0x13642f840f38042) (w 0x289c07d42718db2 0xe9c0b1427388a2 0x1b020b1c45d1156 0xfbc30d42418482))) (q (q (w 0x121c142c45d1156 0xd8c071821d074e 0x22dc1c2802913de 0xd1401681cb008a) (w 0x114407986690422 0x9cc01083070d5a 0xf5418a42a99486 0x22ac30d85d10bbe)) (q (w 0x43c09f845d02c6 0x27bc028821d008a 0xdc419a83410616 0x2a140fc8057000a) (w 0xc1c35682a90b52 0x9cc5218021054a 0x1cbc0b184ba827f 0x3544f780510266)))) (q (q (q (w 0x7e402b800506e2 0xd141a089d7043a 0x290c1528273066a 0x147410e413382fa) (w 0x1cbc071845d04b2 0x72c1838029090e 0x22dc4eb89ef005a 0x17dc0228133150a)) (q (w 0x3cc334813f02fa 0x290c139802108a2 0x284203ac27300ea 0xdfc0ae407980f2) (w 0x4ce22e80d502c6 0x3fc13e82cf1261 0x102c1f683e511a6 0x1d6c12c8133006e))) (q (q (w 0x3cc334817d0e5e 0x14f40e380450132 0xc2c183825f08ba 0x27bc26484bd10ba) (w 0x8a423d84f30c06 0x5a402b839703f2 0x90412282a500f2 0x1d44c4802109b2)) (q (w 0x3fe521827308a2 0xb1c09fc5a70a75 0x1ab4362825905ae 0x14408780ff0d5e) (w 0x13cc42e84bd095e 0x114114830708f6 0xa9402b81f90616 0x9cc010824500f2))))) (q (q (q (q (w 0x1d44c484d90482 0x1202028ca4308a2 0x144302894d10f2 0x14622880750042) (w 0x20c29d882501e9 0x12f419182cf0186 0x1344a68967029e 0xd2423f840b0c0a)) (q (w 0xe5c29e80bf00a2 0xc2c1148045037e 0x5a44eb81f900ae 0xc1c15280f30cd2) (w 0x1364120824500f2 0x1d44c4802104e6 0x492026ca4308a2 0x14f40168487004a))) (q (q (w 0x72c079866902d2 0x9cc26c8241009a 0x114403a89890042 0x96410240259486) (w 0x27bc1d38933042a 0x87406183f70c06 0x11e450a88e30052 0x12c427988ad0912)) (q (w 0xc2c022802508ba 0xb40e583970452 0x91403c8307009a 0x262426c80210482) (w 0x3cc334827300ea 0x9652182a508a2 0xa6397817d0d59 0x136362817d0eb5)))) (q (q (q (w 0xe2c18789150549 0x15e4aa821280a3 0x28c203ac4510311 0x1ca203cc2c91062) (w 0x1fbc3a44083948a 0x1e6a079c2d7023e 0x242a07fc77309b2 0x13643c04125818e)) (q (w 0xa74092414f8f8e 0x20540d8415d84b2 0x119c28f418990ca 0xd942d8862d063a) (w 0x1d3408f872e838f 0x1b40a280d68397 0x1b617288070fb6 0x35e11d82390b85))) (q (q (w 0x7e61da812d0111 0x1382072c0e50ced 0xc34f40df81be 0x77c3bf40038d46) (w 0x3041e383e8842b 0x8a620b87848183 0x8e6216897f0a8d 0x1ce212fc9d50f45)) (q (w 0x129419240298052 0x13844ce427382d6 0xd745218a270b86 0x113c252816a84fb) (w 0x290c513827d005a 0x290c513827282d7 0x13841db89e884e7 0x41400380bf0876)))))) (q (q (q (q (q (w 0x5a4139841101c6 0x38c20880c102d6 0x5ac003816904e6 0x2fc19f8332800f) (w 0x113c0b580e3020a 0x1c0b48a27140e 0x13640cf40c19486 0x14f43fc898901c7)) (q (w 0x113c2e180c10816 0x1e5138a43000e 0x170c26c853d0f4d 0x902060ca271312) (w 0x262406084d900ea 0x7b4002843f144e 0x1d65138a07000e 0x2e430187e7114d))) (q (q (w 0x281c227807501b6 0x1eaa03aca270b86 0x10ec03a404d809a 0x41653f899c8183) (w 0x290c03a80c1144e 0x3061f881ae80eb 0x5ae42f84d90a61 0x289c252885914e6)) (q (w 0x17c20f6c3991486 0x1d406f40338066 0x289c52181ed133a 0x7b626e89f081bf) (w 0x113c205853d01c5 0x289c071c9890b86 0x140430a84fa84e7 0xb5c1f483a304b2)))) (q (q (q (w 0x1ae42d0887c84fb 0x96445480250b2a 0x9f406180db0532 0x1d44fd8029089e) (w 0x289c521804d008a 0x28544a8839a80eb 0xd2c108827300ea 0x37c5138353000e)) (q (w 0x37c4c481ed1486 0x2452003ca43144e 0x37c5138a0706a6 0x38a003c0071486) (w 0x1d65138a4301be 0xf943d383c30a79 0x137412f89f1004a 0x1c4c484d909be))) (q (q (w 0x290c06f85c300ea 0xec419940e3944e 0x282c1f3803103db 0x1c03a80e301b6) (w 0x170c503844f02d2 0x1e5138a4301be 0x14f4018c4d90ead 0x37c4c480070b86)) (q (w 0x27fa03aca43144e 0x944fb40e3944e 0x113c3a780e308be 0x1c03a8a43144e) (w 0x754091400781be 0x97c26b824080eb 0x1e9a06fca27035e 0x6bc12f80df09ae))))) (q (q (q (q (w 0x113c2e183910fce 0x37e0038a43144e 0x48e1c7853f1339 0x290c513800701be) (w 0x37e03f8020800f 0x756010830b0089 0x9ce4c484df04bd 0x8213ec4d90f4d)) (q (w 0x13644c440ed81da 0x1e2b28006854b 0x2932154c3170a3d 0x27c215fc79102f2) (w 0x312161c4511486 0x1dec07840c58172 0x14f438e401f803e 0x7c08180bf0ff2))) (q (q (w 0x1c17f8099018a 0x25d415a824d005e 0x5a416182ef05d6 0x944309401f829a) (w 0xabc017c3210486 0x26540b4805912ea 0xba02cc2c3003e 0x266161801f02d2)) (q (w 0x1afc39f80d51151 0xa3c3938129025e 0xb42c686e8818b 0x17bc2cd80c50022) (w 0x5a44e887cf08a6 0x1f041fb805905fe 0x91c003821d0572 0x265404c82af12ea)))) (q (q (q (w 0x1b72016c2c3003e 0xb405f87f90a7a 0xbfc0518726805b 0x35401789d1021e) (w 0x49c09686bf0f32 0x2e409589d10e7e 0x5a400f8059005a 0xbfc3938007043a)) (q (w 0x5dc385401f8586 0x7e161801f0cf6 0x7c32e817b0e15 0xc0c50e401f8586) (w 0x1d200fc2c3003e 0x4d4144849b05b2 0x216c2aa85e510ca 0x15cc2ba85710b42))) (q (q (w 0x96406a89250caa 0x1f400b8288805b 0xbe06a85711086 0xfb41da83430021) (w 0x22a202cc00507d2 0x278203ac01f01ce 0xc2c0394099871a 0x1ff44c38a8a80e7)) (q (w 0x2e637680208147 0x31612b8473092d 0x1d3a078c2cd0f39 0x21a422c410384d6) (w 0x173c05a83da824f 0x1cda05ac7e10aaa 0x47400941298bae 0x15e42b4829711d2))))))) (q (q (q (q (q (q (w 0x1cbc367873b0b66 0xb342af85d30e2a 0x16ac009412b8192 0x210c08d85670ab2) (w 0x964454890b0b32 0x1d3438f8737052e 0x32409586df0f2a 0x32609487388027)) (q (w 0x260407584d910f5 0x9641d387368253 0x1e4a095c4f909ee 0xc4c01f412f8fca) (w 0x27a09ac8a9007f 0x40409d81b305a6 0x15e4310815b01a6 0x45c08d85ef0b66))) (q (q (w 0x1a2432581bd08b2 0x53638d86cb0e46 0x2d40bbc5e90935 0xdc06a81270efe) (w 0x90e434849a82f7 0x65c2d5802f0291 0xb5c12c807b12f6 0x3264e080c880f7)) (q (w 0x3c2089c11310fd 0x1d2c078c5cf016a 0x35451241498b9e 0x60442b8937048f) (w 0x294c049879e849b 0x5243ce874d0b5e 0x5260c080d50abe 0x166c2ad813512f5)))) (q (q (q (w 0x1fcc34341358b66 0x1c920c0c4890a46 0x35442a42518a0e 0x293404086c084af) (w 0x157a135c6af0d86 0x136c3e042af81aa 0x136c39342b58f76 0xae646c8a5f01aa)) (q (w 0x1a2a0a2c1450f15 0xb0e038871f0ce6 0x1cac35080d50225 0x71423e8a308227) (w 0x44e1d381130322 0x1a9c0c480710d15 0xb5c31542c785ae 0x1e7414c826e85cb))) (q (q (w 0x1a7a137c71f0d2e 0x13543e14027804e 0xb5407e42eb8f8e 0x53439540fd8d5e) (w 0x140c38b871510ae 0x1b0c4778660829b 0x4ec04f42ef8e86 0xc0616a818885ff)) (q (w 0x15bc28a81b904a5 0x6e64a580551222 0x1cac3e482d710c9 0x16d40a042538eb2) (w 0x1fbc3d4414182a2 0xc1e41480928607 0x71a184c4dd0e7e 0x1fa416f82e10802))))) (q (q (q (q (w 0xc243a28501111e 0x1cbc3a18715040a 0x138c23687390d9e 0x1a6446b8914838f) (w 0x4cc16a86770a06 0x1fbc390818902ba 0x4ce08f837912ce 0xde409987ef1411)) (q (w 0x1fbc3a74133823e 0x47c18181330613 0x1fba099c211038e 0xb5c0c4430d823e) (w 0xc343d58721061f 0x4cc1818309023e 0x4ce10881c7023e 0x10c41be837b146d))) (q (q (w 0xc2c02280d50e06 0xa450a83a7023e 0x5440998007043a 0x141434641338042) (w 0x1c5443387450b6a 0x844099872f0e86 0x201c1be842e838f 0x94c2d285590bbe)) (q (w 0x15e40364303823e 0xb1c0fd83ab0c7e 0x1b2c396868b0226 0x47c151829900e2) (w 0x1a2c0528a2a80db 0x62418c86cb0e5a 0x1b42da811f038a 0x1b618184dd09c6)))) (q (q (q (w 0x1d6c35a85b50d1d 0x219c181806d0e2e 0x1b60998211038e 0x1b4052c3990335) (w 0x2452036c1510266 0x1e0c0df869703ea 0x22a434381ad0186 0x24c2d588430fea)) (q (w 0x44e38f829904b2 0x1404099c2d7111d 0xa64089879f038f 0x1e7439b830b0e3e) (w 0x5440a089fa8227 0x1b43a689f90226 0x140a036c3790042 0x294c3c040c18182))) (q (q (w 0x1d24399877f0e36 0x506306861c8227 0x24520fdc11f11d9 0xbec0dc82210b6e) (w 0x7cc16082028373 0x16842aa85ab0596 0xbcc2b985750ae2 0x242c06880cd100e)) (q (w 0x118c4cf891483e7 0xb3c53585030372 0xa9c12c81890caa 0x1ccc359877f0e36) (w 0x88603681510e92 0x15c44e085b50c5d 0x3542d585af01e2 0x1cbc3a187150126)))))) (q (q (q (q (q (w 0x215c04840f18a06 0x69412c87210547 0x15fc2f681a7092e 0xe9c25184e308da) (w 0x140c078838d05da 0x844110806d05da 0x31c3f3866c81e3 0xd041f881a58c7a)) (q (w 0x69e38a8743035e 0x35439c89c104ed 0x140c1d3838d0a06 0x1cbc38a8205034e) (w 0x3c423182110442 0x1f9c063867e8583 0xc0e1f887a9121a 0x1ffc12c80d50419))) (q (q (w 0x1ea43ac872b0f82 0x29f2106c3a7023e 0x215c1fb82590532 0x188416988868613) (w 0x16cc09d8101013e 0x126c32585ef00c2 0x33c06981fb0722 0x157c39087230d96)) (q (w 0x47c0a88309055e 0x33e1fb82ae813f 0x83404f87170e9e 0xb041768503071a) (w 0x3c6108822101e2 0xb5c18581890e35 0x1acc3bf87810042 0x4ee0a887490e66)))) (q (q (q (w 0x1ce43f487e71469 0x1d0c0d7838d07e2 0x1ce44e0809083f7 0x1a3429f85030d9e) (w 0x7ec28183a704aa 0x1d0c280846d0946 0x1a342da80c88123 0x140c1d380d504aa)) (q (w 0x2442808463034e 0x1d0c38a82050e8a 0x1b4078813b0e5e 0x1ff410b40918422) (w 0x94c2d285590fb6 0x1952064c11f0e56 0xb1c39682590532 0x69e1d3811f013e))) (q (q (w 0x69c38b80a30eb5 0x32417680a38a06 0x3c409d82110122 0x714178409180da) (w 0x16d413740f18322 0xbb40a48503126e 0x1d3439b806d0ee6 0x4ee04882110e3e)) (q (w 0x26441f881bf0301 0x1e4a0a4c1af0e0a 0x17ac1c6879d0936 0x52428189490b32) (w 0x1b43b9813b08c6 0x9643a6879d0532 0x24439b82110e3e 0x26242da85308123))))) (q (q (q (q (w 0xe440cd413b82a2 0x1b409d81510303 0x266c48a406d8122 0x29ac281878107e2) (w 0x6240f3830f0102 0x1df43bf871b054e 0x8444f3811f061a 0x9f43ba409180da)) (q (w 0x3fc0368091034f 0x266c1cf409180da 0x1f1c28184210e02 0x7a418786550cfa) (w 0x47c3948a4f0106 0x1b4048821113ce 0x20e03681df09b2 0xc3c53584470f01))) (q (q (w 0x20c3bf871b0312 0x1b410889e7023e 0x20e03680ff0122 0x2461f881af1381) (w 0x1b43948a4f04b9 0x1ce20f4c2110106 0x2443a182050102 0x201c07787da83f7)) (q (w 0x152c1d2861d0af2 0x85c48540ef84b2 0xb4407782950caa 0x11b411a819705a6) (w 0xaba077c259023e 0x8363958503049a 0x1cac1068303035d 0x8440f481fb023e)))) (q (q (q (w 0xa8c281420d8106 0x15dc36587cf035e 0x85e1bc846d0532 0x79c060c0c10101) (w 0x1c82110c64b0cb2 0x140c18480d5138a 0x17ac3ed80c30e1e 0xc742d585b10ae2)) (q (w 0x54410b8221046a 0x277a10bc1fb023e 0x30c3fc868b017e 0x215c1d3855f1206) (w 0x15dc3e782e70a06 0x2fe147829907b2 0xc2415780810e41 0x85c05f82ed0a06))) (q (q (w 0x13540fd811f041a 0x844041815103d2 0x79c14c80c0817f 0x1e743cd87930e3e) (w 0x844041806d017e 0x1ecc26a80ee817f 0x30639587430de6 0x14cc06087010cc1)) (q (w 0x6ba060c7430192 0xfec0a240c9927a 0x47408c83df003a 0x249406a898f0f96) (w 0x172c0648503074e 0xc742d585711086 0x1b3c1bc846d046a 0x741c7864c803b))))))))) (q (q (q (q (q (q (q (q (w 0x7a40608715040a 0x760418211017e 0x1b1c01cc0390b59 0x1c411a868b05aa) (w 0x3041bc82990f22 0x299a060c4d5023e 0x1a2c11a82d50072 0x28f408f80710c96)) (q (w 0x135406082ed0a06 0x741c7811f06f2 0x2fc108808303d2 0x210c3c188a8803b) (w 0x8d418e85ab0192 0x195a01cc71f0f36 0x1c7c14c8039071e 0x2fc00e87370f3a))) (q (q (w 0x7603680830422 0x740368151033d 0x740a882a48073 0xb943c040718072) (w 0x13643298701118a 0x8740a889e5023e 0x84402280ff000e 0x74036803900e2)) (q (w 0x174403f89068073 0x10c42cc802106c6 0x15dc06a87031152 0x4bc1d38211008a) (w 0xa450a89fb0b86 0x1c0be821d02a2 0x2a02038c039003a 0x1294326407f871e)))) (q (q (q (w 0x22a444a846a8107 0x1c10e82bf107a 0x20c1c7804504b2 0x84402280d50c8a) (w 0x5bc0bc821d02a2 0xe41bc801d000e 0xb9c281401d80e2 0x1c5c0ae866f019e)) (q (w 0x72c3a6874f0bee 0x38201cc8610e5e 0x1ff432a85730a36 0x9640648503055e) (w 0x218401c85f70e2e 0xe639781cb0e9a 0x112038c01d0bed 0x1c10e80711506))) (q (q (w 0x1cbc3ac87570072 0x76036801d0e9a 0x14f201cc08702e9 0x134402a406d887e) (w 0x1c6414897a80ab 0x20e22b86290a3d 0x1fa420082df08ce 0x14042ff822d111e)) (q (w 0x1d0c367846d0e8a 0x19341838739040a 0x138c3a187150e72 0x15ec4ec40878422) (w 0x1a2a05fc6610dc6 0x30616a8441060e 0x20e2070c0d10201 0x29e20a2c0bf0182))))) (q (q (q (q (w 0x1dd432c80690882 0x21c1088151028a 0x7426388b90456 0x51603887c880d3) (w 0x5d639682990bfd 0x25ec0bcc5530b59 0x5140ba81e985ae 0x38608b80e0828b)) (q (w 0x152c2ac816d0001 0x8b401f82910b4a 0x4042c541758462 0x7ee0688085810a) (w 0x45c0ba85bb1032 0x96411682ef0236 0x1cac33086e30f92 0x8360a887b30de6))) (q (q (w 0x161c1de88950229 0xfa41da86f6822b 0x46c0de83f1014e 0x34408a8101006a) (w 0x23cc28180c3019a 0xa6411682311026 0x1bd43da866304b2 0x180a01ac46d0e5a)) (q (w 0xc7a053c3ed067a 0x29c0a68857053e 0x25a451780c30d16 0x743e7864b0c6e) (w 0x140404382d70422 0x53614c888e814f 0xd416b8501014e 0x1a40a2820d003a)))) (q (q (q (w 0xd62518211010e 0xa6418781550b75 0x54401a868913d6 0x21c0348145041a) (w 0x38201ac4a30422 0xc3c2dd85830236 0x1b5c38d82a70f02 0x11b40a2820d006a)) (q (w 0x21c10884e30946 0x15dc0e3403580d2 0xd4053c7a90f56 0xd6108808700d2) (w 0x1ce2034c3971181 0x77404140878bfe 0x1cec04684e3046e 0x1d1417082df0d9e))) (q (q (w 0x1d1428080870bf2 0x1d0c102873900d2 0x20e01a8211003a 0x8dc31982090a75) (w 0x76401f82910fea 0x7ea043c2d70946 0x21c40c85bb03fe 0x964251811b022e)) (q (w 0x268c129408780e2 0x1bcc3d9808701c3 0x14da043c72b0f92 0x76411b82091316) (w 0x5e4254897b0df6 0x1b2c39682d70a02 0x7d430141458e46 0x6fc06185030d46)))))) (q (q (q (q (q (w 0x202c4548949035a 0xc742d588430fea 0x16620aac29904b2 0x8dc0e9868706ca) (w 0x23427182d305a2 0x5e63da86f50532 0x74c0ff81010229 0x202c45482c50032)) (q (w 0x6c42d588430fea 0x11b408d811702f2 0x1bd414c82590946 0x1ac04240198f6a) (w 0x15642d081591166 0x74c34385990b2a 0xb4406680d1046e 0x640c4890b05a6))) (q (q (w 0x128c37a87b502aa 0xa6412c808d09c6 0x21c0a28299038e 0xd4046808300d2) (w 0x6600e84e30422 0xa9c46281330f01 0xd404180690032 0x1a4053801d0422)) (q (w 0x7410880350106 0x1fda01ac9e70033 0x2002034c1510882 0x1ca403481890882) (w 0x84426c81df003a 0x1a4a034c0350032 0x9643fa81ad0882 0x6c42208a6a80d7)))) (q (q (q (w 0xc2c38d806b0b56 0x74034877f0042 0x71c3e34069806a 0x84426c81df149e) (w 0x1ae03480350032 0x3742d684e512e5 0xb5c010830b0226 0x1ac3be88c50f02)) (q (w 0x6601a801900d2 0x35406586030d41 0x1ea40c582590a06 0xe2410887430e56) (w 0x71201ac019003a 0x75c39640698c06 0x1a4035c3f7065a 0x8440c585031182))) (q (q (w 0xd400c801d0712 0x1eac06a85ba806b 0x62c45a850300d3 0xd439c87210aee) (w 0xd6108801d0032 0x2354025c05f0095 0x35406586a10c06 0x1ea412c82ed0a06)) (q (w 0x2d2041c7430e56 0x2394460408581aa 0x1cb4220868b145e 0x21438a87290556) (w 0x126c2f785e90af2 0x21e176850307ee 0x1a62046c0a10041 0x35451c85bb106e))))) (q (q (q (q (w 0x15dc12c82ed0a06 0x20c04387390e42 0x7400c8211006a 0x12e410f815e8033) (w 0x3d201ac4c71182 0x30c0df861d0b36 0x11741f6848509f2 0x123c20a899f067a)) (q (w 0x14041d6868f0c06 0x1c5c12c80350eb6 0xd63ac801d0e5e 0x35404a810f1219) (w 0xd4041c50307ee 0x842fb87170206 0x1d3c3ac801d02a2 0xed436a40358032))) (q (q (w 0x1f9c201802307d2 0x140c1fb82428047 0x17dc38b81030046 0x740a8803506e6) (w 0x643a4874f0eb2 0x8e00c87490062 0x20a01ac0190bed 0xd438b810305ce)) (q (w 0x643a7875902a2 0x6600e802306da 0x279c011c01d1352 0x4440c48a48806b) (w 0x10ec21c8003038a 0x85400c8035003a 0x6446382110046 0x26a40184003803a)))) (q (q (q (w 0x1d24001801d0032 0x7400c88c70006 0x2428b804c8007 0x13642ca87a710b6) (w 0x1142bb82591292 0xa410e89890422 0x5440be8007142a 0xe2c30140198006)) (q (w 0x281c00e80190047 0x660a880030b86 0x412018c1510149 0xc00c81510876) (w 0xe5c1204019803a 0x5442e1860309b2 0x54442c87490e9e 0x8c00e80030032))) (q (q (w 0x170c00c8859003a 0x2162011c1510006 0xc01181510876 0x5ea001c019003a) (w 0x140c1e88a0902fe 0x286c14c85f88033 0x23040e283d11426 0xc2318019133e)) (q (w 0xc36e8211003a 0x1d0c24d87388047 0x118c24781c8806b 0xc231899f0032) (w 0x7401186030dba 0xc0a881850006 0x1f2200cc00313ee 0x36c460820b0b76))))))) (q (q (q (q (q (q (w 0x27d40d489010186 0x1cac002899f0e0a 0x40403382568047 0x16ac08d8843005e) (w 0x19e12c831b032e 0x1982041c5ef08ad 0x2043c22d0722 0x152c11b80958b2e)) (q (w 0x1bcc3d984e3010e 0x1cac148829501aa 0x65c08b8066810f 0x1cac3798295010e) (w 0x1f242dd87c905ae 0x35406586a10882 0x8412c80230a06 0x11b43a187a90e56))) (q (q (w 0xc00c821108c6 0xd040d24023803a 0x17a401a4087835e 0x118c0438503010a) (w 0x84438a82050122 0xd601180030032 0x21e16a84410d15 0x34c01d82ff00dd)) (q (w 0x156c47a8a2f0592 0x126c2f785b30af2 0x26c220868b0222 0x1c8c00283790d9a) (w 0x21c41a82990d96 0x140c2bb82990042 0x8c108803505da 0x7400184630032)))) (q (q (q (w 0xfdc06a80748123 0x276a03ac7a50e4e 0x21e1768503010e 0x21c042c08502ed) (w 0x21e176850307ee 0x1c8451d84410d31 0xbb42818091010e 0x8c00e8211006a)) (q (w 0xb5c03540878032 0x140c2bb82990e5a 0x8c108803505da 0x1cb2035c0870032) (w 0x2161fb85c7010a 0x1ac04280690e41 0xd41768503010e 0x8e00c82110046))) (q (q (w 0xd63e084d50f89 0x1d426a808b0be1 0x140c41a80350532 0x26ec0f28a650c26) (w 0xc23182110046 0x8e00e8019000a 0x5442e183910031 0x27c40be89970046)) (q (w 0x8e00181510046 0x52448084030415 0xd638b8759000a 0x3541fb81111219) (w 0x1794017817280d3 0x152c12c8455005a 0xa4c14d83f705b6 0xb63698751053a))))) (q (q (q (q (w 0x96419585e70935 0xb43ac402f8a02 0x140401781710e2e 0x1a434784410eb6) (w 0x1b5401a850307ee 0x1c5c12c8021106a 0x6400284630bee 0x1d543ac872f003a)) (q (w 0xb6011874f0006 0x54401683910b85 0x8c3aa87110032 0x26a400e40198006) (w 0xc36e80238032 0xc0118a64805b 0x6421c801c805f 0x84400189ba806b))) (q (q (w 0xa6426040698046 0x16ec175406b949e 0x1a406a802f00d6 0x118c01181e50a06) (w 0xc01a802d0422 0x1d540118710805b 0xaa2011c02d0006 0xb5c42d85ab0c4a)) (q (w 0xbac2ca88430a02 0x1fc2608a651152 0x3540a8806b0dba 0x8440228007043a) (w 0x6401184390062 0xc440d801d0006 0x6601180190006 0x6400ec46113c5)))) (q (q (q (w 0x643bc801904a2 0xb600c873c8047 0x2fc4d380c10279 0x54402a822b048a) (w 0x259c027802304fe 0x64230804903de 0x11844b38441005a 0x8e00c87790032)) (q (w 0xb639b8191085d 0xb4017c21f05f5 0x1c5404985ab105a 0x13c0248743003a) (w 0x118440f836d06c6 0x2592016c0230032 0xeec48a403185aa 0x11843e7881f06da))) (q (q (w 0xd404f8502806b 0x1cac38f80310d16 0xdb41b1804903de 0x7600e8461103e) (w 0x24c3ce80310d41 0x64416587f50b56 0xe8c1c183ea806b 0x177c0ab84310186)) (q (w 0xb2c28185a50ab2 0x1240f7811f14ae 0x118440f87cf06c6 0xbc01a404584b2) (w 0xdb4016801d04b2 0x12440f81ef06c6 0x8c00c8461009e 0x7400c8908803b)))))) (q (q (q (q (q (w 0xbe00c82b4805b 0x84401ac1610e4d 0x9b202ac01d0032 0x1fd440582cb0382) (w 0x28144db40699086 0x16844d0810a80d7 0x201c17985730462 0x152a03ac11f04b2)) (q (w 0xf42d5816d0c42 0xe4432e807500d2 0x9643d786eb0f6e 0x62416982d10532) (w 0x16ac310403d823e 0x7cc3fa854b00de 0x1eb437382cb02da 0xf426d84ad06d2))) (q (q (w 0xb4c06880cd00d6 0x47c0c4890b05a2 0x640178299136e 0x96400e802306f2) (w 0x6411e802d00aa 0x7601188b5003a 0x8e00e80191355 0xeec1f481ed1399)) (q (w 0x1f9c016c7cd07ea 0x1f343e9889d0cfa 0x242c061815d08c2 0x96413a811f0532) (w 0x2041f8802c805f 0x242c28180c3005e 0x1dc12c8299019e 0x47c3e9889d0616)))) (q (q (q (w 0x26f423087cd04ea 0x7400c8023138e 0xb611a83268047 0x22c01c88d51181) (w 0xed405788c0805f 0x1f64281836b139a 0xbc26b808103ce 0x1f4c18580770532)) (q (w 0x26f43e68005138e 0x175400e80190046 0x44a00ec019003a 0xa642d9830b14e2) (w 0x84446888f0c7e 0x26cc16b8a550a02 0x8e00e80190e7a 0x21f2017c1730a95))) (q (q (w 0x1fd4416885b09ea 0xe616b85ab0b5a 0x1e7408f830b01c1 0x4fc01f403d8e86) (w 0x1bec4bd830b0e56 0xdb425984bd1056 0x1f2416b8021007a 0x6423087b30e86)) (q (w 0x254c28f403d8946 0x12f422b85e90fc2 0x17fc115898b0a6a 0x84280830b040a) (w 0x7e41b586d080ab 0x1543a2406b800a 0x15600e8023007a 0x1be1c4845f0665))))) (q (q (q (q (w 0x12ec03782010355 0x74c136406f913a 0x156c403880b1166 0xb4412c85790b36) (w 0x1ba03ac18905a6 0x1d42f0893b06c6 0x16aa037c0210946 0xa64179831d00d2)) (q (w 0xb44169868100de 0x1cb412c818902ba 0x1ed4010830b0146 0x11843cf87bd127e) (w 0x8c01e84a30032 0x68a034c055003a 0xec0ff84a90542 0x256401c888f0e46))) (q (q (w 0x47c4958891061e 0x1aa2037c2d70a02 0x294c06c85ab08e2 0x14043cb871f0532) (w 0x1a4108806f05ae 0x8c01e84a30032 0x622034c055003a 0x7e404481c5021e)) (q (w 0x140c1b581ab076a 0x1d60028299010a 0xb24087827b0869 0xb5c29b863f0ab6) (w 0x7bc03a872d084e 0x12cc25d84bd0616 0x154034802106da 0x7400c8461007a)))) (q (q (q (w 0xc2c390403d8046 0x1eac3d4812f061e 0xf40108739003a 0x1bec185857680ab) (w 0xdb425984bd1056 0x1eac16b802100aa 0x1184011803d0e72 0x273a011c01d0032)) (q (w 0x1bc13a403d8032 0xf600c89c7007a 0x297401e894f0f99 0x7400c84611356) (w 0x26c4011c0230946 0xad200ec019003a 0xd201ec0190046 0xf42808211029a))) (q (q (w 0x8c484801d05ae 0xe3452a401d8032 0x271c011c019003a 0x16d434d403d8032) (w 0x1a6433801c80ab 0x64034838d1365 0xe343bc4069803a 0x1d6223869a80df)) (q (w 0x1f344d5853f1001 0x2164e780768103 0xb5404084d700e9 0x62404240759356) (w 0x10e413a811f00ea 0x640348a5d1356 0x18d201ec03d003a 0xe3439e4069897a)))))))) (q (q (q (q (q (q (w 0x68a03ac01d0032 0x26d401d81ff0eee 0x54409c81590592 0x14e2040c5790ab6) (w 0xe341cc80810c7e 0xb5c28084a303d2 0x6400e803d00ea 0x223c01182a1053e)) (q (w 0x140403a82d70b6a 0x8e01e801d0046 0x1ba03ac4110a05 0x7600e80190046) (w 0x271c14c830b00ed 0x26ac16b888f0fa6 0xf400e89c70a02 0xc2c38b401d8032))) (q (q (w 0x13c1b6874d008a 0x11844ff89dd103e 0x743ad872f0032 0xf61b183848047) (w 0x6400e802314b1 0x44413d868e8047 0x27fc52c872f0396 0x25c2022c01d0032)) (q (w 0x10bc29a80d10076 0x18cc0ab81590596 0x19042bc855b0bbe 0x68a01dc61d0c36) (w 0xb2c21780430536 0x166c2ad882d0d0e 0xb6c16c85ef0bca 0x11d422b82591192)))) (q (q (q (w 0x8e41d5803b09f2 0x1b4c185871704b2 0x136c280872f0ea2 0xee3a9802109be) (w 0xb2c3fa86330a69 0x12f4185871704b2 0xdb425d84b303de 0x1184022803b0e9a)) (q (w 0x1d6401185010e5e 0x7401089dd13fe 0xe343a740238032 0x7452c89ff0046) (w 0x17c2b0401d8032 0x26f41c889a68047 0x5f400c81510b86 0x137c02a403b803a))) (q (q (w 0x10e0b787cd0276 0x116021838f047d 0x544027c38f0335 0x10c02284d700fe) (w 0x7400c81510076 0x29640c089fe8077 0x54400c801d0076 0xa54119831c803b)) (q (w 0x10e4b783328077 0x1161d784091241 0x13b203fc41312dd 0xaf415988ad099a) (w 0x1f3c174880d0306 0x1a44564081891a 0x60c16b828f09fe 0x1f3c396880d125e))))) (q (q (q (q (w 0x6fc1d1863080d3 0x222c24283e50186 0x2302042c493067a 0x24741314087812e) (w 0x13e427e84ff0746 0xf34131408b88ba 0x124c1994091875e 0x1baa048c09111b6)) (q (w 0x244c0d7409789aa 0x28620c883a813f 0x172051c59b04ad 0x2ac2e440a58882) (w 0xd641c58089031a 0x1e1c0b48603025a 0x29e29f86968113 0x1d200fc01f0f49))) (q (q (w 0x3da03ac2b101aa 0x20d42f840ab876a 0x2d60fb8020815f 0x8205fc2230041) (w 0x89c01040c1844a 0x33e11d8020819b 0x82069c21f0041 0x1fec01040d9910a)) (q (w 0x376302802081b7 0x82070c82f0041 0x4dc01040f591f2 0x40644e802081ef) (w 0x82081c5c50041 0x20d4010410586d6 0x35e06b80208217 0x82028c0510041)))) (q (q (q (w 0x1244010407380e6 0x2be05780208223 0x82040c0810041 0x1ac010406980d2) (w 0x1e003821c8043 0x14b2035c8a10e19 0x1612089c49305f2 0x742744115837e)) (q (w 0x4840d94117944e 0x9840e181c105a6 0x36434382c50596 0x16ac17d88430fea) (w 0x170c01880930d06 0x1a9445a83910d6e 0x21bc12c86af0d76 0x207c25a836303de))) (q (q (w 0x1af436186ad08c2 0x9fc513801d149a 0x2512018c117098e 0x12ec25981ef097a) (w 0x59c00340d986da 0x1b1416b86b7111e 0x45c06c886e822f 0xb5c12c84611142)) (q (w 0xc435786ad0d8a 0x74361827f149a 0x289c52c4031944e 0xb8c521803081b3) (w 0x172018ca27003a 0x290c018405d888e 0x4862da86928063 0x12ea09bca271511)))))) (w 0x99c1b688d50182 0x118448e858f0666 0x273 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,963203790936997240536834424849),(1,9150643533478849101855),(2,14698537099),(3,704545),(4,1139543211909562401),(5,8855491097759551512599),(6,98967590600843),(7,1121523315909517519),(8,1053922586415644778),(9,4422040718792915361733747056828441),(10,39881261899388620699379814779800780831),(12,1117019714067316767),(13,4612194978515621650464),(14,136352328269855),(15,128657893703713),(16,71032472544651480619262010),(17,1058466322848104463),(18,8671010151720326799393),(19,131957100085276),(20,8265006138415519318049),(21,139104395567159),(22,508960088569348113),(23,2028387053007461865898507810070534),(24,1117021915640709175),(25,8855450541172038959159),(26,128658296979510),(27,14362787926),(28,11843372695307095072799),(29,11806425149669825126432),(30,113812742193227),(31,777458384895080181466887807025),(32,27506309415035393538449430),(33,1135044011470029012),(34,75264118759691102709203144),(35,1585390226350981152),(36,1139543212648317098),(37,5276205702077233758239),(38,9298167925029865488417),(39,8892344067256501911585),(40,9334984851982746656801),(41,1139547609419415733),(42,1085493969133813788),(43,1058456975187476648),(44,70730241094255822408695914),(45,16979787809),(46,139103321702433),(49,37782510927659966658904096),(51,1137456434189944823225816590599489236303601682),(52,5111783787106088913445938946031648),(53,7505115550090148285628731990925342),(54,132505849274513),(55,132506856505569),(56,4612122903329330561056),(57,8523368653383382794263),(58,8302012216546710249495),(59,131956831862838),(60,3357699267572028227610),(61,4560672553060346798519302003057408087020535839),(62,10551929453568162258958),(63,1135044011470020809),(64,76473745654668519332560950),(65,28991823904),(66,75264155639668450440003639),(67,9335174024613009776855),(68,581899526390633384715977121825),(69,13651712137861111930930),(70,127007486197895),(71,16712106216),(72,76171514154726668554141911),(73,792358098593123057195991621664),(74,963146669192020449308329558033),(75,15704399907),(76,132506856464487),(78,1139547611097399374),(79,1121523315238363336),(80,1139547610023583928),(81,15975272213439337250847),(82,139102919049249),(83,1013429776818061340),(84,1080984317696565360),(85,986407080079597715),(87,72544072590567129333448816),(88,19647221536770239666298902),(89,72543814282106352920887408),(90,15772000427),(91,131956093378672),(92,136904701427881),(93,4612122903329330626592),(94,16174686381),(95,1400999),(96,1400975),(98,17115656360431076157566888998676455450),(100,127008694264015),(101,29318849468124207614500886),(102,1368207),(103,11879686289),(105,1450155),(107,1008903634921177121),(108,16108011584),(109,132506923581613),(110,129207784661131),(111,13892722831),(112,1072107455766801901202658549782),(113,15436726336),(114,118207701319704),(115,170980568399904),(116,4868318102952712262531781740453910),(117,9187564043223227007144),(118,58035080966592741019230241),(119,11601353052495474909727657925400703652515201069403055453364241),(120,41875103907943641952497364479131246614),(121,4178651785109840634527261546250271),(122,136904701657257),(123,139103993348269),(124,7708187255898544279535809903157280),(125,123158188392481),(126,41210611604507597074134447139231875101),(127,131956026753114),(128,129207784562827),(129,127558852821161),(130,1058466323385409671),(131,39881606779602410641065157351595835423),(132,4611978784842451247129),(133,127008761307271),(134,7896134288641394221145),(136,1139543212648358057),(137,9335174025712856924344),(138,50474866843942231130456086),(139,41875103823744072760783243816015945758),(144,1085491219079479324),(145,1013423728498032673),(146,16926990841650492131721241),(147,29319698144468332349489183),(148,9187518993483057954984),(149,111833681932502644967530551),(151,8265123232001669980187),(152,6369300603218489616740098515394584),(153,4612208471722250666016),(154,8782592875431218500006714691289110),(155,5801351041031615615678951845003295),(156,76473745650167121278853327),(160,1670871199909281824),(161,1139547610627752038),(163,8597223194668955943054),(165,29622040279825436851494950),(167,138554572914812),(169,436866758121570326),(177,68609897962403275251048470),(178,1139547610560651483),(181,72543150100214119161274401),(182,14351814606019314769930),(185,14351832620417824284678),(186,1182075619270065670947624350678892814490804234),(195,5132066196709777698117437411999896),(196,36572404390320531703070746),(200,981886983817388059),(201,436892596644790289),(202,1040450275608043655),(203,19647258443769187041280026),(204,4868320570371933720248125938352150),(206,309504657079788835163043348512),(207,1080969474289303585),(211,131956429406304),(213,94018043199622),(215,127008090284239),(218,95117554827398),(219,76170960720816577041539104),(220,626472622171607642554704035997),(221,1693481561385541688),(229,8043645209524696244251),(230,1020159315624173911801562882080),(231,1072180602568011019818344341536),(234,442401),(237,103371201177208931308200006),(240,12618009843415447429145),(245,136905573990569),(250,1040449724912812182),(257,247603725516224686323537100806),(259,8855446075510126411918),(263,98967926169768),(264,183),(265,1058470170803470504),(268,27506087995559712257204246),(269,76473265746556739791331473),(276,1139547609352282265),(283,277328793864097631546246447120),(286,128658297323616),(288,8855301933377975492641),(291,3357699267022003896351),(292,61356343022191452939870230),(295,1121523315305160857),(296,126457663111222),(298,37783211917454912755327005),(299,11437373171306787553311),(301,8855419042361449373723),(302,39881525649970345625266229907502137375),(303,8486511185786645037089),(305,75264635322574959376261330),(306,112443752373287389384835154),(307,1121516168412782793),(308,14020966716623857033248),(309,5030631850959625915637973905571870),(312,1080977170065604742),(313,8486511193485508591649),(314,131956832157786),(315,29319698144469982288011286),(316,131957100101662),(321,136904701567183),(322,68609897962409873327480887),(323,616563963000100890667562369176),(325,1135044011470201048),(326,1121523315976560841),(342,103370795438872269179502607),(343,27506309415035393471152159),(347,1008905284121591904),(348,8634112154476527411223),(350,75264192533143952200892568),(353,104580385413383373074120735),(358,1540281106246066198),(366,132506251935774),(373,138554573144188),(374,15503909071),(379,623991301299312499258460430386),(382,136905640968373),(384,36572404385814731508916250),(386,120410953285782),(423,1666466558878638135),(429,131957033533646),(466,503638508511075218679651362702857299361826),(470,4612122900030191558685),(480,981902930159517831),(506,118211392749703),(511,4612172442925231636512),(513,7932964726946336424000),(514,963870386419859479),(526,16711884953),(527,16711950553),(538,9298167939876225515674),(539,16643981342),(550,139104395845789),(551,1008911880251703329),(559,118211795427475),(560,1884387),(561,1917155),(562,203424282624101),(567,37781108803955435071840278),(581,224307486441571),(587,3615971711097099403295),(590,76171514195260714266558664),(594,15100780689),(597,3579078210303484485654),(603,26599578080275080573018134),(628,131956831666206),(630,819754099772031030),(631,9335174030106943537182),(641,14362820694),(654,3615971713845878472735),(659,711654509138894875),(671,15101190301),(677,14315123789751604543522),(682,3449143),(684,3514655),(685,3547451),(686,4612172457220426514492),(688,1058466322848104590),(690,187),(700,3547423),(701,19647221500728248306376718),(702,14794739135668052885538),(712,139104932995150),(715,19261038624),(718,1540350382927732823),(720,3416379),(724,711649014735487006),(729,3547457),(731,15503794342),(733,37781330205429911982964758),(736,136905372737753),(737,1008911880251637793),(739,37783396371375504717447200),(741,3383639),(742,188574029594674),(743,3449175),(744,3514711),(746,16108044518),(751,3514715),(753,1053968766440915078),(757,3514721),(765,9298240006267967209642),(769,14698479773),(771,138555177107672),(772,4612095891077415190557),(773,11806208973589243494429),(775,3357676734178849406990),(779,3416435),(780,3449203),(785,11806208971389213605905),(796,16980426977),(800,3383667),(809,7600923336367873310753),(810,26296202859679909463449626),(818,13651612981694099316791),(820,1008911879848075288),(834,131955221004312),(835,1396148323836420134),(857,8043708259925788049435),(870,819735405792378934),(872,837749804301860922),(874,864771402066083904),(877,131957100593242),(878,16108044494),(880,981864992377716826),(882,1008886590141939808),(891,1134987379708313724),(893,11806479192865622130720),(900,1058470171944542378),(905,8080642293667281977494),(926,126457663143994),(952,98967590625448),(956,15705358542),(961,8043744286519219970071),(962,1139547609419391129),(963,1058466322848080019),(998,16108011726),(999,217),(1008,3449209),(1014,8486484160886587252763),(1018,3383611),(1022,86441553801713007995387935),(1026,136904768684089),(1029,11437526296992653131814),(1030,1121528813870317752),(1032,10551974489564368805902),(1033,26296202859679909463449614),(1036,309514328670813196232205615135),(1037,131957100380224),(1038,837768498281513018),(1040,810742502202261534),(1043,1445722007349682208),(1046,3383643),(1048,2842939),(1049,2580767),(1054,16980385999),(1055,16980385992),(1057,3383607),(1058,864790096045736000),(1059,2629943),(1064,2547999),(1065,8043618185727237677083),(1069,3416445),(1071,131955221053470),(1072,113262583488576),(1073,131955221332032),(1074,1414163272303042586),(1078,235851351736346),(1079,126457662914590),(1080,1035947767908458579),(1081,128656686170142),(1086,94905288935630121780789279),(1087,3357676734178849406998),(1092,3039553),(1099,1558295504352665631),(1104,1135043456143368222),(1108,1396148323836420118),(1111,136901546647641),(1115,1058466322848465038),(1117,203426093613106),(1118,7084369466306188484638),(1120,16980336840),(1123,15101288655),(1127,1139547610493280440),(1130,1058466322848489614),(1132,128658296782878),(1136,16175079636),(1137,118210788794503),(1143,309504657042854804172140847118),(1144,1121520016703504534),(1156,128658297012282),(1157,16926990841650492131721238),(1160,1139544862318485692),(1162,16980181149),(1163,1121530463809020120),(1166,16711885015),(1169,75264635363109005894017224),(1170,10551929453568162258970),(1175,1121530463808970968),(1180,981883686357368922),(1183,9298140900131283918875),(1184,75264118786712700272099528),(1185,932350686586437665),(1187,436884901942657053),(1188,11437373169657520209951),(1190,1062978719844090062),(1191,9298240006267967594703),(1192,138555177181415),(1194,124806650757288),(1198,98967590600871),(1203,9335137998015014060238),(1205,12885426230),(1207,1135044011470029001),(1213,11806479192865622065184),(1216,927840490828922958),(1218,16913473737),(1222,1035926881885814886),(1225,11806208974138932191257),(1228,131957100642400),(1229,1040451375187288265),(1234,7896044216647773003834),(1235,126458871267424),(1236,16175079643),(1237,131956831895610),(1238,1121530462734844057),(1240,138554170458236),(1241,138553901826172),(1243,128658297274458),(1245,131957100298294),(1246,131956832206944),(1249,981871590654828571),(1258,8486367051903113371681),(1262,128658297061440),(1267,131955221282874),(1270,3357676749022323531798),(1277,8265123235304366096417),(1278,116562125734030),(1279,126457663193152),(1280,126458468614234),(1281,75264524651112766155096154),(1282,3579078218552036515871),(1283,1008911880251736097),(1286,1139543212648112304),(1297,190229135450194),(1298,3357699267020460384278),(1299,193),(1300,96768433111182),(1302,113260167569436),(1305,9187564045425672847533),(1309,26296313544650700127199261),(1312,16174686377),(1313,159),(1315,27506272395444807218233375),(1316,131955221250102),(1318,9150449851754554531870),(1320,1932061834408574990),(1321,96718677800160054364004384),(1323,27506272463000450896314394),(1324,131956831944768),(1325,138553901154417),(1328,136904768757944),(1330,131957100331066),(1334,8043645190834743615543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x204c08780230fd9 0x21c44f640238caa 0x35434d84410f2e 0x9fc0188139006e) (w 0x110408380e88277 0x32c09d84d70d3e 0xdc4d5825901aa 0x9fc01887cd0272)) (q (w 0x4e606c89bd09d2 0x4ee12f84d7033d 0x4e65218a270272 0x290c51381370d5d) (w 0x4f652186ae826f 0xba09fca430d59 0x95c49280170342 0x18e409c401780fa))) (q (q (w 0xce43018274805f 0x105c3fa83ed10fa 0xdc33c85ab0186 0x8c08486fb0b76) (w 0xc413f82f70f7a 0x289c52c8259005e 0x1c22011c4e90f9a 0xb5c40c801503de)) (q (w 0x128c01184d70f8e 0x26ac12c8461005e 0x1f345138a59137a 0x6c0cb402389d2) (w 0xb5c26b87ed0273 0x41c52d8a2714b2 0x1f342748023129e 0xbc51389bd14b2)))) (q (q (q (w 0x8e52189ab08c2 0x290c0118a270275 0x135c43e87bc8047 0x242c2b981070b42) (w 0x47c12c802f02ae 0xf1424e410784ea 0xdc13388f11246 0x41c06180d500ea)) (q (w 0xbc13f894f09d2 0x364018802308c2 0xbe52187cd1356 0x8c03aca270245) (w 0x8e52187cd005e 0x43c017c04b0ac1 0xde42c8404b924a 0x1b44056830481b3))) (q (q (w 0xdb40108105086a 0xd0c4714021800a 0x41e22f86d1015b 0x9a417080650405) (w 0x216c4c986231022 0x47408c85b30af2 0x115c0a985ef0bce 0x1934083866d018e)) (q (w 0x1b3c08083330722 0x289c39787390e76 0x8439b86ad0e8a 0x1fc011803101b2) (w 0xc4011846101b2 0x17c19a803c8043 0x20b40ad83df0856 0x17bc2f285790b96))))) (q (q (q (q (w 0x1f3c14584b2807b 0x19623080d906da 0x1cdc1d3803d08ad 0x8401b80d500ca) (w 0x8c13f87390d5a 0x1e1c1f440218062 0x4141d784bb0356 0x1bda01ec00506da)) (q (w 0x492082c45f015a 0x24fc3408107852e 0x289c3ad86c5020a 0x1b5420183f4820b) (w 0xd8c50285a88233 0x6ac37086e50976 0x2b622f8119015a 0x1d3433780c70955))) (q (q (w 0x16ac0e641198e9e 0x42409887f5023b 0x2ea08cc2590232 0x1abc35c8667052e) (w 0xccc01e80ad0232 0x41448e80d900fe 0x1fc48e8333007a 0x8412c80d9144e)) (q (w 0x118408080310046 0x24fc1d380c4815b 0x96436287bd0f3e 0x316512874c8177) (w 0x4163fe883310f9 0x12d41b184bd0ab9 0x35406241198976 0x144c50140c58d5e)))) (q (q (q (w 0x19d420e852d0a5e 0x41433a841d0086 0x35408485bb051e 0x18cc07c404384b2) (w 0x16943fa85eb0b56 0x4960f7811881f3 0x1adc1d380f9058a 0xb5c06d80430d72)) (q (w 0xdc03280bb018a 0x36413f8a27015a 0x964018802308c2 0x3ea010ca430042) (w 0x289c01180210722 0x2442010c023071a 0x83c021c2cf0a22 0x7bc50682c51482))) (q (q (w 0xcca056c0491182 0x2ee48e896f008a 0x12446080d31419 0x1264289898081a7) (w 0x14b44b7852f0666 0x263206cc671083a 0x14bc19984990a26 0x49c1f8852d12de)) (q (w 0x16ec14780d909be 0x26cc01b810901aa 0x27fc43780d30176 0xc4513873d134e) (w 0x118413f80db0042 0x8451382730046 0x26cc07c887c8177 0x38c4d3886f1402)))))) (q (q (q (q (q (w 0x259c018873d04b2 0x8401184610176 0x2ee0108a2704e6 0x290410780430635) (w 0x1fd450685ab0456 0x10e02480ad1182 0x2522024ca430175 0x27fa056c319108e)) (q (w 0x259a05dca270042 0x245c4a640438086 0x25044708045078a 0x964021840f00fe) (w 0x137c090404588c2 0x354237405580aa 0xe9c304805480ff 0xdc4d48a0100ab))) (q (q (w 0x96402189b3008a 0xc413f80bb0e7a 0x118402480210046 0x280412c80548063) (w 0x11844b3873d1366 0xc44d480070042 0xda010c0230092 0x9fc01082ed026e)) (q (w 0x1ae41fb826a8047 0xc601b8a430d86 0xfc4521826b0d71 0xc0184043835e) (w 0x10c513827f0042 0x289c010800304fe 0x10e001885e8063 0xc45218a270042)))) (q (q (q (w 0x32451380428063 0x10e0188a430042 0x1b14035888914a5 0xdc21d86b7088e) (w 0x1a0a022c6c304fe 0x11446389c30602 0x1b0c35686af10be 0xc451380210006)) (q (w 0x45a018ca430086 0x144021c6c31142 0x1ae442f80250112 0x22f401885c3140e) (w 0x1abc356827f0d86 0x9651380210006 0x217c4a1853f10bd 0x289c0108003004a))) (q (q (w 0x2082012ca430062 0xac08881b905ea 0x1b1445081328063 0x9fc36188bd0062) (w 0x209c04940318d5e 0x1161fb85c70d8a 0x202c0df81f50609 0x16ac06189c31086)) (q (w 0xb5430580b10312 0x11401b80310d06 0x1abc13f86c3117a 0x10a018c6b904b2) (w 0x170c503800900da 0x9fc36188bd0062 0xc35682dd0d5e 0x290c0128a270042))))) (q (q (q (q (w 0x28ec220868e8007 0x9fc0438009806e 0xc513872f0042 0x31c114866e804b) (w 0x72c32a890b006e 0x964001827f004a 0x14a012ca270e5e 0x9414780318f9e)) (q (w 0x289c07a80f7108a 0x2182012c0210006 0x289c30e85790046 0x8c04580088047) (w 0x964010800304fe 0x2182004ca270e5e 0x31c3378417035e 0x72c32a890b006e))) (q (q (w 0xc010827f0012 0x26513872f04b2 0x13e427f87cf0a59 0x1cbc12c80030046) (w 0xda011c45d144e 0xa3c01140438a3a 0x1abc3ab80250012 0xdb402b4009944e)) (q (w 0x10743c240238252 0x1f3c0b282bc804b 0x3d40118025008b 0x289c001802101ee) (w 0x41c342404984fe 0x279c114811f04b2 0xc141812901fe 0x291c49c40518042)))) (q (q (q (w 0x940014055903a 0x2694009866c80d7 0xe92009c037144e 0x1e5436f803b8076) (w 0xb4c08f86170b56 0x2b432a85951086 0x1ac00982591152 0x354074805504c2)) (q (w 0x128c13f8051006e 0x3d4299851908da 0x15607b80210006 0x199c20283f90081) (w 0x217c1418025006e 0x15435688210d6e 0x3dc07a80090092 0x10613f80030042))) (q (q (w 0x8400180310045 0x208401286668063 0x3dc07a80308093 0x92202ac0030042) (w 0x207449c8057074e 0x29b4157801280af 0x15c029806b07e2 0x289c028803701aa)) (q (w 0x8400180f504fe 0x154024828f01ee 0x3dc020828f052e 0x24001802101ea) (w 0x247404288c08083 0x12622e80210006 0x1874294834f13cd 0x12e4070849306da))))))) (q (q (q (q (q (q (w 0x8c26580b51182 0x840018025083a 0xdc06a845d008a 0x8400480410092) (w 0x8e13f8a270006 0x279c059810d096d 0x7ac28783330676 0xcd446782bb0f9e)) (q (w 0x35401184950172 0x840208049006e 0x19c2011c27f0006 0x14bc1f8841d024e) (w 0x230425c849306da 0x2e2022c4cb016a 0x1140188495119e 0x84011828f052e))) (q (q (w 0x9fc01b80090006 0x191a011c0410092 0x217c460802d0716 0x594297402d8d82) (w 0xa3c14b8667083a 0xc0108023005a 0xf0c13140238012 0x24744cd83330a1e)) (q (w 0xc60108003005b 0x150c22484af13f9 0xb3c0c886b300be 0x11605686551026) (w 0x112024c0250025 0x11606a80e909b2 0x124c15789150d2d 0xa3c029852b07e2)))) (q (q (q (w 0x12412c80cb008a 0xc401b80d50a22 0x8400480410046 0x10aa024c27f0006) (w 0x112028c737074e 0x187402882591176 0x35422e80e10bc2 0x132c25c8363006e)) (q (w 0x8c0208031016a 0x13da022c27f0012 0x186413282cd077e 0xe9c2ed861f0b9e) (w 0x1cec39b80510afa 0x1460fe85330d9e 0x14e20e81130a5d 0x14c53683a70431))) (q (q (w 0xa3c14a829100a2 0x2d425c8363008a 0x35422e85190996 0x1040118031006e) (w 0x289c00180210012 0xfc413b404584fe 0x1cdc00983a7049e 0xdc06a80210006)) (q (w 0x185c1d2401384fe 0x1e5436f82d305a2 0x22a40b180ad0b2a 0x11b4251801304b2) (w 0xdc06a85330a32 0xcd40e8827f0062 0x14601080030172 0x4c0ed82590b99))))) (q (q (q (q (w 0x14ac29784ff07e2 0x2e419a8051051e 0x1240228955092a 0xc0108031006e) (w 0x10422e800904fe 0x167412740098046 0x288c25c40138172 0x4c4aa84cb016a)) (q (w 0x177c0f08667004a 0x19941d3861b0ba2 0x1ab435b802d006e 0x8402080230012) (w 0x1212004c27f0006 0x124c19d88d5019a 0x8426c87751182 0x8e00487a70006))) (q (q (w 0x3d407b806b056d 0x41c33b80210006 0x964513874f025e 0x6bc0d340318e72) (w 0x19dc0018021082e 0x289c3a7812f020e 0x1174021873904b2 0x96401187930062)) (q (w 0x9fc00487390d72 0x3ac288808e8013 0x24246802b0222 0x233a004c0210006) (w 0x1254241848103c6 0x2652180088047 0x94422817d1041 0x290c07a80f7089e)))) (q (q (q (w 0x240108003144e 0x132c05a821a8063 0x186c2e8801312aa 0x3b405289fb0cca) (w 0x170c2278a07004a 0xc5138a430052 0x4e00480070042 0xc2020c02500b5)) (q (w 0x3dc15b40138026 0x8400180230082 0x292018c0130012 0x1ae2020c0091486) (w 0x1e4c1d38a43092e 0x964018845d0082 0x2400380130e72 0x121c1c183748013))) (q (q (w 0x36006895d0426 0x14442948493107d 0x10e420f8023001a 0x16dc199400d81ee) (w 0x29840f581e30a1e 0x22009c495083e 0x9414340238872 0x964aa883f083e)) (q (w 0x8400180130011 0xc004800d004a 0x4e513827f0042 0x290c1d3852710d9) (w 0x4ac07f89e70c36 0xe1c249852909fe 0xb401b8447107e 0x24006845d083e)))))) (q (q (q (q (q (w 0x8c13f80210006 0xb12004c0130056 0xd6c241400d85ae 0x244a785fb017e) (w 0x2400189510042 0xa402540138042 0x8e39c8a270d5a 0x289c01180290b2d)) (q (w 0x22450340238e72 0xb648e8090804b 0x30445b84790c0d 0xc61b687cf0972) (w 0x14b44aa849305f9 0xa3c20e824f0a5e 0x5f408480ad0d0a 0x218c42f825905ae))) (q (q (w 0xc40d3814f13ce 0xdc2698a271486 0xc0048013005a 0x244a8827f0042) (w 0x662009c0210006 0xc606a807f145a 0x115c014ca430051 0xe9c215882d0bca)) (q (w 0x10651387390e6e 0x1b143cf893f14ad 0x96c11780168087 0x115c35c4017924a) (w 0x1bec4bd8295002e 0x155430c85ab08ca 0x168c3fa85590bd6 0x10c16b82c50b4a)))) (q (q (q (w 0x9640048a27018a 0x290c13f80370082 0x3d40f7877104c2 0x8400480030bf6) (w 0x14743cf40178026 0x6c03340438d8a 0xa5430e84fd0752 0x1b7c3c180ad026a)) (q (w 0xdc3cd87950d6e 0x11616b825904fe 0x1994360801b0281 0x11b42518045020a) (w 0x117412c827f006e 0x4143c9404985ae 0x31402180490d72 0x117412c827f006e))) (q (q (w 0x289c00b8a430093 0xd8c02080210012 0x5e009827f006e 0xb5c21588310589) (w 0x96452b811f0d5e 0xa1425a404b874e 0x1341d3804b03de 0x10400b8a4313f6)) (q (w 0x4c0048a2706c6 0x1f200bc27f006e 0x17942bc85cb055a 0x12e06a84570bde) (w 0x1cdc1d38739027e 0xc0108283006e 0x146513802904fe 0x1874357855b0019))))) (q (q (q (q (w 0x27ec1d38665092e 0x96452180430092 0x12e422e81ef00a2 0xa0c01b80170966) (w 0x84001827f144e 0x3600484d30026 0x3cc00a811f0271 0x69c0a7886310be)) (q (w 0x279c2518a2701fe 0x4c00aca430012 0x290c42f4013801a 0x218c021c17d002f) (w 0x289c0068013034e 0x11403d848a801b 0x1e543cf87930dbe 0x4e13f80370f36))) (q (q (w 0x217a022ca2710c5 0x290c02281a702fa 0x25440104051802a 0x36004800d0006) (w 0x203412782b301d5 0x4b43474055883a 0x4f412c802f075a 0x289c397874f0eb6)) (q (w 0xdb404681b50012 0x15e0028021001a 0x35409680cb0d45 0x6a017c6c5005e) (w 0xbe01783ff05ae 0x35429d81350c7d 0x1e843d586b905ae 0x15c0118259005e)))) (q (q (q (w 0x290c0da80370152 0x12e404684bd0506 0x128c13f800506da 0x2d400480030042) (w 0xa0c0104023801a 0x290c062402f8006 0x289c397802f006e 0x12a02bc02304fe)) (q (w 0xdc1d3804106c6 0x1cdc52182830d5a 0xc010827f0e72 0x91c36240418046) (w 0xa44009404b8f3e 0xdc12c8105015a 0x462009c2d704fe 0xb5c00986b7074e))) (q (q (w 0x3405a846d0096 0x15c024827f006e 0x8c01780410946 0x290c51380210012) (w 0x24010800312a2 0x6d401680dc8027 0x1a1420b80ab032a 0x218c521885f0212)) (q (w 0x3400989e7029e 0x289c01080030012 0x1ddc09a80828047 0x8da016c0d509b2) (w 0x1ec43be80710326 0xa4414a802d0dde 0x96425180d5015a 0xdc0fe801705ae)))))))) (q (q (q (q (q (q (q (w 0x69c0a7827f0046 0x3400989e710c6 0x4c00a8a270012 0x4c05e8a328027) (w 0x4e00680210006 0x23452180250369 0x84513836d000a 0x11400ac013001a)) (q (w 0x5c02181a6802f 0xe7200bc0150026 0x5c51989850496 0x240108003002a) (w 0x6fc0514015801a 0x37c44b8a290bc2 0xe9c2e180d70d5e 0x289c397874d1486))) (q (q (w 0x2d400a8013000e 0x289c0144017801a 0x11ec402814a8047 0x28a40df811908ba) (w 0xe9c06f82d7083a 0x27ec2e1804d01ae 0x63c33480b5000e 0x45451440259486)) (q (w 0x1ae406f80d5025e 0x1c51385c301ae 0xb5c5218023016a 0x8c12c80250f56) (w 0xc0108a27002e 0x54009800d0012 0x1c00a8050800f 0x24010800312a2)))) (q (q (q (w 0x13fc12a868c800f 0xa5c33689ad0a7e 0x289c3978003051e 0x3429f80f0801b) (w 0x1d14513872f01aa 0x231c39b83a70012 0xc003800f006e 0x3609f827f0042)) (q (w 0x3c01b8a270189 0x840018007118e 0xe3c331401384fe 0x1f1c3cf86c501de) (w 0x146425186f50f6a 0xc00388c70012 0x5600680130042 0x5e082807f014d))) (q (q (w 0xe9c29f86090d05 0x4c00a80170d6e 0x1c463800f006e 0x96413f80210006) (w 0x1d2006ca43001a 0xe34003800d1486 0x3e022800d800e 0x654138809101b9)) (q (w 0x114420780e50156 0x4c01880368027 0x10ec0a7885f0212 0x8413f89e704b2) (w 0x3400380090006 0x344f34013801e 0x1fd4211811c802b 0x217c084887d0d0a))))) (q (q (q (q (w 0x5412c80ff029e 0x3400180070012 0x3e5218013001e 0x1c2e080090c0d) (w 0x84001800f091a 0x13642528652801f 0x1c513819f02d6 0x36521800f001a)) (q (w 0x3424685c10c0d 0x840018009000e 0xc1da85e28007 0x2600185d4800f) (w 0x360018a271035 0x9e2007ca431499 0x2451380191486 0xa3404f40138006))) (q (q (w 0xea00ac4630dba 0xb4416986170b56 0x252405685951086 0x14c33d401784b2) (w 0x1bac00b828f052e 0x14cc23684d50f5e 0x4c00a80370a32 0x9fc004800d14ca)) (q (w 0x9a00bc00304f2 0x5c3d380cb122a 0x1b7414682790016 0x4c00a803708c6) (w 0x240068a6504b2 0x2e521827f0006 0x1412e828f0141 0x42c13c80170066)))) (q (q (q (w 0x2400984630dba 0x2e521800b0006 0x9e40be805d1331 0xc006800b1486) (w 0x26c0db80668017 0xa5404b84d50022 0x3612c82d7015a 0x4600280b7015d)) (q (w 0x14008853f0019 0x1fc08280270db6 0x740858015006e 0x11b4231827f04f2) (w 0x2c17586dd0012 0xc40d8a6504b2 0x902004ca43144e 0x7c26a87a71486))) (q (q (w 0x2c09186dc8017 0xc0048a43144e 0xb5c00d89468013 0x289c00e813c8017) (w 0x289c00e813e801b 0x21cc22680088023 0x1a0c513801d0006 0xdc1c885c301fa)) (q (w 0x9fc43988d905da 0xc0048a27003a 0x21ca009ca430022 0x4c0018009071a) (w 0x4e5218a27003a 0x19ea00aca4309dd 0x25240638037082e 0x39c12c827f1152)))))) (q (q (q (q (q (w 0x137c04e83f11212 0x4c001814309b6 0x4c01580150012 0x107433d40158012) (w 0x136c04e8015052e 0x27740a1823d09be 0x4c0048003144e 0x14443e7892e802b)) (q (w 0xc231810301d6 0x24009848d0056 0x50a00ac015002f 0x4c00480030132) (w 0x1540c34019802a 0x5400c848d083e 0x24015827f144e 0x136c0a140158026))) (q (q (w 0x540098003003e 0x2362009c0170c72 0x289c00e80159486 0x1c38940178006) (w 0x26dc1fa810f000a 0x1fd443e803710ca 0x16ac06188d90572 0x9fc37d85bb1486)) (q (w 0x4c4d882d70ef2 0x242412c8a2713ba 0xfc402c40058006 0xa2403180370186) (w 0x47c42189b704ae 0x9fc4bd81970b56 0x1e12c82d70ef2 0x169408d806114a1)))) (q (q (q (w 0x18a00cc03f02ea 0x11d432084f9115e 0x644bd80070b56 0x1ebc37587b70cba) (w 0x152a003c28f04b2 0x8b40ce4019812a 0x62010c2d703e2 0x18447740198502)) (q (w 0x8e068816d02e6 0x8c14488510001 0x196c010854b0032 0x1c26d86e70f5a) (w 0x5414a829104b2 0x5c0048391000a 0x26c451389dd1212 0x8f400187790026))) (q (q (w 0x290c4ea40018006 0x400f823d09b6 0x1ba000c003144e 0x600480010006) (w 0x120a002ca430d89 0x1a1c0df84370376 0x16ac2d788430fc2 0x289c00e80010df6)) (q (w 0x9fc007800308c6 0x4c0028a27003a 0x440068a27003a 0x170c1c88872800b) (w 0x2400180051486 0x21ca003ca27003a 0x740048a43009e 0x140018007144e))))) (q (q (q (q (w 0xc00989508007 0x1aaa000c0010012 0x289c00e80010422 0x1aaa002ca430007) (w 0x403b40079486 0x2c39640098422 0x235430188c10d16 0x11044bd872c8017)) (q (w 0x15ec2f7868b0b66 0x37c3258047046a 0x1c84394800b00be 0x1cc43f400b9376) (w 0x33c0a3400d8566 0x3427680b501ee 0x143c296852903d6 0x36355838b0666))) (q (q (w 0x1c545138a050e2d 0x3e000871f0d56 0x340078363040d 0x1c844298037074e) (w 0x2c0d7871f1376 0x289c38b87150d56 0x400280090f9e 0x1402f860e800b)) (q (w 0x1c7c01b83a710a6 0x1aac00587cf035e 0x2451387170e2a 0xe44bd40058002) (w 0x1439682d70036 0x1c84355800b0e3e 0x289c38b87150e52 0x75452182110002)))) (q (q (q (w 0x40ea40058002 0x3641e80048017 0xb0c2f0882d039d 0x743e7800d0e5a) (w 0x289c38b86ab118e 0x2406485030e2a 0x8445218001000a 0x1b32002c00103aa)) (q (w 0x30c1e083e90762 0x1f3c01e871f0956 0xe9c09280788013 0x140c032871f10a6) (w 0x1c5439682d70012 0xccc23081010e2e 0xde42c887cf12de 0x14513801d0002))) (q (q (w 0x2600087210d56 0x290c004838d0009 0x362c880688013 0x289c38b800506f2) (w 0x2600480010e2a 0x24003c01d000d 0xd2004c001144e 0x1a004c0090002)) (q (w 0x1c5c0028379001a 0x240008715144e 0x1600081d50422 0x84400280011491) (w 0x4513896a800f 0x1400082508013 0x84438a40058422 0x844040400d8002))))))) (q (w 0x3e0038001144e 0x24007821100d1 0xc0038001001a 0x1594521800b000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h57 h59 h61 h95 h97 h104 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z1082 18),Z2240,Z3810⟩,⟨Z341,Z1349,(R (R Z2641 u119 119) u123 123),Z3939⟩,⟨Z600,(R u127 (R u95 Z1588 95) 127),(R u57 Z2966 57),(R Z4022 u23 23)⟩,⟨Z789,(R (R Z1980 u40 40) u47 47),Z3493,Z4113⟩⟩,⟨⟨(R u65 Z126 65),(R u95 Z1160 95),Z2267,Z3849⟩,⟨(R u1 Z417 1),Z1412,(R Z2699 u114 114),Z3959⟩,⟨Z637,(R Z1658 u128 128),(R (R Z3094 u59 59) u64 64),Z4041⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 (R Z2063 u102 102) 104),Z3591,Z4133⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R u110 Z2365 110),Z3881⟩,⟨(R Z510 u66 66),Z1452,Z2767,Z3977⟩,⟨Z674,Z1789,(R u110 Z3223 110),Z4061⟩,⟨Z926,(R u98 Z2145 98),Z3661,Z4160⟩⟩,⟨⟨Z302,Z1288,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3916⟩,⟨Z545,Z1515,(R u55 (R Z2829 u23 23) 55),Z3998⟩,⟨(R u95 Z762 95),(R u98 Z1840 98),Z3385,Z4083⟩,⟨(R u82 Z997 82),Z2200,Z3741,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2252,Z3818⟩,⟨Z346,(R (R Z1367 u31 31) u59 59),Z2647,(R Z3943 u23 23)⟩,⟨Z615,(R u127 (R u95 Z1595 95) 127),Z2977,(R Z4026 u23 23)⟩,⟨Z793,(R u104 Z2043 104),Z3521,Z4118⟩⟩,⟨⟨Z139,(R Z1178 u119 119),Z2276,Z3860⟩,⟨(R u65 Z440 65),Z1426,(R u55 Z2712 55),(R Z3963 u23 23)⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),(R (R Z3118 u123 123) u128 128),Z4046⟩,⟨(R u82 (R u65 Z859 65) 82),(R u57 Z2080 57),Z3613,Z4139⟩⟩,⟨⟨(R u65 Z233 65),Z1223,(R u110 Z2374 110),(R Z3900 u23 23)⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),Z2783,(R Z3982 u23 23)⟩,⟨(R u110 Z713 110),(R Z1794 u97 97),Z3319,Z4067⟩,⟨Z961,(R u110 (R u98 Z2154 98) 110),Z3706,Z4167⟩⟩,⟨⟨Z309,(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),(R Z3922 u23 23)⟩,⟨Z554,Z1536,(R u55 Z2866 55),Z4006⟩,⟨Z777,Z1872,Z3439,Z4093⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),Z3760,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1107 82),Z2256,Z3824⟩,⟨(R Z378 u40 40),Z1395,Z2680,Z3947⟩,⟨Z621,Z1606,Z3004,(R Z4032 u23 23)⟩,⟨Z797,(R u104 Z2047 104),Z3560,Z4123⟩⟩,⟨⟨Z185,Z1199,(R (R Z2302 u47 47) u61 61),Z3868⟩,⟨(R u65 Z447 65),Z1433,Z2733,Z3967⟩,⟨Z653,(R u98 Z1736 98),(R Z3123 u128 128),Z4051⟩,⟨(R u18 Z890 18),Z2094,Z3618,Z4145⟩⟩,⟨⟨Z244,Z1228,Z2435,Z3904⟩,⟨Z529,Z1501,(R (R Z2804 u102 102) u114 114),Z3986⟩,⟨Z724,(R u34 Z1802 34),Z3328,Z4071⟩,⟨Z970,(R u98 Z2163 98),Z3722,Z970⟩⟩,⟨⟨Z328,(R u82 Z1323 82),(R u55 Z2601 55),Z3928⟩,⟨Z564,Z1541,(R u104 Z2901 104),Z4010⟩,⟨Z781,Z1894,Z3460,Z4103⟩,⟨Z1032,Z2223,Z3765,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),Z2261,Z3837⟩,⟨Z400,Z1401,Z2691,Z3952⟩,⟨Z631,(R (R Z1629 u31 31) u64 64),Z3071,Z4036⟩,⟨Z815,(R u104 Z2057 104),Z3578,Z4128⟩⟩,⟨⟨(R u1 Z200 1),Z1210,(R u110 Z2358 110),Z3876⟩,⟨Z486,Z1439,(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨Z659,Z1777,(R (R (R Z3200 u46 46) u61 61) u64 64),Z4056⟩,⟨(R u82 Z907 82),(R (R Z2116 u97 97) u121 121),Z3633,Z4154⟩⟩,⟨⟨Z287,(R u57 Z1248 57),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3909⟩,⟨Z539,Z1507,(R u63 (R u55 Z2814 55) 63),Z3994⟩,⟨(R (R Z748 u31 31) u47 47),(R u104 (R u98 Z1836 98) 104),Z3337,Z4077⟩,⟨(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),Z3735,(R u18 Z981 18)⟩⟩,⟨⟨Z332,(R u82 Z1331 82),Z2623,Z3934⟩,⟨Z590,Z1547,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4017 u23 23)⟩,⟨Z785,Z1958,Z3467,Z4108⟩,⟨Z1065,Z2230,Z3774,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1083 18),Z2242,Z3813⟩,⟨Z342,(R (R Z1363 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z612,(R u127 (R u95 Z1589 95) 127),(R u57 Z2969 57),(R Z4023 u23 23)⟩,⟨Z790,(R u104 Z1985 104),Z3495,Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1166 95),Z2268,Z3854⟩,⟨(R u1 Z420 1),Z1413,Z2700,Z3960⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),(R (R Z3096 u59 59) u64 64),Z4042⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3593,Z4135⟩⟩,⟨⟨(R u1 Z213 1),Z1216,(R u110 Z2367 110),Z3895⟩,⟨Z512,Z1453,Z2773,Z3979⟩,⟨(R Z694 u46 46),Z1790,(R (R Z3225 u125 125) u128 128),Z4063⟩,⟨Z937,(R u110 (R u98 Z2148 98) 110),Z3670,Z4161⟩⟩,⟨⟨Z304,(R u18 Z1290 18),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3917⟩,⟨Z547,Z1516,Z2859,Z3999⟩,⟨(R u95 Z764 95),Z1852,Z3399,Z4085⟩,⟨(R u82 Z998 82),Z2211,Z3756,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),Z2253,Z3820⟩,⟨Z347,(R u95 Z1372 95),Z2670,Z3944⟩,⟨Z616,(R u127 (R u95 Z1597 95) 127),Z2978,(R Z4028 u23 23)⟩,⟨Z794,(R u104 Z2044 104),Z3524,Z4119⟩⟩,⟨⟨(R Z165 u2 2),Z1182,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3861⟩,⟨(R u65 Z441 65),Z1427,(R u55 Z2713 55),Z3964⟩,⟨Z650,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),Z4048⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 Z2083 57),Z3614,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1224,(R u110 (R Z2376 u102 102) 110),Z3901⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2788,Z3983⟩,⟨(R u110 Z716 110),(R Z1795 u97 97),Z3321,Z4068⟩,⟨Z962,(R u98 Z2157 98),Z3716,Z962⟩⟩,⟨⟨Z315,(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z556,Z1538,Z2872,Z4007⟩,⟨Z778,Z1875,Z3445,Z4095⟩,⟨(R u82 Z1011 82),(R Z2220 u123 123),Z3762,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1109 82),Z2257,Z3829⟩,⟨(R u104 Z386 104),Z1398,Z2681,Z3949⟩,⟨Z622,Z1617,Z3007,(R Z4033 u23 23)⟩,⟨Z804,(R u104 Z2054 104),Z3572,Z4124⟩⟩,⟨⟨(R Z190 u66 66),Z1200,(R u110 Z2307 110),Z3873⟩,⟨(R u65 Z450 65),Z1436,(R (R Z2747 u119 119) u125 125),Z3969⟩,⟨Z656,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3177,Z4053⟩,⟨(R u18 (R Z900 u2 2) 18),Z2097,Z3619,Z4149⟩⟩,⟨⟨Z261,Z1229,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3906⟩,⟨Z530,Z1502,(R (R Z2805 u102 102) u114 114),Z3987⟩,⟨Z726,(R u104 (R u98 Z1826 98) 104),Z3331,Z4073⟩,⟨(R u18 Z971 18),Z2170,Z3724,(R u18 Z971 18)⟩⟩,⟨⟨Z329,(R u82 Z1325 82),(R u55 Z2606 55),Z3929⟩,⟨Z565,Z1542,(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨Z782,Z1898,Z3462,Z4104⟩,⟨Z1043,Z2224,Z3767,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1126,Z2262,Z3840⟩,⟨Z406,Z1403,Z2693,Z3955⟩,⟨Z632,(R (R Z1630 u31 31) u64 64),Z3087,Z4038⟩,⟨Z816,(R u104 (R Z2058 u102 102) 104),Z3579,Z4129⟩⟩,⟨⟨(R u1 Z206 1),Z1211,(R u110 Z2359 110),Z3877⟩,⟨Z489,Z1440,(R (R Z2752 u119 119) u125 125),Z3973⟩,⟨Z663,Z1778,(R (R (R Z3201 u46 46) u61 61) u64 64),Z4057⟩,⟨(R u82 Z910 82),Z2117,Z3639,Z4156⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1256,(R (R (R Z2461 u40 40) u46 46) u64 64),Z3912⟩,⟨Z542,Z1509,(R u63 (R u55 Z2817 55) 63),Z3995⟩,⟨(R (R Z749 u31 31) u47 47),(R u104 (R u98 Z1837 98) 104),Z3339,Z4078⟩,⟨(R u18 Z982 18),(R (R Z2193 u47 47) u59 59),Z3737,(R u18 Z982 18)⟩⟩,⟨⟨Z333,(R u82 Z1332 82),Z2624,Z3935⟩,⟨Z593,Z1548,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4018 u23 23)⟩,⟨Z786,(R u55 Z1970 55),Z3488,Z4109⟩,⟨Z1070,Z2231,Z3793,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),Z2247,Z3816⟩,⟨Z344,(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3941⟩,⟨Z613,(R u127 (R u95 Z1592 95) 127),(R u57 Z2971 57),(R Z4024 u23 23)⟩,⟨Z791,(R (R Z2010 u111 111) u119 119),Z3496,Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1169 95),Z2269,Z3858⟩,⟨(R u1 Z421 1),Z1420,(R u55 Z2701 55),Z3961⟩,⟨Z639,(R u34 (R u1 Z1666 1) 34),Z3111,Z4044⟩,⟨(R u18 (R u1 Z838 1) 18),(R u57 Z2070 57),Z3595,Z4136⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R u110 Z2368 110),Z3896⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),Z2776,Z3980⟩,⟨(R Z695 u46 46),Z1791,Z3317,Z4064⟩,⟨(R Z940 u23 23),(R u98 Z2151 98),Z3686,Z4163⟩⟩,⟨⟨Z305,(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3918⟩,⟨Z548,Z1533,(R u55 Z2860 55),Z4000⟩,⟨(R u95 Z767 95),Z1854,Z3424,Z4087⟩,⟨(R u82 Z1000 82),(R (R Z2217 u111 111) u123 123),Z3758,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1095 18),Z2254,Z3821⟩,⟨Z353,(R u95 Z1384 95),Z2678,Z3945⟩,⟨Z617,(R u127 (R u95 Z1598 95) 127),Z2991,(R Z4029 u23 23)⟩,⟨Z795,(R u104 Z2045 104),Z3525,Z4120⟩⟩,⟨⟨Z172,Z1196,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3863⟩,⟨(R u65 Z443 65),Z1430,(R u55 Z2716 55),Z3965⟩,⟨Z651,(R u34 Z1723 34),(R (R Z3120 u123 123) u128 128),Z4049⟩,⟨(R u82 (R u65 Z864 65) 82),Z2086,Z3615,Z4141⟩⟩,⟨⟨(R u65 Z238 65),Z1225,(R u110 (R Z2377 u102 102) 110),Z3902⟩,⟨Z524,(R u95 Z1475 95),Z2794,Z3984⟩,⟨(R u110 Z717 110),(R Z1796 u97 97),Z3325,Z4069⟩,⟨Z964,(R u110 (R u98 Z2160 98) 110),Z3718,Z964⟩⟩,⟨⟨Z318,(R u82 Z1316 82),Z2594,Z3924⟩,⟨Z557,Z1539,(R (R Z2885 u40 40) u64 64),Z4008⟩,⟨Z779,Z1892,Z3452,Z4099⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),Z3763,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),Z2258,Z3833⟩,⟨(R u104 Z389 104),Z1399,Z2682,Z3950⟩,⟨Z628,Z1620,(R (R Z3015 u114 114) u121 121),Z4034⟩,⟨Z809,(R u104 Z2055 104),Z3574,Z4125⟩⟩,⟨⟨Z194,Z1202,(R (R Z2328 u111 111) u125 125),Z3874⟩,⟨(R u65 Z452 65),Z1437,(R (R Z2748 u119 119) u125 125),Z3970⟩,⟨Z657,Z1746,(R (R (R Z3198 u46 46) u61 61) u64 64),Z4054⟩,⟨(R u82 Z902 82),Z2103,Z3620,Z4151⟩⟩,⟨⟨Z262,Z1230,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3907⟩,⟨Z531,Z1503,(R u63 (R u55 Z2808 55) 63),Z3988⟩,⟨Z735,(R u98 Z1827 98),Z3333,Z4074⟩,⟨(R u18 Z972 18),Z2174,Z3730,(R u18 Z972 18)⟩⟩,⟨⟨Z330,(R u82 Z1328 82),(R u55 Z2607 55),Z3930⟩,⟨Z584,Z1545,(R u57 Z2922 57),Z4015⟩,⟨Z783,(R (R Z1900 u97 97) u102 102),Z3463,Z4105⟩,⟨(R Z1046 u23 23),Z2228,Z3769,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1156,Z2265,Z3841⟩,⟨(R u1 Z408 1),Z1404,(R Z2696 u114 114),Z3956⟩,⟨Z633,(R (R Z1631 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨Z820,(R u104 (R Z2059 u102 102) 104),Z3582,Z4131⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R u110 Z2361 110),Z3878⟩,⟨Z497,Z1441,Z2753,Z3975⟩,⟨Z664,Z1780,(R u110 Z3220 110),Z4059⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2125 34),Z3644,Z4157⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R Z1283 u121 121),Z2488,Z3913⟩,⟨Z543,Z1510,(R u63 (R u55 Z2820 55) 63),Z3996⟩,⟨(R (R Z750 u31 31) u47 47),(R u104 (R u98 Z1838 98) 104),Z3341,Z4079⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3738,(R u18 Z983 18)⟩⟩,⟨⟨Z335,Z1337,Z2630,Z3936⟩,⟨Z594,(R u127 (R u95 Z1583 95) 127),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4019 u23 23)⟩,⟨Z787,(R u55 Z1974 55),Z3489,Z4110⟩,⟨Z1076,Z2233,Z3794,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1088 18),Z2250,Z3817⟩,⟨Z345,(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3942⟩,⟨Z614,(R u127 (R u95 Z1594 95) 127),(R u57 Z2972 57),(R Z4025 u23 23)⟩,⟨Z792,(R u104 Z2042 104),Z3505,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1172 95),Z2275,Z3859⟩,⟨(R u1 Z426 1),Z1424,(R u55 Z2704 55),Z3962⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),Z3112,Z4045⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 Z2076 57),Z3596,Z4137⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R u110 Z2371 110),Z3897⟩,⟨Z518,(R (R Z1470 u31 31) u61 61),Z2781,(R Z3981 u23 23)⟩,⟨Z702,Z1792,Z3318,Z4065⟩,⟨Z950,(R u98 Z2152 98),Z3704,Z4164⟩⟩,⟨⟨Z307,(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3919⟩,⟨Z551,Z1535,(R u55 Z2863 55),Z4005⟩,⟨(R Z772 u111 111),Z1867,Z3437,Z4091⟩,⟨(R u82 Z1007 82),(R Z2218 u111 111),Z3759,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1103 82),Z2255,Z3823⟩,⟨(R Z377 u40 40),Z1394,Z2679,Z3946⟩,⟨Z618,(R u127 (R u95 Z1599 95) 127),Z3003,(R Z4030 u23 23)⟩,⟨Z796,(R u104 Z2046 104),Z3546,Z4122⟩⟩,⟨⟨Z184,Z1197,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3866⟩,⟨(R u65 Z446 65),Z1432,Z2732,Z3966⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R (R Z3122 u123 123) u128 128),Z4050⟩,⟨(R u82 (R u65 Z866 65) 82),Z2091,Z3616,Z4143⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R u110 (R Z2381 u102 102) 110),Z3903⟩,⟨Z525,Z1500,(R (R Z2802 u102 102) u114 114),Z3985⟩,⟨Z718,Z1799,Z3327,Z4070⟩,⟨Z967,(R u110 (R u98 Z2161 98) 110),Z3719,Z967⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1319 82),Z2597,Z3925⟩,⟨Z558,Z1540,(R u104 Z2897 104),Z4009⟩,⟨Z780,Z1893,Z3456,Z4101⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3764,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2259,Z3835⟩,⟨(R u104 Z399 104),Z1400,Z2690,Z3951⟩,⟨Z630,(R (R Z1628 u31 31) u64 64),(R (R Z3016 u114 114) u121 121),Z4035⟩,⟨Z814,(R u104 Z2056 104),Z3575,Z4127⟩⟩,⟨⟨(R u1 Z195 1),(R Z1205 u23 23),(R u110 Z2356 110),Z3875⟩,⟨Z455,Z1438,(R Z2749 u119 119),Z3971⟩,⟨Z658,Z1769,(R (R Z3199 u61 61) u64 64),Z4055⟩,⟨(R u82 Z906 82),(R (R Z2115 u97 97) u121 121),Z3632,Z4153⟩⟩,⟨⟨Z275,Z1235,(R (R (R (R Z2459 u40 40) u46 46) u47 47) u64 64),Z3908⟩,⟨Z536,Z1504,(R u63 (R u55 Z2811 55) 63),Z3993⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3335,Z4075⟩,⟨(R u18 Z974 18),Z2185,Z3733,(R u18 Z974 18)⟩⟩,⟨⟨Z331,(R u82 Z1329 82),(R u55 Z2613 55),Z3931⟩,⟨Z588,Z1546,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4016⟩,⟨Z784,(R u34 Z1911 34),Z3465,Z4106⟩,⟨Z1053,Z2229,Z3773,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1157 95),Z2266,Z3847⟩,⟨(R u1 Z411 1),Z1407,(R Z2697 u114 114),Z3957⟩,⟨Z634,(R u95 Z1633 95),(R (R Z3093 u59 59) u64 64),Z4040⟩,⟨Z827,(R u104 (R Z2060 u102 102) 104),Z3589,Z4132⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R u110 Z2362 110),Z3879⟩,⟨Z498,Z1447,Z2755,Z3976⟩,⟨Z670,Z1781,(R u110 Z3222 110),Z4060⟩,⟨Z917,(R u34 Z2131 34),Z3651,Z4158⟩⟩,⟨⟨Z300,(R Z1287 u121 121),Z2511,Z3914⟩,⟨Z544,Z1513,(R u63 (R u55 Z2823 55) 63),Z3997⟩,⟨(R u95 Z756 95),(R u98 Z1839 98),Z3359,Z4081⟩,⟨(R u18 Z985 18),(R (R Z2196 u47 47) u59 59),Z3739,(R u18 Z985 18)⟩⟩,⟨⟨Z336,Z1341,Z2636,Z3938⟩,⟨Z599,(R u127 (R u95 Z1586 95) 127),Z2965,(R Z4020 u23 23)⟩,⟨Z788,(R u55 Z1977 55),Z3491,Z4112⟩,⟨(R u18 Z1077 18),Z2235,Z3800,(R u18 Z1077 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
