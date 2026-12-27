import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (lf 155659) (lf 106115288719541) (lf 1908841) (lf 155659)) (node (lf 99516339658901) (lf 5839069255) (lf 16443662515) (lf 99516339658901)) (node (lf 95668787273862) (lf 123709085573325) (lf 3244331) (lf 95668787273862)) (node (lf 132503030849709) (lf 136903762026649) (lf 136351656640566) (lf 132503030849709))) (node (node (lf 84122371432583) (lf 4501284809600976371738) (lf 130307900334251) (lf 84122371432583)) (node (lf 3959660571) (lf 14564335817) (lf 2039991) (lf 3959660571)) (node (lf 58827831894059) (lf 63227757748243) (lf 3342709) (lf 58827831894059)) (node (lf 32439284441139) (lf 120960977551514) (lf 133053792796736) (lf 32439284441139))) (node (node (lf 1140973579) (lf 106115557187765) (lf 925807) (lf 1140973579)) (node (lf 414364153013288980) (lf 981897982156300426) (lf 8255332411) (lf 414364153013288980)) (node (lf 3288702989) (lf 7852466261) (lf 113259898847256) (lf 3288702989)) (node (lf 7852171315) (lf 1008927826794610844) (lf 128657491050586) (lf 7852171315))) (node (node (lf 1187857) (lf 516151) (lf 132507057660081) (lf 1187857)) (node (lf 123155772539024) (lf 4058707078016750108686) (lf 8658034753) (lf 123155772539024)) (node (lf 792729753094504590) (lf 14430134471) (lf 102266258800686) (lf 792729753094504590)) (node (lf 101717107957927) (lf 15101305041) (lf 136355683172466) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 136902151184567) (lf 13282196226605859799080) (lf 1204363)) (node (lf 47832447000599) (lf 113812943986823) (lf 133605898215603) (lf 47832447000599)) (node (lf 3825606697) (lf 132505178595529) (lf 3260741) (lf 3825606697)) (node (lf 106114751783057) (lf 136903761928345) (lf 117660227125306) (lf 106114751783057))) (node (node (lf 5033517067) (lf 102816351084699) (lf 1062978719843958954) (lf 5033517067)) (node (lf 6107127819) (lf 15638012041) (lf 136355683942582) (lf 6107127819)) (node (lf 102816082665643) (lf 120410819158163) (lf 100065222246416) (lf 102816082665643)) (node (lf 63225610002451) (lf 53332555817037) (lf 123159127523406) (lf 63225610002451))) (node (node (lf 3154239499) (lf 103916399599773) (lf 7449960527) (lf 3154239499)) (node (lf 121508719730837) (lf 6241787981) (lf 1056891) (lf 121508719730837)) (node (lf 12685025453) (lf 14832804051) (lf 128653061865496) (lf 12685025453)) (node (lf 12148170901) (lf 794719) (lf 128657893703776) (lf 12148170901))) (node (node (lf 14026940559) (lf 576496490592567344) (lf 132506990543024) (lf 14026940559)) (node (lf 1482921) (lf 114363102478534) (lf 3162371) (lf 1482921)) (node (lf 96218677297294) (lf 66526963769431) (lf 128654538260526) (lf 96218677297294)) (node (lf 12282290327) (lf 7718396003) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 11208302727) (lf 9150418326558640242840) (lf 136355549880488) (lf 11208302727)) (node (lf 100615582834823) (lf 5436416071) (lf 1675403390463148084) (lf 100615582834823)) (node (lf 15637749927) (lf 132505178595473) (lf 3277139) (lf 15637749927)) (node (lf 132503030833297) (lf 4501428942933745811482) (lf 136351925076026) (lf 132503030833297))) (node (node (lf 11476885643) (lf 103366643761306) (lf 62129722712141) (lf 11476885643)) (node (lf 102814874558603) (lf 12175328513094859710474) (lf 576527280542253112) (lf 102814874558603)) (node (lf 129205167055019) (lf 1089990970954121427) (lf 119856431841296) (lf 129205167055019)) (node (lf 133603213615283) (lf 123709890978005) (lf 1687630) (lf 133603213615283))) (node (node (lf 113809185431691) (lf 864795044384964764) (lf 7449731119) (lf 113809185431691)) (node (lf 12953297041) (lf 15906480331) (lf 1007727) (lf 12953297041)) (node (lf 61026049810471) (lf 1761367) (lf 1245208) (lf 61026049810471)) (node (lf 12685058197) (lf 6376054863) (lf 1835104) (lf 12685058197))) (node (node (lf 10403111059) (lf 12953526449) (lf 67627817787443) (lf 10403111059)) (node (lf 30239724216359) (lf 113813011087502) (lf 3350935) (lf 30239724216359)) (node (lf 62125695688745) (lf 66526963769369) (lf 102266795671606) (lf 62125695688745)) (node (lf 66524279136309) (lf 7047012391) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 13355835527) (lf 67623924949035) (lf 67627280850987) (lf 13355835527)) (node (lf 963853893275631750) (lf 14027399367) (lf 134706416484532) (lf 963853893275631750)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 3342701) (lf 8560118009301034123400)) (node (lf 7084346957107568115856) (lf 121510733373595) (lf 119859653066816) (lf 7084346957107568115856))) (node (node (lf 24740957921293) (lf 35738222026797) (lf 132507057873069) (lf 24740957921293)) (node (lf 981870491076804746) (lf 129207314800843) (lf 16712016057) (lf 981870491076804746)) (node (lf 1053937981860438154) (lf 1744981) (lf 85772107743256) (lf 1053937981860438154)) (node (lf 1089971177462849682) (lf 121510733389981) (lf 133055269191766) (lf 1089971177462849682))) (node (node (lf 113811198697611) (lf 532543) (lf 4722875450107926020144) (lf 113811198697611)) (node (lf 15100747921) (lf 1695823) (lf 778303) (lf 15100747921)) (node (lf 4058562945234340462606) (lf 423386199232135190) (lf 119857237147676) (lf 4058562945234340462606)) (node (lf 279253966913945638) (lf 576514084926357592) (lf 1917034) (lf 279253966913945638))) (node (node (lf 14161240211) (lf 1745097) (lf 549502933931933778) (lf 14161240211)) (node (lf 100617059377319) (lf 62127843434513) (lf 3227941) (lf 100617059377319)) (node (lf 35737416605713) (lf 136904298930391) (lf 119858981978166) (lf 35737416605713)) (node (lf 66524279136281) (lf 60480119652422) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 141838208024582) (lf 101717107974297) (lf 8121098345) (lf 141838208024582)) (node (lf 1237015) (lf 5839118407) (lf 16309313747) (lf 1237015)) (node (lf 100066833784966) (lf 132505178595533) (lf 3277107) (lf 100066833784966)) (node (lf 106114751783081) (lf 136904298930377) (lf 1490998) (lf 106114751783081))) (node (node (lf 756688309946753158) (lf 103916399648939) (lf 130307900137643) (lf 756688309946753158)) (node (lf 6107144219) (lf 15638077641) (lf 1990871) (lf 6107144219)) (node (lf 58827026554891) (lf 12470512453668838203410) (lf 3252619) (lf 58827026554891)) (node (lf 63225610018867) (lf 120410617757850) (lf 136352327729216) (lf 63225610018867))) (node (node (lf 3154255887) (lf 106115557187757) (lf 7584211023) (lf 3154255887)) (node (lf 414364153013288972) (lf 1053955576194228362) (lf 8255266907) (lf 414364153013288972)) (node (lf 11879686315) (lf 5973385237) (lf 117657945423896) (lf 11879686315)) (node (lf 3825639445) (lf 6510338139) (lf 131956025983066) (lf 3825639445))) (node (node (lf 360314359609671692) (lf 516143) (lf 132506789224625) (lf 360314359609671692)) (node (lf 123158188490896) (lf 114912858300615) (lf 8657969249) (lf 123158188490896)) (node (lf 96768768688294) (lf 972895731106496662) (lf 105564793733166) (lf 96768768688294)) (node (lf 12416639155) (lf 15101272273) (lf 1982578) (lf 12416639155)))) (node (node (node (lf 9799024774) (lf 101717107875993) (lf 136905372803273) (lf 9799024774)) (node (lf 5838921751) (lf 118211393151111) (lf 1099011914909499570) (lf 5838921751)) (node (lf 7046897705) (lf 114912858284177) (lf 3293509) (lf 7046897705)) (node (lf 132504104607919) (lf 1794139) (lf 119859250413626) (lf 132504104607919))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 129758144315562) (lf 10403045515)) (node (lf 6107389979) (lf 8560262142083443769480) (lf 2039929) (lf 6107389979)) (node (lf 129204361732267) (lf 133605361377491) (lf 102264245534736) (lf 129204361732267)) (node (lf 11289920815357093109778) (lf 53332555816989) (lf 128656685744206) (lf 11289920815357093109778))) (node (node (lf 3154239495) (lf 106115557138589) (lf 7449960495) (lf 3154239495)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 1056879) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 16443416787) (lf 131951596797976) (lf 15906250925)) (node (lf 16443154611) (lf 6376087639) (lf 131956428636256) (lf 16443154611))) (node (node (lf 7674638247921714299016) (lf 576496490592534576) (lf 132506722107568) (lf 7674638247921714299016)) (node (lf 1482925) (lf 936862535504150670) (lf 3187075) (lf 1482925)) (node (lf 1450033) (lf 53332287348761) (lf 131953073193006) (lf 1450033)) (node (lf 828762948696850582) (lf 194621209395299) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 13355786375) (lf 1531963) (lf 131957033337000) (lf 13355786375)) (node (lf 118207768879239) (lf 5973286983) (lf 1675405039931916340) (lf 118207768879239)) (node (lf 12416589993) (lf 132506252353741) (lf 3318163) (lf 12416589993)) (node (lf 132504104607913) (lf 4501428942383386017818) (lf 1523770) (lf 132504104607913))) (node (node (lf 13624369291) (lf 102816283967642) (lf 62129722712109) (lf 13624369291)) (node (lf 120409073885339) (lf 120410416455883) (lf 576527279736946744) (lf 120409073885339)) (node (lf 129204361715851) (lf 981902380739747986) (lf 123154966773776) (lf 129204361715851)) (node (lf 102816619585683) (lf 123709890977997) (lf 123159664394326) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 4362592315) (lf 1974385) (lf 96216999387271)) (node (lf 15100780689) (lf 14832771277) (lf 1007711) (lf 15100780689)) (node (lf 4058562945784431853606) (lf 423386749323591750) (lf 102265050841116) (lf 4058562945784431853606)) (node (lf 16443220149) (lf 778327) (lf 131957099724906) (lf 16443220149))) (node (node (lf 12013723795) (lf 106115490054320) (lf 64329148424243) (lf 12013723795)) (node (lf 3691323431) (lf 1712209) (lf 3277077) (lf 3691323431)) (node (lf 35737416622097) (lf 123709622509781) (lf 105565330604086) (lf 35737416622097)) (node (lf 35737953558553) (lf 7449894983) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208417415) (lf 4501284810151336230954) (lf 4501501009324950700106) (lf 11208417415)) (node (lf 1253401) (lf 14564270279) (lf 136355885252788) (lf 1253401)) (node (lf 1400875) (lf 1728595) (lf 3285391) (lf 1400875)) (node (lf 8855234388183685070992) (lf 120410684874907) (lf 123158187999296) (lf 8855234388183685070992))) (node (node (lf 918828891648401546) (lf 35738222026781) (lf 130307833036972) (lf 918828891648401546)) (node (lf 981886983818403986) (lf 120410416439435) (lf 1121530463204868280) (lf 981886983818403986)) (node (lf 1053944578930204810) (lf 6241820755) (lf 100065759117336) (lf 1053944578930204810)) (node (lf 1089973376486105234) (lf 123709890928797) (lf 136353804124246) (lf 1089973376486105234))) (node (node (lf 113811198697607) (lf 4228341807) (lf 4722875450107657584688) (lf 113811198697607)) (node (lf 15101075609) (lf 4058707078566841499718) (lf 576527829895462974) (lf 15101075609)) (node (lf 97318524510375) (lf 119311441748167) (lf 128653330300956) (lf 97318524510375)) (node (lf 279253966913945622) (lf 576514084926357584) (lf 133057014022256) (lf 279253966913945622))) (node (node (lf 14161436819) (lf 1745101) (lf 549502933931933746) (lf 14161436819)) (node (lf 96218610196615) (lf 62127843418129) (lf 3260709) (lf 96218610196615)) (node (lf 35737416572945) (lf 119311441666201) (lf 123157516910646) (lf 35737416572945)) (node (lf 66524816023605) (lf 60480119652390) (lf 66524816023605) (lf 66524816023605))))) (node (node (node (node (lf 1138823) (lf 106115288719529) (lf 8121032777) (lf 1138823)) (node (lf 3691192343) (lf 5839052807) (lf 16309313715) (lf 3691192343)) (node (lf 1384489) (lf 114912858316945) (lf 3350935) (lf 1384489)) (node (lf 97318524493969) (lf 123709622395033) (lf 105565599039546) (lf 97318524493969))) (node (node (lf 900803498022609030) (lf 103916399648923) (lf 129758144512202) (lf 900803498022609030)) (node (lf 50031738724379) (lf 14027399305) (lf 1990839) (lf 50031738724379)) (node (lf 10994736874783114616842) (lf 120410953392339) (lf 3187075) (lf 10994736874783114616842)) (node (lf 32439284424723) (lf 1810525) (lf 1572928) (lf 32439284424723))) (node (node (lf 5301739535) (lf 106115557187741) (lf 7584210991) (lf 5301739535)) (node (lf 14832345243) (lf 1053962173263995018) (lf 8255266875) (lf 14832345243)) (node (lf 12684992683) (lf 7852499029) (lf 119856968712216) (lf 12684992683)) (node (lf 12416622771) (lf 6510338135) (lf 136354072559706) (lf 12416622771))) (node (node (lf 9731956873) (lf 1581121) (lf 132506990739664) (lf 9731956873)) (node (lf 160532187676712) (lf 114912858300559) (lf 8657969217) (lf 160532187676712)) (node (lf 96768768688270) (lf 1777753) (lf 117659421818926) (lf 96768768688270)) (node (lf 12416639143) (lf 123709823844560) (lf 2031736) (lf 12416639143)))) (node (node (node (lf 1105927) (lf 136902151184565) (lf 136905372803241) (lf 1105927)) (node (lf 100615582834835) (lf 113263121064070) (lf 2007157) (lf 100615582834835)) (node (lf 11879653543) (lf 132506252353743) (lf 3342661) (lf 11879653543)) (node (lf 132503030849681) (lf 4501428942933745877066) (lf 128655343566906) (lf 132503030849681))) (node (node (lf 11476787339) (lf 103366643826858) (lf 129207784521898) (lf 11476787339)) (node (lf 102814874558611) (lf 1663051) (lf 576527280542384216) (lf 102814874558611)) (node (lf 129205167038635) (lf 120410953375891) (lf 105562780467216) (lf 129205167038635)) (node (lf 102816619602099) (lf 51133398229021) (lf 131955220676686) (lf 102816619602099))) (node (node (lf 5301985295) (lf 106115557073053) (lf 909391) (lf 5301985295)) (node (lf 12953297049) (lf 14027432139) (lf 1056863) (lf 12953297049)) (node (lf 15906349229) (lf 14832836821) (lf 133051108442136) (lf 15906349229)) (node (lf 12685090997) (lf 6376087631) (lf 133055940280416) (lf 12685090997))) (node (node (lf 5570453523) (lf 12953559225) (lf 1085497268139327664) (lf 5570453523)) (node (lf 12081004712) (lf 114363102478478) (lf 3285391) (lf 12081004712)) (node (lf 26941189365777) (lf 66526426882073) (lf 136351119769646) (lf 26941189365777)) (node (lf 1515577) (lf 1917155) (lf 1515577) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 33539064487979) (lf 136355079848104) (lf 10134610055)) (node (lf 118209782145171) (lf 7047028807) (lf 134706483601589) (lf 118209782145171)) (node (lf 15637815465) (lf 132506252353737) (lf 3342691) (lf 15637815465)) (node (lf 132503030800529) (lf 121510733439179) (lf 113262583201856) (lf 132503030800529))) (node (node (lf 13624500363) (lf 1548349) (lf 1639371844329504812) (lf 13624500363)) (node (lf 120409073868947) (lf 129206509478091) (lf 16712114409) (lf 120409073868947)) (node (lf 129205167022219) (lf 1089988771796639890) (lf 136349106503696) (lf 129205167022219)) (node (lf 133603213631667) (lf 123709890977949) (lf 128657222615126) (lf 133603213631667))) (node (node (lf 113809185431687) (lf 4362592311) (lf 70926084186217) (lf 113809185431687)) (node (lf 15101075613) (lf 15906513101) (lf 1007679) (lf 15101075613)) (node (lf 4058562945784431853582) (lf 423386749323591702) (lf 105563585773596) (lf 4058562945784431853582)) (node (lf 9002857885867424759956) (lf 778319) (lf 133056611369066) (lf 9002857885867424759956))) (node (node (lf 14161207443) (lf 178126521466952) (lf 67627683438643) (lf 14161207443)) (node (lf 30239724199943) (lf 62128917192783) (lf 3178789) (lf 30239724199943)) (node (lf 62126769446959) (lf 119311441764505) (lf 113261912113206) (lf 62126769446959)) (node (lf 66524816023607) (lf 6644359207) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355901063) (lf 4501284810151336230938) (lf 4501501009324950700074) (lf 13355901063)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 2040051) (lf 7969822186296669536392)) (node (lf 58827026571307) (lf 63227757764691) (lf 3277173) (lf 58827026571307)) (node (lf 8855301943827363070096) (lf 120960977617098) (lf 128655746220096) (lf 8855301943827363070096))) (node (node (lf 918828892453707914) (lf 33539064438813) (lf 131957301805228) (lf 918828892453707914)) (node (lf 981886983818403978) (lf 129206509461643) (lf 8255332459) (lf 981886983818403978)) (node (lf 3288703019) (lf 7852433491) (lf 102264782405656) (lf 3288703019)) (node (lf 1482805) (lf 123709890863261) (lf 1753174) (lf 1482805))) (node (node (lf 783705509597364358) (lf 516155) (lf 132507057856721) (lf 783705509597364358)) (node (lf 15101075601) (lf 4058707078566841499662) (lf 8658034801) (lf 15101075601)) (node (lf 97318524510351) (lf 14564384979) (lf 136349911810076) (lf 97318524510351)) (node (lf 279253966913847318) (lf 576514084926324816) (lf 136355548954736) (lf 279253966913847318))) (node (node (lf 7748434236364146507923) (lf 14228750536) (lf 549502383035138098) (lf 7748434236364146507923)) (node (lf 100616656707719) (lf 62127843385361) (lf 3309861) (lf 100616656707719)) (node (lf 106114751783085) (lf 136904298930389) (lf 128655075131446) (lf 106114751783085)) (node (lf 66524816023593) (lf 60480119423014) (lf 66524816023593) (lf 66524816023593))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 8121032745) (lf 1204359)) (node (lf 5838675991) (lf 118211393167559) (lf 16309182643) (lf 5838675991)) (node (lf 3288670247) (lf 123709085573321) (lf 3178821) (lf 3288670247)) (node (lf 132503030849705) (lf 136904298930329) (lf 113262180548666) (lf 132503030849705))) (node (node (lf 900812294115631238) (lf 103916399583387) (lf 129758144512170) (lf 900812294115631238)) (node (lf 6107127827) (lf 15638143177) (lf 1761463) (lf 6107127827)) (node (lf 10994736881380184383498) (lf 133605361361107) (lf 3219847) (lf 10994736881380184383498)) (node (lf 63225878470707) (lf 53332555817045) (lf 119860592590926) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 103916399665309) (lf 909419) (lf 43433863553039)) (node (lf 14832607389) (lf 6241755211) (lf 8255135803) (lf 14832607389)) (node (lf 15906218155) (lf 14564368595) (lf 123155503644696) (lf 15906218155)) (node (lf 12685058227) (lf 6510338127) (lf 1785946) (lf 12685058227))) (node (node (lf 11879456911) (lf 576496490592567352) (lf 132506990739632) (lf 11879456911)) (node (lf 1417385) (lf 113813078204559) (lf 8657838145) (lf 1417385)) (node (lf 96768768655502) (lf 53332287348809) (lf 123156980039726) (lf 96768768655502)) (node (lf 12282388647) (lf 1859683) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 9597689991) (lf 136902151184553) (lf 132506789159081) (lf 9597689991)) (node (lf 118207768879251) (lf 117661167575174) (lf 66528306159669) (lf 118207768879251)) (node (lf 12416524455) (lf 123709085573265) (lf 3162443) (lf 12416524455)) (node (lf 132504104607917) (lf 4501428942933745877018) (lf 131953878499386) (lf 132504104607917))) (node (node (lf 13624270987) (lf 103366643826842) (lf 1941613) (lf 13624270987)) (node (lf 120407060603027) (lf 58829979639883) (lf 576527280542384184) (lf 120407060603027)) (node (lf 102816082649227) (lf 133605361344659) (lf 113259361976336) (lf 102816082649227)) (node (lf 102816485367955) (lf 53332555702301) (lf 136353267253326) (lf 102816485367955))) (node (node (lf 96216999387275) (lf 851282596235411612) (lf 909359) (lf 96216999387275)) (node (lf 15100780697) (lf 14832738507) (lf 1056831) (lf 15100780697)) (node (lf 1433647) (lf 16443482325) (lf 136349643374616) (lf 1433647)) (node (lf 16443187381) (lf 778331) (lf 136354475212896) (lf 16443187381))) (node (node (lf 10403094675) (lf 12953559217) (lf 1990771) (lf 10403094675)) (node (lf 1368103) (lf 114363102445710) (lf 3326211) (lf 1368103)) (node (lf 62125695688749) (lf 66526963769417) (lf 1425454) (lf 62125695688749)) (node (lf 31339772813337) (lf 1982691) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 11208351879) (lf 67624059232307) (lf 1925227) (lf 11208351879)) (node (lf 819738705199775878) (lf 5973352521) (lf 136905641074869) (lf 819738705199775878)) (node (lf 15637881001) (lf 132505178546321) (lf 3211625) (lf 15637881001)) (node (lf 132504104607889) (lf 121510733439131) (lf 117660629778496) (lf 132504104607889))) (node (node (lf 15944059559947) (lf 35738222026805) (lf 132507057873101) (lf 15944059559947)) (node (lf 120409073868939) (lf 129207314784459) (lf 16712016089) (lf 120409073868939)) (node (lf 837765199746654346) (lf 1089990970819895442) (lf 1179664) (lf 837765199746654346)) (node (lf 133603213598867) (lf 121510733455517) (lf 131955757547606) (lf 133603213598867))) (node (node (lf 113811198713999) (lf 4362592303) (lf 4722875450107926216752) (lf 113811198713999)) (node (lf 12953264273) (lf 15906611405) (lf 909407) (lf 12953264273)) (node (lf 4058562945784431820814) (lf 423386749323493398) (lf 113260167282716) (lf 4058562945784431820814)) (node (lf 1499191) (lf 1843297) (lf 136355146301546) (lf 1499191))) (node (node (lf 12013756563) (lf 1679561) (lf 67627683307571) (lf 12013756563)) (node (lf 3691372583) (lf 53331750412305) (lf 3195173) (lf 3691372583)) (node (lf 62125695688721) (lf 123709622509769) (lf 117659958689846) (lf 62125695688721)) (node (lf 31339772715033) (lf 7449665575) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 13356032135) (lf 4501284810151336165402) (lf 4501501008774590709802) (lf 13356032135)) (node (lf 1269787) (lf 13490512009) (lf 2040023) (lf 1269787)) (node (lf 58827831877675) (lf 63228026216531) (lf 3309941) (lf 58827831877675)) (node (lf 1466419) (lf 120960977617050) (lf 131954281152576) (lf 1466419))) (node (node (lf 1171471) (lf 35738221977629) (lf 7584211051) (lf 1171471)) (node (lf 981886983751221386) (lf 129207314768011) (lf 8255332443) (lf 981886983751221386)) (node (lf 4094042157) (lf 6241853525) (lf 105563317338136) (lf 4094042157)) (node (lf 3825639475) (lf 995415378645057692) (lf 123159932829786) (lf 3825639475))) (node (node (lf 927820697673220230) (lf 4228309039) (lf 132507057856689) (lf 927820697673220230)) (node (lf 105563586494608) (lf 4058707078566841466894) (lf 8658034785) (lf 105563586494608)) (node (lf 96218744414351) (lf 14564384967) (lf 1277980) (lf 96218744414351)) (node (lf 279253416822489110) (lf 15101305049) (lf 1966192) (lf 279253416822489110))) (node (node (lf 10182981059645284720658) (lf 1630279) (lf 16443662547) (lf 10182981059645284720658)) (node (lf 100617059360903) (lf 62128917192721) (lf 3326245) (lf 100617059360903)) (node (lf 97318524526737) (lf 123709622493337) (lf 131953610063926) (lf 97318524526737)) (node (lf 66524816023577) (lf 60479716769830) (lf 66524816023577) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x179e29981770acd 0xbd422183c705b5 0x17ae150827c8bd3 0x17b6178829905d9) (w 0x17be220844f0ad5 0x173a2f8c04302a9 0xdc42a545f38806 0x9f22fac5dd0b96)) (q (w 0x7fc135437b86f6 0x17e61e483dc8bef 0xe722fdc44109b5 0xc2c13e45fd8572) (w 0x4c40b44305860a 0x17fe07b81528617 0x158a300c17504d5 0x94c2b0425b84b6))) (q (q (w 0xda41ee456184ae 0x18160db800a8c07 0xff2303c29d0829 0x9142c946098806) (w 0x94c134460b8b4a 0x18361e483da84a7 0x183e05680b10015 0x13fc13a84f10a19)) (q (w 0xecc183827c8c23 0xdd61ba837a8c27 0x2ee05e80090175 0x16f205ec30104f9) (w 0x69c0ef437b87a6 0x15dc1b485808c2b 0x7d42e746178af6 0x3b230cc57b0b36)))) (q (q (q (w 0x18762b7861b82fa 0x13ec0d584ed0a05 0x187e0c1856e89db 0x141c13a461d8c3a) (w 0x39427884fe8a0f 0x9d40e1850d09e3 0x13fe15d83a08387 0x2a286c0b70461)) (q (w 0x4c40b14621825e 0x1896098842a8c47 0x177a313c18b04e5 0x177a314c5b1061a) (w 0xe72315c56f0316 0x8ec2af462d8576 0x96413185628c5f 0x11a40a381628ac7))) (q (q (w 0x9aa318c30d0302 0xfa42e4463384b2 0x18de13181568c6b 0x11a423382a30829) (w 0x111c22085d28c73 0x3e40c181668c77 0x9040d6822c8c7b 0xa84153846a8c7f)) (q (w 0x174c225856a8c83 0x111421f85688ad7 0xda42b645698ad6 0x2240ee45658aca) (w 0x39c07582108ad7 0xab418d83a28adb 0x8760d3821c8ba7 0x11ac23382d50875))))) (q (q (q (q (w 0x191614582ee8c87 0x1742323c0f70af1 0x73411746498792 0x46c0ac464b838a) (w 0x135c09081588c9b 0x1494274464f89b2 0x13d6072800309ea 0x1672091c11d0246)) (q (w 0x16e22cec5d703ea 0x16ea2dcc49d093e 0x16e62dc85e10946 0x13a627584e90005) (w 0xbc41768299051d 0x17860cf81de89d7 0x772328c01d05dd 0x4ea329c4d903f2))) (q (q (w 0x8d413346558286 0x19540b34657845e 0xd241e0465582d2 0x7cc0fa854e8cb3) (w 0x19761f4841e8cb7 0x64c32fc24f04e5 0x198e07380e90cc3 0x12c2332c0f703b9)) (q (w 0xc2413e466783f2 0xb5c174843d0cd3 0xe8c1d08361064a 0xc4019842c86c3) (w 0x19b615c82f08cd7 0x10b4212814706c1 0xd8625183ef0572 0x19be016802f0859)))) (q (q (q (w 0x592338c1f504d5 0x69c0ec46738262 0x19de24e83ee8ceb 0x55233cc4a507dd) (w 0xcb41d1467b82ee 0x3dc0ab467d816a 0x1a0604281da8cff 0x23c1b1468383f2)) (q (w 0x69c0ed468586ea 0x193e07b864e8d0f 0x592344c0b5073d 0x592345c1450292) (w 0x814139468d821a 0x1a4618482ee8d1f 0x9a22dcc3e90b71 0x10041fc4693846a))) (q (q (w 0x143e292850e8d2b 0xf92292c3b10c25 0xae41d14613861a 0x1a6620084b28d2f) (w 0x67434dc0e904a1 0xa7c14e81188d3b 0x1a7e0fc85a2853f 0x9f2350c32b0745)) (q (w 0xecc1ce46a38766 0x1a9e14382e88d4b 0x10520cec0eb0339 0x1aa62328469022a) (w 0xdce1b9837704f9 0x9f2355c30d08d1 0x1ec1cf46ad8706 0xb3c1cf46af8466)))))) (q (q (q (q (q (w 0x1a8e1d886a28d63 0x194a22bc40308ad 0xc1c05e465381ee 0xc1e18682e8817b) (w 0x6860d081a509e9 0x9f224dc1d30935 0x100c22d46b3862a 0x6d60da823288b7)) (q (w 0xa3a308c61101c9 0x139c2d2429f853e 0x1ade15c82e88d6b 0xf62276c4ed01c9) (w 0x1ac41d146b9874a 0x1aee25183ee8d63 0xb0a35ec0a1043d 0x1afe1cf839d0066))) (q (q (w 0x10ea360c4e104cd 0x139426d46c385ae 0x1b1e05583908d8b 0xdfe1c2837f04f9) (w 0x12cc0b5840108d5 0x1ab21c2c1ff04d6 0xc4c35946ad86fa 0x11940a586c28d67)) (q (w 0xabc20f46c988d6 0x72c0e9822c8d97 0x21c1b583568397 0x1a3634681688d9b) (w 0x136a367c45109b5 0x2241ab46d18bde 0x1b5604583568da7 0x40236bc3ab07b1)))) (q (q (q (w 0xa0c1ab46d9821a 0x1b7622684da8db7 0x1a0236fc40307f1 0x51c216468184c2) (w 0x9408c46e1887a 0x46617982e8804b 0x1b8e176801905d1 0x1b8c14746e5861a)) (q (w 0x21c1ab46e785d2 0x1bae055838e8dd3 0xf92376c28306a5 0x147a377c2d705aa) (w 0x9d4248850b0a26 0x158e2b184da8de3 0x9f405e82b50dcd 0x1a9615b86a48de7))) (q (q (w 0xb72285c50b04e9 0x1a5423246f5808a 0x1bde02282de8d2b 0x1b1a37cc0b70745) (w 0xa0c1fc46c7898e 0xee01d80ca8df7 0x109c21280350581 0x1bf61d885fc8197)) (q (w 0x126a37fc1f304d5 0x984341449b869e 0x1c0e13081da8e03 0x1af2382c3c506ad) (w 0x139c1ec46bd84ba 0xf261e486cc89cf 0x1bda366c3c3071d 0xdac36946f787aa))))) (q (q (q (q (w 0xe27780028da7 0x392277c4f701c9 0x13ec07244f789f2 0x39627e80e489f3) (w 0x13ba13ac50904e9 0x148c27b44ef8a4e 0x13e628d84f889ef 0x142a13ac51b04e9)) (q (w 0x141400144fb8a26 0x13f608886068007 0x1b52282c3cf0d8d 0x9fc174450987a6) (w 0x39c20a846a8a17 0x1aa4289c43b0296 0x148e22384da8a37 0x1842293c2d708d1))) (q (q (w 0x4e2202c405080e 0xacc37344078062 0x1b1e04587028c0f 0xbbc174802f0589) (w 0x11ac0a5843a8dab 0xbe437a470788ca 0x1c261f484788deb 0xbba37dc4470df5)) (q (w 0xb140178005051e 0xdb404383548e17 0x1c3e0a3843c8e1b 0x2a370c6e10849) (w 0x123423c4711802e 0x1bb618f86ec8e27 0x27238ac27f0cd9 0x24c0054717804e)))) (q (q (q (w 0x112415782da8e33 0x1b8615c86e08e37 0x146238ec43908cd 0xa64232451989e2) (w 0xa8c233471f853a 0x65c235472188d2 0x1c9616882c28e47 0x1c9e21b82b70849)) (q (w 0x1ca605b82bf0741 0x8ba395c2f507b9 0x71c0dc472d8166 0x17a2397c2330462) (w 0x1e419a45e9855a 0xadc35287318742 0x10f2399c27b0766 0x1cd62168425025a))) (q (q (w 0xede1dc83b704f9 0x109421682d70e1d 0x13dc28081248773 0x1c3e17a83da824b) (w 0x9f239bc4370849 0x17aa1c0c3890702 0x11921c4c34d05a6 0x44c07645eb886e)) (q (w 0x1cc6398839c8e73 0x8b411880770371 0x1cf60e984988e77 0x11aa0ccc1430331) (w 0x1acc2f5473f85e6 0x1d06169827c8bd7 0x142a3a1c24304e5 0x9ec398450b855a))))))) (q (q (q (q (q (q (w 0xd4a3a2c6e10772 0xa6c3734747863e 0xd1c2fe474985d2 0x4de0a381368e97) (w 0xac6283850f0561 0x143e1a7834b0bf9 0xe823a2c2b90e89 0x1c4c25d474d876e)) (q (w 0x10b401682ec8e27 0xd343a5474f857a 0x1cde15a87368e97 0x1d4619780b50745) (w 0x19a23a9c2d108c9 0x102c38346698606 0x1a9a3aac27d0612 0xb4428947578612))) (q (q (w 0x1d663a987068a27 0x8ca289c5130d51 0xa24177475b836e 0x1d7e18f83548ebb) (w 0xb443544761810e 0xde41d987308ec7 0xf9c1fd47658d5a 0x1da609782308ecf)) (q (w 0x50416583430385 0x50606180c10212 0x8ca0e1c1ff0b01 0xeec13e42cb8262) (w 0x139a1a1c3e5077a 0x71c11943bd8756 0x11042bf44e78462 0x1db60c581628ed7)))) (q (q (q (w 0x8c23b7c18d02c9 0x11840b247718262 0x1dd609886250ee7 0x5a21a3c3470665) (w 0x1aa23bbc68d0206 0x1cdc18184370cee 0x1de600f81688e6f 0x1dee1d080790739)) (q (w 0x1df61be85eb0d59 0x12a23bfc18d02cd 0xb123c0c3ed0916 0x6c411642c5859a) (w 0x109c16882c08f07 0x127c20a4785885a 0x40a3c3c29d0dce 0x90407647898222))) (q (q (w 0x1dc116478b8486 0x154177478d8462 0xc24174478f8516 0x5a408d841e8f23) (w 0x39c0c086388f27 0x13340f982668f2b 0x71c12844cd89b2 0x133611d84cc89b3)) (q (w 0x1d023cbc0730015 0x1d061d183a10692 0xb1417747998532 0x1e6e097872e858b) (w 0x1e7617882ad083d 0x8c411982410371 0x1e8616b843c8f3f 0x4de21681370849))))) (q (q (q (q (w 0x1e66178879905d9 0x1bfa3d1c2b90859 0x63c3a146ff82ea 0x3dc1f483fa8f4b) (w 0x107c2e9847c8f4f 0x1ea60a6843c8ba7 0x1be419a83490741 0x1eb61a483348f57)) (q (w 0xbba348c2890d21 0x1ebe1848707053a 0xa3a3d8c19f0435 0x71c0dd47b3853a) (w 0x1ede14d828e8f6b 0xe601b803909e9 0x119227ac3e908f5 0xb4421647b98816))) (q (q (w 0x10c29747bb884e 0x3dc2bd452f809a 0x1efe271872a8f7b 0x155a3e0c08b06a9) (w 0x109a2abc5870142 0x13942ef47c38872 0xf9406283be8f8b 0x109c3d482308f8f)) (q (w 0x1342ca47a98f76 0x1f2e25285e28f93 0x60c30d47cd8b06 0x58c01587108c37) (w 0xc7c366471182ca 0x8c43c687108f9f 0xe5c1a483368fa3 0x78e0f1822c866f)))) (q (q (q (w 0x3b23e9c1e502c5 0x1f5e0f187d58252 0x1f660b181e10455 0xe8a3edc3690b2d) (w 0x96c2c247dd80f6 0x1f7e141859684b7 0x58a3f0c1cd0459 0x78a087c113021e)) (q (w 0x13543e741e3828e 0xcce1a483328fc7 0x19560b4812b0ca9 0x1f96094868b0461) (w 0x157a3f0c1c50fc1 0xeac3f147e78756 0x96e2b0825a8fc7 0xb0a2b0c6b308d5))) (q (q (w 0x3b2161c3a30d62 0x1552358c20d041e 0x6e411746d78dae 0x1f9c2e347e98c96) (w 0x15d23f5c3d90fcf 0x4c43c247ed8506 0x1fbe098842c8f0b 0x1fc613b8279077d)) (q (w 0x190a3f9c7e70ba1 0xcca3fac1630262 0xcce24584a3072e 0xe5e00a801b02cd) (w 0xf923fbc12b0f85 0xa0430847f98d66 0x1846059839e8503 0xbb23fdc2b905d9)))))) (q (q (q (q (q (w 0x1792187c30f00ae 0x17423fec5d109be 0x15942b346b58d6a 0x16441b6853c8acb) (w 0x1ffe0a686388acf 0x151e1b4836d0a8d 0x151c2a7836b0b9d 0x16cc1b885428a8f)) (q (w 0x200614183fc8a9f 0x151e2a3854f0b75 0x168a016c02d02c5 0x153e25084a70fb6) (w 0x14ba016c02d02cd 0x59a2ddc30d0632 0x1eba08ac1150222 0x103432147af84ee))) (q (q (w 0x3b409487d88fb7 0x1f6613982050402 0x200e1d2839f0fe5 0x20162bf82f50ae9) (w 0xcda403c34f0e79 0x7c081433780f2 0x1f061e987c09013 0x1bb2405c3cb0ebd)) (q (w 0x138c38746ed879a 0x1b4e1e286d28e1f 0x1f6a37fc2550dfd 0x9dc30347db81ce) (w 0x1bd61ea86f48c0f 0xe4a386c3d30e19 0xf3c3b0480d8796 0x203e12b81548ec3)))) (q (q (q (w 0xf721e9c3d30dd1 0xf4436d46e989be 0x1d961be87648db7 0xe12300c2570c01) (w 0xf1c3df438589c2 0x20461e183d88f7f 0x1c3a1e5c3cb0e8d 0xf0c1de43c7878e)) (q (w 0xf0e004879a877b 0x1b2a37fc4e50dfd 0x110c37a44498892 0x139627286008d97) (w 0xc3a300c25909b5 0x110436f430f8572 0x1bd615c87988dbf 0x1e22387c56d04e5))) (q (q (w 0xbdc29b4747803e 0x51c09d479b8b62 0x205621180351027 0x204e0b1802d1025) (w 0x3b240bc20104e5 0x1fe240cc2050402 0x207635b881b8fe2 0x16c240fc2770875)) (q (w 0x3a408048218506 0x7ac25287b49047 0x10523dac007002a 0xab4406481f903e) (w 0xc4388482585da 0x20062018800904f 0x2032414c4030bc9 0x16c328482b863e))))) (q (q (q (q (w 0x109c3dd843c8ca3 0x1415e84ea905b 0x16fc40585b2905f 0xd7c17448318b9a) (w 0x146c28986ef0dce 0x37402f830d08d2 0x2e2419c0070316 0x1bb42e3483580e2)) (q (w 0x1f342de85b1106f 0x3842a380570586 0x1fd43ed840f1066 0x8cc31e80f90262) (w 0x90c120824501da 0x24130818b0fb2 0x1f6609581628f9b 0x1f34419c25d0b25))) (q (q (w 0x1c40398075012a 0x9842c14095811a 0xb204ac0950f9b 0x62c1cb800b03d2) (w 0x2561308583012a 0x20e6188830d01c1 0x8b241dc02b00bd 0x58c313883d83c2)) (q (w 0x3e43c5818b0f9a 0x20fe3e6818b02c6 0x88c3c580f903d5 0x20fc09488190c4e) (w 0x25641987cd012a 0x206623482e50849 0x8ba41fc071045d 0x904075863f080e)))) (q (q (q (w 0x1c408081ea880f 0x98c2b74101800e 0x1a3a04ac0951083 0x1a64235468f8326) (w 0xc340f184688d33 0x58641e816083c7 0x3b40be81290fa5 0x1f4e4208201040a)) (q (w 0x1d0a41ec1ad01d9 0x60c139484182fa 0xcc05c4843841e 0x1d22422c78d0462) (w 0x1f74117484787c6 0x4c43e847dd816a 0x212e15f86f89093 0x8cc41e82490461))) (q (q (w 0x91c0d6822a8493 0x213e0298168909b 0x214612280ad0455 0x2112429c54707b1) (w 0x2c442648458732 0x21560388232909b 0x215e416814b084d 0xe8a40fc81f0c85)) (q (w 0x64c3554859855a 0x19bc172805e8d57 0x2d4388485b885a 0x217e15c86e690bb) (w 0x201e40383df0975 0x3b22b5c1f90ad5 0x1e32430c7e1021e 0x3dc2ba48638252)))))))) (q (q (q (q (q (q (q (w 0x87e12e821e90cb 0x1562225c44b0f4d 0xfa437d45598142 0x13d60d384f48df7) (w 0x8723d3c0430c6d 0xa0c1e4421d8982 0x21a637685be90cf 0x19d22acc0ab0ab1)) (q (w 0x1632435c25f01ee 0x150a2c6c4c1097a 0x19d22a1c08b010a 0x21c2c4467584ba) (w 0x21c2bb486d8a7a 0x18da2a1c5430a76 0xdb43b0457781ee 0x21c607b858090df))) (q (q (w 0xb82439c3d505c1 0xb862278283009a 0x54a43ac08b03b9 0xa0c43941538236) (w 0x13431b4877809a 0x113c26d487988a2 0x21f60b9863290f7 0x21fe141844d05bd)) (q (w 0x10b2440c0fb02cd 0x4d42864883857e 0x221615c877a8a1b 0x221e02d80ff02cd) (w 0x1b92371c2b90dc5 0x60407648898572 0x136a446c1871117 0xad4215488f84ba)))) (q (q (q (w 0xadc2154891886e 0xc043034893886e 0x16d622385b4912b 0x189a44bc29908d5) (w 0x11aa0e2c1c7038a 0x40a152c2a9054a 0x5940b182a9802e 0x1e2600b87889133)) (q (w 0x158219ec33d0925 0x97410e44938816 0xffc14a8408843b 0xb5c13e440987f6) (w 0x86a16bc4690c82 0x56210dc1a704ba 0xcf423e489b809a 0x9743d8433d88f6))) (q (q (w 0xb5e1a682d688f7 0xcce24580790665 0x19ea1a6c30d08d5 0xc43cc467b8086) (w 0x10aa3d8c42d0cde 0x1cfa0a1c1430296 0xd04248414b82d6 0x10d2248c4af0966)) (q (w 0x9742fd44358a32 0x14661bf83e4895f 0x203a39fc40f04f9 0xfcc23e4047808e) (w 0x203e09887da87e7 0x4c411884d90465 0x213e098884e89b3 0x5a244ec1ad04a1))))) (q (q (q (q (w 0x1e6c301489f80b6 0x178a450c5e50c07 0x11aa25fc5c7097e 0x228e188840d032a) (w 0x2296094817f02c9 0x70e32d81c30a75 0x196e32d869f0a7d 0x1f0a34fc3510a85)) (q (w 0x1d842f148a7825a 0xe142ef48a98b8e 0x22b6045880a9157 0x1b1a33fc44f0cfd) (w 0x65407648af83ea 0xeac40841918322 0x11e0b98046832b 0x14d629a81f50a51))) (q (q (w 0x1c9601a84230e49 0x204600280070171 0x2fe0028007017d 0x1762458c4c70b8d) (w 0x16ba459c5c70986 0x9a245ac57503ea 0x53432148b784ae 0x178411648b988ce)) (q (w 0x22ee25e85d88bc3 0x1c1614183690e09 0x164a3cdc79b07b9 0x138c2ef48bd898a) (w 0x22c64588592917f 0x164c460c4c10bc5 0x231615f800a9187 0x231e2bc84c70ae1)))) (q (q (q (w 0x2326139819701c1 0x232e2a083710b5d 0xdc62a883710bc9 0x23362d8872b0bbd) (w 0x233e2a8836b0b79 0x17d2468c83908d1 0xf641ed88cb05ea 0x1fcc42943db87ae)) (q (w 0x232e15c81368beb 0xf4a469c26309b5 0x230443d48d59042 0x23061318593094a) (w 0x4dc46bc66f105d 0xdac46a41378572 0x90439688c886d7 0x10e441e80ed0402))) (q (q (w 0x178a396c2b9084a 0x236e26d88d99176 0xf5c33c872d089e 0x1294460836b0136) (w 0x19e43a2472d84c6 0x23742b488da91bb 0x53c1b5872d11b7 0x1cb6252835104c6)) (q (w 0x176a46ec4bf10f5 0x23723afc5c30ebe 0x1cb613184a50e5a 0xe841d184890771) (w 0x22f645e85d891bf 0x103c42f85130dcd 0x91441c80e10e46 0x8140c982730942)))))) (q (q (q (q (q (w 0xd4404d83d711b6 0x53c252836b11ba 0xdae460872d04c6 0x171a396c1930fb5) (w 0x23762c988db8156 0x176224cc34f0931 0x16f2090c5930242 0x101a1b5c36b094e)) (q (w 0x4d42164407835a 0x238e46184da91c3 0x234a1b5c36b0aa1 0x17bc46948e5889e) (w 0x1792474c14f11cf 0x1eb442548eb8942 0x23b625f88d90e52 0x554477c0430a6d))) (q (q (w 0x18fc40b811b02d6 0x1e9413180ed0482 0xdac10380d71182 0xbfc2ef48f1889e) (w 0x16f2479c3dd0a6e 0x23de47988f586d2 0x239e0a788f111cd 0x3b447cc24104e5)) (q (w 0x4b442b419b8336 0x35c0cd47438e86 0x23c447388d90e86 0xdac10388c1029e) (w 0xe8a0cdc4a507de 0x10b411383a10cb2 0x180c2de46598572 0x12fc46c87270cb2)))) (q (q (q (w 0xf5c0c9827311ca 0x230410380cd11d6 0x35c25384a507de 0x1cc20cdc36b0336) (w 0xee613d82b70772 0x129c06b819b11ed 0x19820cdc36b11d6 0x75c34f436b81ce)) (q (w 0x88612e822083af 0x1c6a301c3d110fd 0x130c22443cd879a 0x130e00b87b48893) (w 0xb8232cc073107d 0x137422b42e187a2 0x115e00488ec87a3 0x124a03bc0770201))) (q (q (w 0x97c33f410184f2 0x95612a86708927 0x77a330c3d50d9d 0x2114118467184be) (w 0xf161e288a08cff 0x21d234fc4470cb9 0x97434346cf84c2 0xf4622083d08d0f)) (q (w 0x95222bc4571185 0x98c330425589c2 0xee639383b88cc3 0x3b225ec4bd0d3d) (w 0xbfc29b463f8c7e 0x1c6e0a380ec8d3f 0x17423a1c8690b51 0x23542a8419b8336))))) (q (q (q (q (w 0x12fc46c87450f6b 0x20fe33c85bd11d2 0x16f4422c36d0aa1 0x20fe2f2883f10d3) (w 0x1ada43ac30d0d6d 0x21d4410487f84fe 0x23642a883d304fe 0x20fc22788d3097e)) (q (w 0x36c2f285bd108a 0x14c20cdc4a50336 0x66a295c52b098e 0x159c2c4419b8942) (w 0x71c41181ea8a63 0x159e0d98850838f 0x171a2c4c8290965 0xbe430148239016))) (q (q (w 0x21460a6882c907f 0xf6c2d987430b99 0x15c03a82c31006 0xf6e07085470132) (w 0xf6c2d9c08d0015 0x91411381eb072e 0xb40b1813b0446 0x39c2b780f90c7a)) (q (w 0x8140cd861f04e6 0x211441185e287b7 0x18ec46c865c8b9b 0xe8c15685e30bb2) (w 0x1d42f285bd0b9a 0x7ac04183970132 0x58c08d8223044e 0x354127856f01f2)))) (q (q (q (w 0x187c13983db01b6 0x81407380e90336 0x3a40cd861c87b7 0xf7434f875e8b9b) (w 0x11ec0f547439062 0x16f43a1808310da 0x1d142a388c3046a 0x130c06680d100be)) (q (w 0xb408d8131049e 0x15bc07c816702c6 0x81413980e701d2 0x3e4311447b87de) (w 0x354127856f0c47 0x39c074819b08f6 0x8142e6827307b6 0x11ee0d9800a87b7))) (q (q (w 0x177a2e6c8f70ba1 0x6242e645898b12 0x17940cd856f04e6 0x1d7e2a388f28e87) (w 0x58402780530015 0x804076812910c6 0x23643af84db1066 0x174410382710c76)) (q (w 0x66c2b783db0e86 0x586098863e809f 0x18fe220844d0b59 0x17342c884af0bb9) (w 0x5f40c481611186 0x1d14466418984e6 0x17443af80d10bea 0x624103854707de))))))) (q (q (q (q (q (q (w 0x66c2b7804f07b6 0x2e403881ea809f 0x8b4117815b025e 0x1944179845a8313) (w 0x116c36d85b088b7 0x116e2de80830c76 0xfa436d879d0b59 0x236422d85db0b6e)) (q (w 0x176400e80830c76 0x2d40f5809910d2 0x8bc08d815b02ba 0x5ac41e8189045a) (w 0x15bc3e982731082 0x18ec26d40998336 0xf6c04c818991b2 0x179402780db01aa))) (q (q (w 0x23644478592809f 0x13e02780998c76 0x15bc0b0817d1091 0x116e46185fa82c3) (w 0x164c12e84af8bbe 0xf6c0cd804f02c2 0x2663c58098809f 0x58612e878b0b25)) (q (w 0x16de12181311059 0x2642db8161095d 0xf6c0cd856f07de 0x974471404f809e) (w 0x1a434c40998b26 0x7b410080ed114a 0x15bc07088c90316 0x151c027868f0336)))) (q (q (q (w 0x189c2b741618bca 0x8aa103c20707b7 0x5840f085670e22 0x18e4076814702c6) (w 0x15bc313818b0402 0x66c02782070d1e 0xbcc1ee85d082c3 0x786259840108d6)) (q (w 0x1762115c4470ba9 0x148c2eb44af888e 0x3b421c809503c2 0x62c0f682010c72) (w 0x584461856f0c4e 0x13c10385470d1e 0x12bc26d41618336 0x188c103c8d903c3))) (q (q (w 0x66c2b780950f16 0x2560b0826f009e 0x16c2291c81f0c71 0x1e6c2e84567889a) (w 0x9fc35b88208b6f 0x17e41e485c705e6 0x16f42af8551032a 0x18e40a685230ba2)) (q (w 0x254331854704de 0x656027816104da 0xba422e83090049 0x4ec14f88190846) (w 0x58c01684c300be 0x93407680f90c7a 0x9bc0ca80d10496 0x66c04a856f07de))))) (q (q (q (q (w 0x96027816104da 0xb40f584c30b65 0x108c27540d182ce 0x9e4198413b82ca) (w 0x2ec235807d082a 0x23421682b905ca 0x57c02c800b07de 0x34407f85b70276)) (q (w 0x53412781d10a46 0xa9401340bb8c72 0x4ec0f4809c8277 0x2ec1b280d101fe) (w 0x53412781c503a2 0x35c06686630c72 0x9bc04a856f004a 0x13c0cd816104da))) (q (q (w 0x189c40b87d6804b 0x144a04ac18b0d1e 0xa7c02f83071072 0x103c11181eb072e) (w 0x18f43218163005a 0x90c3c5862301f2 0x36c06a809504da 0x1e5204ac18b01ba)) (q (w 0x3b40f28163028e 0x62c3478627102e 0x2ee027819b0ade 0x20e4068c7b308d5) (w 0x108c261805f060e 0x4ee0b18167005a 0x1adc13c86411035 0x20e423584fd082a)))) (q (q (q (w 0x6563da85bc82c3 0x7a62ae86bd0b21 0x1544125c36d0329 0x230c08d81e90b7a) (w 0x594337805e83d3 0x4ec07f816103d2 0xfbc31c814d0a46 0x2ec11a826d0cc6)) (q (w 0x3742b7818b012a 0x13c01280d501b6 0xbf427d40258336 0x25647a85d0809f) (w 0x148a012c4a50049 0x62c31386630ffe 0x4ee223855a8177 0x13a0b0c4470b81))) (q (q (w 0x574176404f85f6 0xcac1ce419b8856 0x93643d856e83d3 0x9b6074820506d5) (w 0x163a012c4a70049 0x13042c8429f8882 0xbee22085dc854b 0x162217ec69f07b9)) (q (w 0x7fc272430986e2 0xdae0ff85508663 0x941b8c2590b49 0x16941b58308872f) (w 0xdae05b800a8613 0x177a184c0250611 0x2c43f543c98882 0x153c12b85648163)))))) (q (q (q (q (q (w 0x1b12215c3d7094e 0x1a4c117445788ae 0x6cc36884bf016a 0x129c2f784570016) (w 0x15bc01285a502ea 0x1ea20bac5df072e 0xfbc09781890cd6 0xbbc13f86088313)) (q (w 0x16c40f5805701de 0xbf439581ed05e6 0x2340d985890dd2 0xe5c0ba81890016) (w 0x5d62ef84410612 0x6261eb84a70129 0x16120bac4a502ea 0x116c17ec25d04b2))) (q (q (w 0x12942ef802502ea 0xc2623d822e82eb 0x8ca22bc1331105 0x1176098845b8366) (w 0x170a261c4c10b0d 0x17f2272c58f098e 0xa6414644fd8d72 0x5d60ba85e48a9f)) (q (w 0x22721b5c0b506d5 0x4d411982310f86 0x155405187e28ab7 0x155612c85a10b2e) (w 0xeac05187cf0b69 0x155426d822b0276 0x12941f780250ab6 0x169425786008277)))) (q (q (q (w 0x113c2b143ab804a 0x61c0b2455b8ade 0x1f0c42680ed0ab6 0x4ec1d581350cde) (w 0x12941f78175004a 0x9640b084da8277 0x235c36e85a682c3 0x4ec2cc825902c2)) (q (w 0x129c01284a507de 0x58632581c68277 0x1b5c0e3c2570add 0x158c0e3860a8ac7) (w 0x84c012842b0612 0x15bc227813b09b6 0x56e0ad8522838f 0xeac215c45d0015))) (q (q (w 0x4ee2e3813b038e 0x16417687730851 0x1d8a0e3c133057a 0xeae36a82e904ee) (w 0xe4c1ee82ad0231 0xf2c18f827f0156 0xda408cc44d0b62 0x16f417e84db0b26)) (q (w 0x129c2f1813b004a 0x3e40b1413b894a 0x4ec2e34429830e 0x158e25284be8277) (w 0x1da4184413b8276 0x10ac15f87aa8acb 0x942d2445d88ba 0x8cc0f381688b0b))))) (q (q (q (q (w 0x243d5802f006a 0x7ac07c815a806b 0x1b0411981ed0252 0xe7c00581b300ea) (w 0x159411a81750b0a 0x93401a86b90276 0x156a01ac13b072e 0x4ec012803508ba)) (q (w 0x220a01ac189094e 0x93207cc42b0262 0x56e012803504b6 0x47c13381fd0869) (w 0x107c20d848f042a 0xc6c156847908fa 0xe94164839f0742 0x17641ec83dd07d2))) (q (q (w 0x20cc2f18593095e 0x344174411f88a6 0x5741a4832d0cd2 0xe8c21683a10016) (w 0x16c415c81c70f32 0x47c12c84db089a 0xd40ad85a507de 0x62401281750276)) (q (w 0x3463ef8594806b 0x7aa01ac4a50069 0x9f439086d90226 0x5840a2842301da) (w 0x6cc03a83290466 0xe8439483090016 0x236439388c3073e 0x324128411f87de)))) (q (q (q (w 0x8cc0a2807d02c2 0x234429407d8366 0xc24253800b00fa 0xe9446188d91096) (w 0x5d409d8035023e 0x208203ec02507ae 0xda41a9827f0f22 0xf043a684a70b7a)) (q (w 0x1f418d83950692 0x236439383d7023e 0xfbc09d8175006a 0x4ec46188d901f2) (w 0x11aa01ac3ef006a 0x129401a407d830e 0x23633482e8806b 0x1662064c0ad0fd5))) (q (q (w 0xd207cc2590aaa 0x2b407c40b18162 0x129c46c81e10016 0x62401a80250162) (w 0x2c441982068163 0x236417e81e08163 0xd401280b106d6 0x19ac064800a8163)) (q (w 0xf5c253809507de 0x2a064c0350162 0x19ac06480f9816a 0x32605883ef006a) (w 0x230c2c981190bc5 0x3242e380990b7a 0x16c204cc189094e 0x1e4471844d09fa))))))))) (q (q (q (q (q (q (q (q (w 0xfbc33582fd0016 0x2c406480990312 0x16aa01ac035004a 0x13aa04cc447089a) (w 0xd2019c0330056 0xb941604035894a 0x32618f87088163 0x197208cc0570edd)) (q (w 0xd42f2411f855a 0x56e15986ac8277 0x78a0bac1cd03d5 0x19220c4c243031e) (w 0x129c1bd41c786e6 0x78e1e785c683c3 0x16c20f3c12f0465 0x2dc3d5420787aa))) (q (q (w 0x8c15542158012 0xb4439840238822 0xa9c3ac424d84f6 0x96e3a482b90a26) (w 0x1a22153c29d0519 0x5cc45b42c1865a 0xdcc1ae86a48593 0xca6159837285fb)) (q (w 0xba21aec2b3038d 0x81c1ae839d06b6 0xd6e1bd864907ca 0x15ba1aec1e10b05) (w 0x15441f486530f26 0x178c26984d70bb2 0x78404b801b06ba 0x1c438c85e50106)))) (q (q (q (w 0xab417282e306c6 0x71c316839f073a 0x81c324835b0602 0x25e19280bc80e3) (w 0x81c324835b00e2 0x25e04b85fc80e3 0xd6c04b849f00e1 0x852038c649040e)) (q (w 0x1c41bd40978576 0x1aa421b837280e3 0x78a0e3c61306ee 0x1c61bd84a300e2) (w 0x2ea10ac3df0c91 0x37402e86270f16 0x2ee1da86c9081e 0x1c2180c49f0bc9))) (q (q (w 0x9c42914215842a 0x19240f080bb0ada 0x13342c940bb80e2 0x5340a382310abe) (w 0x37c03384690a46 0xed42a880bb0b4a 0x1c41d883b304fa 0x1a1400540bb8c92)) (q (w 0x127c1ae80bb028f 0x1adc3ac840f0732 0xe541b182ef002a 0x1d5c15d8215050e) (w 0x1c41d883b304fa 0x197a05dc2070c92 0x107c08d8233021e 0x60c2f185d907d2))))) (q (q (q (q (w 0x17401180e901ce 0xed426984d701ba 0x15ba011c64900e2 0x8c42c985d90c9e) (w 0x3a407382510272 0x15c03282ab0822 0x9f41da802301be 0xab432483b10766)) (q (w 0x1e5c01f80710732 0xba415d82ef002a 0xd8c00a814706ba 0xba41ca82bb05de) (w 0x1b841d8827d050e 0x81c24f80bb0d76 0x1c432483b3042a 0x149410340238946))) (q (q (w 0x8e01180710c92 0xdea032c15d00b9 0x19421640238046 0x8c0f140658e9e) (w 0x1c619682c28047 0x9aa05dc39507c9 0x4bc3bb410f8386 0x51e16a84248273)) (q (w 0x15ca0f0c02309b5 0x13742ef41e38cb6 0x8564098468840f 0xf6216ac0230dd5) (w 0xb4c293435b8046 0x81e10385e485a7 0xd762d382f50b85 0xb521bbc023071d)))) (q (q (q (w 0x13842d242d5898e 0x6c43ea437b8bca 0xe321c7c231045e 0x124c2b9438d8046) (w 0x1f142d243958f92 0x5ac11a87d0872f 0x8c43d43c184ce 0xf5645f85d0879f)) (q (w 0xd4a1e0c3c104d5 0x8c1c843538046 0xd5e01183568723 0xd521acc02306b1) (w 0x8c1c943558046 0xb7601182dc8727 0xb6a16fc02305bd 0x8c37442db8046))) (q (q (w 0x96011802487b3 0x4ea01ac0230069 0xb4438540238046 0x4ee18684690dce) (w 0xc3435684b70ea5 0xc340ad874887bb 0x2241ab415b86f2 0x106e07b86708823)) (q (w 0x15ba21ac31b06b1 0xfc2dd80ef02ce 0xbcc265860307fa 0x12742f1445d8506) (w 0x6400782aa891f 0x1fe424b80ec8927 0x160a266c18f0326 0x132c31b84d381ee)))))) (q (q (q (q (q (w 0x1b9403244d78a5e 0x1b2426b82b90ff6 0x19dc25d84cd07c2 0x15bc139816b01ba) (w 0xf92032c4a10c4e 0x102c23183e18d46 0x1a8a032c27300ca 0xb72266c26f0202)) (q (w 0xab429785b10996 0x103425d834b073a 0x16c216ec7a501da 0x119c1a5c40108ba) (w 0xb742de824f029a 0xf94179849f04de 0x35406e84cd0ff2 0xd2c2de42dd80ca))) (q (q (w 0x9bc16e84970976 0x13341f287f9093e 0x100422e42dd80ca 0x1a2c07684970976) (w 0x16f43318603007e 0x15bc17987f901aa 0x127c26683e505ba 0x17a1a5c06504de)) (q (w 0x1fd4339872901f6 0x21043c5840d0fb6 0x155c10e858688bb 0x15bc22e834b0aea) (w 0x35411a84a105ba 0x194266826f01ba 0x1942668613091e 0x119412686ac80cb)))) (q (q (q (w 0x19425b83e307be 0x19624f848f08de 0x16ec16ec6030b61 0x9c423582f3069a) (w 0xd2e24f85bd0972 0xaa63b682a902c9 0x1c6c154834b0add 0x83c250827108ce)) (q (w 0x19603284b9041a 0x119a154c2830821 0x1df425d434b8972 0x58c3c4816487bf) (w 0x19603285c688bb 0xe94266c2ad0719 0x9fc4108613060e 0xc7c405835906ca))) (q (q (w 0x154226bc48f0992 0x36c03284d7010e 0x1c4a032c49f0b7a 0xc7c3b083e906ca) (w 0x171c2a885bd0bb2 0x226408883ef105a 0x135e0b184c90d62 0x201c42e86af0f3d)) (q (w 0x135c13988990222 0x58c03280db0d62 0x3ac121873a89af 0x70414044d789ae) (w 0xd641d683450866 0xddc20e847908fa 0xc7c051810507d2 0x16f42ef85d901da))))) (q (q (q (q (w 0x9cc12085c70abe 0x150c26584c90d62 0x7041a08280868b 0xd641aa84310866) (w 0x132420e847908fa 0x107a140c3e90996 0xfa4140831b10b2 0x177c2ec80ed020a)) (q (w 0xd1426584c90b7a 0x1ac41398241044e 0x135c08d81310252 0x36c2a1806501aa) (w 0x11430142818bc6 0xa0624e82808683 0x16f42e380c90bb1 0x1bc0ea848d0bc6))) (q (q (w 0x8b4098812f0172 0xd62064c4c9045e 0xc7c23e81df07ea 0x178c2de85830b8e) (w 0x7562a184cf0992 0x3b40ea819f0191 0x13c02080628193 0x147c29080030072)) (q (w 0x11f419e831d0642 0x1b1c00581f7001a 0x174a006c4c9016e 0x8c408d84cb0992) (w 0x5ac0cf81af001a 0x360de85830bc6 0xfe413f82f11041 0x107c20e82ad08aa)))) (q (q (q (w 0x34116811b02ba 0x178c26584c907d2 0x17640988856801b 0x154429b85bd001a) (w 0x354076862b0abe 0x9bc06d814f01ba 0x12ac064818302fa 0x9c403280db01aa)) (q (w 0x12740c1817d04de 0x922006c6770502 0x12fc0f040398166 0x13e25080248083) (w 0x21ca031c009104d 0x8ac0f040c9809a 0x2c616680b083ab 0x8ae150829b0d6d))) (q (q (w 0x92613184450cf5 0x20fa138c0ff0615 0x1640054045808a 0x6cc42a4281913e) (w 0xa6e16282f08367 0x1dda150c2f905bd 0xc7c1c642c58262 0x109c21c87a885bf)) (q (w 0xdec1ee839685f3 0xe0c1bc86e70d6a 0x1ad41bd86ad0626 0x1d942e3431d872e) (w 0xd94247846f0dda 0xc742d883790b7a 0x1a52190c6b506f6 0x123c26585d907d2))))))) (q (q (q (q (q (q (w 0xc4c19082d11042 0xde42de83970d5a 0xb4618e86b506f6 0x16c41688733106d) (w 0xd94247846f063a 0xdec35683790b7a 0x11bc3b242d18d6a 0x44c24c83de863b)) (q (w 0x5740cc411381d2 0x1fec0ccc42d00ce 0x66417643218572 0x132418f83a5099a) (w 0x1b2408983210b8e 0x11bc30983ef069a 0xb44186837b091e 0xb7a0ccc6b5072e))) (q (q (w 0x1a8c37385c7055a 0x184c1d281990816 0xe5c24784c9061a 0x16f416886b506f6) (w 0xb7e04583588333 0xd1625083218b06 0xc7c0cc85b10506 0xdec24785bd0b8e)) (q (w 0x16c4141843486ef 0x12842c1808b0332 0x8821d6c5bd06f6 0x46c1d683a3013e) (w 0x69c1f784c9085a 0xddc25085830b26 0xeb61bd848f08de 0x40c00888090555)))) (q (q (q (w 0x15bc07b88788557 0x108c1d643dd82d6 0xaac1ee81690616 0x40425081130b06) (w 0xddc351840b0f72 0x11bc1f281990b62 0xe5c16886b5091e 0x1bec2ec411386f6)) (q (w 0x16c42de86c90802 0x1ad424783e50332 0xaae1bd839705a2 0x404249806700bd) (w 0xddc351866f0816 0xf941f782ab0226 0xdec1cb848f08de 0x19e0cc82d10d6a))) (q (q (w 0x6642d886030b79 0x406033803f05e6 0x118c076849707bd 0x15bc0b387f7030e) (w 0x77c0f680ef01ee 0x1acc26781a70d0e 0x11bc1f7810100ce 0x160c0458397091e)) (q (w 0x16f435a837b0942 0xab43ba856e8227 0x132c30182db0a5e 0xbcc0cc85b10b7a) (w 0x164c35a83970632 0x40608080670226 0x16c4089c2830b79 0x171a080c1010332))))) (q (q (q (q (w 0xc6c1a242ab879a 0x16f41bd86a30d7e 0x19c18a83130332 0xaac08086b5072e) (w 0x19c17981990b62 0x16f414181010bb2 0x1bda033c1990b62 0x127c03341018996)) (q (w 0x1f8439d406786f6 0xaae33b84268333 0x132418f80a51019 0xb4614e86d4814b) (w 0xb6e24586790f01 0x11aa0f1c1c303c5 0x2ac1c943138816 0xc6603381e0862b))) (q (q (w 0x32a1a2c4470b91 0xf02065c425059a 0x6418542cd8262 0xdee0fa86ce86ef) (w 0x13a1cbc8b50b29 0x18321d6c4a1040e 0x5f43e843c185fe 0x9ca121c1290486)) (q (w 0x106412443cd841a 0x5dc21f81e108b2 0xf7e222863687bb 0x1b021fcc07b0371) (w 0x1b0c126441983ea 0x4c4291424d8876 0x10c622785fe883b 0x18e0b2806300bd)))) (q (q (q (w 0xb42219c6410829 0xd7c1d542d184ee 0x1b9c167870a86bf 0x10d631d81e0859f) (w 0x10e6117849b073d 0x10fe24e848108fe 0x1042222c4b904e5 0xda41ad441186da)) (q (w 0xaf4099842c88ab 0xaf615c87b08267 0x4c40b2810d0615 0x7ce0f98680821b) (w 0xb5a058c02f0161 0x222c0b142d78712 0x7821c4c1ad0852 0x95c2d244598bde))) (q (q (w 0x109a12bc06703c2 0x2640f044638262 0x9dc39b4479917a 0xce002803288fb) (w 0x133c1b8804f0f99 0xf7a23fc1e106e3 0x15321efc5cb0bce 0x14f429c8545014a)) (q (w 0x171a052c5bd07a6 0x15641d283918722 0x2941b285310c26 0x144c15c80db01aa) (w 0xbbc13f88c30512 0x1ff418682ed055a 0x35415c83be814b 0x184c13b82790f5e)))))) (q (q (q (q (q (w 0xbb405287b7051e 0x2963fe830d05de 0x1edc14787f10c25 0x15641c840198032) (w 0xa2646183a50b26 0xd942de88a90aa1 0xba415682890c26 0x35406d830d0032)) (q (w 0x48408f40198ffa 0x1b2414e82e90bb2 0x4dc3fe830d0996 0x6412d86130d46) (w 0x178c18688c30ade 0x19e402780a50ffa 0xeb425384a50942 0x13e3fe804e8033))) (q (q (w 0x642d840a58942 0x3b40f286308033 0x943fe8201040a 0x15c177411f8412) (w 0x190414e881c826f 0xd34250841504f2 0x128429141e5861a 0x11a40a6826d03ca)) (q (w 0x189c052830d01aa 0x640c585b1023e 0x1fec2974019875a 0x55405c803f0b76) (w 0x5ac01880770236 0x1a3c139822f045a 0x217c2e340778ade 0xd341b6840f0ec2)))) (q (q (q (w 0x16c431485510b7a 0x114c137878b0bca 0x641d684a701b6 0x20f403b411f8942) (w 0x132c2f1811f0d1e 0x35406e84a1004a 0xdc400c87a5014a 0x93409d4025875a)) (q (w 0xd3446884a7081e 0x36c07681930b62 0x1de1d680a501aa 0x643d28025080e) (w 0x188c03b4025875a 0x62c31382410f16 0xeb400c87a5004a 0x8040c480ec804b))) (q (q (w 0x29401285b1040a 0x6625283ad0032 0x1582012c22710b9 0x129c04b40778e7e) (w 0x29626482c8812f 0x7aa08fc40d08d5 0x3f604880fd0416 0x23620c4c4a511b1)) (q (w 0x9ec2f541e5893a 0x19603280668403 0x10c2102c6b100cd 0x138c1e0420984be) (w 0x8be15182d08417 0xa82064c4510191 0x137c01a424d8886 0x5561318154806b))))) (q (q (q (q (w 0x71a12dc26302b1 0x9840ee41c7861a 0x98613185f084bf 0xd7a006c00d00cd) (w 0x19c1344263893e 0x81a12cc25904ca 0x12ac01a4269840a 0x9b609882f8806b)) (q (w 0xd62137c4a30b79 0x6ac248806d07e2 0x41c27c85030a3a 0x16f404586cf0d8e) (w 0x99c09f823f0946 0x7942f281f504d6 0x13242d2855f0b06 0x2364237818909aa))) (q (q (w 0x22cc45e80b30426 0x4fe06d8550820f 0x17941a8809506da 0x1b41f881de8357) (w 0xcec13a85110646 0x79614a835b075e 0x15440f280db0ba1 0x123425684b103f2)) (q (w 0xd541ab831b05b6 0x135426485e50356 0x41c1c588d908de 0x2cc2af83510116) (w 0x236424e88b3117a 0x236421c82da820f 0x195a0d5c8b3117a 0x135426485a503ea)))) (q (q (q (w 0x1c342a841e581b6 0xd443e0809503ca 0x22f42f281ab0636 0x6242c1810706a2) (w 0x6ae0b58258820f 0x41e46c849d020d 0x122a0f2c17304c1 0xa0c16f423f887e)) (q (w 0x9d602d888084c3 0x9ba144c4c90ccd 0x16ba083c8d9020e 0x2dc0f3426f84c2) (w 0xa3e182878e83cf 0x1544253824b0b79 0x13c00c82d901b6 0x17e200cc4a10bca))) (q (q (w 0x432027c351119e 0x592125c7850cde 0x4ac44c429590ae 0xa86042825e8257) (w 0x2402f42a381ee 0x7d42ee42c9800e 0x16b2168c57f0b3e 0x40c0b342f9809a)) (q (w 0xc1631785928207 0x16ba191c8ab0aa1 0xa040b4433b889a 0xe843d683a28503) (w 0xd7e23783ee86a3 0xc7c1c9850b0795 0x8840d385e28717 0x47e0c3811e8723)))))))) (q (q (q (q (q (q (q (w 0x1fb21c9c49d1185 0x17121a9c3530f82 0xeb61c98591098e 0x7820a0c2970281) (w 0x113c12b429791b2 0xebe0ad83e084af 0x15ba1dfc11b0859 0x11342a043c1889e)) (q (w 0x28c05585528797 0xe12051c5590b16 0x6418c438586da 0x80610083728633) (w 0x99c306814106b5 0x50611d825d04a6 0x1bca11dc0ab0715 0x41a12ec37d0706))) (q (q (w 0xc4a1b9c8d90362 0x15f2189c27d0cd2 0xbdc1a0437d87d2 0x1d2c115827c85ef) (w 0xd0635d842c8457 0x15ba1c1c15d0add 0x1814165438b80b6 0xfc6120878287c3)) (q (w 0x15ba203c0190b49 0xf62218c44f0efe 0xdc418c43d986d2 0x9c602d82708873) (w 0x6403381ed04d5 0x152221fc16702d6 0xab425e85d70bee 0x7ac048801d05e2)))) (q (q (q (w 0x640338371035a 0x59c0b5889f0236 0x3fc250827100b6 0x3b40c38434835b) (w 0x640338371035a 0x16c0b3889f0252 0x3fc252827111b2 0x19c1b8843f03aa)) (q (w 0x236402d80ff0032 0xf3a0d6c4a504e2 0x129400c806711b2 0xdc420381ad0ade) (w 0x46c0f2853683ab 0xae42b783ef085a 0x6b40ea856f089e 0x1d120d6c4a5080e))) (q (q (w 0x12943fd83ef0622 0x236421a41d580aa 0xdc400c8067094a 0x10fe0ea831103cb) (w 0x10e625288d90871 0x794177801f0862 0x6b421f81d500aa 0x6b625f831880ab)) (q (w 0x19c1b882710869 0x15425284bf0032 0x64033837108b2 0x7562528055097e) (w 0x12941b8844f0359 0x7aa0d6c0550ade 0x19c13581ed107a 0x9c414d801d0032))))) (q (q (q (q (w 0x16c0b3816b030e 0x3fc44f812903aa 0x142038055035a 0x80c0f5401d86e2) (w 0x7ac25281ba80ab 0x6ee253801c835b 0x6ee0dd84a51185 0x2a0d9c1b30015)) (q (w 0x6cc11383a300ea 0x12fc15c81bb012e 0x2a03ac4a511b2 0x143403a86590376) (w 0x129425f88d900ea 0x2c05a845a80eb 0xed401a85d08367 0x58425082510bca))) (q (q (w 0x4b400c83a10612 0x1d404b81b30262 0x23640dd84bf0572 0x129425f836b094a) (w 0x1d625288c30376 0x25e00280590271 0x3fc094818102c5 0x4e6074819c825b)) (q (w 0x21ca0b0c851084d 0x46c110419d84fe 0xa541f883ee8367 0x4c4339818b0c36) (w 0x39c09488988377 0x80e0fc82a083ab 0x9ae07b804304b5 0x4c40b088571091)))) (q (q (q (w 0x236434b84be84e3 0xa8607b825a852b 0xd8a184c2bd1195 0x54185419d833a) (w 0x146406f401b8036 0xdae07f80348633 0x10c60b3874705dd 0xae4145805b05e1)) (q (w 0x10c6218846a886b 0x117221fc19f0595 0x128c2f1444388be 0x22e4387864288a3) (w 0x87a22cc0190316 0xea42834125824a 0x46c2f0445b874e 0x120607b844f04b6))) (q (q (w 0x1ef4299804307bd 0x1b3c084815687bf 0x68c091410981e2 0x76c07880f50352) (w 0x160a078c4cf03ba 0x48e03380f58032 0x15da0abc0850aa1 0x5de02185df02ee)) (q (w 0x48c0edc5370996 0x124603383d501ba 0x1792249c4cf0cc9 0x15da24bc49303f2) (w 0x384122827302d6 0x124c0f6849700ca 0x19c09084910996 0x18604d804300c2)))))) (q (q (q (q (q (w 0x102428b81bf09dd 0x112c1f481df0216 0x132c2f180f101ee 0x114c2ec811d099e) (w 0x38624e84910956 0x384033813f0ff9 0x3843fe406180c2 0x38406e853681c3)) (q (w 0x1ff2030c06700c2 0x16f4042813f093e 0x19c09180610116 0x2163c5806680c3) (w 0x882070c08b0245 0x132c0ac40f18142 0x1cb43fe410b899e 0x132410d411d80ce))) (q (q (w 0x1ff4030848f0243 0x2142c982350246 0x5ac104413f823a 0x4fc3fe820d04e6) (w 0x6fe091806100ce 0x1034076818f0889 0x6fc09f80670ffa 0x21ac0cc85928437)) (q (w 0x9cc23381ed0e36 0x178c08e80ed031e 0x4fc0df821b093a 0x1ff409180670032) (w 0x48c1358536823b 0x19a09fc0610996 0x47608e813f01ba 0xbb2030c0610215)))) (q (q (q (w 0x11bc254410b861a 0x9cc06d8210827f 0x1820ccc0670032 0xf5406e88ef01ee) (w 0x18608e812300ce 0x76a08ec1770a6d 0x48c03380dd00ca 0x65c3d3853680cb)) (q (w 0x23e4033417782d6 0x3dc10185e4837f 0x19603285510246 0x19603280db00cd) (w 0x13429b83110b61 0x63c38e41db8086 0x75c0ef421180ce 0x164c12781a7019a))) (q (q (w 0x75e0918067099e 0x1fcc04d807f0181 0x143c41c809f09e6 0x68c2d8823309f2) (w 0x77c301819f0352 0x18dc12d813d0236 0x18426784cb03b6 0x48c07b833905e6)) (q (w 0x178c2de80650abe 0x3dc0eb82450116 0x74c39e80ed020a 0x19c2de8123046a) (w 0x5dc139407f8bc6 0x84410280f70996 0x19c0918061096a 0x11ac24e807e8137))))) (q (q (q (q (w 0x26c0e980ed0326 0x19c03084b50422 0x18542c9407f893e 0x26e09180f7099e) (w 0x11f41dc80cb08c9 0x8ac41140c1886e 0x154404482a90b62 0x16f42f180c10702)) (q (w 0xd9424f849d0cee 0x1fc10280610976 0x54c155407f8246 0x26c0df816b08be) (w 0x127c2f185bd01c2 0x1fc20680ed093a 0x133c265820501ee 0x1f0a03fc12300c2))) (q (q (w 0x63c0308273028a 0x132c3b3806700fe 0x1fc07b82110802 0x1d9a044c12300c2) (w 0x19d42f1409b8996 0x26c453849d0b26 0x100407b808903da 0x184091807f0422)) (q (w 0x1943fe806507aa 0xae40ae85ec80c3 0x44c08040658f46 0x11ac2f182f30946) (w 0x198c0f681170d0e 0x48c0ab859301aa 0x81c0c587fd01b6 0x1fe03380610ade)))) (q (q (q (w 0x1fc08b834d0b61 0x37406a85370cc6 0x15bc103818b0ffa 0x77a03fc06700c2) (w 0x3bc00b8063087e 0x1fd41a686730262 0x36c0ab80e708b2 0x1842b782070316)) (q (w 0x1fc06e8123099e 0x16e2044c7fd00ce 0xfec1fe81f90506 0x55c2a884cb03ba) (w 0x100409187fd01b6 0x62c22e81310bb2 0x1842b780670032 0x81c044807f099e))) (q (q (w 0x171c35183a08137 0x132420f8449055a 0xe82060c7fd0996 0xabc23485c70d86) (w 0x40443982f3055a 0x132c04d80c107ea 0x1ff406e853701ce 0x46c08a803f081e)) (q (w 0x176408b8627044e 0x81c0c5845d0262 0x15bc04480670032 0x1bba04dc07f00c2) (w 0x1dec37380c184c6 0x2c289851b0d86 0x16c413a830d0d56 0x117401681310136))))))) (q (q (q (q (q (q (w 0x1fc044840f0222 0x19c0c587fd0032 0x39c030856f040e 0x16c41a68433005b) (w 0x1842b782070316 0xba203fc7fd00ce 0xf9436184230f0e 0x774077816300fe)) (q (w 0x23440918157005a 0x1ff41a6830d01aa 0x1842b782070316 0x1fe2d88067099e) (w 0x87c044c11b1131 0x15742c882350142 0x7b40fc8627037e 0x6426480eb00fe))) (q (q (w 0x3540918551005a 0x1842b782070316 0x66203fc7fd00ce 0x1fc04dc0ed029a) (w 0x81c0c585b111a2 0x35401680610ade 0x1ff203fc7fd00ce 0x15bc103818b0136)) (q (w 0x26e016806700c2 0x132410f80a10abd 0x2243fe806701aa 0x6411a82410b26) (w 0x1842b782070316 0x16f2044c067005a 0x122c18d84a304c2 0x204c34384210bc6)))) (q (q (q (w 0x58c0e781c50b26 0x7b40ee80ef00fe 0x55c04d80890c4e 0x15bc103818b0246) (w 0x107403384cf00c2 0x7b40ee80ef02c6 0x26c07580890c4e 0x1842b782070316)) (q (w 0x48c0ab8067005a 0xb431c407f899e 0x15bc103818b00fe 0x1ff406d806700c2) (w 0x19dc42d402d80ce 0x226423587db00d2 0x5c016801908ba 0x15bc0c5816502c6))) (q (q (w 0x226203fc06700c2 0x1842b78019041e 0x32044c067005a 0x39c127809b893e) (w 0x224139889901d2 0xb4030856f0032 0x1fc1ea806701aa 0x48c26786148113)) (q (w 0x1fc06a83d481c3 0x1274016410180ce 0x8ec30385c68223 0x341f18593032a) (w 0xde435683870b7a 0xb400c84c906ca 0x1842b7806707aa 0x3608885e300fe))))) (q (q (q (q (w 0x72c2ec84f50b25 0x132425d848d105a 0x3b41348123005a 0x19c044818302fa) (w 0x178c03f80610ade 0x36006811107de 0xcf41f484270bb1 0x87411e84f10a42)) (q (w 0x69c05080e101e6 0x6f401684ab0992 0x178c080855f01da 0x9dc21e811107de) (w 0x5f40c1800d0826 0x19c030856f0112 0x3603f812302ae 0x34044c09b0b25))) (q (q (w 0xf54016801901b6 0x1fc030856f00ce 0x13240d380f0801b 0x178c044800d0236) (w 0x3542af8019093a 0x1842b7802d07aa 0x21203fc12300ce 0x19c0c5800d101e)) (q (w 0x21601680610ade 0x178c04281210b25 0x3408d82350222 0xd2a042c07f0246) (w 0x34421820d0e36 0x1fc04286270316 0xb403380610ade 0x2a016c1e1001b)))) (q (q (q (w 0x181446c406180b6 0x19e0048007020e 0x175a03fc75b0bc5 0xb2c2b74085888e) (w 0x26e00686608113 0x1f62070c6df0b3d 0x341e740f18302 0x40619585e281e7)) (q (w 0x178a088c1b10bc5 0x122c2f14113892a 0x45e30285e2822b 0x178a090c4890bc5) (w 0x12142f141238906 0x54e23781b8828b 0xd6a0aec00d0bf1 0x342584177801a))) (q (q (w 0x63e00684b28307 0xcd20cac3270bc5 0xcbc2f1419988de 0x6a624385e28347) (w 0x178a0d8c00d0c19 0x3413341b7836e 0x6f600682528373 0x178a0dfc00d0c65)) (q (w 0x1d442f141cf8d42 0x75e237874483a7 0xcda0edc46f0785 0xccc2f141dd88de) (w 0x81623787e883c3 0xf12103c00d10f9 0x11bc39d420d801a 0x84623788c2841f)))))) (q (q (q (q (q (w 0x8a10dc8df0bc5 0x3423f4023801a 0x43e006810e843f 0x178a0f4c1e90bc5) (w 0x6d42f14227871e 0x8ae16d85e2836b 0xb3211dc00d07b9 0x3422a423d801a)) (q (w 0x13e006804e849f 0x12fa129c46f0e5d 0x3423c426788de 0x8fe11f85e284d3) (w 0xe42135c46f06a1 0x11bc020427788de 0x340a04041801a 0xaa61f885e28283))) (q (q (w 0xfe2157c3e10bc5 0x11bc14a42cd88de 0x11bc0068296852b 0xa5e29a852c801b) (w 0xb216dc7f302ed 0xa9c44b42e98c7e 0x6c2176c363051a 0xda42e2432785e6)) (q (w 0x1efc2ba432b8b7e 0xbcc1d281b0865f 0xcd604f821c8667 0x169219bc2f302b9) (w 0xed43084339860a 0x3ce1b880f2867b 0x160a1a5c5ef0059 0x2542f2411d823a)))) (q (q (q (w 0xd6e22085c286a3 0xc9405e80bb05d5 0xbae03a821e8177 0x99a016c2110059) (w 0x22f21bcc8bb0e4e 0x1d5c1db437386e6 0x40608082b90bfa 0x1d04216809f0365)) (q (w 0xae43f741b38572 0x10aa1c0c8bb04ce 0x3e607f845701f2 0x129c15288010b79) (w 0x3bc07c83930986 0xa96133835f09a2 0x10bc25083d10bc9 0x58c0b5835f08c6))) (q (q (w 0xa9615282110262 0x158a1c3c4510b79 0x5d4116438f8166 0x22ec15285de82eb) (w 0x4d4129407580ea 0x19343d442a5816e 0x9c42b780f709a2 0x135410888bb06be)) (q (w 0xd7c138856f009a 0xe462c182111176 0x99c1c883610b61 0x51c37143919176) (w 0x1eea0a3c6e10572 0x134426a81590236 0x1cd407b835f1176 0x99c0a385b1009a))))) (q (q (q (q (w 0x22ec1af82710ade 0xe6c0ce43b78422 0x13441db819d855a 0x51c2d8804d06ca) (w 0x22ec1af82710ade 0x20a20a3c2670422 0x77c23a83fb093e 0x2d400581470106)) (q (w 0x9c42b780f70722 0x99c26884d50bbe 0x160c1af82111176 0x51e10183008107) (w 0x24c2b7855101ee 0xc0610888bb0036 0x56408d819d0859 0xdda0cec0f7009a))) (q (q (w 0xe6c0c383631012 0xdde09887ef0e22 0xe461b183250119 0x6742d8828b0572) (w 0x135418083770ade 0x160c1b2821109a2 0xc061af82671176 0x1354129811b1135)) (q (w 0xd842d8821109a2 0x3dc13388bb0602 0x4c4129439b8b06 0xe6c2b743b79176) (w 0x8440058301076e 0x51c2a843018106 0x2942d2408f811e 0x2960c881930a6e)))) (q (q (q (w 0x8c4273823501da 0xa6438f846b0e4a 0x23c1b1828d054e 0x22ec453836501ee) (w 0xe8c14a800706be 0x99c10880b5065a 0xa3418b805e811f 0x22341b1810d08d6)) (q (w 0x139c039844301da 0x15bc09882cb08c6 0x2d41968295011e 0x20c4538301000e) (w 0xd9410888bb04ce 0xa92041c58306be 0x22ec13380830012 0xd8a041c4a70422))) (q (q (w 0x223416b846b0a9e 0xd7c21382710886 0x1cc00382c1065a 0x84416583b709ce) (w 0x22ec13382b9094e 0x29416b82ec811f 0xb041af88a701da 0x94c03982cd000e)) (q (w 0x129c108823309ce 0x15bc45d82670572 0x1aec0b04073811e 0x1ce45d823500e6) (w 0x15441ba80930339 0x16c415b80f70406 0xdd4087408f8572 0x5ac0c583770b4a)))))))))) (q (w 0x23c2b7885d0036 0x1aec24f81610bca 0x135403980b50016 0x129c2c1821109a2) (w 0x22ec13382bf056e 0xe7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224851335921670),(6,128650578870334),(12,1581239),(13,1058448728514551943),(14,963884132261617799),(17,136351723864161),(18,8080525187430506422427),(22,102262299803710),(25,117661636976779),(26,100614307520609),(28,8080516178031825715357),(29,4462635249165255837419295248351370),(32,119854485848126),(34,62128246087697),(35,4058639516323945988113),(39,83569393983568),(42,6752323580377926148246),(48,932341339932188810),(49,62266173752290751940788358),(50,71032730817082912069263535),(51,128655411011707),(56,70730241089747271422206090),(57,7933014286334721745011),(58,1080964527627919475),(59,8892344070006086434985),(62,1085495067505189033),(63,842266599142613106),(65,118205755318361),(66,136355146301551),(68,1058448728715903022),(70,1085484072322023622),(71,2620645212479022352828781724104522152972574767),(74,123159664599129),(75,932347939418136715),(76,15705161839),(77,8187928623),(81,119859250954267),(88,119860794843279),(93,557139214337006854426701906062),(94,123709286916303),(95,119859250946183),(96,4888647568789136306613495990444237),(100,43435675926575),(101,8707921672962785812686),(104,963883582840430656),(112,8855301913036070633536),(114,222104838832168),(120,1085496714558021798),(121,999471),(122,1581110),(124,71032730817071915745009831),(126,824256599686324359),(128,72846451587902581052252274),(129,6715407572583236878470),(131,15704932475),(132,33248670052124544387588110),(133,1085491219147604110),(134,1058448728514699406),(135,9150404799259365326896),(136,102816485367922),(137,134704470073458),(138,1099002567986659442),(139,842271545871089778),(140,1085481321395208337),(142,1080963975791624239),(143,1121528812326477993),(144,124808731189362),(145,15235440754),(146,20272877019708592427601518286726184970),(149,8670789466544439402664),(150,8892172917275381571719),(153,1058470171138973835),(155,936862535235526801),(156,1080969475833340048),(157,596757829398017483857800528048),(159,136353804632179),(160,3579082717203458662426),(161,129206173704365),(162,15235178610),(165,132506721067057),(169,819754100241612915),(170,495422350444281870),(171,10200997911),(173,9187564039927309738191),(174,6510280784),(186,56524034390564292112203926),(187,6510313560),(193,66528238829624),(196,15704973435),(199,66527433523256),(202,120410819158130),(204,963886882650996851),(205,71335294263840300300902575),(206,2620645212479042664948946871976838270758084655),(208,17833685210871661313736710),(209,120410684416114),(212,14161436786),(213,11878801468),(214,56221839838157080735432850),(216,6510313552),(217,4766925871952299836790698580336690),(218,842273747041992818),(219,102816350888050),(220,35738289143864),(221,1058452027854938254),(222,35738154917936),(223,4362534960),(225,1116992773347090489),(226,1085473625216540847),(227,74962293205220159091564751),(229,134702725243050),(231,986406529451376754),(233,986399381619105906),(234,842273197689004205),(235,72544220164526320643596403),(237,6899902034917157068915),(238,121510196109427),(240,9003029042994028437618),(241,1116998272919207993),(242,16108044471),(243,986391134678147211),(244,990912328974811250),(249,35737819299865),(256,8892389116998886039767),(258,56826413437437135541125235),(259,35737886384145),(260,30239791374378),(261,62128917282833),(262,1117005966950015063),(263,6936818044912748806259),(264,12483256435),(266,72846414644858892733243558),(269,72544220132991775053922418),(270,517946946456313882),(271,999534),(272,549471593488007194),(275,6936818041063652671602),(277,74962403881174953736159346),(279,1053970420540760265),(285,4169446089803113553937),(286,8670811983985437556792),(287,68312389427989571186147442),(289,106115422871725),(292,62125561430033),(293,71032730812578761746538665),(294,508950193299922958),(295,66526963794007),(297,6899902032168378056819),(298,66524816007216),(299,12885901359),(300,4362567728),(301,495421800352890894),(302,9187537018329411272911),(303,30790016876566),(304,47834259382327),(305,72846414689911934054695119),(307,14630740083),(308,128656686399550),(309,8080637785666051260531),(310,8670987630975357657242),(311,9150512868059712733239),(312,1080993118353318063),(314,932341891634372743),(315,4501523500381562552346),(320,932341341542989970),(324,4538444041465041969177),(327,968390482009923719),(331,9150449851753615007760),(333,8634058125027579117706),(335,131953878491194),(336,495426198734979086),(337,30790016950297),(340,869297544567799922),(341,136905037275306),(343,71031291772857637833588850),(344,32039633624114613744893962),(350,1058470171944542347),(352,990912328974688403),(353,8634062630277010899082),(354,8670811987841110884486),(356,113259563843727),(358,950359589014364275),(359,70730314890238766813405384),(360,9150666030035837517881),(361,132505983885488),(362,50583642456123),(363,132505983983792),(365,1008926173768196184),(366,113255536787470),(367,47834259308599),(368,47834058014767),(372,131955220758590),(373,13893034094),(379,53332153065489),(380,1080977167783157775),(381,136355548954735),(382,1058469622188810455),(386,102265050898493),(387,1085491219147604166),(388,8670987648569691291822),(389,1058448728514674830),(391,8670983144970063831185),(393,9187564032779678744752),(394,549489187821797435),(396,68010194857576208845209744),(398,9187491979034602586227),(400,100061397270598),(401,62869750975156258257510462),(403,14026547292),(404,8302021240799134081227),(405,9150593986729276547159),(407,7600878275629433946166),(408,544997681681260569),(409,14832771169),(410,698121168188039223),(411,14026547288),(412,105565599793213),(413,136353267253359),(414,1013430326775996573),(416,129207046324394),(417,1013428677374443677),(418,128657893744736),(419,981904030141407378),(421,131953073274942),(422,1085495068646301872),(424,136354475982937),(425,927841584702742610),(426,48384350765078),(427,48384350666774),(428,47834259308566),(429,131956025974874),(430,8855419053355559501905),(431,1859699),(432,1058466323385409690),(437,824254950284402785),(440,63),(441,15704957051),(442,119311441690777),(443,22016489057509204248107961412248431135352178229383),(444,1085491768768553075),(445,544983388030165030),(446,1053942376081154102),(447,123709622419609),(448,8338860669255665279091),(449,97318255845422),(450,72845455022299458979741721),(451,933974),(452,72844680538322124993282214),(453,113809051148334),(454,549489738181656650),(455,842273746169585787),(456,596753295594139021024115081366),(457,16711630971),(458,7600923349556643889199),(459,9150512907648506642489),(469,74962293200712710368125126),(470,119859250684024),(471,75264524615084520771281096),(478,436899197540114461),(479,129207784521771),(480,1425519),(483,62128917282895),(484,1966191),(485,113259899117592),(486,1121502422705283248),(489,48384350666777),(492,66526963753040),(493,1085473625686343726),(495,72543814137973571719004207),(505,4501523528970677051442),(514,4464584989983174459436),(515,1499200),(520,544983388365709337),(524,544971293200973879),(525,30239925592086),(532,1085468127255675049),(533,71031291808897980798419078),(536,72845455409661261185933454),(538,8670956121173276352647),(540,15704973422),(545,8892398124745010569386),(552,1761394),(555,1058470171944280203),(557,1747449987975569480),(558,1049438780548047018),(561,1062978719843836079),(573,842273747645841542),(576,56826412883424555204526094),(583,2039922),(599,1917039),(606,63229099851818),(617,12214198311),(620,71031476294353117611524250),(626,1080983769819603056),(627,102816485294234),(628,213856219643910),(630,34456525915544702910005266),(635,218256548134952),(637,222656742391880),(639,990912328437547147),(642,50583642390587),(644,48384350666807),(649,9150670556726954647752),(653,9150670556726954655944),(657,9150670556724806910120),(658,1013431426891784399),(661,981886983012835344),(663,113259361722383),(664,9150548933144977547322),(673,117659959230487),(675,1117015867252736089),(683,927843788289327131),(691,1687663),(692,131957100232815),(693,4464503913093844484121),(710,128655343706227),(718,9150639008432972570679),(745,4442229025608296464807049447227434),(756,914292853273387078),(759,16107552879),(761,1117015860474355808),(766,1058466873409683663),(771,986405980098650317),(775,102814874558598),(777,1085491220020134095),(779,9150593984536427307062),(780,9150593972441799458873),(782,106114953125934),(783,106114751733806),(784,842269349062525062),(786,1062978718233223343),(788,123709084794958),(794,1053965465825337440),(795,495422350444249102),(797,16108044399),(799,16107815023),(801,1085496168627437740),(802,968388282986643591),(803,981884780365078567),(808,936862533691826311),(810,6862977020473640075402),(820,132505379938511),(821,129207784136843),(822,1058466322848465038),(823,129207784038539),(827,2040035),(828,1859767),(830,986406529451647123),(831,8154375214670621786268),(833,544969643463688217),(836,990912328639144083),(838,96218677321870),(840,1085481323139809415),(843,1058466323049865370),(845,864795043848069276),(846,72542633577879702846275728),(849,123709890977992),(850,1058469622188753101),(851,968388282987135177),(852,1117025214578426056),(859,1058466322915647686),(861,1859799),(865,130307833176236),(867,47832514355250),(868,1085496168627806416),(869,62127709175825),(870,4501442453732627988506),(871,47832514355238),(873,436896997308817433),(880,8855495625552529318092),(881,1058466322915647623),(883,963884683359764680),(887,130307229155533),(888,4317051569790144544820),(890,1058466322848104590),(892,986403780672577675),(894,8670983144970466771151),(895,508942495712141337),(896,66524144877593),(897,30790016974870),(898,544988887064895510),(899,1085496168627699916),(904,792729753094414482),(906,1058466322848006215),(907,4381495706021261461097490666356870),(913,1085495067505336465),(915,1085496717980950733),(922,8855495625551522644155),(924,101716906614956),(938,9187564044874642219212),(939,1085485721589465289),(940,1085496168627699915),(942,936862535436583047),(949,131953610055734),(950,1085473624813813926),(952,1058449279075868826),(955,819751350858530950),(956,896312544523829383),(959,1085463728604979342),(962,71032730812578761746538634),(966,103366643761299),(967,968388282986668167),(968,1085481323207401670),(971,98416425255046),(972,986402131404865678),(976,131957301944492),(977,1058470171944542378),(983,1085496166949920910),(985,128107467563142),(989,129207784546474),(990,1008906378531954727),(991,62128917250127),(995,68010121106633110146613403),(996,927847080649941007),(997,1499250),(1006,986399381686542483),(1008,102816753819818),(1010,842269349196808334),(1011,119857237205085),(1015,1058470170803527855),(1016,121510666248348),(1017,123159933321309),(1018,72846340763301508094984358),(1021,1058466322915647630),(1026,8855364996965891448886),(1029,517963990832963606),(1032,119857237680263),(1034,130305752514731),(1040,13825138759),(1042,515045623493308057539496787994),(1044,16643924073),(1045,4501523517975896342554),(1047,1058463574068936843),(1050,981870491076845706),(1053,927826745054322822),(1054,842273747646120104),(1059,1013429227532968138),(1060,1058449279075877039),(1061,1058466323049701515),(1063,8670811983992216232071),(1070,8080516174183870578843),(1071,8670956120623587909832),(1072,842274846889312426),(1074,927841584031326247),(1075,53332153065497),(1079,544998782938046489),(1080,1116992771199459367),(1083,495443793068769327),(1084,43433930907686),(1087,1058466322915647559),(1090,1058466873409659027),(1091,932345739992227975),(1092,8892389113150192607367),(1094,132503232192687),(1096,1085496716705767594),(1097,1085496717511073962),(1098,1013430327044595917),(1100,819751900950118568),(1101,4058639514674678546470),(1103,932341341542989959),(1105,1121528812259319953),(1106,842269349196734606),(1107,1085496717980688557),(1110,517963990832963639),(1111,544983388030165042),(1112,14631256187),(1113,15705260155),(1117,15704481907),(1118,15704998011),(1122,1058466322579603590),(1123,981886985562972214),(1128,8892393606851329228952),(1133,14630215707),(1134,14631256091),(1136,1058470170803527819),(1143,9664061455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdd404983770add 0x10f43418551011e 0x109c2f280eb033e 0x1aec24f820f045a) (w 0x129c2c184d109aa 0x2d40058073056e 0x22ec13382bf0422 0x2962388288811f)) (q (w 0x844039808f0461 0x1354052868280e7 0x22ec0398340811f 0x16c4145839080e7) (w 0x15441ba8093033a 0x160c04184d1011e 0x1354098856f094e 0x4d4133867d0016))) (q (q (w 0x84435d873500e6 0x20e24f85e51176 0x20c1b0889b0b61 0x3dc08d826709a2) (w 0x84403981310ade 0x129c2c184d51176 0x134426a81588107 0x4c42b7811b009a)) (q (w 0x3dc45d821100e6 0x22ec10881310ade 0x23e253858300e6 0x23429b82490bbd) (w 0x23c2d8828b051e 0x19f4005808304f6 0x15bc09a811b04ce 0x22ec10880730262)))) (q (q (q (w 0x160c26882a08107 0x15bc026811b094e 0x16c410880730262 0x22ec13380830572) (w 0x1f9427380ec80e7 0x73a041c131021a 0xc443c7408f8572 0x296073812a8127)) (q (w 0x39e1d483a70de1 0x9c2075c14f0695 0xe4c10f410d86be 0x1061b880408257) (w 0x87a09ac1f9031d 0xe941274147820e 0xdc41744159873e 0x31e063825082c3))) (q (q (w 0x87a0c8c3f305bd 0xdc420c41938c76 0x7e61b28508833b 0x292101c3710695) (w 0x704073417d82fa 0x1b1c148818302ee 0x6e2073c50902ba 0xdc40ec41b986e2)) (q (w 0x7661b881de8383 0x43a0efc3710ad5 0xdc411d410f86e2 0x8c61b88268841f) (w 0xc8a11dc3710479 0xdc4240423d86e2 0x4261b881088493 0xe12006c3710019))))) (q (q (q (q (w 0xdc4016426986e2 0x3ae1b880ea805b 0x9aa12ec49f04b9 0x1f2c25382bb0012) (w 0x9ec253803284f7 0x14018877684f7 0xaec3cc827b00b2 0xaec3cc405980b2)) (q (w 0xa361ef856e8513 0xa3e2b4811d0add 0x9ec15d83070d6e 0x13fc292805100b2) (w 0x48c15e42918512 0x664028828f052b 0x16414480090762 0x1c1a147c4ff04f6))) (q (q (w 0xa4414e828f052a 0xec429286a30332 0x66600484ff0766 0x1be434b88bd01e5) (w 0x1642b782bb0332 0x13fc35185250d4e 0x113c00641998576 0x73c1af82bd051f)) (q (w 0x73e02c856f0576 0x5da08ec44f0239 0x9fc3aa82df0c2e 0x474334808d0c0e) (w 0x16f40cc828900a2 0xd241d2831b039e 0x9ec15d83a30742 0x6642e880590ade)))) (q (q (q (w 0x2413583a3052a 0x20ba004c2bb039e 0xac01882bb0682 0x163410f402b8012) (w 0xc422880328063 0xac2278009016e 0x2a004c0590ade 0x16c2015c009110a)) (q (w 0xbdc2de40318f7e 0x60c23987028067 0x1e44373405183ea 0x236257821e80b3) (w 0x1dfa08ec16b037d 0x159c020405380a6 0x1d603a821e82ef 0x87a0c1c44d0aad))) (q (q (w 0x84402d81998ace 0x5d407641cf8f96 0x3fc09684290712 0x4b408687ca825b) (w 0x560e78131002a 0x4360b387390359 0xc3c31f80750f95 0x1432a810d0272)) (q (w 0x59c00c80070616 0x6f203ac0ff002a 0x101c14f80d3060a 0x1d43e58267043e) (w 0x59c0b580190272 0xc2c0028655021a 0x1d600380ff002a 0x32e18684610195)))))) (q (q (q (q (q (w 0x1aa2069c1770f95 0x34c08586910846 0x12840b3835f0196 0x3fc0b480750f96) (w 0x8440cc40cb802a 0x1f2c065888901a7 0x3fc00a830b00ea 0x5408e816680eb)) (q (w 0x7fc2f2401581fe 0x24400a84a10aa2 0xaa00ac40700ea 0x22c0ec40758dc6) (w 0x7b407781c08197 0x8d408d827302c6 0x4360d3821d0442 0x2be19680af0d2d))) (q (q (w 0x212208ec099043d 0x3cc2b7412d848a 0x46608c856e82cf 0x15ba0b4c0570add) (w 0x22cc10f4175831a 0x63645e821e82ef 0x15ba0d6c1810add 0x4a42b741c18486)) (q (w 0x73e3f2856e8253 0x1044121c3f703bd 0x20e041856e848b 0x15ba028c05106a9) (w 0x640be423b8476 0x47e08f856e82fb 0x142139c7ef0add 0xd1410f40518116)))) (q (q (q (w 0x6060c081d484f7 0x292073c1f501cd 0x16742be417f82fe 0x160a0eac41f037e) (w 0x93c2d742898116 0xc28a4291878e 0x5942b7400387d6 0xa5619c81b882cb)) (q (w 0x16942c181a7115d 0x39c2c142998b7a 0x39e2f283510ba2 0x9a414a80cf0aa1) (w 0xa562f2858303ea 0xa860d381570e05 0x160a152c33700e9 0xe94152419d833a))) (q (q (w 0xa442ee42a586d2 0x1442c14291849e 0x22ec08e405186d2 0xade31d800c854f) (w 0x221a019c0330a6d 0xaee01a86e308c2 0xe9418182350075 0x15442af81bd0102)) (q (w 0xef407686cd104a 0x5ac0c3831f10de 0x16f41a8805301e2 0x1405f888700b6) (w 0x84401a84a706d6 0x9da01dc8dd0b8e 0x1414156842d0236 0x15c049810280a7))))) (q (q (q (q (w 0x394082817b0a6e 0x10140c7836f09f6 0x5ac02983a9074e 0x87411b823904aa) (w 0xec14c858303ea 0x171c46e844f0ade 0xb42f2821106be 0xcd201dc59301a6)) (q (w 0xcb405786970672 0x1442de84350016 0x109415d85830012 0x164c01d83c10572) (w 0xb4069835f0bca 0x1104016403b8ba2 0x32016c03b0bbe 0xb6016803b895e))) (q (q (w 0x103c40a84a71131 0xd0c1a684690eae 0x6fc2de836502d6 0x15440ff8269047a) (w 0x1461868453019e 0x492029c37f0139 0xe9405080c3006e 0x11a421b837f0c26)) (q (w 0x14dc12c816b02f2 0x7fc0fe855101b2 0x157c186841703f6 0x14419c81b90b26) (w 0x87c2b3844f0ade 0xb6046802d0bca 0xb401bc3c9043d 0xed4015402d8422)))) (q (q (q (w 0xb601685a48057 0x85c38140518f96 0xfc38a40818372 0x286152824e8127) (w 0x204057c08b070d 0x164c2f2858303ea 0x146016821f00a2 0xc343d785130215)) (q (w 0x114407385bc8103 0xe1a05fc7cb0b8e 0x1f2c05f8629052a 0x14422684410bbe) (w 0x5042e840bf805a 0x157c04f83a50d46 0x40404781e90eae 0xce40ce408f8572))) (q (q (w 0x1744444802b0f96 0x177c04785bd0142 0x2fc2b384af0882 0x164c028802d0bca) (w 0x1bd40d180608057 0x1692016c0090d2e 0x8640ec402b8056 0xf5c16d405184b6)) (q (w 0x23e06a80a280c3 0x176205fc18b0219 0x5bc0d040c3898a 0x30c0c940d382e2) (w 0xbc43bc877681cb 0x1c1405085b081e3 0x22c080c3930bca 0x14aa081c4510b7a))))))) (q (q (q (q (q (q (w 0xbcc1ae82ff026e 0xcac284815d04fe 0x40c27284510b7a 0xf62081c5d10726) (w 0x16042de80a1100a 0x40c2bd857908a2 0xdc2608393098e 0x822081c0e50032)) (q (w 0x40c10140d381a6 0x41426080ae820b 0xbe410c80d2815f 0x1440ec804b0092) (w 0x42e260845081a7 0x34c438870510c9 0xffc049805081a7 0xc2405083e710e2))) (q (q (w 0x15bc08585bd01a6 0xa049c3930bde 0xfec0258049034a 0x17cc001c05103b2) (w 0x12626085cb0f7a 0xeb432384030005 0x2bc024809309ca 0x15bc07284170032)) (q (w 0xe4c26081030bde 0xcba001c105098e 0x11442de86170142 0x15ec2bf88c70b02) (w 0x41426083930006 0x10c2001c0e50032 0xf2a024c31100ae 0xc4a025c183019a)))) (q (q (q (w 0x1a5c09f83a10692 0x1c9c2b383610572 0x27c001818b0032 0x87c04688db06be) (w 0x15e12186d280a3 0x1512025c04b0676 0x28c2e280cd00ae 0x11442de804b005a)) (q (w 0x2ac10f8051091e 0xa016c08d013e 0x1172016c02d017e 0x11ac1ce804b902a) (w 0xbcc1d2831b08d2 0xda41ec824f06a6 0x1460c580190676 0x14402bc0a10bc9))) (q (q (w 0x14622885bd091e 0x11a4235804b00b1 0x13c1ab82f304fe 0x182025c5bd0a8e) (w 0x159c02580cd06a2 0x11442de808b00a2 0x234016821f091e 0x3d400c80030316)) (q (w 0xa22001c5d102ce 0xb622885bd0032 0x16f401681011161 0xc06184c108a2) (w 0x21fa001c5930ba2 0x14c437e83d3017a 0x1b8406d81230a7a 0x11442de8393112a))))) (q (q (q (q (w 0xc14f821f0422 0xb614f821f1162 0x14f2025c0db0005 0x12c2de85910822) (w 0x15c422885bd0506 0x161c10883930032 0xb614f821f005a 0xae421286ef0dc1)) (q (w 0xc7417e813e809f 0xc00c82b9009e 0x1dac10f404f86be 0x87c38082fa80a3) (w 0x186047800280b3 0x69c2a8849f00b1 0xac202cc02d0096 0xb1c014833f0526))) (q (q (w 0xc5416a82df0442 0x87c1ad88ad063e 0x69c02c85bd011e 0xb6401684170006) (w 0xa600c8051009e 0xbec22082450a95 0x12c02885bd043e 0xa400c8451091e)) (q (w 0x4d42c1402982c2 0x20a406d855106da 0x11442de85df0bca 0xb426083930032) (w 0xd32014c0030052 0x37414e805d0316 0x1fec35b80750d46 0xb618680091112)))) (q (q (q (w 0x12e01480030332 0x36c00c81570b05 0x5441ed404f8006 0x8840ec823503da) (w 0x3d40d3821d0542 0xc06d804f043e 0xa4025859300c2 0x20543d983068097)) (q (w 0x10c4468845d00b6 0xc3400c818b069a 0x114406a83c10006 0xc02580db043e) (w 0x844025c1990052 0xc01688b0809f 0x16f2014c04b0052 0x20842a885830822))) (q (q (w 0x36c22885bd0bca 0x12c1c980030032 0x64a014c029009e 0x1172016c029117a) (w 0x8541a6843102be 0xc3401480190316 0xa40c640038006 0xb4001856f089e)) (q (w 0x15ba001c0290462 0x65433440298eda 0x1b22016c0750bfa 0x56c1d783e50816) (w 0x4c42b7404b861a 0x14607f856e809f 0x15ba02cc0fb0add 0x61c2b7405b82c6)))))) (q (q (q (q (q (w 0x1860c5856e80bb 0x15ba03ac12f0add 0x6142b7408f82be 0x27e346856e8127) (w 0x15ba050c6250add 0x76c2b740a38eee 0x2be3fa856e8157 0x15ba05fc7110add)) (q (w 0xc2c2b740c38f0a 0x356328856e81a7 0x15ba072c8610add 0x7142b740f590ba) (w 0x3fe44f856e81f7 0x15ba080c84f0add 0x66c2b74103914a 0x42e214856e820b))) (q (q (w 0x15ba086c4570add 0x89c2b741258856 0x4c622e856e825f 0x15ba09ac7710add) (w 0x18c2b7413784da 0x506231856e80c7 0x15ba099c1330add 0x22642b741519092)) (q (w 0x57e0f3856e82b7 0x15ba012c0250add 0x9d42b741618712 0x59e125856e82c7) (w 0x15ba0b7c2810add 0xabc2b74171911a 0x25e04b856e82f3 0x15ba0bdc2710add)))) (q (q (q (w 0x13642b741838376 0x6e00d856e830b 0x15ba0c3c4430add 0x1942b7418b8862) (w 0x636310856e80cb 0x15ba0c0c1810add 0x3e42b7418f8702 0x66e162856e81f3)) (q (w 0x15ba052c0a50add 0x53c146407d80fa 0x5600a856e829f 0x15ba0bec17d0add) (w 0x1242b7412d825a 0x3c6078856e8093 0xaa0bfc17f0add 0xae09580038006))) (q (q (w 0x4ae0018393006d 0xc0c15a810508d1 0x127c0014105886e 0x9e40d9885e8343) (w 0xc4a0d2c0030726 0xd7c0d2827d00ca 0xc0828593034e 0x642032c12b0342)) (q (w 0x1940d385c7063e 0xc2c9802b0726 0xac22781a10b7a 0x122032c003091e) (w 0xe4c0cc404982ea 0x16f2032c0650006 0x12bc01541058522 0x6541cf402b80ca))))) (q (q (q (q (w 0x1284015858280cb 0xae10980038006 0x4ae001835f02f5 0x5e404482bf0435) (w 0x187c02d80f500b2 0x13c0e082a901da 0x4ac2d281918006 0x6961c5800a8343)) (q (w 0x25c15c80f103a6 0x8ea078c003009e 0x69e001826505a2 0x8cc11a81ab0049) (w 0x4ac0bd8145045a 0x68600181a1009e 0x9cc1af87cb01e1 0x175a078c0030572))) (q (q (w 0xab41d284bd049e 0xc3ee807b0d12 0x6ce0d082b68357 0x8cc05582cd0585) (w 0xa0ddc00309ce 0x44400141af835e 0x6f612080028223 0xa0e2c2470005)) (q (w 0x45c001404f809e 0x2de05b8002822f 0xa05ac0b50005 0x8a400140b38166) (w 0x76e112800283a7 0xa056c0ad0005 0x8cc00141e7845a 0x49e015812683d3)))) (q (q (q (w 0xa094c1290005 0x6dc001407580ea 0x7b61118002836f 0xa0e5c1cb0005) (w 0x1a2400140a18142 0x1fe03f800283f7 0xa0fec78d0005 0x2ac00141ff8df2)) (q (w 0x2be05780028157 0xa101c2050005 0x34c00140c38186 0x73e0e7800281a7) (w 0xa102c7e10005 0x212c0014209907a 0x84e3ee80028423 0xa072c0e50005))) (q (q (w 0x40400140f581ea 0x40e08180028203 0xa10ac60f0005 0x49400142178cfe) (w 0x4be0978002824b 0xa10cc8e10005 0x4d400141b5836a 0x2260448002826b)) (q (w 0xa09bc1370005 0x50400140398072 0x5460a880028283 0xa0e0c1c10005) (w 0x57c001421b8582 0x96012800282bf 0xa0b0c1610005 0xac276421d84a6)))))))) (q (q (q (q (q (q (q (w 0x88645380028057 0xa111c23f0005 0x8ec001416782ce 0x89e1548002844b) (w 0xa0bcc1790005 0x5ec0014097812e 0x60e0c1800282f7 0xa0c2c1850005)) (q (w 0x6c001401d803a 0x19e03380028037 0xa114c4e70005 0x634001422d8492) (w 0x6060c08002831b 0xa118c33d0005 0x3e4001418f831e 0x8ce23d800281f3))) (q (q (w 0xa11bc38f0005 0x20c001419b8336 0xe09680028107 0x73c04fc09f01d9) (w 0x8e60d08192825b 0x63408b81a30445 0x88e0fa85a48347 0x11442de81a902b1)) (q (w 0x174408385e503a6 0x123c0d981a10472 0x2cc07141598366 0x27c0e781030382) (w 0x19c1b9800b0716 0x5640d080090472 0x38e0d9845080cf 0xc6c1d285e90739)))) (q (q (q (w 0x208417a82df0362 0x160c2ef85d10b62 0x19e03380e30b7a 0x19a00ec4a70039) (w 0xe7a033c1a103ca 0xa2c19282ef0666 0x40e02e816281c7 0xd4c30b836904dd)) (q (w 0x13c04641598b7a 0x9f20b1c04f020e 0xe2c33486910c0e 0x65408981148343) (w 0x114408181a101da 0x2d4005811d0227 0xb9c171818a822b 0x16f20c5c2d706c6))) (q (q (w 0x5c40c5827b0356 0x6bc10981fb0586 0x19c0c6879700f6 0x7b40e980750236) (w 0x62e02788bb02c6 0x1e6415980e304f9 0xf6425e85d681c7 0x2740fc837c832b)) (q (w 0x9fc009810f03aa 0x35423682ef02d6 0x22ec08d819505e6 0x12bc2de838b009e) (w 0x10540e4820301c6 0x3ec2d282ad01d2 0x54c0f686910876 0x1e64159804f000e))))) (q (q (q (q (w 0x58c0e9818b0716 0x174a009c0670302 0x22ec2e48635068a 0x264027800c813b) (w 0x13c08d809d0026 0x4e0b181d3033e 0x5642bd82610b51 0xb0c228831b0b7a)) (q (w 0x4c08b812f0206 0x1d40b181d303da 0x31a009c067009e 0x1ec0fd80690e46) (w 0x4d410e82290592 0x1cc0cc409d8106 0x166a063c0f1027e 0x16f41068619044a))) (q (q (w 0x94030817508a2 0x862012c1e703d2 0x5e446282110246 0x3b402d80bf00b2) (w 0x9408881b702e2 0x19c0c080f1018e 0xb9403e40258026 0x3b404f83a30262)) (q (w 0x8a40f4807b02e2 0x1ee0c0821d0376 0xea03ec05d01d9 0x41c08a409f804a) (w 0xfb40c081e902be 0xbc0d481fe818f 0x16c0b280590016 0x4440db817101da)))) (q (q (q (w 0x4c012809f018e 0x222009c0670302 0x16c2012c04f013a 0x5d4019c5d10066) (w 0xaac0c3802501ea 0x127c0c0804f01e2 0xec0098067091e 0x3e2009c013091e)) (q (w 0x2240da816106be 0x1440f54025809e 0x944102800b0036 0x3d40d6820903ce) (w 0xe401280b7016a 0x9600c804f0216 0x3404280350689 0x128401cc01d0f96))) (q (q (w 0xee0338013004a 0x94028c0990871 0x4e00980670076 0x10200fc01f0535) (w 0x5ec00980258c76 0x5ec0c9403b86be 0x19e459819280b3 0x167a042c013009e)) (q (w 0xe2c096409f834e 0x35603f82290016 0x38e01d8097010a 0x22cc074c14502f5) (w 0x38c31f8013043e 0x21601d808503d2 0x38e0e9863b028d 0x89207cc085009e)))))) (q (q (q (q (q (w 0x4ac15b40fb83ea 0x5bc1c5801e8207 0x7e0f381fd022e 0x85429b87e70415) (w 0x60c2ef838b02d2 0x6742d241159166 0x5ec0a281e7046a 0x45413380f90bca)) (q (w 0x4560098085006e 0x45400f81db020d 0x214009803704ce 0x30a00fc0f9012e) (w 0x4c02040858cd6 0x41207cc01f0c7e 0x187c00184510fce 0x13c113817d01da))) (q (q (w 0x8940fa85e4820b 0x4c2c181050b4a 0x4c0bb80f9003e 0x7e2e8801f0c7e) (w 0x3e604280ab0185 0x166133835f00b1 0x7e00f803b091d 0x1840c180b108d5)) (q (w 0x2c607d85988077 0xec2c180fb0b49 0xd7c213842d030e 0xc9a01dc04f0bca) (w 0x4c4001846b0fce 0x2c4001c04f00c2 0x39c2d240b18af2 0x2c400184510b7a)))) (q (q (q (w 0x4c00f85e50076 0x116c14284e88007 0xe3405380a906ce 0xc7c415880b06b2) (w 0xab4133808b0b8e 0x160c0278677085a 0xc247849f0b7a 0x3e2001c5d10026)) (q (w 0x18c044401f86be 0x5c0b38069028a 0x60c098815b08d6 0x7c02780610052) (w 0x60409886428053 0xc459808c8077 0x7401140038026 0x30c0028022803b))) (q (q (w 0x4c1af85d1003a 0x4e00187cb0006 0x62408e80030072 0xc25080030026) (w 0x7c04c80408007 0xe0c23481928027 0x1a8c361828705de 0x3c4001821b0a4a)) (q (w 0x4fc094835f031e 0x1ec0c9401d831a 0xd7c0c780f1003a 0x2ec292839e803b) (w 0x1e64194828b05de 0xc00e838b027e 0x13c038818c803b 0x1e8404980768047))))) (q (q (q (q (w 0x86c076805f0762 0x20c3dd8141026e 0x8c0dd821d0452 0x13c15340238156) (w 0xc011813e8073 0x872011c01d06be 0x7401180070072 0x2f43ae827c803b)) (q (w 0xe61d880648047 0x68c44a838b0045 0x3c406a83ed08a2 0x2600180390012) (w 0x8e10881230219 0x6140bd81210461 0x16c30e814902e2 0x8a40118179002e))) (q (q (w 0x13c0418089026a 0x1d40d140238006 0x106114812c8073 0x17e18d88210641) (w 0x7400484510b7a 0xe8c017804080c7 0xe403f800b00c6 0xbe00e802307da)) (q (w 0xbc002805f0585 0x2422885bd0046 0x4c41a64009803a 0x8a40bd8171003b) (w 0x8e1af804f003e 0x2413380030326 0x1ecc060843a805f 0x23c1c180af08d2)))) (q (q (q (w 0xc3404083ab0716 0xc0048023005e 0x8c133811d0252 0xea01cc0030012) (w 0x9542d2404180c2 0x10401d816b0b06 0xe42f2802f0077 0x8e00480030046)) (q (w 0x24459804f0325 0x103c09d402f809e 0xc291811d069a 0x20408e40399166) (w 0x114445980390706 0xc0278129005e 0x7a2017c0230012 0x106011802f01d2))) (q (q (w 0x19a02fc09701a9 0x5da020c0090082 0x56c0a281670132 0x7a402f804102e2) (w 0x24011802f0452 0x8e02782b68013 0x146a017c38b0c89 0xa1c309838305a6)) (q (w 0x2d41d582630102 0xc3409f802f031a 0x2402780030046 0x8e02788bb023a) (w 0x118409f820107c9 0x3d41cc817b030e 0xd7c001842d0282 0xadc0d280808083))))))) (q (q (q (q (q (q (w 0x10405a80b70006 0x22ec08e80090046 0x10600480230082 0x314173883506c5) (w 0x8040e380a303ba 0xc340c3813f005e 0xc21681410256 0x92017c09706be)) (q (w 0x242f2802f0076 0x472011c0410046 0x1041338023003e 0x89c30f80ec803f) (w 0x5a40a482150d3a 0x3bc069805b01fe 0x13442ef840307f6 0x179400f8009006e))) (q (q (w 0x8e0bd83e7009e 0x7c011814503cd 0x9a011c17b009e 0xdfc02986130fe2) (w 0x744408883501be 0x44410281e7038a 0x74030807d00ba 0x8c0c088910092)) (q (w 0x24001804f01e2 0x22011c097003e 0x632012c02301c6 0x74c09480b50226) (w 0x2041c18038804f 0x4a40128451004e 0xfb400f80090006 0x76c0a340258046)))) (q (q (q (w 0x3bc0658582804f 0x9c0f3819f02de 0x2405a84510b7a 0x8c31d8025003e) (w 0xbe011863b02ee 0x78403c83470c25 0x4440e580c70456 0x60400e845100fa)) (q (w 0x8c1f68025005e 0x8e00f80090006 0x78c0dc825f0ae5 0x40407780d90a86) (w 0x8d40a482510272 0x5fc04980ec804b 0xe5c3658296805f 0x169415681bf006f))) (q (q (w 0x38201cc43d0142 0xee12c85a301a2 0xab42c180370d8d 0x1a9401780390286) (w 0x79c0cf81110242 0x5ec0b5804f004a 0x64422885bd013e 0x2dc05a80f50016)) (q (w 0x7c00480030166 0x1692012c023009e 0x7c2284037821e 0x187c16480be8073) (w 0x5f411380ed01ba 0x10602780030306 0x2fc0ad80ad0d35 0x12602780a502a2))))) (q (q (q (q (w 0x1b1c29b8045072d 0x79c0cf8111005e 0x16f4027803b046a 0x1242c1816b013e) (w 0x2141f380390082 0x8c00f8009004a 0xe642308318804b 0x224c059842d0282)) (q (w 0x13c07a817500c2 0x3c00880d2805f 0x3c0298036801f 0x3b40f3801b03a2) (w 0xbc07281450016 0x224c0b5806100ba 0x2405b80b501ea 0xc0128181009e))) (q (q (w 0x20ec0cd400f803e 0x17407681c51022 0x51402481e702ea 0x60400780850052) (w 0x7c004804f004a 0x74c0a3400f8046 0x24011800f0132 0x187400480f50023)) (q (w 0x6e008801f044e 0x17942c182230d8d 0x26401381e7033e 0x1144008801b0b7a) (w 0x2400f8023001e 0x8c007809902ee 0x24078804a8013 0x61c04e400f8006)))) (q (q (q (w 0xd7c02780890282 0x3c153800f0302 0x12c153400f8206 0x2400781b3005e) (w 0x164007c35f0006 0x6e24f80088023 0x13c00e822902e1 0xb3c11786c8803b)) (q (w 0x211c25b8758803f 0x3c186801f0c26 0x6c00880030012 0x85c0e680ec8037) (w 0x184c1dd834f0976 0x97400e87c7030e 0x13c21687bb0282 0x24186811f0036))) (q (q (w 0x604007835f0006 0x3c00940118022 0x26004848f0022 0x1bc10287f10e2d) (w 0x20d405c80ed07ca 0xc34067837f01b2 0x37c0e280ec801f 0x5ec085800f0232)) (q (w 0x8cc09281e7029a 0xd7c0a087bb0266 0x5400c80f10f96 0x3e02780090006) (w 0x6d4119835f0cdd 0xc00a80830112 0x2a008c04f0012 0xc00a80b5016e)))))) (q (q (q (q (q (w 0x212001c0110012 0x3c00480030cf2 0x2421c80038022 0x93a001c003095e) (w 0xda401840098fe6 0x17942de85df0ba2 0x67c045841a8017 0x16c44518536801f)) (q (w 0x3cc001401181da 0x46c3d182dc8027 0x4200ac0f704b6 0x18da008c04d0086) (w 0x3b400a840d0296 0x99c26880730b7a 0xc07b88bb0442 0x6f41e640118022))) (q (q (w 0x23bc116401b832e 0x160c09f808b0036 0x6f400980730b7a 0x4409f401b8006) (w 0x6c00980730b06 0x461af80030442 0x76200dc00301d6 0x3dc04582df08ee)) (q (w 0x16f40eb85831042 0xc00d826700e6 0xa008c01106be 0x52008c01104ae) (w 0x1adc33682f3007e 0x11dc1ac827f1042 0x160c04580f703b2 0x134413380730b7a)))) (q (q (q (w 0xa3c1af80030022 0x5625380118006 0x2c00dc4a10021 0x3642a8400b802a) (w 0x934198801d8a6e 0x16c42d28821009a 0xc2ef85e50b7a 0x6400a800b0036)) (q (w 0x101c008400b8022 0x7e15682e0802b 0x1ac076801700a9 0x57401e80fd05e6) (w 0x9ac216823703a6 0x2441338007000a 0x160b5801f0042 0x32415683bf02a9))) (q (q (w 0x219c2a88005000f 0x16f404a80330506 0x884227837900e6 0xd4001804d06be) (w 0x1744001809b0bca 0x11c1b6801c800b 0xab4216811b06ae 0x16f4141800310ee)) (q (w 0x14dc0b98006802f 0x5c043855101b2 0x16f41418003009a 0xd7c2f28005094e) (w 0x442d88003089e 0x3400a801b0016 0x441758003089e 0x123c002c003089e))))) (q (q (q (q (w 0x2e00287ca800f 0x15ca006c00508a1 0x97a008c53f0546 0x5e2c1801581ee) (w 0x14040158001024d 0x96c09e84f703b2 0x55c0f780f7072a 0x14fc3e4801103ee)) (q (w 0xc22780050ae6 0x5c22885428003 0x70a00bc0050006 0x105c0008017000e) (w 0x78a000c0050f96 0x140018011091e 0x15440cf81f28023 0x16c404d8583020e))) (q (q (w 0x14400085a50006 0x1bfc2a840018002 0x5e2ef85830006 0x4600287cb0021) (w 0x9a200ac0150005 0x14ec2c085290622 0x81c2de8017002a 0x1c0f1800d0a86)) (q (w 0x4400280010f96 0x134c0ef40018006 0x16f400185e50aa2 0x1c00680010032) (w 0x600080190b06 0x134c2f2837b0b05 0x342de85a50006 0xaa005c00b000e)))) (q (q (q (w 0x4240f8816d00da 0x35c000401183b2 0x4436740158016 0x1ef4045826110f2) (w 0x83429985cf0b52 0x54297844f000a 0x1c00685bd0006 0x642c1800b0032)) (q (w 0x82c2ef40118016 0x83a00bc5d10a6e 0x174429b85df05fe 0x6e2ec80150006) (w 0xc0a7800700ad 0x64008800d0b7a 0x1e00d80150016 0x1c3f98015002d))) (q (q (w 0x1e000800b019a 0x41a006c0050059 0xe940068583001e 0x4422885bd0006) (w 0xe0058019000a 0x123c001824f0bc9 0x1c00284510b7a 0x16f2001c0130ba2)) (q (w 0x17942e884510012 0x3340018005091e 0x2c06d800b0002 0x2) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h62 h79 h80 h95 h115 h123 h125 h126 h128 h143
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u51 := (R (R (R Z4157 u62 62) u115 115) u126 126)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1421,Z2647,(R u1 Z12 1)⟩,⟨Z497,(R u51 Z1754 51),(R u123 Z2942 123),Z497⟩,⟨(R (R Z966 u81 81) u115 115),Z2039,Z3521,(R (R Z966 u81 81) u115 115)⟩,⟨Z1212,Z2265,Z4048,Z1212⟩⟩,⟨⟨Z172,(R Z1473 u157 157),Z2733,Z172⟩,⟨(R u15 Z621 15),(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),(R u15 Z621 15)⟩,⟨Z1038,Z2080,Z3849,Z1038⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z4076,Z1236⟩⟩,⟨⟨(R u15 Z302 15),Z1527,(R u63 (R u51 Z2811 51) 63),(R u15 Z302 15)⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1900 u97 97),(R u63 Z3137 63),(R (R Z694 u16 16) u142 142)⟩,⟨(R u18 Z1088 18),(R u34 Z2131 34),Z3928,(R u18 Z1088 18)⟩,⟨(R u18 Z1297 18),(R Z2381 u126 126),Z4128,(R u18 Z1297 18)⟩⟩,⟨⟨Z353,(R u63 (R u15 Z1572 15) 63),Z2901,Z353⟩,⟨(R u80 (R Z825 u79 79) 80),(R Z1984 u167 167),(R u63 Z3271 63),(R u80 (R Z825 u79 79) 80)⟩,⟨(R Z1176 u95 95),(R u123 Z2210 123),Z4018,(R Z1176 u95 95)⟩,⟨Z1369,(R u80 Z2476 80),Z4165,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1427,(R Z2673 u50 50),(R u65 Z28 65)⟩,⟨Z522,Z1779,Z2958,Z522⟩,⟨(R u18 Z981 18),Z2043,Z3637,(R u18 Z981 18)⟩,⟨Z1216,Z2269,Z4054,Z1216⟩⟩,⟨⟨(R u1 Z213 1),Z1490,(R Z2749 u119 119),(R u1 Z213 1)⟩,⟨(R u15 Z633 15),(R u98 Z1841 98),(R u123 (R Z3068 u115 115) 123),(R u15 Z633 15)⟩,⟨Z1051,Z2097,Z3901,Z1051⟩,⟨Z1251,Z2331,Z4105,Z1251⟩⟩,⟨⟨(R u15 Z314 15),Z1534,(R u63 Z2820 63),(R u15 Z314 15)⟩,⟨Z716,(R u34 Z1916 34),(R u63 Z3232 63),Z716⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3935,(R u82 Z1113 82)⟩,⟨(R u82 Z1322 82),(R u63 (R u15 Z2392 15) 63),Z4136,(R u82 Z1322 82)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z1630 u16 16) u160 160),(R (R Z2909 u119 119) u128 128),(R u80 Z388 80)⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3317,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2229,Z4029,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u123 Z1387 123),(R u51 Z2499 51),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1444,(R (R Z2695 u114 114) u115 115),(R u65 Z117 65)⟩,⟨Z546,(R u34 Z1800 34),(R (R Z2990 u50 50) u62 62),Z546⟩,⟨(R u82 Z1000 82),Z2047,Z3703,(R u82 Z1000 82)⟩,⟨Z1224,(R Z2300 u173 173),Z4063,Z1224⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),Z2756,(R u65 Z237 65)⟩,⟨Z652,(R Z1875 u33 33),(R (R Z3094 u59 59) u188 188),Z652⟩,⟨Z1064,(R Z2111 u97 97),Z3908,Z1064⟩,⟨Z1268,Z2356,(R (R Z4113 u62 62) u126 126),Z1268⟩⟩,⟨⟨Z330,(R Z1552 u126 126),(R u63 Z2826 63),Z330⟩,⟨(R u80 Z817 80),(R u98 Z1937 98),(R u63 Z3238 63),(R u80 Z817 80)⟩,⟨Z1142,Z2170,(R (R Z3939 u62 62) u126 126),Z1142⟩,⟨(R u82 Z1331 82),(R u63 Z2399 63),(R (R Z4140 u62 62) u126 126),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u80 Z1649 80),Z2919,(R u65 Z443 65)⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),Z3328,Z922⟩,⟨Z1189,Z2242,Z4034,Z1189⟩,⟨Z1398,(R u51 Z2604 51),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1465,Z2709,(R u65 Z127 65)⟩,⟨(R Z560 u79 79),(R u98 Z1826 98),(R (R Z3016 u114 114) u126 126),(R Z560 u79 79)⟩,⟨Z1021,Z2057,Z3817,Z1021⟩,⟨Z1229,Z2311,Z4069,Z1229⟩⟩,⟨⟨Z261,Z1502,Z2783,Z261⟩,⟨(R Z666 u79 79),Z1892,(R u123 Z3106 123),(R Z666 u79 79)⟩,⟨(R Z1072 u81 81),Z2117,Z3918,(R Z1072 u81 81)⟩,⟨(R Z1285 u81 81),Z2364,Z4121,(R Z1285 u81 81)⟩⟩,⟨⟨Z342,(R u63 (R u15 Z1563 15) 63),(R Z2883 u184 184),Z342⟩,⟨(R u80 Z821 80),Z1958,(R u63 Z3246 63),(R u80 Z821 80)⟩,⟨(R Z1155 u151 151),(R (R Z2196 u59 59) u171 171),Z3951,(R Z1155 u151 151)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2458 u16 16) u176 176),(R (R Z4161 u62 62) u126 126),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1736 98),(R (R Z2933 u59 59) u185 185),(R u65 Z450 65)⟩,⟨Z948,Z2021,Z3491,Z948⟩,⟨Z1196,Z2255,Z4040,Z1196⟩,⟨Z1404,(R (R (R u51 Z2615 51) u59 59) u179 179),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1423,(R u51 Z2652 51),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R u51 Z1763 51),(R u123 Z2952 123),Z512⟩,⟨(R (R Z967 u81 81) u115 115),Z2040,Z3559,(R (R Z967 u81 81) u115 115)⟩,⟨Z1213,Z2266,(R (R Z4049 u62 62) u126 126),Z1213⟩⟩,⟨⟨(R Z188 u66 66),Z1478,Z2736,(R Z188 u66 66)⟩,⟨(R u15 Z622 15),(R u98 Z1837 98),(R u127 (R u123 Z3056 123) 127),(R u15 Z622 15)⟩,⟨Z1039,(R Z2089 u33 33),Z3854,Z1039⟩,⟨Z1239,(R (R Z2328 u111 111) u125 125),Z4077,Z1239⟩⟩,⟨⟨(R u15 Z308 15),Z1528,(R u63 Z2814 63),(R u15 Z308 15)⟩,⟨(R (R Z695 u16 16) u142 142),(R Z1901 u97 97),(R u63 Z3138 63),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1103 82),(R u34 Z2132 34),Z3929,(R u82 Z1103 82)⟩,⟨(R u18 Z1302 18),(R u63 Z2385 63),Z4129,(R u18 Z1302 18)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u63 (R u15 Z1573 15) 63),Z2904,(R (R Z377 u16 16) u136 136)⟩,⟨(R u80 (R Z827 u79 79) 80),Z1985,(R u63 Z3272 63),(R u80 (R Z827 u79 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z4019,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u123 Z1371 123),(R u80 Z2479 80),(R (R Z4166 u62 62) u126 126),(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1428,Z2690,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z531 15),Z1790,(R Z2963 u125 125),(R u15 Z531 15)⟩,⟨(R u18 Z985 18),Z2044,Z3639,(R u18 Z985 18)⟩,⟨Z1217,Z2276,Z4055,Z1217⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),(R u65 Z231 65)⟩,⟨(R u15 Z634 15),Z1850,Z3071,(R u15 Z634 15)⟩,⟨Z1053,Z2102,Z3902,Z1053⟩,⟨(R Z1260 u17 17),Z2333,Z4109,(R Z1260 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),Z1538,(R u63 Z2821 63),(R u15 Z317 15)⟩,⟨Z722,(R u34 Z1918 34),(R u63 Z3234 63),Z722⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3936,(R u82 Z1115 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2394 63),Z4137,(R u82 Z1323 82)⟩⟩,⟨⟨Z402,(R (R Z1631 u16 16) u160 160),(R (R Z2910 u119 119) u128 128),Z402⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),Z3318,(R u82 Z910 82)⟩,⟨Z1182,Z2230,Z4030,Z1182⟩,⟨(R Z1388 u95 95),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1447,(R (R Z2696 u114 114) u115 115),(R u65 Z118 65)⟩,⟨Z547,(R u34 Z1801 34),(R (R Z2991 u50 50) u62 62),Z547⟩,⟨(R u82 Z1007 82),Z2051,Z3756,(R u82 Z1007 82)⟩,⟨Z1226,(R Z2302 u173 173),(R (R Z4064 u62 62) u126 126),Z1226⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z2757,(R u65 Z238 65)⟩,⟨Z654,Z1880,(R (R Z3096 u59 59) u188 188),Z654⟩,⟨Z1065,(R Z2112 u97 97),Z3909,Z1065⟩,⟨Z1273,Z2357,Z4115,Z1273⟩⟩,⟨⟨Z332,(R u63 Z1557 63),Z2859,Z332⟩,⟨(R u80 Z818 80),(R u98 Z1942 98),(R u63 Z3239 63),(R u80 Z818 80)⟩,⟨(R Z1151 u151 151),(R (R Z2191 u59 59) u171 171),Z3945,(R Z1151 u151 151)⟩,⟨(R u82 Z1332 82),(R u63 (R u15 Z2401 15) 63),Z4158,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),Z2922,(R u65 Z446 65)⟩,⟨(R u51 Z926 51),Z2011,Z3417,(R u51 Z926 51)⟩,⟨Z1190,Z2250,Z4035,Z1190⟩,⟨Z1400,(R u51 Z2606 51),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1469 u157 157),(R Z2721 u181 181),(R u65 Z128 65)⟩,⟨Z565,(R u98 Z1827 98),(R (R Z3017 u114 114) u126 126),Z565⟩,⟨Z1023,Z2064,Z3823,Z1023⟩,⟨Z1231,Z2320,Z4070,Z1231⟩⟩,⟨⟨(R Z296 u66 66),Z1503,(R (R Z2804 u114 114) u126 126),(R Z296 u66 66)⟩,⟨(R Z667 u79 79),Z1893,(R Z3123 u128 128),(R Z667 u79 79)⟩,⟨(R Z1074 u81 81),(R u34 Z2122 34),Z3923,(R Z1074 u81 81)⟩,⟨(R Z1286 u81 81),Z2368,Z4122,(R Z1286 u81 81)⟩⟩,⟨⟨Z345,(R u63 Z1568 63),(R Z2884 u184 184),Z345⟩,⟨(R u80 Z822 80),(R Z1979 u167 167),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u80 Z822 80)⟩,⟨Z1156,Z2198,Z3956,Z1156⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2459 u16 16) u176 176),Z4162,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1739 98),(R (R Z2934 u59 59) u185 185),(R u65 Z452 65)⟩,⟨Z949,Z2027,Z3493,Z949⟩,⟨Z1199,Z2258,Z4041,Z1199⟩,⟨Z1407,(R (R (R u51 Z2616 51) u59 59) u179 179),Z1407,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1425,(R u51 Z2655 51),(R u65 Z24 65)⟩,⟨(R u15 Z518 15),(R u51 Z1766 51),(R u123 Z2953 123),(R u15 Z518 15)⟩,⟨Z970,Z2041,Z3613,Z970⟩,⟨Z1214,Z2267,Z4050,Z1214⟩⟩,⟨⟨(R Z189 u66 66),Z1479,(R (R Z2747 u119 119) u125 125),(R Z189 u66 66)⟩,⟨Z628,(R u98 Z1838 98),(R u127 (R u123 Z3057 123) 127),Z628⟩,⟨(R Z1046 u17 17),Z2091,Z3866,(R Z1046 u17 17)⟩,⟨Z1247,Z2329,(R (R Z4078 u62 62) u126 126),Z1247⟩⟩,⟨⟨(R u15 Z309 15),Z1529,(R u63 Z2815 63),(R u15 Z309 15)⟩,⟨(R u80 Z701 80),(R Z1903 u97 97),(R u63 Z3139 63),(R u80 Z701 80)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3930,(R u82 Z1107 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2388 63),Z4131,(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 Z384 80),Z1606,(R (R Z2906 u119 119) u128 128),(R u80 Z384 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1988,(R u63 Z3273 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z4023,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u123 Z1376 123),(R (R Z2482 u111 111) u128 128),(R (R Z4167 u62 62) u126 126),(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨Z88,Z1433,Z2691,Z88⟩,⟨Z541,(R (R Z1795 u97 97) u115 115),Z2965,Z541⟩,⟨(R u82 Z997 82),Z2045,Z3641,(R u82 Z997 82)⟩,⟨Z1218,(R Z2297 u173 173),Z4060,Z1218⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R u65 Z232 65)⟩,⟨Z650,Z1852,(R (R Z3092 u59 59) u188 188),Z650⟩,⟨Z1058,Z2103,Z3903,Z1058⟩,⟨Z1262,Z2338,Z4110,Z1262⟩⟩,⟨⟨(R u15 Z320 15),Z1540,(R u63 (R u51 Z2823 51) 63),(R u15 Z320 15)⟩,⟨(R u80 Z815 80),(R u98 Z1932 98),(R u63 Z3235 63),(R u80 Z815 80)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3937,(R u82 Z1120 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2396 63),Z4138,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u80 Z1644 80),(R Z2911 u128 128),(R u1 Z426 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2008 u111 111) u119 119),Z3324,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1185,Z2233,Z4032,Z1185⟩,⟨Z1394,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1452,(R (R Z2697 u114 114) u115 115),(R u65 Z125 65)⟩,⟨Z554,(R u34 Z1802 34),Z3001,Z554⟩,⟨(R u82 Z1009 82),Z2054,Z3774,(R u82 Z1009 82)⟩,⟨Z1227,Z2307,Z4067,Z1227⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R (R Z2779 u50 50) u62 62),(R u65 Z239 65)⟩,⟨Z663,Z1881,(R u123 Z3099 123),Z663⟩,⟨Z1069,(R Z2114 u97 97),Z3916,Z1069⟩,⟨Z1274,Z2359,Z4119,Z1274⟩⟩,⟨⟨Z333,(R u63 Z1560 63),Z2870,Z333⟩,⟨(R u80 Z819 80),(R u98 Z1943 98),(R u63 Z3240 63),(R u80 Z819 80)⟩,⟨(R Z1153 u151 151),(R (R Z2193 u59 59) u171 171),Z3946,(R Z1153 u151 151)⟩,⟨Z1337,(R u63 (R u15 Z2402 15) 63),Z4159,Z1337⟩⟩,⟨⟨(R u65 Z447 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2930,(R u65 Z447 65)⟩,⟨Z934,Z2019,Z3488,Z934⟩,⟨Z1191,Z2253,Z4038,Z1191⟩,⟨Z1401,(R u51 Z2610 51),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1470 u157 157),(R Z2722 u181 181),(R u65 Z129 65)⟩,⟨Z615,(R u98 Z1828 98),(R u127 (R u123 Z3045 123) 127),Z615⟩,⟨Z1027,Z2067,Z3847,Z1027⟩,⟨Z1234,(R (R Z2323 u111 111) u125 125),Z4074,Z1234⟩⟩,⟨⟨(R Z298 u66 66),Z1508,(R (R Z2805 u114 114) u126 126),(R Z298 u66 66)⟩,⟨(R Z668 u79 79),Z1894,(R u63 Z3135 63),(R Z668 u79 79)⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3924,(R u18 Z1077 18)⟩,⟨Z1288,Z2370,(R (R Z4123 u62 62) u126 126),Z1288⟩⟩,⟨⟨(R Z347 u79 79),(R u63 (R u15 Z1569 15) 63),Z2897,(R Z347 u79 79)⟩,⟨(R u80 Z823 80),(R Z1982 u167 167),(R u63 Z3269 63),(R u80 Z823 80)⟩,⟨Z1158,(R u123 Z2199 123),Z3959,Z1158⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2460 u16 16) u176 176),Z4163,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨Z455,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2938 u59 59) u185 185),Z455⟩,⟨Z951,Z2030,Z3495,Z951⟩,⟨Z1210,Z2261,Z4045,Z1210⟩,⟨Z1412,(R (R (R u51 Z2619 51) u59 59) u179 179),Z1412,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,(R u51 Z2656 51),(R u65 Z25 65)⟩,⟨(R u15 Z519 15),Z1777,(R u123 Z2954 123),(R u15 Z519 15)⟩,⟨(R u18 Z971 18),Z2042,Z3632,(R u18 Z971 18)⟩,⟨Z1215,Z2268,Z4053,Z1215⟩⟩,⟨⟨(R Z190 u66 66),Z1481,(R (R Z2748 u119 119) u125 125),(R Z190 u66 66)⟩,⟨(R u15 Z631 15),(R u98 Z1839 98),(R u127 (R u123 Z3063 123) 127),(R u15 Z631 15)⟩,⟨(R Z1048 u17 17),Z2096,Z3868,(R Z1048 u17 17)⟩,⟨Z1248,Z2330,Z4104,Z1248⟩⟩,⟨⟨Z310,Z1532,(R u63 (R u51 Z2817 51) 63),Z310⟩,⟨(R u80 Z713 80),(R u34 Z1910 34),(R u63 Z3140 63),(R u80 Z713 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3931,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2390 63),(R (R Z4132 u62 62) u126 126),(R u82 Z1319 82)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z1629 u16 16) u160 160),(R (R Z2907 u119 119) u128 128),(R u80 Z387 80)⟩,⟨(R u82 Z906 82),Z1997,(R u63 Z3274 63),(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2228,Z4025,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u123 Z1382 123),Z2488,(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1438,Z2692,(R u65 Z115 65)⟩,⟨Z542,(R (R Z1796 u97 97) u115 115),Z2969,Z542⟩,⟨(R u82 Z998 82),Z2046,Z3661,(R u82 Z998 82)⟩,⟨Z1223,(R Z2299 u173 173),Z4061,Z1223⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z2753,(R u65 Z233 65)⟩,⟨Z651,Z1866,(R (R Z3093 u59 59) u188 188),Z651⟩,⟨Z1063,Z2109,Z3906,Z1063⟩,⟨Z1267,Z2344,Z4112,Z1267⟩⟩,⟨⟨Z329,(R Z1551 u126 126),(R u63 (R u51 Z2824 51) 63),Z329⟩,⟨(R u80 Z816 80),(R u98 Z1936 98),(R u63 Z3236 63),(R u80 Z816 80)⟩,⟨Z1129,(R u98 Z2160 98),Z3938,Z1129⟩,⟨(R u82 Z1329 82),(R u63 (R u15 Z2398 15) 63),Z4139,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u80 Z1646 80),Z2912,(R u65 Z437 65)⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z3327,Z917⟩,⟨Z1186,Z2240,(R (R Z4033 u62 62) u126 126),Z1186⟩,⟨Z1397,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1454,Z2700,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),(R u34 Z1810 34),Z3007,(R Z559 u79 79)⟩,⟨(R u82 Z1011 82),Z2056,Z3794,(R u82 Z1011 82)⟩,⟨Z1228,Z2309,Z4068,Z1228⟩⟩,⟨⟨Z249,Z1501,Z2782,Z249⟩,⟨Z664,Z1886,(R u123 Z3105 123),Z664⟩,⟨(R Z1070 u81 81),(R Z2115 u97 97),(R (R Z3917 u62 62) u126 126),(R Z1070 u81 81)⟩,⟨Z1280,Z2362,Z4120,Z1280⟩⟩,⟨⟨Z336,(R u63 Z1562 63),(R Z2881 u184 184),Z336⟩,⟨(R u80 Z820 80),(R u98 Z1948 98),(R u63 Z3244 63),(R u80 Z820 80)⟩,⟨(R Z1154 u151 151),(R (R Z2195 u59 59) u171 171),Z3949,(R Z1154 u151 151)⟩,⟨Z1341,Z2435,Z4160,Z1341⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1735 98),Z2931,(R u65 Z449 65)⟩,⟨(R u51 Z935 51),Z2020,Z3489,(R u51 Z935 51)⟩,⟨Z1192,Z2254,Z4039,Z1192⟩,⟨Z1402,(R u51 Z2613 51),Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1471 u157 157),(R Z2726 u181 181),(R u65 Z130 65)⟩,⟨Z618,(R u98 Z1829 98),(R u127 (R u123 Z3050 123) 127),Z618⟩,⟨Z1032,Z2076,Z3848,Z1032⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z4075,Z1235⟩⟩,⟨⟨Z300,Z1512,(R u63 Z2808 63),Z300⟩,⟨(R Z670 u79 79),Z1898,(R u63 Z3136 63),(R Z670 u79 79)⟩,⟨(R u18 Z1087 18),(R u34 Z2128 34),Z3925,(R u18 Z1087 18)⟩,⟨(R u18 Z1290 18),(R Z2380 u126 126),Z4124,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z348 u79 79),(R u63 Z1571 63),Z2898,(R Z348 u79 79)⟩,⟨(R u80 (R Z824 u79 79) 80),(R Z1983 u167 167),(R u63 Z3270 63),(R u80 (R Z824 u79 79) 80)⟩,⟨Z1167,(R u123 Z2204 123),(R (R Z3960 u62 62) u126 126),Z1167⟩,⟨(R (R Z1367 u59 59) u155 155),(R u80 Z2474 80),(R (R Z4164 u62 62) u126 126),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R Z483 u2 2),Z1746,(R u123 Z2941 123),(R Z483 u2 2)⟩,⟨Z960,Z2031,Z3496,Z960⟩,⟨Z1211,Z2262,Z4046,Z1211⟩,⟨Z1413,(R (R (R u51 Z2620 51) u59 59) u179 179),Z1413,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
