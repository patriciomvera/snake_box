import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564270217) (lf 141838208024582) (lf 141838208024582)) (node (lf 7969822190145161576596) (lf 4353927053985891008550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816082649227) (lf 138555110105330) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416639129) (lf 131951059927056) (lf 12416639129) (lf 12416639129))) (node (node (lf 13490069641) (lf 7583965201) (lf 13490069641) (lf 13490069641)) (node (lf 8117414157133615939732) (lf 130307900334251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768688270) (lf 136904835801273) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826858) (lf 128654538260526) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11745239183) (lf 14832803989) (lf 11745239183) (lf 11745239183)) (node (lf 12953329821) (lf 925807) (lf 12953329821) (lf 12953329821)) (node (lf 16174686353) (lf 2072701) (lf 16174686353) (lf 16174686353)) (node (lf 4362592315) (lf 133053390143546) (lf 4362592315) (lf 4362592315))) (node (node (lf 116558434312338) (lf 8389369885) (lf 116558434312338) (lf 116558434312338)) (node (lf 127005338427527) (lf 4501537042520553046098) (lf 127005338427527) (lf 127005338427527)) (node (lf 4353710854812276670486) (lf 8658067577) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 106115489988768) (lf 138553901154406) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 9799024774) (lf 14832738507) (lf 9799024774) (lf 9799024774)) (node (lf 3959660571) (lf 1044962122311188646) (lf 3959660571) (lf 3959660571)) (node (lf 102266259726474) (lf 8121147507) (lf 102266259726474) (lf 102266259726474)) (node (lf 16711688377) (lf 131951596797976) (lf 16711688377) (lf 16711688377))) (node (node (lf 13624270987) (lf 114912656949392) (lf 13624270987) (lf 13624270987)) (node (lf 1319063) (lf 129207784521898) (lf 1319063) (lf 1319063)) (node (lf 35737416622097) (lf 136904768684216) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850312) (lf 64877092192278) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106113677893785) (lf 7449960495) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816619585683) (lf 139104597410012) (lf 102816619585683) (lf 102816619585683)) (node (lf 4228341807) (lf 133053792796736) (lf 4228341807) (lf 4228341807))) (node (node (lf 10268893331) (lf 121510263619740) (lf 10268893331) (lf 10268893331)) (node (lf 1368201) (lf 134706483716275) (lf 1368201) (lf 1368201)) (node (lf 101167352135846) (lf 8658034753) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 138554572243056) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208351879) (lf 14027432077) (lf 11208351879) (lf 11208351879)) (node (lf 102814874558611) (lf 136905372803303) (lf 102814874558611) (lf 102814874558611)) (node (lf 1433647) (lf 974963) (lf 1433647) (lf 1433647)) (node (lf 4501284810151336230954) (lf 100066027552796) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 85771571798154) (lf 7852433491) (lf 85771571798154) (lf 85771571798154)) (node (lf 1237135) (lf 132507057873101) (lf 1237135) (lf 1237135)) (node (lf 12953460911) (lf 1024123) (lf 12953460911) (lf 12953460911)) (node (lf 106115557187741) (lf 128655075131446) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10403094675) (lf 136903761928345) (lf 10403094675) (lf 10403094675)) (node (lf 12282355879) (lf 1974385) (lf 12282355879) (lf 12282355879)) (node (lf 102266796662930) (lf 1056891) (lf 102266796662930) (lf 102266796662930)) (node (lf 4722659250934311747632) (lf 1966192) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 100615582834823) (lf 63229100089443) (lf 100615582834823) (lf 100615582834823)) (node (lf 1908913) (lf 1099011914909499570) (lf 1908913) (lf 1908913)) (node (lf 1515577) (lf 3326245) (lf 1515577) (lf 1515577)) (lf 15436677319))) (node (node (node (lf 13356032135) (lf 60478508843022) (lf 13356032135) (lf 13356032135)) (node (lf 121506572230805) (lf 16712081641) (lf 121506572230805) (lf 121506572230805)) (node (lf 4058562945234340462606) (lf 70926621122617) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 103916399648939) (lf 102266258800686) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1140973575) (lf 14832836821) (lf 1140973575) (lf 1140973575)) (node (lf 35736342732817) (lf 138554371817676) (lf 35736342732817) (lf 35736342732817)) (node (lf 132504104607919) (lf 8255332411) (lf 132504104607919) (lf 132504104607919)) (node (lf 105565801365660) (lf 138550679928886) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 12013756563) (lf 136354006106264) (lf 12013756563) (lf 12013756563)) (node (lf 15503646887) (lf 132506990543024) (lf 15503646887) (lf 15503646887)) (node (lf 7852204085) (lf 1007679) (lf 7852204085) (lf 7852204085)) (node (lf 106115557171361) (lf 128658296356966) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 1253401) (lf 16242262243) (lf 1253401) (lf 1253401)) (node (lf 1400875) (lf 13724936103172250435636) (lf 1400875) (lf 1400875)) (node (lf 66524816023577) (lf 95667175669776) (lf 66524816023577) (lf 66524816023577)) (lf 15638012103)))) (node (node (node (node (lf 1138823) (lf 876619) (lf 1138823) (lf 1138823)) (node (lf 7969822190145161576584) (lf 128108608643239) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 129205167055019) (lf 136355885498580) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711622839) (lf 95667712540696) (lf 16711622839) (lf 16711622839))) (node (node (lf 900803498022609030) (lf 132505178579089) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10805797007) (lf 129758144512202) (lf 10805797007) (lf 10805797007)) (node (lf 96768768655502) (lf 136905574121688) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826842) (lf 131953073193006) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11745222795) (lf 16443416725) (lf 11745222795) (lf 11745222795)) (node (lf 10805780625) (lf 7584210991) (lf 10805780625) (lf 10805780625)) (node (lf 1080969475564880016) (lf 4722929499901061201980) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 4362592311) (lf 138550948364346) (lf 4362592311) (lf 4362592311))) (node (node (lf 116558702747794) (lf 139103053717661) (lf 116558702747794) (lf 116558702747794)) (node (lf 127005875298439) (lf 4501537042520553046066) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957927) (lf 8658067569) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115221553312) (lf 131957099724906) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 9597689991) (lf 15906480331) (lf 9597689991) (lf 9597689991)) (node (lf 10537361555) (lf 127558852591782) (lf 10537361555) (lf 10537361555)) (node (lf 128654538793098) (lf 991351) (lf 128654538793098) (lf 128654538793098)) (node (lf 136902151184537) (lf 136349643374616) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 11476885643) (lf 1728595) (lf 11476885643) (lf 11476885643)) (node (lf 1319055) (lf 1941613) (lf 1319055) (lf 1319055)) (node (lf 62126769446959) (lf 1121530463204868280) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674638256168252833928) (lf 1777753) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 19596214316) (lf 909415) (lf 19596214316) (lf 19596214316)) (node (lf 133603213631667) (lf 139104597409980) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228309039) (lf 138551351017536) (lf 4228309039) (lf 4228309039))) (node (node (lf 100615582834835) (lf 138553297895580) (lf 100615582834835) (lf 100615582834835)) (node (lf 1908903) (lf 134156727894226) (lf 1908903) (lf 1908903)) (node (lf 101167352135830) (lf 8657969217) (lf 101167352135830) (lf 101167352135830)) (node (lf 14228750536) (lf 136355683172466) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 13355835527) (lf 13355835527)) (node (lf 102814874558603) (lf 16175145191) (lf 102814874558603) (lf 102814874558603)) (node (lf 4058562945784431853606) (lf 7986896951) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 4501284810151336230938) (lf 105563585773596) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 112159850864778) (lf 14564368595) (lf 112159850864778) (lf 112159850864778)) (node (lf 87971266216078) (lf 139104127639757) (lf 87971266216078) (lf 87971266216078)) (node (lf 11879702673) (lf 8389615675) (lf 11879702673) (lf 11879702673)) (node (lf 139101174472891) (lf 131953610063926) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013707411) (lf 136354006204616) (lf 12013707411) (lf 12013707411)) (node (lf 11745419399) (lf 132507057856721) (lf 11745419399) (lf 11745419399)) (node (lf 133053390700723) (lf 1056887) (lf 133053390700723) (lf 133053390700723)) (node (lf 4722659250934311747616) (lf 1982578) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 12282159251) (lf 133606435250403) (lf 12282159251) (lf 12282159251)) (node (lf 1908921) (lf 133605831098546) (lf 1908921) (lf 1908921)) (node (lf 35737953558553) (lf 3309867) (lf 35737953558553) (lf 35737953558553)) (lf 13423403142))) (node (node (node (lf 7305658333200028598407) (lf 60478508810254) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103914386137229) (lf 16712016073) (lf 103914386137229) (lf 103914386137229)) (node (lf 97318524510351) (lf 136905641238745) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399648923) (lf 105564793733166) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 3154255887) (lf 16443449557) (lf 3154255887) (lf 3154255887)) (node (lf 35736342700049) (lf 138554573168844) (lf 35736342700049) (lf 35736342700049)) (node (lf 132503030849681) (lf 1007723) (lf 132503030849681) (lf 132503030849681)) (node (lf 138551351550138) (lf 105565599039546) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 14161436819) (lf 67076383981642) (lf 14161436819) (lf 14161436819)) (node (lf 15503515783) (lf 132506722107568) (lf 15503515783) (lf 15503515783)) (node (lf 4353710855362368127014) (lf 974911) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115557105825) (lf 131956831289446) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 119307280507017) (lf 1892455) (lf 119307280507017) (lf 119307280507017)) (node (lf 58827831877675) (lf 139104933028083) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953526455) (lf 105562780467216) (lf 12953526455) (lf 12953526455)) (lf 14564335817)))) (node (node (node (node (lf 1204359) (lf 13691871370) (lf 1204359) (lf 1204359)) (node (lf 7969822190145161560200) (lf 127558852821190) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 129204361715851) (lf 138554908754132) (lf 129204361715851) (lf 129204361715851)) (node (lf 136901614297241) (lf 105563317338136) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403045515) (lf 132505178546321) (lf 10403045515) (lf 10403045515)) (node (lf 1319067) (lf 129758144512170) (lf 1319067) (lf 1319067)) (node (lf 96218677297294) (lf 136905574121656) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643761306) (lf 133052584837166) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11745222791) (lf 64877092290630) (lf 11745222791) (lf 11745222791)) (node (lf 12953329817) (lf 7449960551) (lf 12953329817) (lf 12953329817)) (node (lf 1466419) (lf 4722929499900524331068) (lf 1466419) (lf 1466419)) (node (lf 4362592303) (lf 1572928) (lf 4362592303) (lf 4362592303))) (node (node (lf 1237015) (lf 139103053652125) (lf 1237015) (lf 1237015)) (node (lf 1450151) (lf 4501537042520552914994) (lf 1450151) (lf 1450151)) (node (lf 101717107957911) (lf 8658067521) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679561) (lf 133056611369066) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208302727) (lf 14832771277) (lf 11208302727) (lf 11208302727)) (node (lf 10537361547) (lf 127008761233574) (lf 10537361547) (lf 10537361547)) (node (lf 128655344099466) (lf 8121147447) (lf 128655344099466) (lf 128655344099466)) (node (lf 16711622809) (lf 138548666662936) (lf 16711622809) (lf 16711622809))) (node (node (lf 13624500363) (lf 942163) (lf 13624500363) (lf 13624500363)) (node (lf 1269911) (lf 68727060930667) (lf 1269911) (lf 1269911)) (node (lf 62125695688721) (lf 8389615731) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723839311931) (lf 1490998) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5570256915) (lf 8120901657) (lf 5570256915) (lf 5570256915)) (node (lf 1368103) (lf 7449927727) (lf 1368103) (lf 1368103)) (node (lf 133602945163411) (lf 139104597278908) (lf 133602945163411) (lf 133602945163411)) (node (lf 1581121) (lf 1884262) (lf 1581121) (lf 1581121))) (node (node (lf 10268893319) (lf 138553297830044) (lf 10268893319) (lf 10268893319)) (node (lf 1515697) (lf 134156727894194) (lf 1515697) (lf 1515697)) (node (lf 101167352037526) (lf 3293443) (lf 101167352037526) (lf 101167352037526)) (lf 1630279))) (node (node (node (lf 11208417415) (lf 14832738445) (lf 11208417415) (lf 11208417415)) (node (lf 12550627475) (lf 16712016103) (lf 12550627475) (lf 12550627475)) (node (lf 4058562945784431853582) (lf 974951) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 4501284810151336165402) (lf 1277980) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 1171471) (lf 14832804051) (lf 1171471) (lf 1171471)) (node (lf 1318945) (lf 139104396091597) (lf 1318945) (lf 1318945)) (node (lf 16174686383) (lf 8255332459) (lf 16174686383) (lf 16174686383)) (node (lf 139100906021021) (lf 133053121708086) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013723795) (lf 119311240331416) (lf 12013723795) (lf 12013723795)) (node (lf 15503581351) (lf 132506990739664) (lf 15503581351) (lf 15503581351)) (node (lf 133053122240658) (lf 1056879) (lf 133053122240658) (lf 133053122240658)) (node (lf 4722659250934311682080) (lf 2031736) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 12282159239) (lf 15705358563) (lf 12282159239) (lf 12282159239)) (node (lf 1908873) (lf 2007157) (lf 1908873) (lf 1908873)) (node (lf 66524816023607) (lf 3318163) (lf 66524816023607) (lf 66524816023607)) (lf 14027399367))) (node (node (node (lf 10268778631) (lf 60478106157070) (lf 10268778631) (lf 10268778631)) (node (lf 6936696433977169445004) (lf 4501501009324950503466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96218744414351) (lf 136905641238713) (lf 96218744414351) (lf 96218744414351)) (node (lf 103916399583387) (lf 1425454) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 9731956875) (lf 14564368533) (lf 9731956875) (lf 9731956875)) (node (lf 10805813401) (lf 7584211051) (lf 10805813401) (lf 10805813401)) (node (lf 12953460881) (lf 8255266875) (lf 12953460881) (lf 12953460881)) (node (lf 138551150198940) (lf 1523770) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 7748434236364146507923) (lf 67076383916058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617059360903) (lf 1085497268139327664) (lf 100617059360903) (lf 100617059360903)) (node (lf 4353710855362368126998) (lf 909375) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 106115490054320) (lf 133056342933606) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 6789122479188201341064) (lf 4353927054535982596134) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 58827831894059) (lf 136905641320661) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115288719513) (lf 1179664) (lf 106115288719513) (lf 106115288719513)) (lf 15638077641)))) (node (node (node (node (lf 1204363) (lf 14027432139) (lf 1204363) (lf 1204363)) (node (lf 1269787) (lf 127558852821158) (lf 1269787) (lf 1269787)) (node (lf 129205167022219) (lf 138555110105300) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953526425) (lf 1245208) (lf 12953526425) (lf 12953526425))) (node (node (lf 11476787339) (lf 131955422757064) (lf 11476787339) (lf 11476787339)) (node (lf 10805764239) (lf 129758144315562) (lf 10805764239) (lf 10805764239)) (node (lf 1450033) (lf 136905573990584) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 136351119769646) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 6493974569610265067656) (lf 64877092290582) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953329809) (lf 909419) (lf 12953329809) (lf 12953329809)) (node (lf 63225878470707) (lf 139104664527037) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228341815) (lf 131954281152576) (lf 4228341815) (lf 4228341815))) (node (node (lf 3691192343) (lf 138553297895628) (lf 3691192343) (lf 3691192343)) (node (lf 1515687) (lf 4501537041969656250418) (lf 1515687) (lf 1515687)) (node (lf 100617327796375) (lf 8658034801) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745097) (lf 138554169589866) (lf 1745097) (lf 1745097)))) (node (node (node (lf 10134610055) (lf 15906513101) (lf 10134610055) (lf 10134610055)) (node (lf 12550643867) (lf 1908841) (lf 12550643867) (lf 12550643867)) (node (lf 4094009387) (lf 7986896999) (lf 4094009387) (lf 4094009387)) (node (lf 1531963) (lf 95667980976156) (lf 1531963) (lf 1531963))) (node (node (lf 86321394720907) (lf 14228807826) (lf 86321394720907) (lf 86321394720907)) (node (lf 1269903) (lf 139104396091627) (lf 1269903) (lf 1269903)) (node (lf 62126769446929) (lf 8389615723) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723839311901) (lf 126456051843126) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10134659219) (lf 136903762026649) (lf 10134659219) (lf 10134659219)) (node (lf 56628540203047) (lf 909359) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213598867) (lf 139104060407996) (lf 133603213598867) (lf 133603213598867)) (node (lf 35738221944865) (lf 1917034) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 12282175639) (lf 1859683) (lf 12282175639) (lf 12282175639)) (node (lf 1450121) (lf 134156727763122) (lf 1450121) (lf 1450121)) (node (lf 100617260679318) (lf 3350935) (lf 100617260679318) (lf 100617260679318)) (lf 843847))) (node (node (node (lf 13355901063) (lf 60478508843078) (lf 13355901063) (lf 13355901063)) (node (lf 12550627467) (lf 136905372803273) (lf 12550627467) (lf 12550627467)) (node (lf 4058562945784431820814) (lf 974903) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 4501284809600976371738) (lf 100067235512366) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 1140973579) (lf 16443416787) (lf 1140973579) (lf 1140973579)) (node (lf 35736342732825) (lf 131957302051020) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751783057) (lf 1007731) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472861) (lf 136351656640566) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161207443) (lf 136354006204568) (lf 14161207443) (lf 14161207443)) (node (lf 12282290311) (lf 132506990739632) (lf 12282290311) (lf 12282290311)) (node (lf 133053390676114) (lf 1056831) (lf 133053390676114) (lf 133053390676114)) (node (lf 4722659250934043246624) (lf 2064508) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 819738705199775878) (lf 16242229475) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1044936280432230536) (lf 68727597867123) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 66524279136281) (lf 3342709) (lf 66524279136281) (lf 66524279136281)) (lf 14564270279))) (node (node (node (lf 10268844169) (lf 1712209) (lf 10268844169) (lf 10268844169)) (node (lf 8117288054694580748428) (lf 4501501008774590709802) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96768768688294) (lf 136905641107641) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816351084699) (lf 126455514972206) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 9731956871) (lf 16443482325) (lf 9731956871) (lf 9731956871)) (node (lf 10805813393) (lf 7584211047) (lf 10805813393) (lf 10805813393)) (node (lf 16174817457) (lf 1007675) (lf 16174817457) (lf 16174817457)) (node (lf 138551351550108) (lf 128655343566906) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 86321931657363) (lf 67075712827418) (lf 86321931657363) (lf 86321931657363)) (node (lf 127005875364007) (lf 1990771) (lf 127005875364007) (lf 127005875364007)) (node (lf 4353710855362368028694) (lf 576527830432464958) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 106115490054304) (lf 136354877866086) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 7969714099905612644488) (lf 4353927054535982366758) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 10994520702001000833034) (lf 139104933028053) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 136902151184567) (lf 126453501706256) (lf 136902151184567) (lf 136902151184567)) (lf 15638143177)))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b6096812f0735 0x4b41bc812b06f5 0xde60fd81ea825b 0xdee1ed82c3073d) (w 0xdec15f82cd0745 0xfb609481d686f7 0xa12140c0cf0501 0x70c1cb43ef84e6)) (q (w 0xcfc1af4397838a 0xfce073816a87e3 0x40c09243f582de 0xfe6067811287ef) (w 0xe6a1fdc12b03ad 0x70c1d443fd8392 0xc541ef43ff8382 0xc5c1db43df8616))) (q (q (w 0x3f408a43b78616 0x7140e083988803 0x100e0a780088733 0xbba202c2af05a9) (w 0x7040ea42ef85f6 0x102609f81e2880f 0xf5a205c3310785 0xc5c1dc440d86ca)) (q (w 0x104606f816e881f 0xf52209c0f10649 0x10561d683c502ea 0xd0a20bc30b07a9) (w 0xdbc1b84343865a 0xbec19340cb8196 0xdc6075832886df 0xe6a20cc103023d)))) (q (q (q (w 0x70c1d6439b8396 0xc441e4441b878a 0x107e09c81dc883b 0xc8a210c2fb05d9) (w 0xd841ea442385f6 0xd9e1b383d4884b 0x109e1e2836907a9 0x10a606a82930515)) (q (w 0x10ae19d833f077d 0x18a216c0df0249 0x14602882410132 0x48a04cc271079d) (w 0x10be06882418262 0x5aa1b3c36707a1 0x7fc16d44318292 0xb241d1443383f6))) (q (q (w 0xaf41d0443587c6 0xf5a21ac4350586 0x57a21bc39504c2 0x51c0c9443980ce) (w 0xb5c10782b88877 0x8f4031443d85b6 0x1106077807c887f 0x110e03a80730011)) (q (w 0x57a1a2c2ad0689 0x3340af444582ee 0x9c01482a8888f 0x5d60ba81d68053) (w 0x74a224c2af0549 0x51c0ad444b8356 0x1136072812082b7 0xd3a222c445070d))))) (q (q (q (q (w 0x19c0ae444f847e 0x114e033838688a3 0xe061d181290701 0xe0222ac1110256) (w 0x3f40894381825a 0xb5407882d888af 0x8ec10081ea88b3 0x117617b82e088b7)) (q (w 0x9f222fc3050645 0x69a230c28f019e 0x3cc1934463828a 0x3c419444658646) (w 0x11a6082812488cf 0x11ae0f080ed03bd 0x69a236c14b02dd 0x8ec1a4446f8296))) (q (q (w 0x8601081ea88e3 0x9b2239c1f703e5 0x101a135c26b03d2 0xd440e9426d8356) (w 0x52c179447586b2 0xc26184835e88ef 0x11e60fe81f50515 0xb5a23dc36b06bd)) (q (w 0xa4416d447d827e 0x32606481de88ff 0x492240c203053d 0xb3c1af444d889a) (w 0x121603382488907 0x1212243c0650491 0xa4c1434489849a 0x4f40f1448b81b2)))) (q (q (q (w 0x123e072816c891b 0x922248c1b703bd 0x6040b6449383de 0x32206bc0d7092b) (w 0xb4c19140c9836e 0x1266198835e892f 0x77210bc1ef042d 0x7bc122449b827e)) (q (w 0x1276076816c848b 0xca224fc17b02d1 0xa5414384a181ce 0x129606c82868947) (w 0x129e143801903e5 0xa4419144a9850a 0x12b617d83488957 0x12be19480f103c5))) (q (q (w 0x812258c29905a9 0x12ce15282a3005a 0x12d604781b10345 0x75a25bc29105a9) (w 0x7341c044b982e6 0xe060218468839b 0x582038c07101ad 0xcc412d40d7838e)) (q (w 0x12ee18b835e88d3 0x61ba836d0001 0x85a1b6c05b045d 0xd7a10bc2c50406) (w 0xcec1af42c5858a 0xae015810a86eb 0x101a25ec10b034d 0x80c12f4407835a)))))) (q (q (q (q (q (w 0x12fe033824684bf 0x8de176823705e5 0x12aa260c2c706e9 0x1cc0b544c385fa) (w 0x6cc1a744c5829a 0x11a61018468898f 0xd32264c33706bd 0xb041af44cb836a)) (q (w 0x133e0088008899b 0x9bc170c2f505c1 0x916116824489a3 0xd22269c33906bd) (w 0xcdc12d44d5856e 0xa8c103845889af 0x98c13281ea840f 0x99606c849484c7))) (q (q (w 0x11c222cc1e904a5 0x7f416b44718472 0x9cc151449585b2 0xa340fc828689b3) (w 0x136e0d981a483f3 0x9cc26c82090965 0x13760aa81a689b3 0x137e0fd81ff0809)) (q (w 0x41c049c0930349 0x12160f7848489c3 0x5a2015c02b0345 0x13c03144e38296) (w 0x862031c083010a 0x7dc25442198406 0x93c0f544a9850a 0x8341bc44e584a2)))) (q (q (q (w 0x3b419443798472 0x1640aa44e785ae 0xca2274c1a1034a 0x5240b744eb831a) (w 0x13be0c1832889db 0xa6427344f1852a 0xa0c0b644e7855e 0x5c23942838642)) (q (w 0x13ce04380b28643 0x1192122c30f0489 0xdb417644f585f6 0xac40f5436d85d6) (w 0xb1619a82c48563 0xabc26f847104a5 0xbde17b834289ef 0x77a1a1c1e704d1))) (q (q (w 0x8d425644f982fe 0x137c23881ea89f7 0x3b416d44df855e 0x11660f2845889fb) (w 0x69a27fc29308f9 0x7b41244501829e 0x14160a282e68a07 0x13aa283c2f505c9)) (q (w 0x8b412344eb852a 0x142e20181a28a13 0xc8a286c24d074d 0x96a191c34906f2) (w 0x624194450f845a 0x144e11d83048a23 0x1cc0ab4515864a 0x77a0abc16902da))))) (q (q (q (q (w 0x9bc13e45178182 0x146e08081a48a33 0x69a28ec0f90229 0x41c0d3451f8206) (w 0xcbe19783448a43 0x134a0eac12b03a9 0x8cc1754345861e 0x4ec09044d38476)) (q (w 0x148e13984d28277 0x492292c233045d 0x2540044527821a 0x82c1024529812e) (w 0x962102c2a9054a 0x78a105c25703ce 0x96609e8257830e 0x7aa0a7c14f0345))) (q (q (w 0x9cc29184a903fe 0x148e06a811e8553 0x14ae0d280590341 0x1422296c51d034d) (w 0xa3c13e45098622 0x111e223828c84fb 0x22297c50502dd 0x40426e453180aa)) (q (w 0x14ce06f816c89bb 0x9b229ac0fd079d 0xef2136c3950172 0x7fc14545358a6a) (w 0xd2c10982688a6f 0x3e42314539869a 0x12e609584b888c7 0x45a13fc0cf04fd)))) (q (q (q (w 0x3f40c8453b8076 0x44009828c81fb 0x14f603a85308023 0xf3229fc16d02d2) (w 0x10cc1584541819e 0xb5614b82d48563 0x134c2a1c2fb06d9 0xdb22a2c2fb08ca)) (q (w 0xe6c1d5454789a6 0x78c0df4397872e 0x15041d6439b813e 0x152607683248a83) (w 0xdca2a3c54708c9 0x482000c0ff0002 0x133a07fc1010086 0x96090811f004a))) (q (q (w 0x862172c22d05c9 0xc1a10cc35d0442 0x221b9c2ed046e 0x152e02184cf808a) (w 0x7ca1fec3fd0775 0xa3400981f983f2 0x153e13982868a9b 0x47a2a8c0ed0245)) (q (w 0x40c2a9c0ed01ce 0x876101821c8aab 0xc0a2abc1870789 0x6041d64303889e) (w 0x155e2ab81c3089f 0xef2180c3030601 0xe641fe43038a52 0xeec0e383aa8733))))))) (q (q (q (q (q (q (w 0xabc16b43bb87fe 0xffe0ce81e087fb 0x8761ae821d079d 0x15661ce81cb0759) (w 0x1f22adc2fb0695 0x1b400e8083087e 0x61c09881e2887f 0x157e0c481e28abb)) (q (w 0x84c15b45618262 0x77c2ab8386856f 0x4920cec19d078a 0x70c022819d01a6) (w 0x4c41c2419d8ab2 0x2cc00a806d0246 0x156402281c3033a 0x404004419d875a))) (q (q (w 0x159629182768ac7 0x159e0d380530881 0x15642b4c1010899 0x1a4059456b8012) (w 0x15ae2b5856d812a 0x159a2b7c54b0ab1 0x78c1e245678236 0x15bc04a80690ace)) (q (w 0xe1c2ac85570ad6 0x6760ce83ad0386 0xe6c2b3c0e70245 0x6cc018826b0262) (w 0x2cc02780550346 0x78a018c007012a 0x1b4004426b8ace 0x78408d81a48737)))) (q (q (q (w 0x15ae08182048acf 0x2cc03b80150481 0x67403c85590ade 0xe440e1839280ef) (w 0x1de03b841a833b 0xd741ac82030539 0x1564098841a8483 0xe441ff80248723)) (q (w 0x962ac841b00ee 0x156203bc0e703c5 0x4dc018426b84d6 0x106c2ac802504d6) (w 0xf2c0e183b88063 0xc425a841a826f 0x9404a80b300aa 0x136c08d81e08063))) (q (q (w 0x2542b340558366 0xf4419783d684d7 0xd5c079843d079e 0x40c13581a900aa) (w 0x106c0f18025012a 0x10dc2ac80310236 0x9ac0d8809500aa 0x106c2ac80250062)) (q (w 0x156403b811e804b 0x156409880250836 0xadc1a640258836 0x5409140318696) (w 0x9a202ac531001e 0x1de11f8263041a 0xdc208dc0eb0649 0x83608d83050476))))) (q (q (q (q (w 0x432131c1e90451 0x154c086c123004e 0x772135c0ed01ce 0x1dc1a742b78366) (w 0xa4416b40778696 0xe460c482b6860b 0xc921c9c22d05cd 0x8940f543ff8312)) (q (w 0x159e14a8286896b 0x48a2b7c2c306bd 0xf5a2b8c28701e2 0x10341e24425884a) (w 0x71e0e383ac881b 0xe1a2b9c17f0651 0xf122bac3d5049a 0x9c08f41c18382))) (q (q (w 0x15de068816c804f 0x9c091457980de 0xc9411d82b0804f 0x48a158c329087a) (w 0x10f22bdc0f101d6 0x1cc218457d8532 0x15fe04b851a8863 0x160612583290ae9)) (q (w 0x12122c1c0d504e9 0xeb41c383cd0b02 0x2cc06280d501d6 0x241ad80950862) (w 0x2cc0ed80fe890b 0x12122bfc0970afe 0x106a242c57f01ce 0x121624280090862)))) (q (q (q (w 0x3fe24280e501fd 0x3fa12fc35904bd 0xb2420040ff81ce 0x7940f4825486b3) (w 0x12161b284068803 0xcba17bc36105ed 0x70c25c432f86c6 0xc261b083088973)) (q (w 0xa7a1b0c363080d 0x71408a429f8676 0xfee0e283fa880f 0x1372186c30d088d) (w 0xdac25c4447800e 0x10fe002843e8973 0x1202184c32d0611 0xc3c162432d858e))) (q (q (w 0xc3e1b583fa858b 0xfbe1f78273094d 0x47a0e4c1c90739 0x2a40f1410d821a) (w 0x70421781c687f7 0x2ac0f1442f8392 0x78c053816c8903 0x10bc0e3817b01a2)) (q (w 0x6f2053c1c90382 0x2a40b641c78182 0x1cc0a6816e885f 0x5a40078530829b) (w 0x3e013812302da 0x422110c22106f9 0xb615282a3005a 0xc92084c0c10921)))))) (q (q (q (q (q (w 0x7e414642a38522 0xa9617d841283f3 0x702209c50907a5 0x29e0e480a70262) (w 0x7720e0c2a105ad 0xcba0e4c1890262 0x36413b4491835e 0x5e00b816c894f)) (q (w 0x52c271801502d5 0xc06180834a802b 0x13760fe81fb0651 0x5b2233c467023d) (w 0x14542b9453181b2 0xc9428983288a2b 0x15ce0c482950a27 0x6522bfc1810aed))) (q (q (w 0xb241ec4195814e 0x29c07e4585859a 0xc941a3847c81fb 0xc9224dc49b0532) (w 0x72c1d4458785f6 0xce421d4589814e 0x162e0d981a08877 0x47a24dc1890935)) (q (w 0xefa2c6c0cd01f2 0x57219ac339066a 0x56a19cc1470626 0x64a0adc0a70626) (w 0xa542884313814e 0x1646167839c8b1f 0x31405e826d0789 0x164e053835e84db)))) (q (q (q (w 0x4b622a812d078d 0x86a09dc0410275 0x48a10dc1ef0596 0x1b405943c781a6) (w 0x47407f4455808a 0x9cc06a8566823b 0xd9405381d28acf 0xd940e94595835a)) (q (w 0xbcc11b822e86cb 0x1a404580b2845f 0x8de0fa81f28117 0x89427284c303d5) (w 0xff2112c47f0446 0x160c08642f38526 0x165e1b581d68987 0xad414c84e50651))) (q (q (w 0x1940594599831a 0x10ee053843a8b37 0x9aa2cec2fb0699 0x95a2cfc0f307fa) (w 0x4ac2424257818a 0xd960d683648b43 0x51c0c8c0a70321 0x169609f855e8b47)) (q (w 0x45c0b080350b35 0x166e139854482c3 0x5421ffc29507fd 0xabc16c45a780b6) (w 0x16ae0d4843a8b53 0x3a25ac2230969 0x1522d6c18301a2 0x37c2998169004e))))) (q (q (q (q (w 0xd16053834480ab 0x45c0c9803509e5 0x4d42cf4193814e 0x129607984a489e7) (w 0xb5a203c03b080d 0xc441f542b18562 0x4a40ba43eb8616 0x24e08080928b3f)) (q (w 0xeca2d7c1bf0345 0x7bc14045b18532 0x16ce14c82b08503 0x16d608181bf0349) (w 0x141e1258507064d 0xf3a2dbc14b0b5d 0x120c1ce84c10b6a 0x106c20680bd014a))) (q (q (w 0xf5c19883ad062e 0xe7418884828b73 0x2a42db857f07a6 0x16e420680bd014a) (w 0xe722dbc3d70662 0x16dc0e280a90afe 0x16ca2dbc3c50b72 0x3142db45b9827e)) (q (w 0x16ee14a828a8b6f 0xeba2dec36307a1 0x11d21d7c317062a 0x7fc12a447582e6) (w 0x16fe19383250472 0xe0a2e0c2550651 0x48a2e1c385038a 0x6922e2c0d1093a)))) (q (q (q (w 0x6040b5451d8a3a 0x172619d83ce8b8f 0x554003810b0a55 0x173601581a08b97) (w 0x173e14c814105ad 0xdb413a82b309c9 0x11942c3824f052a 0x11922e8c2fb031a)) (q (w 0xbec153820909ca 0x4a42034209895a 0x101e26083ce854f 0x66424182090b91) (w 0x82617d85d10696 0x8241e983370975 0x8261d68317059e 0x8240d380f9054d))) (q (q (w 0x30c1e2837d059e 0x8261ce85b7014a 0xc941e982f505c9 0x5140c682990b0e) (w 0x4a401d83d10a5a 0x30c1e2837d06d6 0xd441ce85b7014a 0x826104835506a6)) (q (w 0xdf2153c5990b9d 0x30c1e2841507da 0x824213839d016a 0xb96094853a8413) (w 0x3341e2837d059e 0x2a4061818102da 0xe72104c209073a 0xe7a256c3c5038a)))))))) (q (q (q (q (q (q (q (w 0x12b410444c1848a 0x14b62cf83d48413 0x126229dc3170931 0xea41e18317059e) (w 0x167e16784ba8787 0xf0c1eb83ad0666 0x4a413643c3881a 0x8241ce83bd06fa)) (q (w 0xf340f7827e84db 0x101425b828f04ff 0x10ec1e945b7855e 0x87c10d83cd0b36) (w 0x2241ac83cf0b6e 0xe5401d81290356 0x2f41d6837d07a2 0xd4c1aa83bd06d6))) (q (q (w 0xe641ce83c304da 0xdf2136c0c30412 0xe741d680b50a5a 0x9b421382090732) (w 0xc4a136c3c50186 0x33417243138112 0x5b41be82cf05cb 0xe740c280a90186)) (q (w 0xd6613682090732 0x105c1de82cf07e1 0x8241cc839d06b2 0x5b4172837c86b3) (w 0x109c0c280a90186 0xe641ce835906aa 0x55a061c26d0412 0x30c1e24209894e)))) (q (q (q (w 0x3340b8816c8187 0xca208bc11703ae 0x5400441d78522 0x68c2708402802b) (w 0xdec139843484db 0x7ac14b832885cb 0xa64194435989ca 0xf0e075858686f7)) (q (w 0x171a1f8c0e902d9 0x92c28444a78296 0x6a40e7851c8a5b 0x1476213835e839f) (w 0x4a41e8822506f9 0xa1a112c1270256 0xd3a2dbc0f301ce 0x12a425144d989b2))) (q (q (w 0x13841cd80b28b8f 0x1fa059c56d011e 0x144134801d0472 0xba41a5834d0426) (w 0x23c04b82050012 0x6840d2852b015a 0x1461678374803b 0x61403fc06f0a61)) (q (w 0x6860c6837a815b 0x9a6198833b07cd 0x682140c3170501 0x7f403b41a189ca) (w 0x7f61fe85a9055e 0xd6419382430101 0x582121c18509ca 0xf720b0c11308c6))))) (q (q (q (q (w 0xe4a1a6c3150622 0x9bc1404359828e 0xbac2d382ec86f7 0xa0c29282ea85db) (w 0xbec2c3836f098a 0x161a141c06f030a 0x60403f4393831a 0x4ac15383d080ff)) (q (w 0xe74094c12906fa 0xcfc16784ad0a3a 0x9bc17642a7873a 0xe6e17d82cf0502) (w 0x118e19f84830739 0xb222bc2cf08ad 0x115c1e78483855e 0xe741e68277019e))) (q (q (w 0xa442e344e1831e 0x149413783588a4b 0x138619f83d309c2 0xe6e1d6818f0735) (w 0x139415a8323096d 0xe6c1e682910956 0xdac1e884e105f6 0x14741d6839d08c6)) (q (w 0xcfc1ce82cf095a 0x115c1e7439b854e 0x9dc0164457873a 0x63e15a818f08ae) (w 0x63c22bc2990b0d 0x5b412180cd015a 0x109c1b5818507a2 0xa9c1cd806f08c6)))) (q (q (q (w 0xf4a056c4ad0186 0xc441d683cd0506 0x2b420b8317062a 0x63e256835e815b) (w 0x103419f839d059e 0x3340c94243815a 0x8940b5816d028a 0xf341e9806f030a)) (q (w 0xc5c18a8311075a 0xf5c0d68243082e 0xb3c061833f015a 0x25c10240ad873a) (w 0x44c0b083cf01f2 0xf3413b80cf058a 0x5861e98317059e 0xa5425484d10649))) (q (q (w 0x8b40b0818d09d6 0xeb418b83d3066e 0x14618b8050830b 0x166c2a3837b0799) (w 0x61417d8051079e 0x1461d682cf0252 0xf5a094c18d0545 0xb3c02881858932)) (q (w 0x1461d68317073a 0x64e16782710501 0xbac1b6859909f5 0x9d40c983d305f6) (w 0x9e20c9c3cf079a 0x64c29282910726 0x81c2594193873a 0x63422b41ad855e)))))) (q (q (q (q (q (w 0x8b41708128840b 0x9bc10283d304ee 0xdac1e88193035a 0x30c0288351081a) (w 0xc5c05683bd095a 0xdd41e74051875a 0x9fa094c317059e 0xb3c1fe828f05e6)) (q (w 0xf440948185062e 0xc5c16781270256 0xeb421381288257 0x6a407c801c8253) (w 0xcc41eb81d10226 0xf340b080cf0b3e 0xc0200ec12b059e 0x167c1d6411389b2))) (q (q (w 0x16dc0314161873a 0x6d40f4845901ea 0x44e13981130966 0x16dc0fc806d0105) (w 0xacc15480eb01ea 0x9b2089c2730226 0x12cc1b68063068e 0x39c0f281e70606)) (q (w 0x12a41f780e901b6 0xf4c1398113050e 0xeb400e8161066e 0x73a00ec39d077a) (w 0xe5404780b3006a 0x5d40e881a9035e 0x4ac094801d07ae 0x14421383d5082a)))) (q (q (q (w 0xb3c25680c3075a 0x7605683bd073a 0x92c0c083f10105 0xf3425383d3048a) (w 0x74037826500de 0xf1406180ad077a 0xf0419e83e4803b 0x61c0ef4051866a)) (q (w 0x79c03140ad818a 0x39414581f308e6 0x78c21f80ef01e2 0x61c2044063818a) (w 0x30e07282868167 0x7206dc03b0435 0x2ce00e80c50166 0x78c072806f02d9))) (q (q (w 0x78a089c0c502fa 0x16241ce4129818a 0x72095c0c5004a 0x32403141618812) (w 0x18c10d83cc80c7 0x88412c837d0076 0xe740b083d104b2 0xcfc2054063803a)) (q (w 0x4ac2cf839c8193 0xef419983ad003a 0x18c1e883d706c6 0x61c00e80c502c2) (w 0xd8c29d4063803a 0x6cc1d683d107ae 0x2cc16780c503be 0x18c0c3812b073a))))) (q (q (q (q (w 0x7600e8113003a 0x36414a858702ad 0x2ce15784fe80c7 0x77c0ee80a9091d) (w 0x31c246411382f6 0x58621b82f68257 0x39407884e30a29 0x5ec204417d82f6)) (q (w 0x8320c3c0c1030b 0x2a40b6816b0296 0x5f60bd817d0abe 0xdbc269829b04a9) (w 0xa4c21e41938b0e 0x17c03e41ad827e 0x73e18a83da835f 0x4b20e8c2b905b9))) (q (q (w 0x29c0cb412d8222 0x22e05e808a832f 0xfb2102c33b0659 0xcf407e4207838a) (w 0x18e0c1806281fb 0x5d210dc33706b1 0x5fc28a41758386 0x90e24d85b8844b)) (q (w 0x86a12cc0a70671 0xda40ba421b862e 0x79e0f3826282eb 0xf5a131c2ad079d) (w 0x5861ea83d302c2 0xef2112c0f10449 0xf32132c3cf01fa 0x5240044245848a)))) (q (q (q (w 0xb0416583da84db 0xa0616583cc84ff 0x13b2013c0d1004d 0xfcc276428380e6) (w 0x9b40d142a78292 0x40c0a481a6855b 0x9240f783dc858b 0x4d401342e18a12)) (q (w 0x4d4068811e804f 0xab628d82ac85e7 0xf620cac1ab0329 0xc4a0d5c2cb058e) (w 0x19c12c42cb8352 0xb1c16083e284b3 0xe1c05d837c85ef 0xc0e14c84ee8177))) (q (q (w 0xf42189c189095d 0xb1c1e7426384c6 0xcb60f28342858f 0xf12199c33f0b25) (w 0xffc13a43358176 0x7560e281d48673 0xfa41dc84b90719 0x24c285433b8796)) (q (w 0xd0e20184bc867b 0x221acc0d50b75 0x246049833d0122 0x24e1ed80cf0765) (w 0xa9219ec5bd07ad 0xa64288436381da 0x5e00c801686d3 0x148200cc22b048d))))))) (q (q (q (q (q (q (w 0x23404f436f812e 0x71423d402f805e 0x374136408d8586 0x5aa04fc16d02d6) (w 0x2ac22642c38306 0x38407f43758206 0x52c1f9846c86f7 0xe6e2a585508727)) (q (w 0x9521e5c0a50049 0xf6600e832909ba 0xc8c09a80ed05fe 0x1034213829905ae) (w 0xf4425884268647 0xf421eec3c506d6 0xf141ee836b0646 0x4d407683d88647))) (q (q (w 0xf321ecc29905ae 0x9240f681ef0516 0x39c125835307bb 0xc940c183ad00ce) (w 0x125c272838705a6 0xf141b583d1056a 0xf8e2138323081a 0x7d414282170799)) (q (w 0xbfc17d81eb04f2 0x109c10f82d307c6 0xf4415783cf056a 0x103419183c506d6) (w 0xa1c2c08244842f 0xa6416d80e501da 0x87e17d83d304f2 0x87c14c854905b5)))) (q (q (q (w 0xabc1b583d100f2 0xad40d08387042e 0xc8c1e2836b07a2 0xeaa0d0c427081a) (w 0x9e210bc38500ce 0xa6421184a309ce 0xef42258394843f 0xf82122c1a1078a)) (q (w 0x4bc0ba42858662 0xb4e2a6857082eb 0xbfe0b683210651 0xb6a191c1350a45) (w 0x4c0f942db8526 0x7ce00e82548027 0xc21c2c0410245 0xdec09243e385f6))) (q (q (w 0xa240fa801287cb 0xa4c06a82db0246 0x7d61bd81228027 0xd3c1808379043d) (w 0x9dc1498405055e 0x14642a3428984f2 0xd3e16683f88603 0xde605380250751)) (q (w 0x15420cac0890329 0xea62bb80d1008a 0x221f6c1010885 0x30423542838506) (w 0x3941fb43ef836a 0xf4a1f8c1030242 0x2641e64337866e 0xfce18883d28133))))) (q (q (q (q (w 0x9b21fcc5090791 0x88c16e43ff80ea 0x1ec22d8023056a 0xbca011c0f70402) (w 0x14241d2407b8202 0x88e0e283c48403 0x144a15ac49306fd 0xb760b2814b0532)) (q (w 0x804179c22306bd 0x6ac1a681a1066e 0xc8414582770892 0x6ae125849b00ca) (w 0x88c08a803b0569 0x122c1a682010b0a 0x3e40cc81070512 0x8c09381410356))) (q (q (w 0xa6418183250496 0x52c03d82dd0936 0xc0b3816500ca 0x684179402387fe) (w 0x41e0d9811280f7 0xd340c7411582fa 0xc058856903f2 0x68417b8279066e)) (q (w 0x8c0b3814b022a 0xbcc1d1414187fe 0xfcc046417d8342 0xfe2046c39d066e) (w 0xf2420e822d0a0e 0x5f2046c337011a 0x2341d183f3059e 0x5041c08115066e)))) (q (q (q (w 0x594032814b028a 0x8e1ff802302ce 0x5b2046c22107a1 0x8c0a58183041a) (w 0x6a40d88160822b 0x454083814b0226 0x3941fd4107820e 0x41e083816b02d2)) (q (w 0x41a08ac0a508d5 0x5ec007410782f6 0x7720a0c13101a2 0x5860bf8107038e) (w 0x5860b081db0225 0xaec01680fd079d 0xba412a83bd03ca 0x127c19282fd028a))) (q (q (w 0x39407882250352 0xc4c2af84f9030a 0x74083839d02c2 0x55a07ec17f0282) (w 0x78a0abc0e506c6 0x5fc0838157085e 0x5fc1fd416181fa 0xf4c04c82e282cb)) (q (w 0xb0c0a2810700a2 0x41c031834d02ca 0xbd41a38209005a 0x7740b0811b0786) (w 0x41c0a080fd02ae 0x61c0de402d82fe 0x5141fe826480a3 0x2a40b6816b01d6)))))) (q (q (q (q (q (w 0x6a4028813f030a 0x5040bd8107073a 0x105c19940518226 0x1441678367077a) (w 0xb40838141073a 0x8c2868508805b 0x14624883b28047 0x11aa031c3ed08dd)) (q (w 0xbec17540998366 0x41e1b581d481fb 0xd3a017c0bf005d 0x62412140bf8396) (w 0x46e1f982e08227 0x9220a0c3110991 0xc5424941578622 0x4e09a801282c3))) (q (q (w 0x48208bc1c5022d 0x10c2b441218206 0x5ee14a827482cb 0x462097c12f0b2d) (w 0x31c0f341198076 0xa601483f082fb 0x15aa0bfc0df0519 0xcc41dc40298052)) (q (w 0x2860dd80a0830b 0x1272048c1b50121 0xcf4203418781ca 0x340058122831f) (w 0x3610283be8017 0x61614280cf0309 0x9dc17381450821 0x11820d5c2df04de)))) (q (q (q (w 0x2e41be41b184de 0xef205cc395078a 0x11400d41bd867e 0x3e4102401b80da) (w 0x71606a82d280db 0xa2a0eac13f05b5 0x76e06c84e301e6 0x806182820f08fd)) (q (w 0xc2205bc0b70729 0x100c28f4205859e 0x8361b183908413 0xbe2030c00700c1) (w 0x16841eb422186ee 0xe4a112c3bd07a2 0x52c23b822f00ae 0x90e198838c80af))) (q (q (w 0x4600880e10ae1 0x92614c84fd0651 0x10b407c81010019 0x29c03a80090086) (w 0x37c13c814d04de 0x14cc236826a801b 0x3606f8279001a 0xe041e085550a7d)) (q (w 0x29c06f800d04e6 0x25c2d7400d8836 0xe640a5846d0886 0x11bc07c829e84cb) (w 0x9ae101835d012e 0x9ac00480950685 0x9cc1d0826501c6 0x9bc0068399074a))))) (q (q (q (q (w 0x3620d82230682 0x88c1cc80570749 0x7e4252801684cb 0x5fe0bf80df04d7) (w 0x3620d800d04ca 0xe82132c26b0519 0xe3c130822d08d2 0x2404a85ae84d7)) (q (w 0x58c135828586de 0x5fc1cc826501c6 0x9961118341001a 0x364146801703f1) (w 0x14140b5401784ca 0x38c0b1828482d7 0xcc40b5852f0732 0x8b413c826f06b6))) (q (q (w 0x341a082df002e 0xe0c011836e82c7 0x58c032806f0886 0x5c13c82230732) (w 0x6aa011c00d05be 0x110c1ad8331045a 0x37c16f82790702 0x5e00680170046)) (q (w 0x40c05580a907c9 0xec4101850e8047 0xe5c0ce82610046 0x3400b83bb004a) (w 0x361e281c30662 0xfda00bc27902fd 0x58e1628381099e 0x58c00b806308d9)))) (q (q (q (w 0x149a031c0df011e 0x10b20b1c009008a 0x9bc0b1804300da 0xefc00b814d02fe) (w 0x5fa036c0a701be 0x110c0d5416384e6 0x58c1e0817f045a 0x37c031806d0702)) (q (w 0xcc4256835b014e 0x1712006c41b001a 0xef2031c04500ea 0x59c07f406d814e) (w 0x10c00181a7024a 0x5ae04781678202 0x524276811d034d 0x5ac22183a90012))) (q (q (w 0x47620d806d011e 0x3760b780dd0a51 0x1d404b81bf0559 0x52608e83410886) (w 0x474294826d0b5d 0x5260a483a90682 0x5240b5c09702cd 0x1420b7c3cb0293)) (q (w 0x16bc20183c7026a 0x67401283410156 0x16d41d883c50386 0x1461e281c30682) (w 0x70c1da822d09ad 0x15ac1d88203078a 0x340b7805104ee 0x67413083c50386))))))))) (q (q (q (q (q (q (q (q (w 0x492006c11d0292 0xc021810101fe 0x52401280a9001a 0x3625680a7077a) (w 0x34028c02d0ab1 0x476098812081ff 0x2428081310ac9 0x10c02280a30ad6)) (q (w 0xb4012811d0206 0x3fc00680a7077a 0x96c026825c8147 0x43c01c80370002) (w 0x80c19782190482 0xcc41e7826306fa 0x28c07f8111014e 0x31c16880c1086e))) (q (q (w 0xd04016806d004a 0x7bc10e4001801a 0x6b42bd83cd006a 0xf440518139087a) (w 0x3407f80010682 0xedc163835e8003 0xb40008331084a 0x361a0857d0682)) (q (w 0x3201ac44307e9 0x3ac086400d8272 0xc8c14981c0806f 0x14ca01cc1350026) (w 0x4e4094404d80de 0x3fe01683c48147 0xe22001c00303f1 0x16340c8410f8582)))) (q (q (q (w 0x18208ec14702b6 0x48a017c02f047a 0x7740f080e70156 0xcaa030c1b30262) (w 0xe4407680f10472 0x4960d983ef0a72 0x3c411f832d0b81 0xfbc092839101da)) (q (w 0x6cc08a81a2824b 0xf3406d837c822b 0xa1c046c08d073a 0x554003810b0542) (w 0x3c4072813d022a 0x49426384e90722 0x6cc016849b041a 0x19c1d9400780c2))) (q (q (w 0x114c1d640db8712 0x11141d64115805a 0xe741db83d50a82 0x184016800700a2) (w 0xb41d64051822a 0x39c23c8228822b 0x75427f81dd041e 0x14406381b3027e)) (q (w 0xe1c0338412818f 0x1c2ba8115024b 0x394078854e800f 0x4a613985b7056e) (w 0xadc08580e50005 0x18405285b709b6 0x4a42e6803105d2 0x14403081b3000e))))) (q (q (q (q (w 0x6cc0568099018e 0x1e2d281a08007 0x68400380990849 0x6cc1f184e880a3) (w 0x14d4028833d06ce 0x14607c81a1005a 0x14d40d080030679 0x14d4001842480c3)) (q (w 0x7ec0e840998342 0xc9411d825503ca 0x6940ec829906d2 0x294056c1a10936) (w 0x144062853501f2 0x1460d080610132 0x1440d0813f00c1 0x18608a81a080a3))) (q (q (w 0xcf404cc13f0341 0x68401685ca814b 0xd9c1f1815307c6 0x26408881a1005a) (w 0x11441c34099814a 0xeb41ab8353018a 0x5140d0802d02e2 0x2640d081dd03c2)) (q (w 0xbec19c80fc8133 0x6cc0a8815300b6 0x6840168367067a 0x2960c883bc80b7) (w 0x6a40a283510366 0xd4405240c78342 0x2b2052c1a9028a 0x66c003813f04ae)))) (q (q (q (w 0x31c21280a50332 0x1440d0809900b6 0x2662d183d2800f 0x12fa052c127017d) (w 0xc0d040ad8456 0xb6424a8076818f 0x12d408c837c80ef 0xeb4067835706aa)) (q (w 0x78a07ec1a1005a 0xb6407980fd02fa 0x13fc1e6813f08fa 0xa7207ec1a100a2) (w 0x144101835506a2 0x3f607e82ab079e 0x145a015c02b0b15 0xe5401881a1063a))) (q (q (w 0x1c01583bd0112 0x65c07e81a10222 0x51c05f83cd0186 0x49c0288351077a) (w 0x3f41f1827907a6 0x68408880070056 0x167411a85388057 0x9641e982fb05de)) (q (w 0x31c1de81a10182 0x7740b8818b070e 0x1c0d0802b03c2 0xae0d0802d075a) (w 0xc621082fb0671 0x1441a883bd0132 0xac0d981a9000e 0x3f41b380610342)))))) (q (q (q (q (q (w 0xf4a003c0fd067a 0x6240d0402b85de 0x26614c832900a3 0xc7c18d813f0561) (w 0x2660d0849b0132 0x2fe04c80510649 0x33c1aa83530601 0x26402882a3079a)) (q (w 0x30605f828f00c2 0x306060852d07a5 0x2fc14b81e903e5 0x139422940bf8222) (w 0xc9c03080c1017e 0x142204cc09900a2 0x19c2c383d30b02 0xeb4062838701e2))) (q (q (w 0x1440d0833d005a 0xb2c0ef40bf8132 0xd4408480bf072a 0x14415283d3028e) (w 0xeb419e8003077a 0x2fe0d0802d0132 0x6a4016843b0759 0x7740db83950112)) (q (w 0xc1de8051017e 0x2fe04c81a1067a 0x15142c381b10799 0xd4c05f83d30b36) (w 0xb400383ad06aa 0x26402881a1067a 0x1c05983668133 0x2fe04c84250342)))) (q (q (q (w 0xb41d680a503f9 0x3e405f83cd0342 0x26421283670892 0x6cc24140a5800e) (w 0x1c08881a1014a 0x29604c842506ce 0xd541a9827d08f9 0xd9c0038425055e)) (q (w 0x2641d683cd019e 0x29413781a1005a 0x31c2794007817e 0x1c1ce8367083e) (w 0x7241ce40998342 0x2660d08099000e 0xe741b3857b07f9 0x13cc24040a5800e))) (q (q (w 0xe740d980a506ce 0x2960d08099000e 0x2fe0d08257070d 0x3542c085870235) (w 0x2ac091857b00ce 0xeb42af80bf04ae 0x684003839d005a 0x4c40d080a50312)) (q (w 0x2960d08007073a 0x68400381310739 0x5640658220817f 0xb8c07d82310632) (w 0xd4c1a8819105ce 0x9c404c81a90682 0x6a41a88147023a 0x43406a83cd079e))))) (q (q (q (q (w 0x2fc05281a10366 0x30604c8007073a 0x35c0a2801905e1 0x28c1c3857500ce) (w 0x3341a384f306a6 0xdc16b810d0b06 0x29404c80bf0366 0xe741b380c107a6)) (q (w 0xf4a003c1a1000e 0x126c02d80310b56 0x6840528099000e 0x2640db83950112) (w 0x6cc1de80610342 0x1094003c1a10132 0x1c02885b28033 0x2fc003833d0032))) (q (q (w 0xf4a00cc35f000f 0x9cc00840318a02 0x14600384cc806f 0xeb202dc22d08b9) (w 0x9cc1e94061862e 0x26620183d28113 0xf4a051c2df04f1 0x52c1e940a585f6)) (q (w 0x30617e83d2817f 0x9da061c00703a5 0xb7c22f40c785be 0x33623683d28197) (w 0xf4a067c0070975 0xdb41e940d7898a 0x3f6003834481f7 0xf4a084c4d307a5)))) (q (q (q (w 0xb7c223410b8a8e 0x4660a783d2822b 0xf4a08dc37307a5 0x156c1e9411d89c6) (w 0x4e616f85728253 0xf4a09fc58707a5 0x8bc1e941478b3a 0x52e2cd83d28293)) (q (w 0xf4a0a7c56707a5 0x1c1034015802a 0x55617283d282a7 0xd320acc2df07d5) (w 0xbb41e9415b85be 0x5f60c983d282df 0xf4a0bfc3c307a5 0x1c0a0418b86c6))) (q (q (w 0x45e00381168283 0xcda0c8c54307a5 0xe4c1e9419385be 0x6660ed83d2832f) (w 0xf4a048c09107a5 0x58c1e9419b89ea 0x67615483d282c7 0x15ba00bc2df002d)) (q (w 0x8241e94007800e 0x15e02b83d28343 0x4920a6c14d07a5 0xa941e9412585be) (w 0xde01b83d28347 0xf120d2c2cf0031 0x1cc15341ab844a 0x6b602280430012))))))) (q (q (q (q (q (q (w 0xf4205dc1810175 0x29c05d84f3025e 0xf140b881ad077a 0xef205dc37d005a) (w 0x35c1e6828101fa 0x1cc05d85330862 0x1ce02280430012 0x2ee1e683150031)) (q (w 0xf5a07ec001026d 0x70c1e2412f8002 0x60613f8018826f 0x11320d6c0010771) (w 0x620d8c043020a 0x160c0a441b38326 0x4d4091414982a2 0x6fe164839c836f))) (q (q (w 0x70606a81330709 0x620e1c31100a1 0x6f400c41d1875e 0x75620a824483a7) (w 0xf120ecc1f70a6d 0x63a05bc387016e 0x63a0edc3ad062e 0x4941d6418f825e)) (q (w 0x776062802d024b 0x774125858f0ae9 0x72c0d641dd818a 0x72e012806c835b) (w 0x7120efc55d0039 0x19c0ab41c58146 0x7b41d6838702af 0x15d40f180f30516)))) (q (q (q (w 0x77c09c80d50262 0x14220f0c02d03ba 0x8141c541e580ce 0x7941d641e9871a) (w 0xe7409c857503d2 0xb40e581df03c2 0x1574087413983ba 0xb1c05982cf073a)) (q (w 0x2ce09c81dd0282 0xa2c1d681ed02ad 0x6242ba80e701e6 0x2ce0598079005a) (w 0x2cc0f181310b21 0xc036814103ba 0xe41e840b38272 0x16da087c2c1058e))) (q (q (w 0xe1c227821b04de 0x40c0514139877a 0x55e07685b70a46 0x67c21641dd803a) (w 0x170c0d2419f8822 0xc440c981570706 0x4e6059813903ba 0x28a08ac0970229)) (q (w 0x11400880e107ee 0x47c05584408023 0x35400e810307ee 0x25403481a700a6) (w 0x71400e81030012 0x7402681150022 0x72008c139070e 0xc440c98019021e))))) (q (q (q (q (w 0x4409c804d0776 0x46059801d00f2 0x1a6129820103d5 0x11fc0f3821f0195) (w 0xf4203cc5750522 0x146092807900a2 0xdf41ea817902a5 0x1e607f8335070e)) (q (w 0xdf4032803b022d 0x4440e682cf0a12 0x1e627880788197 0x1cc137805b07ad) (w 0x37c02a81230b6e 0xc440c983d5073a 0x2cc008807909e2 0x2ac05481f480b7))) (q (q (w 0x64c02883bb004a 0x16c18880b30022 0xdf40b98152804b 0xcd41e28387075a) (w 0x16c0128051873a 0x492012c0b30022 0x16e00880250496 0x10cc23f81e700d1)) (q (w 0x1560c1805480d3 0x1a402a80cb0739 0x92c105805b01fe 0x2cc0088335004a) (w 0x14240328116804b 0xdf409282cf0076 0x75a01dc335078a 0xec125857501da)))) (q (q (q (w 0x2cc00881110286 0xf42008c025024e 0x940c981350386 0x14fa008c011073a) (w 0x5c06f838101da 0x2cc00884ad004a 0xdec05182d2802f 0xde405580a90046)) (q (w 0x88c00b839d0776 0x7040598011026e 0xe7416781408023 0x2cc00884ad0022) (w 0x5e15e80188023 0x62011c4850779 0xc5c0538025858e 0x10ac1de802d075a))) (q (q (w 0x15601680608077 0x63a00bc01707a1 0x3602a83d7001a 0x3600680030075) (w 0x30a00bc017079d 0x4fc0b8818d016e 0xf140d481b5052a 0x384048403b8836)) (q (w 0x7dc00c81bf0516 0x84c29c817b03d6 0xec0a381290472 0xf3c05280030836) (w 0x52c2e483ad062e 0x15606a81b68077 0x3040f981d90119 0x158407280f1064a)))))) (q (q (q (q (q (w 0x169418981e3027a 0x2b202dc0b50312 0x2641d6805d062e 0x17605a80a1032e) (w 0x4641d681bd019d 0x174029809b0586 0x92c1c380b704ce 0x2405780b10096)) (q (w 0x84024803f007a 0xcd40fd80b50802 0x16c0f982cf0446 0x6f40da81188097) (w 0x4fc0c183ad019e 0x2dc11182cf0096 0xf400480af03fe 0x10040108049007e))) (q (q (w 0xcd40f981fb016a 0xeb2010c39d00b6 0xfe0c1803d819e 0x4fc025c2950175) (w 0xb3c26581bd007e 0x12e167804a80bb 0xcc4025803f0649 0x8ec167805d07ae)) (q (w 0x88c05b80210472 0xeb2010c05b073a 0xc5418b83cd09e2 0xcc41eb403f80f6) (w 0xb3c010819b007e 0xf72010c05b073a 0x14fc1d683af00ce 0x99c0f9802f03b2)))) (q (q (q (w 0xc9409f84010182 0x3b407883290b02 0xcd41c3802101ca 0x952010c05b016e) (w 0x12419284dd0182 0x15ec09180e901ce 0x2d419a81330082 0x48a017c02100b6)) (q (w 0x4cc020857b0942 0x16c010802f066a 0x742a581228043 0x3c40428083009e) (w 0x2d41b8832901ea 0x1392017c021031a 0x10402480470422 0xbc05a801d003e))) (q (q (w 0x2c40d7401f8042 0xfe00e80b50a96 0x158c00481050291 0x48c226808b01a6) (w 0x28410a809c808f 0x10640c7404b8376 0x3a409f82b10096 0x2bc01f805f01ea)) (q (w 0xeb418b80470a96 0x7c05c81eb0b5a 0x742b08251031a 0x84017824f016a) (w 0x13e0378186803f 0x16e05a81cb03b5 0x6c40f8801b0011 0x22c027805b029e))))) (q (q (q (q (w 0x3c405c803f027e 0x39409a813301de 0x94400e8561003e 0x2d4010818d005e) (w 0xfc405781a0803f 0x9440f8801b03a6 0x9fc19480fd075e 0x3bc078804f0702)) (q (w 0x63407281350262 0x22010c01d029e 0x40c02280af0062 0x74a018c121005f) (w 0x2ac041403f84fe 0xca409180f50162 0xfa027c18d06e2 0x6c41d780310b66))) (q (q (w 0x95c0a7818d01fa 0x6e2010c01d0042 0x2403e834b00be 0x6c05880ab0566) (w 0x7c427282570062 0x3d407880eb0af6 0x66c052813f04a2 0x15e40a781b10042)) (q (w 0x3ea00dc18d003a 0x29409f824f02f6 0x3ea010c18d0336 0xc614a831b04ea) (w 0x16e2be83af031d 0xd6407b800b08e5 0x93c018805b01aa 0x840c68579009e)))) (q (q (q (w 0x76a005c01d0036 0x2c09a813101fa 0x6342bc801b0042 0xbfc145400b803a) (w 0x6e14a818301b2 0x624010c12b0119 0x44c0888401033a 0x44401040318016)) (q (w 0x44c0c480310b1e 0xd24150811e8043 0x5fc0d185bf073a 0xc60c480a502fa) (w 0xe740e481c70ac1 0xdd4010800b0062 0x86010839d0ac2 0x44c21a85c90079))) (q (q (w 0xb41ce81ad0042 0x1352006c021001a 0x66c05284010b7e 0x6240898021001a) (w 0x5ec09f400d8016 0xec0a8402182fa 0x8cc0158473000a 0x16dc14581d904aa)) (q (w 0x39c07981830336 0x642002c00b0042 0x1413a40218212 0xf12002c19b0042) (w 0x60c2a983970186 0xa84006801f02e2 0x6a4010800508e2 0xb60cd8239028e)))))))) (q (q (q (q (q (q (w 0x41c1c484750b61 0x7c0de80bf078a 0x8e40a381a9001a 0x47c1ce813f0056) (w 0x137c0c5802d02fe 0x11c4150800b0802 0x66c11980050042 0xee11181d08063)) (q (w 0x194083816107b5 0xc401d816d078a 0x5fc08f839d02aa 0x51c15081a9005a) (w 0x3400f823908e2 0x6740c580210496 0x2c200800509be 0x36c0af40218336))) (q (q (w 0xaa016c0930766 0x91c0ae822b028a 0xb418782170756 0x602015c3af0446) (w 0xe742aa81bd0776 0x5c40c183af0056 0x8412a81ff027e 0x100400284df033a)) (q (w 0x2c00f819b0496 0xebc01f4005801a 0x64198833a8043 0x842aa839d02aa) (w 0x3400280fd003e 0xc7c0ce83af0216 0xee2010c00b0802 0xcc412181850872)))) (q (q (q (w 0xa8408f839d034a 0x6741d7802105ae 0x3f400584010216 0x3cc0b8800d000a) (w 0x8618f80ed01ce 0x842e480610049 0x86006800501fa 0xf4414c81350561)) (q (w 0x6416682bf073a 0x9618b80fd079a 0xae1ac80070739 0x7ec16a81f707a2) (w 0xc9415c80c104aa 0xcc40128295033a 0x841d683170802 0x2c002800d01fa))) (q (q (w 0x7dc01583e8804b 0x30412a81fb05aa 0x67419285c90572 0x9418b8401052a) (w 0x3407e8021075a 0xf82010c00b000a 0xe34033802102c2 0x1400583ad004a)) (q (w 0x141eb40218496 0x541b78274804b 0x5606b8057017e 0x401f83150799) (w 0x9400d8183002a 0x8c1e2402b8042 0x7c01582b1024e 0x60c00d8015004a))))) (q (q (q (q (w 0x8e00680050042 0xf140e783610779 0x1241ce803f025a 0x5b405880a9001e) (w 0x3d407880eb044e 0x54011829b0532 0x60c01280010036 0x2c00f84010042)) (q (w 0x6ac1ce4001801a 0xdc4078811d0b5a 0x7c0c183030652 0x3e0008005001a) (w 0xaf41f0814f07cd 0x1c00c839d057e 0x92410783d8802b 0x103c00a83e88037))) (q (q (w 0x5cc1b24015837a 0xe1c1d683c5077a 0x16541de4015802a 0xca40b883d7078a) (w 0x14200ac0150532 0xf6425a82b90aaa 0xa64124801b0652 0x40c1b884668037)) (q (w 0x1c1ce80170aaa 0xeb418b801b07a2 0x3f400a80250662 0x423280c1001e) (w 0x7c005800d000a 0x9a407e80168003 0x4bc001806c800b 0x1e116825e8007)))) (q (q (q (w 0x27a005c0030959 0x36036800b02d6 0x14a2007c0d10015 0x1b4006801580ea) (w 0x5a429e800c802f 0x1b400b8167001e 0x54036400d8016 0x56294806c801f)) (q (w 0x15ac0438007079d 0x1b404b827b018e 0x1c05f80dc800f 0x1e005806d001e) (w 0xc1118011073d 0x67c1e6400f800e 0x540368075008a 0xe7a007c007001e))) (q (q (w 0x110c06680dd01c6 0x1c00780bf0012 0x1b404a80970446 0x18c14140078006) (w 0x662007c06d0202 0x440cb80650a06 0x65a00ac06d06b6 0xc111806d0982)) (q (w 0x541cf81ef090e 0x155c2e1835b049a 0x3c0018223001a 0x540c183a6802b) (w 0x3c00680030446 0x69c0b5826c801f 0x18c003806d001e 0x1e00680e70016)))))) (q (q (q (q (q (w 0xe00380030835 0x22401b80d503f1 0x2e0018018800f 0xc32006c0df0299) (w 0xc0d9400f8006 0xe00181d4802b 0x2200bc30b0911 0x48c045810501a6)) (q (w 0x2a00cc135089a 0xbdc005401b837a 0x860f68016803f 0x8e00a801102b5) (w 0x52008c0110501 0xd200ac01102b2 0x6a012c0bf06de 0x9600a8025082e))) (q (q (w 0x94015c5c90015 0x58c2c84025882e 0x9400a8281058e 0x3e044800e804b) (w 0x7b400781ef0799 0x19c0bb85c9002e 0xa04010800e802f 0x5dc03380170016)) (q (w 0x5c00582c7075a 0xedc00a83d5075a 0x8a005c387004a 0x4005400f8022) (w 0x3142ae400b801e 0x9c03580088023 0x56005857f00e2 0xe409a84c30025)))) (q (q (q (w 0x7a009c00b003a 0x341cd40178856 0x3c00580df009a 0x5c0078006801b) (w 0x74009800d076e 0x4d403b40078016 0x32421582af0372 0x2e400a8002801b)) (q (w 0xe540ca80f90276 0x7400683c5077a 0x13dc08640038016 0x17c03e808101d2) (w 0x11402180b10012 0x5409a84f3008e 0x2c05e801d001e 0x2740258032801b))) (q (q (w 0x2bc020800900be 0x640dd80450086 0x282004c00b017a 0x54402c8053047e) (w 0x540b7811b060e 0x2f4006800904ea 0x2c00e800f0006 0x9fc00d4003800e)) (q (w 0x4400383df0006 0x3c000800b003a 0xb6c02282368007 0x7402a81350852) (w 0x1fc00540078016 0x9d401783f08013 0x1154005400d801e 0xeb40ba83d08027))))) (q (q (w 0x1c1ea80b906fa 0x3c00081c10012 0x561e2800b003a 0x2420b80070009) (w 0x59404881a10002 0x5405e808f0026 0xc005801d001e 0x34014802a8003)) (w 0x5941e683150502 0x2c00e80030002 0x5801d0022 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h79 h84 h90 h95 h109 h111 h123 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1840 98),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z614,(R Z2620 u179 179),Z614,Z614⟩,⟨Z1063,(R (R Z3013 u90 90) u114 114),Z1063,Z1063⟩,⟨(R u84 Z1428 84),Z3914,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u39 Z2021 39),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z720,Z2733,Z720,Z720⟩,⟨(R (R Z1179 u95 95) u119 119),Z3117,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4029,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2161 98),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u79 Z806 79),(R u63 (R u39 Z2814 39) 63),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R u84 Z1227 84),Z3177,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z1557 63),Z4062,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u45 Z2339 45),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z962,(R Z2933 u185 185),Z962,Z962⟩,⟨(R Z1367 u155 155),(R u63 Z3265 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4157,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1936 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u45 Z628 45),(R Z2643 u119 119),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u63 Z3019 63),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1438 84),Z3936,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2059 u103 103) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2752 u119 119) u125 125),(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1190,(R (R Z3122 u123 123) u128 128),Z1190,Z1190⟩,⟨Z1500,Z4034,Z1500,Z1500⟩⟩,⟨⟨Z404,(R (R (R u43 Z2195 43) u47 47) u171 171),Z404,Z404⟩,⟨Z815,(R u63 Z2821 63),Z815,Z815⟩,⟨Z1273,(R (R Z3224 u125 125) u128 128),Z1273,Z1273⟩,⟨(R u63 Z1568 63),Z4076,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2377 u109 109) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2947,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3271 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z4164,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1944 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z650,Z2678,Z650,Z650⟩,⟨Z1129,(R u63 (R u43 Z3030 43) 63),Z1129,Z1129⟩,⟨(R Z1469 u157 157),Z3944,(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u34 Z2125 34),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2782,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u84 Z1213 84),(R u63 (R u45 Z3127 45) 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1529,Z4045,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z437 65),Z2269,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z948 84),Z2859,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u63 Z3232 63),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z1628 u160 160),(R (R Z4137 u48 48) u112 112),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z546,Z2499,Z546,Z546⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2963 u125 125),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1394,Z3496,Z1394,Z1394⟩,(R (R (R Z1793 u97 97) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u39 Z1982 39) u47 47) u167 167),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z704,(R u84 Z2691 84),Z704,Z704⟩,⟨(R Z1155 u151 151),Z3084,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1478,Z4018,Z1478,Z1478⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z2154 98),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z791,(R (R Z2804 u86 86) u114 114),Z791,Z791⟩,⟨Z1217,(R u63 Z3137 63),Z1217,Z1217⟩,⟨(R (R Z1547 u86 86) u90 90),Z4049,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2274 u107 107) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z952 84),(R (R Z2909 u119 119) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u18 Z1303 18),(R u63 Z3240 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1644,Z4153,Z1644,Z1644⟩⟩,⟨⟨Z565,(R (R (R Z2539 u81 81) u97 97) u114 114),Z565,Z565⟩,⟨Z1023,(R Z2991 u50 50),Z1023,Z1023⟩,⟨Z1413,Z3900,Z1413,Z1413⟩,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u39 Z1866 39) 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z616,Z2624,Z616,Z616⟩,⟨Z1064,(R (R Z3015 u90 90) u114 114),Z1064,Z1064⟩,⟨(R u84 Z1429 84),Z3922,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R Z189 u66 66),Z2053,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u79 Z752 79),(R (R Z2747 u119 119) u125 125),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3118 u123 123) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4030,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2163 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u79 Z808 79),(R u63 Z2815 63),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R Z1232 u86 86),(R Z3200 u190 190),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u63 Z1560 63),Z4064,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2374,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z963,(R Z2934 u185 185),Z963,Z963⟩,⟨Z1369,(R u63 Z3266 63),Z1369,Z1369⟩,⟨(R (R Z1657 u95 95) u128 128),Z4158,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1937 98),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z645 79),(R (R Z2645 u119 119) u123 123),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u63 (R u43 Z3024 43) 63),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1439,Z3938,Z1439,Z1439⟩⟩,⟨⟨(R u65 Z237 65),Z2064,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2753,(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1191,(R Z3123 u128 128),Z1191,Z1191⟩,⟨Z1503,Z4035,Z1503,Z1503⟩⟩,⟨⟨Z405,Z2223,Z405,Z405⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u63 (R u39 Z2823 39) 63),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1274,(R (R Z3225 u125 125) u128 128),Z1274,Z1274⟩,⟨(R u63 Z1571 63),Z4078,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z541,(R (R Z2378 u109 109) u112 112),Z541,Z541⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2959 u123 123) u125 125),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3273 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4165,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z652,(R u84 Z2680 84),Z652,Z652⟩,⟨(R Z1151 u151 151),(R u63 Z3031 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1470 u157 157),Z3946,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z2145 98),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R (R u79 Z771 79) u95 95),Z2787,(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R u84 Z1214 84),(R u63 Z3128 63),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1530,Z4046,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2270 u107 107) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z949 84),Z2897,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u63 Z3233 63),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z1629 u160 160),(R (R Z4138 u48 48) u112 112),(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R u79 Z550 79),Z2525,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2964 u123 123) u125 125),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1400,Z3524,Z1400,Z1400⟩,(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩,⟨⟨⟨Z139,(R (R (R u39 Z1983 39) u47 47) u167 167),Z139,Z139⟩,⟨Z714,(R u84 Z2693 84),Z714,Z714⟩,⟨Z1158,Z3111,Z1158,Z1158⟩,⟨Z1479,Z4019,Z1479,Z1479⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z2157 98),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z794,(R (R Z2805 u86 86) u114 114),Z794,Z794⟩,⟨Z1218,(R u63 (R u45 Z3138 45) 63),Z1218,Z1218⟩,⟨(R (R Z1548 u86 86) u90 90),Z4050,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R u45 Z2297 45) u47 47) u173 173),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z953 84),(R (R Z2910 u119 119) u128 128),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1363 u155 155),(R u63 Z3243 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1646,Z4154,Z1646,Z1646⟩⟩,⟨⟨Z600,Z2594,Z600,Z600⟩,⟨Z1032,Z2992,Z1032,Z1032⟩,⟨(R u84 Z1425 84),Z3903,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z617,(R (R Z2641 u119 119) u123 123),Z617,Z617⟩,⟨Z1065,(R (R Z3016 u90 90) u114 114),Z1065,Z1065⟩,⟨Z1430,Z3925,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z231 65),Z2056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2748 u119 119) u125 125),(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3119 u123 123) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4031,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u43 Z2191 43) u47 47) u171 171),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u79 Z809 79),(R u63 Z2817 63),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1235,(R Z3201 u190 190),Z1235,Z1235⟩,⟨(R u63 Z1562 63),(R (R Z4070 u48 48) u112 112),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z512,Z2375,Z512,Z512⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2935 u185 185),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1370,(R u63 Z3268 63),Z1370,Z1370⟩,⟨(R u98 Z1735 98),Z4159,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1942 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z646 79),(R (R Z2646 u119 119) u123 123),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u63 Z3025 63),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),Z3939,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 (R u43 Z2076 43) 45),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2755,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1192,(R u63 Z3125 63),Z1192,Z1192⟩,⟨Z1504,(R (R Z4041 u48 48) u112 112),Z1504,Z1504⟩⟩,⟨⟨(R u1 Z424 1),(R u43 Z2233 43),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z917,(R u63 Z2824 63),Z917,Z917⟩,⟨Z1277,(R (R Z3226 u125 125) u128 128),Z1277,Z1277⟩,⟨Z1606,(R (R Z4135 u48 48) u112 112),Z1606,Z1606⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z2379 u109 109) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2960 u123 123) u125 125),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3325,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z1746⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1949 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z656 79),(R u84 Z2682 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1153 u151 151),(R u63 (R u43 Z3035 43) 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R Z1471 u157 157),(R (R Z3952 u48 48) u112 112),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z300,(R u98 Z2148 98),Z300,Z300⟩,⟨Z777,Z2793,Z777,Z777⟩,⟨(R u84 Z1215 84),(R u63 Z3135 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1536,Z4047,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2271 u107 107) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z950 84),(R (R Z2906 u119 119) u128 128),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u63 Z3234 63),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z1630 u160 160),(R (R Z4139 u48 48) u112 112),(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2965,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1401,Z3756,Z1401,Z1401⟩,(R u98 Z1826 98)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R u39 Z1984 39) u47 47) u167 167),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z718,(R Z2724 u181 181),Z718,Z718⟩,⟨Z1167,Z3112,Z1167,Z1167⟩,⟨Z1481,(R (R Z4025 u48 48) u112 112),Z1481,Z1481⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2158 98),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u79 Z804 79),(R u63 Z2808 63),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u84 Z1225 84),(R u63 Z3139 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z4056 u48 48) u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨Z455,(R (R (R u45 Z2300 45) u47 47) u173 173),Z455,Z455⟩,⟨Z960,(R Z2911 u128 128),Z960,Z960⟩,⟨(R Z1364 u155 155),(R u63 Z3245 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4155,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z612,(R Z2616 u179 179),Z612,Z612⟩,⟨Z1038,Z2994,Z1038,Z1038⟩,⟨Z1426,(R (R Z3909 u48 48) u112 112),Z1426,Z1426⟩,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1932 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z618,(R (R Z2642 u119 119) u123 123),Z618,Z618⟩,⟨Z1069,(R (R Z3017 u90 90) u114 114),Z1069,Z1069⟩,⟨(R u84 Z1437 84),(R (R Z3931 u48 48) u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2058 u103 103) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u79 Z755 79),(R (R Z2750 u119 119) u125 125),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1182,(R (R Z3120 u123 123) u128 128),Z1182,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),Z4032,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z400,(R (R (R u43 Z2193 43) u47 47) u171 171),Z400,Z400⟩,⟨(R u79 Z811 79),(R u63 (R u39 Z2820 39) 63),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1248,Z3221,Z1248,Z1248⟩,⟨(R u63 Z1566 63),Z4075,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z2376 u109 109) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2938 u185 185),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1381,(R u63 Z3269 63),Z1381,Z1381⟩,⟨(R u98 Z1736 98),Z4161,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1943 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u79 Z647 79),Z2647,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u18 Z1081 18),(R u63 Z3029 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1447,Z3943,Z1447,Z1447⟩⟩,⟨⟨Z275,(R (R (R Z2112 u97 97) u107 107) u109 109),Z275,Z275⟩,⟨(R u111 (R u79 Z765 79) 111),Z2781,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1202,(R u63 Z3126 63),Z1202,Z1202⟩,⟨Z1516,Z4044,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z434 65),Z2265,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z935,(R u63 (R u39 Z2826 39) 63),Z935,Z935⟩,⟨Z1280,(R (R Z3227 u125 125) u128 128),Z1280,Z1280⟩,⟨Z1620,(R (R Z4136 u48 48) u112 112),Z1620,Z1620⟩⟩,⟨⟨(R u79 Z544 79),Z2488,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2961 u123 123) u125 125),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3328,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u43 (R u39 Z1763 39) 43)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u39 Z1979 39) u47 47) u167 167),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z658 79),Z2690,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1154 u151 151),(R u63 (R u43 Z3037 43) 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1473 u157 157),Z4017,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 Z2151 98),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z789,(R (R Z2802 u86 86) u114 114),Z789,Z789⟩,⟨Z1216,(R u63 (R u45 Z3136 45) 63),Z1216,Z1216⟩,⟨Z1542,Z4048,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2272 u107 107) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z951 84),(R (R Z2907 u119 119) u128 128),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 Z3236 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z1631 u160 160),(R (R Z4140 u48 48) u112 112),(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨(R Z562 u107 107),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u84 Z1021 84),Z2966,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1404,Z3849,Z1404,Z1404⟩,(R u98 Z1827 98)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2011,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z719,(R Z2726 u181 181),Z719,Z719⟩,⟨(R (R Z1177 u95 95) u119 119),Z3113,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,Z4028,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2160 98),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u79 Z805 79),(R u63 Z2811 63),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u84 Z1226 84),(R u63 (R u45 Z3140 45) 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1552 u86 86) u90 90),Z4060,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨Z486,(R (R (R u45 Z2302 45) u47 47) u173 173),Z486,Z486⟩,⟨Z961,Z2912,Z961,Z961⟩,⟨(R Z1366 u155 155),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4156,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z613,(R Z2619 u179 179),Z613,Z613⟩,⟨(R Z1044 u17 17),Z3003,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1427,Z3912,Z1427,Z1427⟩,(R u98 Z1839 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
