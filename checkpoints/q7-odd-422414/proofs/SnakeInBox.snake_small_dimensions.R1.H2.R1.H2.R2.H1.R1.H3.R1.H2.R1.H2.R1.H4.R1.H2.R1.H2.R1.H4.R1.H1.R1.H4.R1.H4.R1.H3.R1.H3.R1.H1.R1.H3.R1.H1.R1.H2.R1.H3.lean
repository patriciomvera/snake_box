import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 548871) (lf 1450033) (lf 66526426882121) (lf 10469965852)) (node (lf 10537345173) (lf 8120639513) (lf 958565) (lf 12483231802)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 134156727894194) (lf 121508719730829)) (node (lf 56628540137479) (lf 4058707078566841466894) (lf 3162419) (lf 56628540137479))) (node (node (lf 112710479126669) (lf 11289920815357093109794) (lf 4501428942933745877018) (lf 11677319203)) (node (lf 100615985504407) (lf 846779546229620890) (lf 1908841) (lf 128656685744206)) (node (lf 3468267126078467915790) (lf 127008023060679) (lf 7986896983) (lf 3468267126078467915790)) (node (lf 12416589993) (lf 114912858284177) (lf 3187075) (lf 12416589993))) (node (node (lf 113810124972175) (lf 16443154611) (lf 121510733389981) (lf 119858445107246)) (node (lf 119309428007049) (lf 103916399599773) (lf 129758144512202) (lf 126458467762266)) (node (lf 18143888220177) (lf 15638012041) (lf 8255332411) (lf 18143888220177)) (node (lf 129205167055019) (lf 14698602707) (lf 9664692240) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 101717107859607) (lf 1810593) (lf 126456051843126)) (node (lf 102815008792731) (lf 4228259873) (lf 7449960527) (lf 128658296356966)) (node (lf 417827) (lf 5436448843) (lf 909407) (lf 417827)) (node (lf 26941189349415) (lf 1761367) (lf 133051108442136) (lf 26941189349415)))) (node (node (node (lf 2617434119) (lf 7583703087) (lf 119311441764505) (lf 102265185058846)) (node (lf 99516339658901) (lf 101717040857240) (lf 2007269) (lf 14630469699)) (node (lf 8117414157133615939724) (lf 1745101) (lf 2007157) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 114912858267791) (lf 3293509) (lf 127005338443943))) (node (node (lf 1171471) (lf 12550840499) (lf 121510733373595) (lf 14362001443)) (node (lf 14429708439) (lf 102816283967642) (lf 128108541542568) (lf 13825441870)) (node (lf 720663361889681550) (lf 126458200129735) (lf 7986667575) (lf 720663361889681550)) (node (lf 15637881001) (lf 941365585509941392) (lf 95667175669776) (lf 15637881001))) (node (node (lf 113260302041231) (lf 12685058197) (lf 6376087639) (lf 128654538260526)) (node (lf 7969822186296669536392) (lf 103915929829532) (lf 1941613) (lf 14630715482)) (node (lf 88521357631641) (lf 58829979639883) (lf 68727732084797) (lf 88521357631641)) (node (lf 4094009387) (lf 6241853525) (lf 95667712540696) (lf 4094009387))) (node (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 1712289) (lf 12214796342)) (node (lf 120409073885339) (lf 34088887451696) (lf 7449731119) (lf 15436054630)) (node (lf 1482921) (lf 13758980237) (lf 3162371) (lf 1482921)) (node (lf 4058562945784431853606) (lf 4353854988144777773126) (lf 95667980976156) (lf 4058562945784431853606)))) (node (node (node (lf 109962438246537) (lf 7583703057) (lf 14564368537) (lf 119857371365406)) (node (lf 30238650343447) (lf 4501284810151336230954) (lf 4353927054535982366758) (lf 917571)) (node (lf 18144022454287) (lf 1630279) (lf 134706483601589) (lf 18144022454287)) (node (lf 126455515512999) (lf 114363102445710) (lf 3293515) (lf 126455515512999))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 120410617757850) (lf 917539)) (node (lf 48930482233367) (lf 4094124061) (lf 58830516477995) (lf 126458199326806)) (node (lf 87421510402190) (lf 14564270279) (lf 545000433883217976) (lf 87421510402190)) (node (lf 58827831877675) (lf 63228026216531) (lf 117657408552976) (lf 58827831877675))) (node (node (lf 2951695242168969052168) (lf 1499191) (lf 6376054815) (lf 11677958190)) (node (lf 32437673631771) (lf 516127) (lf 130307900154029) (lf 15705350250)) (node (lf 10805829785) (lf 129206509478091) (lf 563017030879117372) (lf 10805829785)) (node (lf 15906218155) (lf 14295916693) (lf 113259898847256) (lf 15906218155))) (node (node (lf 1728661) (lf 3825655861) (lf 106993846205060452603936802) (lf 117660227125306)) (node (lf 14698373275) (lf 32989107322912) (lf 1990771) (lf 15704490090)) (node (lf 1876149) (lf 15906611405) (lf 3244315) (lf 1876149)) (node (lf 97318524510375) (lf 119311441748167) (lf 113260167282716) (lf 97318524510375)))) (node (node (node (lf 5033287691) (lf 97318323159184) (lf 51133398278219) (lf 10604118046)) (node (lf 47832447049751) (lf 103916399648939) (lf 127558852821158) (lf 117661569302606)) (node (lf 17044242358287) (lf 56630151012359) (lf 8121147495) (lf 17044242358287)) (node (lf 11879653543) (lf 62127843434513) (lf 3162467) (lf 11879653543))) (node (node (lf 25840603750407) (lf 3825639475) (lf 14832853205) (lf 102266258800686)) (node (lf 119307280507017) (lf 8389107765) (lf 4501501008774590709802) (lf 14362280022)) (node (lf 2214846493) (lf 15638077641) (lf 8389615707) (lf 2214846493)) (node (lf 90068884532266470469812234) (lf 133605361361107) (lf 128652524994576) (lf 90068884532266470469812234))) (node (node (lf 97316511015049) (lf 4353710855362368028694) (lf 1810649) (lf 117659958689846)) (node (lf 50029859659787) (lf 4228309039) (lf 7584211047) (lf 16242221170)) (node (lf 10805813393) (lf 128656686547147) (lf 1007679) (lf 10805813393)) (node (lf 12684992653) (lf 16443482325) (lf 15369175064) (lf 12684992653))) (node (node (lf 1466523) (lf 3825639449) (lf 128658297356515) (lf 126456320278586)) (node (lf 121506572230797) (lf 811075) (lf 4501537041969656250418) (lf 16241328242)) (node (lf 56628003282983) (lf 1695823) (lf 3326245) (lf 56628003282983)) (node (lf 96768768688294) (lf 118761685827734) (lf 126454307012636) (lf 96768768688294))))) (node (node (node (node (lf 548875) (lf 3288719405) (lf 66526426882073) (lf 10469998620)) (node (lf 12147957909) (lf 101717107974297) (lf 1876195) (lf 12483264570)) (node (lf 6936696433977169445004) (lf 1679561) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 88858040197222780681601030) (lf 4058707078016750108686) (lf 3309875) (lf 88858040197222780681601030))) (node (node (lf 112711552868493) (lf 102816619602099) (lf 4501428942933745811482) (lf 12214255651)) (node (lf 118208171548823) (lf 103366643826858) (lf 66528037642343) (lf 13825343566)) (node (lf 88521357615255) (lf 127008023109831) (lf 7986896951) (lf 88521357615255)) (node (lf 11879653513) (lf 14027448465) (lf 83572547584016) (lf 11879653513))) (node (node (lf 113811198713999) (lf 12685090997) (lf 14832803997) (lf 11677769774)) (node (lf 6789122479188201341064) (lf 103916332548268) (lf 129758144512170) (lf 128657491050586)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 8255266907) (lf 2214830105)) (node (lf 102266259734699) (lf 16309215443) (lf 85772107743256) (lf 102266259734699))) (node (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 1777873) (lf 128655075131446)) (node (lf 120407194837147) (lf 4094107681) (lf 7449960495) (lf 15435956326)) (node (lf 811043) (lf 14027432139) (lf 909375) (lf 811043)) (node (lf 26941189349391) (lf 52232775721031) (lf 10201530392) (lf 26941189349391)))) (node (node (node (lf 4765048839) (lf 62125695688721) (lf 14564384969) (lf 10603749406)) (node (lf 117108525703317) (lf 101717040758936) (lf 1892455) (lf 827459)) (node (lf 8117414155484147122316) (lf 1876173) (lf 68727597867123) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 113813078204559) (lf 3342661) (lf 127005875314855))) (node (node (lf 17043571204107) (lf 133603213615283) (lf 120960977617098) (lf 14630469667)) (node (lf 14429905047) (lf 1548349) (lf 128108407095464) (lf 119861129461846)) (node (lf 87971601793174) (lf 126458200178887) (lf 66528440393785) (lf 87971601793174)) (node (lf 15637749897) (lf 1728595) (lf 100065222246416) (lf 15637749897))) (node (node (lf 113261375783055) (lf 16443220149) (lf 6376087631) (lf 11677859886)) (node (lf 7969822190145161576584) (lf 516155) (lf 68727060930667) (lf 14630748250)) (node (lf 88521357631633) (lf 50033081278475) (lf 563017031416119388) (lf 88521357631633)) (node (lf 11879686315) (lf 14564368595) (lf 100065759117336) (lf 11879686315))) (node (node (lf 1237141) (lf 101167352037526) (lf 120960776274080) (lf 12214829110)) (node (lf 12550660251) (lf 34088887451680) (lf 62129856946225) (lf 15704391786)) (node (lf 1876137) (lf 14832771277) (lf 3227907) (lf 1876137)) (node (lf 4058562945784431853582) (lf 4353854988144777773078) (lf 100066027552796) (lf 4058562945784431853582)))) (node (node (node (lf 109962438312073) (lf 97318524526737) (lf 14564270233) (lf 15369224222)) (node (lf 47830836387863) (lf 4501284810151336230938) (lf 4353927053985891008550) (lf 16241279043)) (node (lf 52229017165851) (lf 56630151028807) (lf 134706416615604) (lf 52229017165851)) (node (lf 126456052383911) (lf 113813011087502) (lf 3342681) (lf 126456052383911))) (node (node (lf 43432789811215) (lf 16308953267) (lf 1810525) (lf 16241279011)) (node (lf 48932092846089) (lf 8389107771) (lf 4501501009324950700106) (lf 128657222615126)) (node (lf 1318945) (lf 15638012103) (lf 545000433077911608) (lf 1318945)) (node (lf 32438747488267) (lf 120410953392339) (lf 119856431841296) (lf 32438747488267))) (node (node (lf 79724190736521) (lf 31339772796951) (lf 6375989279) (lf 102266795671606)) (node (lf 50029859676187) (lf 4228341815) (lf 130307833233580) (lf 917605)) (node (lf 10805829777) (lf 129207314784459) (lf 1007735) (lf 10805829777)) (node (lf 12685025453) (lf 14832836821) (lf 117657945423896) (lf 12685025453))) (node (node (lf 1269911) (lf 3825655833) (lf 106994141352965631956762658) (lf 119859250413626)) (node (lf 981886983952629915) (lf 581699) (lf 4501537042520553046098) (lf 16241279088)) (node (lf 125356406571176) (lf 14832738445) (lf 3178789) (lf 125356406571176)) (node (lf 97318524510351) (lf 119311441649815) (lf 117658213859356) (lf 97318524510351)))) (node (node (node (lf 2885902347) (lf 1466419) (lf 51133398278171) (lf 133051511095326)) (node (lf 10671562903) (lf 103916399648923) (lf 1044962122311188646) (lf 119860592590926)) (node (lf 3468267126628559306774) (lf 98530627489893313900199942) (lf 8121147479) (lf 3468267126628559306774)) (node (lf 12416524455) (lf 14027448525) (lf 3309923) (lf 12416524455))) (node (node (lf 43432789794823) (lf 4094107701) (lf 14832853197) (lf 11677491246)) (node (lf 119307817394325) (lf 8389107757) (lf 130307900334283) (lf 14362312790)) (node (lf 18144022437905) (lf 14027399305) (lf 8389615675) (lf 18144022437905)) (node (lf 102816082665643) (lf 14698586323) (lf 9664593936) (lf 102816082665643))) (node (node (lf 114908697059465) (lf 4353710854812276670486) (lf 14832836769) (lf 119858981978166)) (node (lf 50031738740763) (lf 4228309023) (lf 7584211023) (lf 983141)) (node (lf 10805780625) (lf 128657491853515) (lf 974959) (lf 10805780625)) (node (lf 15906349229) (lf 14832803989) (lf 126454038577176) (lf 15906349229))) (node (node (lf 1728667) (lf 8120639541) (lf 133056343867619) (lf 128655343566906)) (node (lf 121508719730843) (lf 598083) (lf 134706483716307) (lf 16241361010)) (node (lf 30239724199943) (lf 52232104534031) (lf 3162407) (lf 30239724199943)) (node (lf 96768768688270) (lf 118211594469526) (lf 128653330300956) (lf 96768768688270))))) (node (node (node (node (lf 1161964990027087878) (lf 3288719401) (lf 12691760790363645214744) (lf 95668115193886)) (node (lf 12147990677) (lf 101717107875993) (lf 1908965) (lf 13825065027)) (node (lf 8117288054694580748428) (lf 1745097) (lf 1099011914909499570) (lf 8117288054694580748428)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 3350935) (lf 88859811120682653817520134))) (node (node (lf 112161729937549) (lf 12282405043) (lf 4501428942383386017818) (lf 12482723875)) (node (lf 118209782161559) (lf 103366643826842) (lf 66528037642313) (lf 133054732320846)) (node (lf 88521357615247) (lf 117661570236615) (lf 7986798679) (lf 88521357615247)) (node (lf 15637815465) (lf 14027432081) (lf 85771570872336) (lf 15637815465))) (node (node (lf 113811198828687) (lf 12416622741) (lf 14832738461) (lf 15369355310)) (node (lf 7969714099905612644488) (lf 103916332548252) (lf 129758144315562) (lf 14630649946)) (node (lf 2214830097) (lf 1663051) (lf 8255266875) (lf 2214830097)) (node (lf 128654538801323) (lf 16309248211) (lf 86871619387416) (lf 128654538801323))) (node (node (lf 7674638256168252850316) (lf 101167352135846) (lf 14564335777) (lf 12214730806)) (node (lf 12550643867) (lf 4094042145) (lf 7449927759) (lf 133056342933606)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 778303) (lf 10773348927599370633250)) (node (lf 26941189316623) (lf 52232641470487) (lf 10201563160) (lf 26941189316623)))) (node (node (node (lf 92919001391241) (lf 7583703085) (lf 14564384921) (lf 113260301500446)) (node (lf 954862087519273109) (lf 101716906541208) (lf 4353927054535982596166) (lf 15435874371)) (node (lf 8117414157133615890572) (lf 1876181) (lf 68727597867093) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 114363102478534) (lf 3342663) (lf 127005875364007))) (node (node (lf 17043571204103) (lf 16308936883) (lf 120960977617050) (lf 15435874339)) (node (lf 118209782210711) (lf 4094124085) (lf 1925227) (lf 14362124374)) (node (lf 87971601793166) (lf 1646665) (lf 545000433883349080) (lf 87971601793166)) (node (lf 1400875) (lf 50033618231379) (lf 102264245534736) (lf 1400875))) (node (node (lf 113261375897743) (lf 16443154581) (lf 6376087583) (lf 133052584837166)) (node (lf 7969822190145161560200) (lf 516151) (lf 68727060930637) (lf 15435874405)) (node (lf 10805829789) (lf 99740291233316286277107722) (lf 563017031416119356) (lf 10805829789)) (node (lf 12684992683) (lf 14832804051) (lf 102264782405656) (lf 12684992683))) (node (node (lf 1269909) (lf 100617260679318) (lf 1859683) (lf 12482797626)) (node (lf 14698143899) (lf 34088887386144) (lf 62129856913457) (lf 133056611369066)) (node (lf 1482925) (lf 15906513101) (lf 3293443) (lf 1482925)) (node (lf 4058562945784431820814) (lf 4353854988144777674774) (lf 102265050841116) (lf 4058562945784431820814)))) (node (node (node (lf 1812062219) (lf 97318524493969) (lf 1794139) (lf 126454441230366)) (node (lf 47832447000599) (lf 4501284810151336165402) (lf 127008828350631) (lf 983107)) (node (lf 52229017165847) (lf 56630687948871) (lf 134705476960436) (lf 52229017165847)) (node (lf 1384489) (lf 1712209) (lf 3162463) (lf 1384489))) (node (node (lf 43433863553039) (lf 16308986035) (lf 68725718605901) (lf 983075)) (node (lf 101715094462613) (lf 68723570860085) (lf 4501501009324950700074) (lf 14362214486)) (node (lf 18144022470681) (lf 13490512009) (lf 8389615731) (lf 18144022470681)) (node (lf 58827831894059) (lf 133605092925651) (lf 15369109520) (lf 58827831894059))) (node (node (lf 97316511015053) (lf 4353710855362368127014) (lf 12913148743045081579550) (lf 12214362166)) (node (lf 50029725442059) (lf 4228341807) (lf 130307430383788) (lf 1876080)) (node (lf 88521223381137) (lf 129207314800843) (lf 1007727) (lf 88521223381137)) (node (lf 11879686285) (lf 16443449557) (lf 119856968712216) (lf 11879686285))) (node (node (lf 1466519) (lf 8120639543) (lf 106994141370980030466244642) (lf 12483076154)) (node (lf 1286173) (lf 614467) (lf 4501537042520553046066) (lf 983152)) (node (lf 1368103) (lf 15906480269) (lf 3227941) (lf 1368103)) (node (lf 97318524477583) (lf 118761685926086) (lf 119857237147676) (lf 97318524477583)))) (node (node (node (lf 5033385995) (lf 63225878470707) (lf 52232909905995) (lf 10604183582)) (node (lf 12282175639) (lf 103916399583387) (lf 127558852591782) (lf 15369617486)) (node (lf 3468267126628559306766) (lf 118211393167559) (lf 8121147447) (lf 3468267126628559306766)) (node (lf 11342766217) (lf 114912858316945) (lf 3342691) (lf 11342766217))) (node (node (lf 43433863667727) (lf 12416622771) (lf 14832853149) (lf 113261375242286)) (node (lf 119307280490633) (lf 8389107741) (lf 130307900137643) (lf 14630559834)) (node (lf 2214846489) (lf 15638143177) (lf 8255332459) (lf 2214846489)) (node (lf 129204361732267) (lf 16309199059) (lf 133050571571216) (lf 129204361732267))) (node (node (lf 114908697043081) (lf 101717107957927) (lf 1810641) (lf 12214640694)) (node (lf 10404369013426366930954) (lf 4228243487) (lf 7584210991) (lf 1876088)) (node (lf 319523) (lf 128657491869899) (lf 974943) (lf 319523)) (node (lf 15906218125) (lf 16443416725) (lf 128653061865496) (lf 15906218125))) (node (node (lf 1728691) (lf 3825541145) (lf 133056612303075) (lf 12483166266)) (node (lf 103914654638229) (lf 630851) (lf 133605898215603) (lf 1015928)) (node (lf 56628540203047) (lf 4058707078566841499718) (lf 3244331) (lf 56628540203047)) (node (lf 96768768655502) (lf 1777753) (lf 10469900316) (lf 96768768655502))))) (node (node (node (node (lf 1543626759) (lf 3288719377) (lf 14564384981) (lf 100066161770526)) (node (lf 14295474325) (lf 101717040857256) (lf 1941733) (lf 14362001475)) (node (lf 8117414157133615939732) (lf 1876169) (lf 133605831098546) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 114912858300559) (lf 3178821) (lf 100617059377319))) (node (node (lf 112161730035853) (lf 133602945179827) (lf 121510733439179) (lf 548899)) (node (lf 12282224791) (lf 103366643761306) (lf 66528037642281) (lf 13825409102)) (node (lf 88521357582479) (lf 126457663258823) (lf 7986798647) (lf 88521357582479)) (node (lf 12416524425) (lf 14027399313) (lf 86871082516496) (lf 12416524425))) (node (node (lf 95668115996815) (lf 16443187381) (lf 995415378645057692) (lf 126455514972206)) (node (lf 7969822190145161576596) (lf 103916332482716) (lf 129207784521898) (lf 133055537627226)) (node (lf 2214797329) (lf 50033081294923) (lf 8255135803) (lf 2214797329)) (node (lf 128655344107691) (lf 1089990970954121427) (lf 10200834072) (lf 128655344107691))) (node (node (lf 7674638256168252850312) (lf 101167352135830) (lf 1777825) (lf 133053121708086)) (node (lf 14698127515) (lf 3825606689) (lf 7449927727) (lf 15436021862)) (node (lf 1417385) (lf 15906480331) (lf 549504033107984446) (lf 1417385)) (node (lf 61026184060943) (lf 47834326425623) (lf 86871887822876) (lf 61026184060943)))) (node (node (node (lf 110511187435657) (lf 7583703081) (lf 119311441666201) (lf 117658348077086)) (node (lf 1237015) (lf 1531963) (lf 4353927054535982596134) (lf 15704342595)) (node (lf 1302559) (lf 125358554317000) (lf 68727597867061) (lf 1302559)) (node (lf 100067236446375) (lf 114363102478478) (lf 3244363) (lf 100067236446375))) (node (node (lf 43431850270727) (lf 12550856883) (lf 120960977551514) (lf 15704342563)) (node (lf 1253401) (lf 4094124077) (lf 61030076801099) (lf 15369683030)) (node (lf 87971601760398) (lf 14027399367) (lf 545000433883349048) (lf 87971601760398)) (node (lf 32438747504683) (lf 63228026200147) (lf 113259361976336) (lf 32438747504683))) (node (node (lf 1187857) (lf 9002857885867424759956) (lf 6376054863) (lf 11677925422)) (node (lf 1269787) (lf 516143) (lf 68727060930605) (lf 15436914790)) (node (lf 88521357598865) (lf 120410416455883) (lf 563017031415988284) (lf 88521357598865)) (node (lf 11611234445) (lf 16443416787) (lf 10201096216) (lf 11611234445))) (node (node (lf 1466517) (lf 1515577) (lf 63229100089443) (lf 113262180548666)) (node (lf 120409073901723) (lf 34088618950688) (lf 62129722695729) (lf 15704457322)) (node (lf 1876141) (lf 14027432077) (lf 3350935) (lf 1876141)) (node (lf 4058562945234340462606) (lf 4353854987594686316566) (lf 10469531676) (lf 4058562945234340462606)))) (node (node (node (lf 2885804043) (lf 97318457409704) (lf 52233044189259) (lf 128653464518686)) (node (lf 47830836371463) (lf 4501284809600976371738) (lf 127558852821190) (lf 1015875)) (node (lf 52229017165839) (lf 47834057990151) (lf 8121147507) (lf 52229017165839)) (node (lf 3825541159) (lf 62127843434569) (lf 3318163) (lf 3825541159))) (node (node (lf 43432789794827) (lf 1089973376620331187) (lf 68725718605853) (lf 100067235512366)) (node (lf 101715094462601) (lf 68723570860061) (lf 4501501009324950503466) (lf 133055269191766)) (node (lf 18144022470673) (lf 14564335817) (lf 8389615723) (lf 18144022470673)) (node (lf 90068884478223274941366282) (lf 14430150867) (lf 126453501706256) (lf 90068884478223274941366282))) (node (node (lf 114908697059469) (lf 4353710855362368126998) (lf 14832836817) (lf 113261912113206)) (node (lf 50031738724379) (lf 4228341791) (lf 7584211051) (lf 16241279077)) (node (lf 10805813401) (lf 119860593524939) (lf 1007711) (lf 10805813401)) (node (lf 15906250925) (lf 14564368533) (lf 10201374744) (lf 15906250925))) (node (node (lf 1728663) (lf 66524279136281) (lf 133606435250403) (lf 15369453626)) (node (lf 103914386186389) (lf 680003) (lf 4501537042520552914994) (lf 1015920)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 3309861) (lf 30239724216359)) (node (lf 96218744414351) (lf 118761685926038) (lf 15369207836) (lf 96218744414351)))) (node (node (node (lf 95118293082253) (lf 11289920813158069854242) (lf 4501428942933745877066) (lf 10604216350)) (node (lf 14429659287) (lf 102816351084699) (lf 127008761233574) (lf 126457662455886)) (node (lf 3468267126628559273998) (lf 127007486189767) (lf 7986896999) (lf 3468267126628559273998)) (node (lf 15637749927) (lf 14027448521) (lf 3252619) (lf 15637749927))) (node (node (lf 96217938927759) (lf 12685058227) (lf 121510733455517) (lf 117659421818926)) (node (lf 119309428007061) (lf 103916399665309) (lf 129207851638955) (lf 15369715802)) (node (lf 2214846481) (lf 14564270217) (lf 8255332443) (lf 2214846481)) (node (lf 129205167038635) (lf 133605361377491) (lf 9664659472) (lf 129205167038635))) (node (node (lf 114910844559497) (lf 101717107957911) (lf 14832771233) (lf 15369420854)) (node (lf 10671595675) (lf 4228358201) (lf 7449960551) (lf 1876092)) (node (lf 352291) (lf 1679437) (lf 974911) (lf 352291)) (node (lf 1433647) (lf 9003002018649834406036) (lf 10201464856) (lf 1433647))) (node (node (lf 945853788618670228) (lf 8120639529) (lf 827491) (lf 133053390143546)) (node (lf 121506572181645) (lf 630857) (lf 134156727894226) (lf 121506572181645)) (node (lf 56628003266567) (lf 4058707078566841499662) (lf 3326251) (lf 56628003266567)) (node (lf 96218677297294) (lf 66526426882133) (lf 133051376877596) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a237fc3bf07e9 0x1a7a380c2110412 0x16da381c4d909b6 0x136426e86470086) (w 0x1c1e19b830e8e0b 0x1c261c9832f071d 0x191a385c5190919 0x192a386c6e309ba)) (q (w 0x1c3638684d909ce 0x46a387c20705dd 0x1c4e168871181b6 0xe3a38ac0730549) (w 0x1c660218717873a 0xbba38dc0cf0549 0x9d4297471d8422 0x1c8623b84968e3f))) (q (q (w 0x14b2391c40f061d 0x18da392c4a30a32 0xbba393c2cf059a 0x151c2b347298502) (w 0x1cb6168811e8e57 0x63a397c19b04cd 0x13642b347318466 0xb3413a82548e67)) (q (w 0x1cde0ba848e8e6b 0x12aa39cc3550855 0xefc215473b833e 0x1cfe1b187068e7b) (w 0xe8418747418722 0x8cc13343a1873a 0x12541364743813a 0x1d1e11985070e8b)))) (q (q (q (w 0x7fa3a4c31107d1 0x8c4133474b8382 0x1d3e0d681e88e9b 0xbba3a8c2310545) (w 0xac42fe47538412 0x4bc039812c8eab 0xbac15885f48eaf 0x8d407582a48eb3)) (q (w 0x18140e086088eb7 0x1d7e13785308ebb 0x9b23b0c08f04cd 0xb4c395476382ea) (w 0x150c2a286728ecb 0xb2c16686528ecf 0x146428d86b08ed3 0x135c26f86e28ed7))) (q (q (w 0x1b9c29286b88edb 0x3b4216476f8ed6 0x1dce06d811c8ee3 0x1dd6327851b0c7d) (w 0x1dde28d85290cd1 0x1ddc35c851d0cb1 0x1d063a083928ef3 0x1dee28c851d0cc1)) (q (w 0x1dec33485270dcd 0x12740d482648ef7 0x6d40f5477d8316 0xb3c16586388eff) (w 0x1e0e1d183908f03 0x16023c2c153025d 0x59410f85730b42 0x16060568130843f))))) (q (q (q (q (w 0xed41fb83d509fd 0x1e2615982e88f0f 0x7a23c5c2470a29 0xad42a6478d8412) (w 0x128c24842b58a1e 0x1e4625185328f1f 0xaac38d47938a32 0x1e5615982ea8e37)) (q (w 0x17d42f883550bf5 0x1e660c684988f2f 0x19623cdc0a3025d 0x1e7609580a10146) (w 0x195a3cfc0450259 0xbb23d0c637008a 0x112430847a38596 0x1e9e16986088f4b))) (q (q (w 0x1ea633985390d05 0x1eae36584490d75 0x15e4180856f0b15 0x1ebe1cf830e8f5b) (w 0x1eba3d8c3230719 0x102439147af8876 0x1904022869a8e47 0x112c22786aa8f67)) (q (w 0x1ede1cd830e8f6b 0x1ee630f84510d75 0x1eee30684510d31 0x1eec229844f0c1d) (w 0x1964224865a8f77 0x113c07686aa8f7b 0x146c37e47bf8896 0x147432b47c18d76)))) (q (q (q (w 0x9d435c47c38d4e 0x63413647c58cb2 0x1f2602281fa8f8f 0x5ca3e5c5350a9d) (w 0x1b7c0b947cd8d5e 0x19c428d86808f9f 0x183c28d861c8fa3 0x1f5620687788fa7)) (q (w 0x1f5e303851d0c39 0x1f6630c84db0c19 0x15be0b2856f0af1 0x15e615380790545) (w 0xb3430347db8376 0x1f7e04d812a8fbb 0x122428047e181d6 0x4c23f2c4830fc7))) (q (q (w 0xf041fb47e781de 0x1fae0e081f88fd3 0x4c23f6c1c10989 0x2a409547ef808a) (w 0x1fce23b84c28fe3 0x1fd62e480450ba1 0x141a3fbc0ed0255 0xec421047f988ee)) (q (w 0x1814228863e8ff7 0x1ffe02383908ffb 0x200630984510d5d 0x1d9c33d85470d85) (w 0x181416b86388ecf 0xb7416a86089007 0x114c30248039006 0x1e9430748058c7a)))))) (q (q (q (q (q (w 0x114422686aa8f4b 0x135c30b47a58f4a 0x6340ff48078c32 0x183427086169013) (w 0xacc15886029017 0x203e29a8566901b 0x204633c82b10bf1 0x204e2ff82b10cfd)) (q (w 0x20562f482bd0ca1 0x205e16882cf0c09 0x206630e844d0d91 0x206e30e84530d4d) (w 0x207630e84510d71 0x207e30d846f0c2d 0x2086241848909fd 0xfda411c2dd03d9))) (q (q (w 0x209e2048825876e 0x20a626f84d90dd5 0x20ae292851f0d6d 0x274416c22f04cd) (w 0x1bac271864a905f 0x137426b86489063 0x76c26248319062 0x142c2984833839a)) (q (w 0x20de15e82ea906b 0x20e615b81b50529 0xa2614581690511 0x14c2145c5650e1d) (w 0x874149483b8806 0x59c0b68286907b 0x2106265854a907f 0x12da421c21d09e9)))) (q (q (q (w 0x90c15248458996 0x16842b44847847a 0x59400285730ad3 0x212e250852e9093) (w 0xa92426c50b0c39 0xf9412b484f8556 0xf962b2855709ee 0x1bba19fc33f0021)) (q (w 0x213430f485184ea 0x214e15b87ca909b 0x154242ac32f0651 0x142c27b48578996) (w 0x216e13b825890b3 0x21561c98855071d 0xbb242ec1cb038d 0xaac175485f8402))) (q (q (w 0x218e0ba825890c3 0x219613982750bc5 0x18da433c46f0971 0x3bc216486984ea) (w 0x21b613b853090d7 0xf9223dc48308f5 0x5f40f643e58a16 0x21c613a82ee90df)) (q (w 0x1594439c2b105d5 0x21de0e081fa90eb 0x13e243cc21d04a9 0xf04218487b843a) (w 0x1dc095487d81e2 0x2206078842c90ff 0x220e0e681d303f5 0x12da442c19903f5))))) (q (q (q (q (w 0xeac27c4887836a 0x222e10d82549113 0x1aa2446c2ab05d9 0x3b43d5488f8a16) (w 0x1ebe21c87ae8f57 0xa92448c3550861 0x159438e489390c2 0x192c10385ba912b)) (q (w 0x22660ef8209112f 0x1e4244bc701112d 0x6b425b489b8aba 0x227e284852e913b) (w 0x10ac450c07b085d 0x229623483909147 0x1fc12283d70119 0xc74203830e848b))) (q (q (w 0xc9a453c3fb07ee 0x22a61fd83f70662 0x22ae205831d07f1 0xfda456c07b07f5) (w 0x119c095445b88b6 0x1cbe3978190915f 0x10ba458c3230725 0x10ec18748b38876)) (q (w 0x22de21d842a916b 0xc3a45cc4a30a5d 0x1141c748bb87a6 0x22fe234812e917b) (w 0x2306216807307ed 0xfda22dc45b0859 0x5b410c48c38662 0x101c205830e918b)))) (q (q (q (w 0x232603d83f6918f 0xa32465c50b09e5 0xd9421648cd82ce 0x234646383f8919f) (w 0x22d2469c3cd061d 0x142c29748d58872 0x236603d812a91af 0x236e22c846107ee)) (q (w 0x123a1c4c389025d 0x118409648dd82fa 0x13de10e84f691bf 0x12ca470c38507e9) (w 0x155c2a848e388da 0x239e03b843091cb 0x1eda474c18f0931 0x66c0c847b7873e))) (q (q (w 0x23b6397826c91d7 0x23be053812b00f2 0x23c634e844b0d7d 0xc0400285690b0d) (w 0x161e25188dc8ad3 0x1b2246ec24b0a29 0x161a479c6a70896 0x195a47ac5610aba)) (q (w 0x175247bc65b0896 0x140247cc5d10896 0x8c413648fb88da 0x1a6c224869891fb) (w 0x113c34e48ff8f6a 0x8c415449018d5e 0x1eb63d681649207 0x16ba482c5090a9d))))))) (q (q (q (q (q (q (w 0x18fa483c5b1089e 0x1a8a484c63d089e 0x19ca485c6b5089e 0xbba486c6710892) (w 0x1124320490f8aca 0x11242ea49118c7e 0x10dc2a849138ba6 0x1ad422486c4922b)) (q (w 0x11e62418478922f 0xfda48cc3310649 0xf6427f491b877e 0x247e1dc842d123b) (w 0x1f82490c2b10f45 0xd541c6492382a2 0xc5431e87b7124b 0xc4432284770c8e))) (q (q (w 0x230e46183fa924f 0x46a467c8cf0861 0x141a494c4510126 0x125423d492b8462) (w 0x24be1128266925b 0x159a498c2b30525 0xd2c2b449338a2e 0xd642154347868e)) (q (w 0x24de07782a4926b 0xaa249cc7270acd 0x3bc218893b897e 0x135c26584b2927b) (w 0xcd4009493f8a6e 0x250e16b811a9283 0x15a24a2c0db0845 0x104418743ad875a)))) (q (q (q (w 0x34c21145698826 0x12e24a3c5430692 0x92c15149498692 0xcc08e494b8482) (w 0xb5c068811a929b 0x168c09b85c2929f 0x4e0098068826f 0x7fa4a8c32307f5)) (q (w 0xd142124885910a 0x14fc2dd83a3071e 0x159c06783b109ba 0x14fc08e80290062) (w 0x254e16880cf0a42 0x31406381a70021 0x118c1d184690116 0xe3c38485e90f6e))) (q (q (w 0x10942108345086e 0x46c01485c9011e 0x1914328811d1252 0x33c1d8853f12a6) (w 0xa04299495385a2 0x255e28c856692ab 0x1c5a4acc14f025d 0x8c42804717869e)) (q (w 0x2576071812c92b7 0x1cb24afc2a50c71 0x11d424649618066 0xfb24b1c5970b36) (w 0x26408d49658132 0x6640c8496785b6 0xaac08585e892d3 0x25ae2a5854d086e))))) (q (q (q (q (w 0x24a24b6c31507d9 0x162c180496f819e 0x25c606385c88b17 0x192a4b9c53b0acd) (w 0x2ac1fb49758e4a 0x25e6251870a92ef 0x17224bdc64b0e1a 0x1d41fb497d814a)) (q (w 0x131c236870a92ff 0x1c3426a84a303a2 0xf541fa83110c96 0x260632383090c8a) (w 0xc444bdc97b0c8d 0x13fc23688c707ea 0xc24322864f1302 0x153416f85669303))) (q (q (w 0x142429786510a72 0x8d43b2863885bf 0xb7c28182330c6e 0x9dc29942df8992) (w 0x1c3425182de8ecb 0x2444292864f0c96 0x190432389810c7e 0x260629c856685bf)) (q (w 0x159a4c1c1330255 0x128c24649858f02 0x26161188984930f 0x25ea4c4c46d0919) (w 0x1e4281498b88da 0xb7c218842b07b2 0x25d64ba864685bf 0x18e431b82d30acd)))) (q (q (q (w 0x14e411a870d0466 0x14e44b542d38ca2 0x26360a8881692d7 0x141c320891105a5) (w 0x191c25d864f0a32 0xb4c03c842c85a7 0x141c1ea83d912fe 0xb4e16f84bb09fe)) (q (w 0xb7e15b80d70525 0x1c2a25dc9790c9d 0x25cc31c498f8622 0x264e201886c9323) (w 0x18e24cac1510255 0x1cc424c49978546 0x11dc398c1670956 0x141c322830909aa))) (q (q (w 0x247a169c2d308ee 0xc9c1fa499980f2 0x2676194838c9337 0x267e31b85271271) (w 0x12ea4d0c2350385 0x268426384bb88da 0x268e38686470c96 0xc444d184bb0a0d)) (q (w 0x1c34323864b071a 0x261428c89388977 0x1c34323864f0a32 0x112c32889a38a72) (w 0xdb426884bb0c7a 0xb4c322830f06ce 0x267c0c88264934b 0x140c3c5851502d2)))))) (q (q (q (q (q (w 0x12ec31e844b134a 0x191c268836d06ce 0xc3c32885390e1a 0x64225dc64505a6) (w 0x19024cfc26502d2 0xdc41b384bb0856 0x12ee32282d3061e 0x11dc28389a1098d)) (q (w 0xc3c1b384d10976 0xa42169c64505a6 0x36c21044bb8566 0xaac159899689a3) (w 0x26861188780932f 0x19024d2c3bd061d 0xfa431f49a7878a 0x1d963b286369353))) (q (q (w 0x17224d5c44d0acd 0x14641f449ad82b6 0x258c2c449af862a 0x26bc20083ff0602) (w 0x267431e8909062a 0xd9c1b683c30c7e 0x190c310863b06be 0xb4c1d584ad09e2)) (q (w 0x192c251870d0a32 0x107a310c6470c9e 0x1d443c04963868a 0x159c0e881db1272) (w 0x1944322853909aa 0xed432089110a32 0x1c34310830f0772 0x191c32782d30c8a)))) (q (q (q (w 0x26be0ad85a88c43 0x99a4d8c34506f9 0x62c24c49b380ee 0x24e64c28938936b) (w 0x127a4c2c325092d 0x25aa39dc4970e76 0x1c432885010a12 0xdc41ba807b00fa)) (q (w 0xb4c2648645061e 0xb4c1de862108ee 0x2672169c2d3134e 0x188618787b706a2) (w 0x22da4b5c70d0acd 0x269e32088b786a6 0x26de40b80ef0f01 0x140c055878b04cd))) (q (q (w 0xc02401c8030462 0xa042e443018b12 0x26ae29c89aa8b13 0x13041c6846d131d) (w 0x128c38683510736 0x26aa4c7c6470c96 0x200c31b49b985b6 0x200e32286051372)) (q (w 0x13fc28382410a29 0x11b44bd864e9373 0x26f632289b91377 0x146430288031355) (w 0x2b43b248038c9e 0x26f418883fb1006 0x193c25185190e1a 0x17244d386470c96))))) (q (q (q (q (w 0x263c4cd83fd081a 0x193c322830f05a6 0x18f418a870a8ecb 0x193c251870d0c42) (w 0x26e423686470c96 0x1c2e3b2863f0c8a 0xa043b2c14305d5 0x1c2e38586509007)) (q (w 0x26424c7c9a10e4d 0x26462628431053e 0x14b24a2c5471289 0x22c1ef49a18806) (w 0x26ae203899a934f 0x1d409549bd9212 0x13140d68290937f 0x19444d185029383))) (q (q (w 0x270e1ab84c09347 0x2844e2c0eb0255 0x205c3c08727131a 0x271c4d085c8938f) (w 0x192c38684a30ace 0x1424323864f0a32 0x18fc4d186510a72 0x205c05687269343)) (q (w 0x25fc4c585069347 0x1c2c20383f50622 0xa044be49c98c9e 0x27244d0497d90d2) (w 0x14ec11a86389343 0x272628c84e50ace 0x155414f89c10c71 0x13144c88431102a)))) (q (q (q (w 0x18f439c8355087e 0x86c328898f1392 0x146438582d30a06 0x268432086470c9e) (w 0xe644d7846a9323 0x13941be49af872a 0x205c17549c18c8e 0x5640a98281102a)) (q (w 0x11ac2d485c90266 0x27041ca8399135e 0x18f432383150c96 0xf642158739068a) (w 0x1904327870b1322 0x27224d7c63f1342 0x1ce431e8651136e 0xf541e98503085a))) (q (q (w 0x193c3858647135e 0x266a4d7c9a10c82 0x26441ea83d90e72 0x1c2c4d08641135e) (w 0x268621c87389323 0x1d445349af9222 0x26f44d783090c8a 0x128c18889889383)) (q (w 0x270432583f50a0e 0x15844de89af080e 0x193c28c870b1322 0x1cc40e1470b8c8e) (w 0x11dc3228507046a 0x1c2e169870b0fe6 0xfd2398c9990a0d 0x9cc17749918646)))))))) (q (q (q (q (q (q (q (w 0x172420189549333 0x193c32584a3138e 0xd5c26249558a4a 0x27064aa8646937b) (w 0x191c31f852512d5 0x194432085391222 0x144a4e0c63f1382 0x12243c545138912)) (q (w 0x145624485148f17 0x12a2382c7050e05 0x121425544a9890a 0x135624384d48957) (w 0x2372269c48709a5 0x57c0db48dd87b2 0xad629d82b4836f 0x6e21a6c2f50699))) (q (q (w 0x58411041b982be 0x60e0ae81828443 0xc6a0c2c15d0309 0x58c239431b85e6) (w 0x11c60b1847088e7 0x209a23ac16308e9 0x11343894827813e 0x271e16587888e27)) (q (w 0x87a3d5c7ab0f71 0x146c1f2421f82c2 0x20e629d883887cb 0xd1a4e4c2db04ad) (w 0x14e420f434785ea 0x2536229894c9397 0x25921d6c2f70759 0x14a42b349658a52)))) (q (q (q (w 0x15b62b68004939b 0x592002c56b0009 0x15d40b2456b8ae6 0x5962bb81648ae7) (w 0x166222ac59508a9 0x16842bd45758b42 0x11562d084548aef 0x15ca002c59f0009)) (q (w 0x165c2c845738b3e 0x15b62cb856c8af7 0x15fa180c5970601 0xbe4239457f8b0a) (w 0x11c617c847088e7 0x11ca23ac2f908e9 0x11fc238447388fe 0x11d623f847488e3))) (q (q (w 0x237223ec48308f9 0x147439a45858912 0x165622889668b23 0x25122cbc2d51071) (w 0x11444b24599889a 0xed41dc89c08b3f 0x1686322870b061e 0x23b239ac9550c7d)) (q (w 0x263c39387351346 0xffc18047358c8e 0x166c1f483018802 0x190c327897b08ea) (w 0xeac25684f10c76 0x149438585a106be 0x188431e83150c8e 0x191c32289110c7e))))) (q (q (q (q (w 0xe321afc5a10612 0xf0c38543ff8622 0x26ec260435f86be 0x18fc260892706a6) (w 0xb4c1af83bf06a6 0xd7e2d083090e16 0x92c0e1807b0549 0x1f4280851502da)) (q (w 0x1c2c32289a50612 0xd7c16984770fe6 0x10064c685c886bf 0x14ba2d0c4df0acd) (w 0x159c488878712fa 0x14244c784a30a32 0x141c27f864b0c9e 0xc3c32384df08f2))) (q (q (w 0x192432085430c8a 0x24e4280462186be 0xf3c31f89110a4a 0x19042a18621076a) (w 0x192432384df08f2 0x1886322830f06be 0xc3c31083b90e61 0x18861af84790c8a)) (q (w 0x107a321c5430acd 0x1dc47647318692 0xa940e681c48f0f 0x237603d88398552) (w 0x1e8a38dc71b0841 0x15b42c149458566 0x255c1e189108b07 0x150c32789b90e6a)))) (q (q (q (w 0x137c23c86450c82 0xc241af86490c8e 0x26dc2b347358c42 0xd8c1cd842f1212) (w 0x1e024aac5190876 0x25964db898f1072 0x159a4b3c34f1339 0x25544b289671212)) (q (w 0x193c29b83bf0a32 0xc2439a86511372 0x137c23c86450c42 0x18861af86490c8e) (w 0x247239ac0e1020d 0xf3c283491d879a 0x2644e449558a02 0x26ee1a4893e934b))) (q (q (w 0x159a321c4e10c85 0x13842b349c19062 0x27461ad838c939f 0x159a4e9c9910c79) (w 0x24d432049d58eea 0x18f4484844b076a 0xee41da891093af 0x276e40a855093b3)) (q (w 0x132c29b84330886 0x24fc32849dd8ca2 0x25524efc64b0c92 0x277c23689e19272) (w 0x194429b88310eea 0x36c49849e38c92 0x24ac05686390c0a 0x86c2b3851d0c6e)))))) (q (q (q (q (q (w 0x268c4ef846d12aa 0x19041a489e307ee 0x14dc3278831126a 0x192c31e89dd0ca2) (w 0xd7c3248645061e 0x277e236893e9263 0xd244f086490c96 0xee41da86410eea)) (q (w 0x18f432885371062 0x278a4f0c35f0c92 0x24c432084070692 0x18f44ee89e1126a) (w 0x1914187835f0c92 0x6b44cb49318c96 0x142429b84b50a9a 0x263c283850308da))) (q (q (w 0x192432884cb1062 0x1dd42b389978c96 0x192432885371322 0x24e428149e19062) (w 0x278420383d50eea 0x192432885371062 0x20541764939877a 0x24e449849e18e02)) (q (w 0xd7c322830f0c42 0x19244ee89d69263 0x10e44c889109273 0x277c39d49d787a6) (w 0x24443b887fc93bb 0x278c203899093c7 0x24c44ec893913ae 0xc3c310835f0c96)))) (q (q (q (w 0xadc48a49318c8a 0x275e21b89469273 0x12cc188846d0e75 0xbc24ecc39506fa) (w 0x172438088150502 0x26364c68153029a 0x263c3c088dd132d 0x11144ed498f86be)) (q (w 0x1ca24cbc5430866 0x55c0ac85c90e02 0x24524f2c13313b7 0x279448ac5e9102a) (w 0x132c4ec899708d6 0x13841a4864b0c9e 0x150c49886210c8a 0x265e4c7835f0c92))) (q (q (w 0xe6c1b287b113a9 0x193c4ed891493b3 0x132c4ec846b0266 0x18f41cd864b1062) (w 0x24c4310898f132e 0x24561af86490a86 0x265e095806b0209 0x15424ecc46d1375)) (q (w 0x140a4f3c437057a 0xacc2848639046a 0xeac20c85510a96 0x18f41c6831107d2) (w 0x10662a183450692 0x26e439d83ab0e91 0x1dd420c893f08da 0x192c26586450c7e))))) (q (q (q (q (w 0xd243d8863c8833 0x73c1bb49e9868a 0xa8c0e2835d03a2 0x105417582ab0462) (w 0x27ac3ca863893d7 0x4f44e0851d0c6e 0x192432782810a86 0x2a445749eb86f2)) (q (w 0xc8c4ee49ed81be 0x27b430289eb0c7a 0x106420685c913d2 0x118c22c89e70bd2) (w 0x24c418486210c8a 0x132c48a83fd0a86 0x263c1af86490c96 0x24561d585028833))) (q (q (w 0x159a4c7c2810a61 0x86c47d49dd8a3a 0x24a609e892891f7 0x99a20cc4190ca1) (w 0x27a611989e7814e 0x47a4b2c35f12c9 0x25944ea49eb8132 0x14dc41884190c82)) (q (w 0x25961af86490ca2 0x10ac4dc834511c5 0x14dc2658965077e 0x1914328864b1062) (w 0x10ec184835f0c92 0xd7e49884190c82 0xfea20cc3630855 0xc8c05489658786)))) (q (q (q (w 0x113431e860513db 0x27be32089110896 0x24241a783c50855 0xd3c076880493e3) (w 0x27c41df88cf0856 0x24c41af89ef0876 0x11bc279435f8c42 0x201640a854e8c43)) (q (w 0x139401783190701 0xc6629f87fa805f 0x2012498c0a1018d 0x14fc22186510866) (w 0x193428584390c82 0xd7c322830f0ca2 0x11b427948058c9e 0x244422589d293df))) (q (q (w 0xd244e549d38c82 0x27ce06b842093e3 0x1814201809307d5 0x27d60ab814d0b92) (w 0x54c30280d30631 0x27de15e854e8633 0x142c29f89f9886e 0x4aa4fec64f13f7)) (q (w 0x1c9c07089ff814e 0x159c500c781102e 0x18f426d89fd0bd2 0x1944325853f0a2e) (w 0x193c501c35f0c9a 0x17240458106940b 0xbbc17682810556 0x254e09f8953140f))))))) (q (q (q (q (q (q (w 0x281c15980e10c71 0x24c44344a0785da 0x248c31c89c704de 0x281c0a385c90116) (w 0x16a432889530c0a 0x17a4500846b0746 0x28141d1870113fa 0x2014322830f08d6)) (q (w 0xd7c32686510c96 0xa0420049318c9e 0xc6438082f105da 0x27d42f48815086e) (w 0xec432889310266 0xd7c326864f0a2e 0xe241fc43198c96 0x100640b89a30713))) (q (q (w 0x131c498c1d109a9 0x11ec4fac4c112a7 0x28161fa8991070a 0x9bc4be828112e1) (w 0x18e439a860492e3 0xba44e3813f0556 0x28141e8897105de 0x1c0420089fb0bd2)) (q (w 0x11ac50183a30b52 0x192c4028645061e 0x193432883190c7e 0x205a18cc64f06be) (w 0x159a200c133131a 0x276c2f4470189b6 0xc64099840113f6 0xd7c326864f0ca2)))) (q (q (q (w 0x23c1fc43198c96 0x28044fe85e88e6b 0x159c328835f0c9a 0xd7c326853f0a2e) (w 0x25c618c88310c9e 0x20c44b884010acd 0x14fc32785170632 0xc66325835f0c9a)) (q (w 0xbba200c21b0ec1 0x145c41a4761828e 0x1944140883492e3 0x17241fe864f0a2e) (w 0x191418783190822 0x1e4218cc35f0c9a 0xeec216498d8502 0x10ba4dbc9b713b7))) (q (q (w 0x26dc18749fd86aa 0x1c924dbc8050c8a 0x26dc3204a018a16 0xeac1f449b78632) (w 0x281629e85669407 0xbba503c5351265 0x135c2b34a0984de 0x28361d988c09417)) (q (w 0x192c32785170e01 0x283e1af864d0a6a 0x14d428b87391381 0x1944507863d0776) (w 0x193c4028645061e 0xc64320835f0c9a 0x15042b34319936e 0x19444be88d6936f))))) (q (q (q (q (w 0x274c32384a307ee 0x235e32589110a2e 0x235a3cdc1510f35 0x225246bc911076e) (w 0x132c2a649118502 0x26bc0718649102a 0x1ff43288557085a 0x192c28583bb1212)) (q (w 0x193446b8a0d0ca2 0x101c1e589e291af 0xc3c1af831911ae 0xc6632788050c8a) (w 0x1eb2402c43710a5 0x193a3d6c4cf099a 0xa043b048539266 0x1c06380864a91af))) (q (q (w 0x13ca484c3b10c7d 0xd544fa497d8762 0x1e1e03e8786935f 0x4224e9c53f083d) (w 0x205a084c10d00da 0x19140b949e3829a 0x283629f885293eb 0x13e2507c0a307ed)) (q (w 0xeac20f4a1188da 0x2856285854a9427 0x285e1fc807707e9 0xfe250cc47d092d) (w 0xa0c1334a1b8146 0x287e23b89b8943b 0xfe2510c4770981 0x39c2164a23814a)))) (q (q (q (w 0x289e43f842c944b 0xe041be80190699 0x28a61df88c086fb 0xfd2501ca03143d) (w 0xc143854a2b8642 0x2102385c645143e 0xc0c26a4a2d8a16 0x288426382d303a2)) (q (w 0x8d428342d388ee 0x127c1998498945f 0x28ce12585149463 0x11dc51083651385) (w 0x28de1e08880946b 0x140251cc2350551 0x228445b4a3b8456 0x28fe21d8a3d86a6))) (q (q (w 0x271a520c07904cd 0x14ba521c20f04fe 0xd145094a4589de 0x1c2e169870b1427) (w 0x200a46ec07d11b9 0x2782401c5e9102a 0x27862d485e9028a 0x26b64f088031359)) (q (w 0x1eb413f820f05d1 0x15442a7850f0a1a 0x1eb60df84d48a1b 0x1c024d6c9e51359) (w 0x109c50f4a478eea 0x14ca169c64505a6 0xe9c4f04a4987fa 0x104c2c48a4893c3)))))) (q (q (q (q (q (w 0x19141e28a1e8b13 0x26c42174a49860a 0x11ac1ca89e101d2 0x191c18a84a30b12) (w 0x155431f864f1492 0x192c1af853b0c72 0x14d432685370c92 0x291c32885390c82)) (q (w 0x20bc43445898eea 0x248c30249b184de 0x17244d888370272 0x10f42f486511006) (w 0x131c3d684c09363 0x193c4d885888f5b 0x14ec31c85390c82 0x193a2c4c651148e))) (q (q (w 0x16262c4864b135a 0x193429a85170e01 0x285a380c64f0ca2 0x26b423549e18642) (w 0xc44190898a935b 0x19141df86ff1372 0xd7c20583050c9e 0x262c4c086409317)) (q (w 0x1624380864b09b6 0xf0c1fa498b8ca2 0x14643238321148f 0xd7c205864f1316) (w 0x10ba2c4c5890e02 0x1c0649a807b06b2 0x3324c5c23104c9 0x2752524c0cb00d6)))) (q (q (q (w 0x9bc17549d58816 0x110421f830e9497 0x131c1b88930887f 0xf2c39f49318982) (w 0x125c19889848e7f 0xf4c1b58706949b 0x293e117826c8e0f 0xc62528c00d0195)) (q (w 0xd1a529c3050612 0xf142834347875e 0xc3a52ac233075f 0x8c41524a5786d6) (w 0x296e039826694b3 0x14024e7c537139d 0x15aa52ec4ff00fa 0xffa2bac4750aea))) (q (q (w 0x52c09643ff868a 0xffc20f4a5f8082 0x24c445143ff87d2 0x298e191849694c3) (w 0xfa2532c0410259 0xf2c39c4a678762 0x29ae1a788a294d3 0x70a536c0a91049)) (q (w 0xf3c39c41d183a2 0x14f42d04a6f87b2 0x29c61918a168b43 0x10ba539c35514c1) (w 0xec41ff4a75887e 0x285a53bc63f07ff 0xf4c5344a79863a 0x29ee18f838c94d3))))) (q (q (q (q (w 0xc3a50ac5351429 0x228439c4a7d904e 0x142c3e548a186aa 0x834107856e8f97) (w 0x2a061b288ba94ff 0x25da541c3c50861 0x3c421849778786 0xfc41c64a85878a)) (q (w 0x2a261a8838c950f 0x272a545c3c307ed 0xd6c3d849cb868a 0xc0c18e89d0951b) (w 0x2a460508266951f 0x140c549c78b04cd 0xd944694a958462 0x159c385870c91a7))) (q (q (w 0x2704385c6510a72 0x2a6610d84f8952f 0x2a6e07383c50859 0x254254ec0771321) (w 0x1cea54fc07b00e6 0x63a550c497067a 0xdb41874aa38332 0x2a961d883ea86db)) (q (w 0xd1419189090849 0x242629f838f0722 0x26a23a4c3b10e91 0x242418883230836) (w 0x1c8c50d441b8722 0x294c3db83fe9213 0x14e432285890c7a 0x1e0c1918a7687ff)))) (q (q (q (w 0xff43228a530f6e 0x26a632785170a72 0x286e152806f020d 0xaac159863901ca) (w 0x1c2e38589d094ef 0x142c28b841b12e9 0x1e0c198835f0c9a 0x162431e8a530f6e)) (q (w 0x106e1fe864f0c8a 0x99c01080790209 0x172404e85690102 0x1914137828110d2) (w 0x29dc175886982b2 0x1edc235864f0ca2 0x18f40ac864514a6 0x26a44ba4a778b12))) (q (q (w 0xcc41af864d0a16 0x162431e87830836 0x193220dc3fd0c9e 0x104c3ba835f106a) (w 0x181409e85c9081a 0x193c20d804110d2 0x294c3db846b07fa 0x162431e81590c8a)) (q (w 0x2a6c499864c8837 0x228432488310a6e 0x18f453b841b0c82 0x106e32786510b12) (w 0x257a1ffc51707fd 0x1d42a782ab0566 0x20400780c500e6 0x18fc1ff84030b92))))))))) (q (q (q (q (q (q (q (q (w 0x162431e850b14f2 0xffe320853902b2 0xa9241ac31d148d 0x1dd454b4869846a) (w 0x18f41ff864d106a 0x1164219864f0b12 0x190429c84450632 0xffe328841b087a)) (q (w 0x2a9220dc9630719 0x20c2499c5210126 0x281c4afc7b106a2 0x18f452987b7118e) (w 0x258e32786450b12 0x1cec1c6835108f9 0x145c27887490606 0x15a44c785c88e93))) (q (q (w 0x25d44b1863f0e92 0x18f452987b707fa 0x142c28b86450b12 0x1edc20d47498c9e) (w 0x19142c4863d14a6 0x1c3418f86410a72 0x29e431f83b1141a 0x11ac21984450632)) (q (w 0x18f452987b70e92 0x106e32086450b12 0x193c20988d70b91 0xc0c385474986be) (w 0x20d43ba846b0866 0x16a444b86410e92 0x194420d864d06be 0x191452987b707fe)))) (q (q (q (w 0x25aa385c5890c7a 0x20d43ba870b063e 0x106c326835f0e92 0x225c2d485890c7a) (w 0x1944320853907fe 0xffe327864b13ca 0x192429b883110a5 0x27544f2846a8837)) (q (w 0x14dc20d864d06be 0x10f445086491062 0x1edc325864f07fe 0x19142c4863d14a6) (w 0x10dc2a743ff8ca2 0x14d42f486410837 0x193c28583ff102a 0xc7c23d45a98ca2))) (q (q (w 0xe3449883190e17 0x270445083550876 0x14d432785170b52 0x18f452987b709e2) (w 0xc6632886450b12 0x26bc236892712f5 0x200c2e442d385a6 0x19341af83ff0826)) (q (w 0x26b22d4c64f0632 0x18f452987b7088e 0xd7c18186450b12 0x193c32583190c9a) (w 0x1bfa1ffc5a907fe 0xb4c4504749863a 0x18fc327830314a6 0xd7c2d483ff0e92))))) (q (q (q (q (w 0x162431e83190c9a 0xffc3a487751382 0xd7c2c4863d0b52 0x2282169c3190c9a) (w 0x192431c86411362 0xb4c29b853b0a72 0x19442c4863d0c9e 0xc6610d826485a7)) (q (w 0x4ba1ffc3b113a5 0x11b424745898142 0x18f60d684b48b53 0x192619e81a50955) (w 0x1cea3bac3690049 0x5b426a480388ee 0xd5433148158a2a 0x214e29c85370cb6))) (q (q (w 0x194a46bc09b0b95 0x258e1558927854e 0x25ae3bc83230ef5 0x258e176894512c5) (w 0x5244bac0df0fbd 0x194c077865a92f7 0x7aa4c7c53b0a72 0x10341fc49a9835a)) (q (w 0x258e4d48962935b 0x4cc0a388d70255 0x263c3de856691af 0x118443f47bd81da) (w 0x258a4d8c42f0862 0x19ac3bb87bd11ae 0x81c16783e10052 0xb3c3bb856692c7)))) (q (q (q (w 0x196c3298547089e 0x249a4e0c0ed01d6 0x140c3334927835a 0xaac49349d38a12) (w 0xa0417489c703d6 0x19a4095809b0b96 0x199410481530cd6 0x16ac02086571382)) (q (w 0x249e167802912c6 0x249e49384dd0cc9 0x19924b1c1c11471 0x249c3d089c189b6) (w 0x1ef446b82ee93ab 0x4aa4f2c6650422 0x1ef604d81510f7a 0x27943de82810b95))) (q (q (w 0x19ac1f086690eee 0x249c31b803f0b56 0x534095477793aa 0xa942f587bd80ea) (w 0xa0417882ab057a 0x248c33285cb0422 0x19a43b480eb11ae 0x18dc01f85ab0eee)) (q (w 0x1e823bbc66b124e 0x19a23d0c4db09ba 0x27ec32d48d78502 0xf0c1e08667124f) (w 0x22bc0a683f70bd6 0x19a433580a90256 0x27ec4e9854e93ab 0x196c15e843713a7)))))) (q (q (q (q (q (w 0x1e403d898f0bd6 0x19a44ea80df01da 0x1dde3bb86590cd6 0x131a4eac1c10551) (w 0xaf433549e588ee 0x291e21b866a941b 0x16ac3bb80730f09 0x3bc4a2865294a7)) (q (w 0x294c33282110cd6 0x1e403d89d294ef 0x37c2f58a47057a 0x196c335898f0cd2) (w 0x5142f5498f94ee 0x263e529898f01be 0xa044e9c21105e1 0x16ac2f585cb057a))) (q (q (w 0x54433586690cca 0x4b40998153029a 0x194a3bbc777131e 0x14dc42b4a478a76) (w 0x294e42f81fa90af 0xbaa53bc20905d9 0x15aa54bc27b0572 0x15b2553c203040a)) (q (w 0x110c1874aa981b2 0x8140b24aab888a 0x147c4db42038406 0x1c661a88718936f) (w 0x2ab6153823f0551 0x17aa557c65f02e5 0x2a8a506c445141a 0x24cc33341f583ea)))) (q (q (q (w 0x1e8433086070e42 0xd5432d866509b2 0x1e8632b838d0ac2 0x2a8e33184d70cc9) (w 0x172c32c87410f42 0x270432b84130816 0xc1419e8331066e 0x13fa3d0c3fd0cbe)) (q (w 0xc3a558c3d50796 0x2ace23b8ab11512 0x15a432c89330b95 0x15841fe865f118e) (w 0x13643308ab30cce 0x1ddc30387a10cbe 0x199455189250cb6 0x27064e086569267))) (q (q (w 0x2702499c3091266 0x2a8c499830f1512 0x1d7a3d0c7a10cbe 0x118c3d0475f87fa) (w 0x24ce0e082a68f43 0x7fa559c4771561 0x196255ac8850326 0xff4330832314ce)) (q (w 0x2ade18885610ab6 0x280a55cc4f11259 0x156c1fe865f1566 0xc8c32c83110ac2) (w 0x1e8433284d90cc2 0x199426c8ab69407 0x1e8650186670f42 0x11643d088a10cb5))))) (q (q (q (q (w 0x280e1e988b48f43 0x21760fe885d03fd 0x12623d0c7a11545 0x1ddc3034ab78312) (w 0x1e863d089c09577 0x38455ec14d0259 0x2b060228390957f 0xd5a561c36306b5)) (q (w 0x2b1626384c306ce 0x2502563c0e5020d 0x250603180650346 0x2b1a564c04303f9) (w 0x11dc4a94085810a 0xcf418749539442 0x293623b8ab3149a 0x14c2563c235075d))) (q (q (w 0x6240fc4acb8abe 0x26a64d482a8959b 0x92552c5211549 0x2b3e082810703b2) (w 0x472568c3490845 0xc3a569c0d3089a 0x225c1744ad5863e 0x2b662b282ea95af)) (q (w 0x10b256dc1b50969 0x7b256ec30f07a6 0x21344fb4adf82ea 0x2ac44bf895495c3) (w 0x2b960da84b895c7 0x9b2573c2730515 0x9cc1754ae99532 0xb22576c56515d7)))) (q (q (q (w 0xac45764aef847e 0x2bc6139825695db 0x2bce09880750549 0x10c421783cd14ad) (w 0x59c0e34a57865e 0x217455a819315eb 0x2b0e561839095ef 0x1cfe1c8873f07f1)) (q (w 0x22a23fbc0a90fed 0xefc2834af98782 0x7260e4884895f7 0x2b7257ec2111289) (w 0xfec1fb88cf0662 0x2b764678adc95ff 0x4c2580c18d04d5 0x96a581c045014e))) (q (q (w 0xf5428a4b0582ea 0x127c0cf818e960f 0x50c5764b09892e 0x24860a2892095db) (w 0x2252585c081018d 0x51c4874b0d828e 0x744260490f840e 0xcf424e41d1898e)) (q (w 0x2c4605485d2961f 0x124a589c323093d 0x295c1c74b158622 0xc841874a578726) (w 0x2c661918b08962f 0x2c6e283846d0925 0x15944ccc2091331 0x121453186ce963b))))))) (q (q (q (q (q (q (w 0x1cfc4a84b1f8906 0x124239fc3231162 0x76c26a48b182fa 0xfdc1908adc9643) (w 0x8240f54add87f6 0x2c961e08adc9647 0xfda593c07d07ed 0x4c21e9c3b707a6)) (q (w 0x12da594c0ed00ee 0x8741f24b2b868a 0xa440ba8318965b 0x1d4132431983d2) (w 0x140a598c26b165f 0x2b9c4894b3380ee 0x4cc0a981510b66 0x2c2e04d8b0a95cf))) (q (q (w 0x26c58580df115d 0x2cd604d812e9617 0x25442d4b378082 0x244c0a3899890b7) (w 0x159449085f51616 0x1b22585c20b0f4a 0xc7c5874b3984ea 0xaac0d68578961f)) (q (w 0x2c2c17481eb121a 0x81c48b85610aca 0x1042d980291672 0x11243d288ff0eae) (w 0x245e22487a515ce 0xac4573c20705d9 0x4cc0a685b30bea 0x2434098812b0082)))) (q (q (q (w 0x29c133822f00f2 0x196c3d288ff0aca 0x16ca486c449122e 0x29c3d249178e1e) (w 0x1b1c28586ca9617 0x17d40a2828a9673 0x104145c5b301be 0x1e94585812f0256)) (q (w 0x2434137844911fe 0x2cdc145812a9617 0x23fc3d282890136 0x2c2c486826f0892) (w 0x4cc0a989168517 0x1594486826f0516 0x1882145c4490f4a 0xca2310c5570aba))) (q (q (w 0x51457e490d8662 0x11243d98756922f 0xa2e14587a50f6a 0x11242b288370d95) (w 0x1ed62b288368f67 0x11243d982810d91 0x11240a685f50266 0x1e9414581511226)) (q (w 0x1ece2b287288517 0x2c2e2618367098d 0x2cde01a803d0b4d 0xfaa59dc03d023d) (w 0x22ca59ec0990a52 0x38409548b386a6 0x186406885fc967f 0x2c841534b418cfa))))) (q (q (q (q (w 0x12ea590cb0b0986 0x3bc15444bb8a76 0x1e9e3d386069687 0x20125a2c0ed0fbd) (w 0x1f6c0b94b478a16 0xb443ee4b498c26 0x26f41c3846a8fbb 0xc241ea83d90fda)) (q (w 0x24ac54a850308f2 0x2a563e5861a937b 0x18243ee8817137a 0x26f630f861d0596) (w 0x4cc0ad89d30b4d 0x184421b8619137a 0x97415480f100f6 0x179c0fc818d04c2))) (q (q (w 0xb040e681db0c3e 0x2d240b982ab1106 0xa14141881704de 0x184c3ee82cb0c12) (w 0x274e0e987da937b 0xa0c40b89bd02e6 0xb2c30487dd050a 0x184c0b949bd8c26)) (q (w 0x2d3621b88569697 0x6ec0b94b4f857a 0x2d4e2af88b896a3 0x1e2a5aac4370a95) (w 0x26f25abc50112aa 0x64c0fc49bd85a2 0x2d6607581308327 0x1140c84b5b8136)))) (q (q (q (w 0xc925afc12f16bb 0x1e44ff4b619462 0x5445a24b6384da 0x2d9e23b849e96cb) (w 0xa8a5b4c4770931 0x66c0fc4b6b8486 0xd241c14b6d8342 0x2dbe18a85650ac6)) (q (w 0x23725b8c9951379 0xa9a5b9c2a9037e 0x2dc25bac1bb1106 0x2daa5b8c9bd0136) (w 0x263c4de4b6b847a 0x4ba4c7c2cd16e2 0x263c0508b7782a2 0x1e3c33e4b79937a))) (q (q (w 0x19e44548671062a 0x157c1368175031a 0xb2c33786810ac6 0x114075807900f6) (w 0x2dc45bc898f0142 0x3ac3c0498f937a 0x263e4c78b71137a 0x19fa4dec67702e5)) (q (w 0x1a0434189711636 0xb2c3c0818d0cf2 0x5d413785630abe 0xfdc1fe807904da) (w 0x2b403d83fb0622 0x22a40c6804a9637 0x2d764a88b5c96e3 0x19fc34089fb0d05)))))) (q (q (q (q (q (w 0x22a41e083c30ce6 0x2c6c2c080ad008a 0xe641c04b798bda 0x16b433785650ac6) (w 0x1f41fd83110cfa 0x2b4014818d04da 0x2dee2c0803f008a 0x4ac5bd814d16f1)) (q (w 0x1e0416580ad1636 0x15bc2ce84729637 0x2dee06f87f096f3 0x1da25bec3c31151) (w 0x3ac3f84b1b9636 0x2e060fb82a896ff 0xfda5c1c22f04da 0x233c1ac4245848a))) (q (q (w 0xb342d54b858862 0x2a4098803f1706 0xa225c1cb1b01d6 0x2a44c78245045e) (w 0xb241524b879636 0x2e1c03e81bb108e 0x2e1e58d80eb1636 0x1dda5c4c0a90261)) (q (w 0x7dc5278b8b859a 0x2e1c0708b89024e 0x49e58d8b7f1636 0x293a5c3c2cd0cb5) (w 0x2e0c027828916e2 0x2c6c0758131008a 0xaa2144c98f0152 0x49c075828900fa)))) (q (q (q (w 0xedc18741279636 0x27d616789f48513 0x2dc25c1c0ef054d 0x4c40cd8b5d0296) (w 0x2dfc1178a4f048a 0x27d2122c0ad01d6 0x1c9c1178b73108e 0x2b40758a4f0336)) (q (w 0x2c6c0938727048a 0x223c3524127931e 0x170428585bc848b 0x2c6e28586c6911f) (w 0x9a5aec3fd0a61 0x186030806706de 0xa825b8c7770fb9 0xb345b84b738452))) (q (q (w 0x2e3e0cd81fc971b 0xa924dfc9bf0549 0x7045624b9181ca 0x2e4e1668aae958b) (w 0x131a5cac2cd0bd5 0x142448a4b978382 0x2e661a484b6922b 0x2e125cdc2cd0cd5)) (q (w 0xb343334b9d90fe 0xc0c1828446973f 0x2e8e42b86c49743 0x10c45d2c07d0549) (w 0x21345654ba781e2 0x2ea603d85029597 0x132c30b4bab90d2 0x2ebe251848e975b))))) (q (q (q (q (w 0x2ec61d283a7061d 0x187c29c88d50c21 0x71c5b64bb38c26 0x3c0624bb582ce) (w 0x27ce2a389f2976f 0x12325dcc0e90859 0xc9c50b448d8a3e 0x2ef619e84aa9777)) (q (w 0x1f6426c89510c29 0xcc43904bbf8c32 0x2d542f3433d867a 0x1ec308810b0a72) (w 0x142428a824b078a 0x187c4dc807114ba 0x2884264837106ea 0x11dc309830906a2))) (q (q (w 0x76c08585e696ab 0x132426a893903ba 0x23a2085c61f0a72 0x59c0de8bc18956) (w 0x12640d281fc9787 0x2f0c5a581c30312 0x1e4304810b0fe6 0x254c1c582350466)) (q (w 0x1ce428883dd0c22 0x24744aa83bd09fe 0x184c18f8b55061e 0x112c395410b88ee) (w 0x1842395c10b0c1a 0xc945df872b15ba 0x2d2c0e181891462 0x182408584770c26)))) (q (q (q (w 0xd5c18489b88e57 0x23a4199832515ba 0x1e9c3958167037a 0x8cc03c80750fae) (w 0x11dc309807d045a 0x270a199c2350216 0xf0c1928303078a 0x11dc25e83330a0e)) (q (w 0xf141ab43338216 0x42c30983051372 0x1cae23b83331616 0x1e403a8add0649) (w 0xc3c4aa810b0772 0x184c1998b0b0e56 0xccc585835708ee 0x254a199c10b08ee))) (q (q (w 0x2d5c133472b8612 0xf0c39589b88f4f 0xc9419984770c26 0x99c303410b8216) (w 0x3242e2840310da 0x1e2c03e807700e2 0x1f4c52e85091372 0xcc419083350c1e)) (q (w 0x184c30e810b060a 0xc0c4a940c988ee 0x127c0cf84bd0956 0x42e064872108ee) (w 0x26e403b82671611 0x90412386130a22 0xcce23b80c914ba 0x10cc2f38157020d)))))))) (q (q (q (q (q (q (q (w 0x14ec212841f01ae 0x183c3d289930b8a 0xf141e1807b0c22 0x1f5c19981df0eba) (w 0xeac03b82670c0e 0x91c12689b90c3e 0x142428882410496 0x11dc3098a5d0c3a)) (q (w 0x42e0858a21068a 0x140408583cf0a29 0x2c22120c47700fa 0x904283424d8466) (w 0x42c5a581bd049a 0x1c8423b849f033e 0xc14401410b8192 0x324309807d1372))) (q (q (w 0x255440a40c988ee 0x130c58580c90a02 0xe3a064c4770216 0x10c1c7410b86aa) (w 0x14ec30f42418746 0x5b4163424d8c12 0x263c06342c5858a 0x1a0420185cc858f)) (q (w 0xf3e19c84aa8667 0x124220fc0a716c5 0x141a395c31102ea 0xcec0084b5588f2) (w 0x2f16064861a96c7 0x146428b8bc78c2a 0x6940cf81fc9793 0x2f3607585809797)))) (q (q (q (w 0x2f3e181835b0e11 0x5ca5e8c0a71059 0x2f4e24184790312 0x252a5eac2cd0cb1) (w 0x3442cb4bd78382 0xadc06882928b2f 0x2f6e04480cc97b3 0x1dfa5eec03d0cad)) (q (w 0x102c501477f89c6 0xa2e1f0828a9407 0x2124d8c0ed1361 0x114459e4085857e) (w 0x2a962248aa4967b 0xb7a4a3c44b128d 0x112c4eb42df8a72 0x1dce226877293af))) (q (q (w 0x27aa533c52114cd 0x151456d49eb88a2 0x26e641089b895b7 0x28b249cc53b1271) (w 0xb344cc4a2d8a7a 0x2c8e1678b229333 0x2e724c9c5291325 0xc0c4b34b9d81da)) (q (w 0x2f7e224842492cf 0x12ea5f0c2cf03d5 0x113c1f444bb8596 0x2f96167875297c7) (w 0xc625f3c4530acd 0xb5c3b942d585aa 0xc662248a6685af 0x2eaa3b9c2db13d5))))) (q (q (q (q (w 0x138c56d4a67846a 0x2eae26e8b2295b7 0x190a4a4c4e11291 0x14644c646438896) (w 0x282e29b8a0a931b 0xffa2d0c51f0b41 0x148450243ff8892 0x2816214835a8893)) (q (w 0x2fa64aa85150a01 0x20da5f5c3550481 0x13644bc4bed84de 0x2fbe192872092f3) (w 0x60a5f8c35514ad 0xc545f1400b8016 0x1aa418a86e88307 0x2fce11f826697c7))) (q (q (w 0x9b25fac0df13fd 0xca25fbc0a70466 0xd145ef4bf9979e 0x28c42554bfb871e) (w 0x157c4b64bfd8932 0xda4013496d8aca 0x1bf2600c06517ff 0x27fa601c6e90946)) (q (w 0x1d5a602c0a71482 0x157c3c74c07807e 0x642b64c098ac6 0x302e053812e8033) (w 0x130a606c0a10255 0x10cc3e54c0f8386 0x2f7e1d88bde9823 0x13523c2c03f0f09)))) (q (q (q (w 0x1be2609c4c31616 0x5ca60ac6e50946 0x2d8424f4c178dba 0x1fbc0538a4096c3) (w 0x142c35d4a41814e 0x49c1334c198d6e 0x141628485049837 0x2d5a60ec0a504cd)) (q (w 0x62c23c4c1f8462 0x3086118898b17d2 0x25b2611c445118d 0x142c36f4c258806) (w 0x5cc613c6dd0db2 0x30ae24181729853 0x13e2616c22302e5 0x142c3794c2f88de))) (q (q (w 0x10dc3644c318dee 0x142c3344c338c02 0x3c45d28880986b 0x30de0e08578974b) (w 0x10ba61cc3bf09fd 0x3a42174c3b9656 0x30fe15e8856987b 0xa82620c5030c35)) (q (w 0x74c1178a4f00e6 0x1872621c1bb03f2 0x183c28185091076 0x8c447e80ab00ee) (w 0xb2c30487dd0abe 0x31164c785c504de 0x10b421987cb0c3d 0x2a9430882a50556)))))) (q (q (q (q (q (w 0x1cc047860f0806 0x8bc52780ab00ee 0x1f7430d898f0b8a 0x187462282cb0c12) (w 0x18741378aca988f 0x11e412385009597 0x31140c3818d1696 0x6ec0e087dd0462)) (q (w 0x31161658609102e 0x2b2c1fe8b1507f1 0x6341308615103e 0x7042b1855f02ea) (w 0x13c440b82cb0c12 0x2b2a58acc470fba 0x263c2e2861d0806 0x22ea565cb150c1e))) (q (q (w 0x22ee1fb83fb0662 0x184258ac0e90bcd 0x90c1464c4781e2 0x9746214c49931e) (w 0xb2c30481bb0546 0x9b2621cc49102e 0x2b2c30d4c4b80e6 0x70423c8c1f1597)) (q (w 0x313640b82cb0c12 0x3134625c18d1895 0xb2c30482a3054a 0x100c5524c4d902e) (w 0x310c6168c4c989f 0xb2c30486131892 0x7e46228aca9887 0x310c40b81a10336)))) (q (q (q (w 0x1cc1544acb8fba 0x182411782671887 0x31163ee8acb0596 0x312660981d70985) (w 0x296a626c4371459 0x2b2c1658609053e 0x184252dcc450fba 0xa92628c3450862)) (q (w 0x18243ee8c53845e 0x12e252dca5b0596 0x158c2ac8c4f18a2 0x70430b8c45035a) (w 0x296c14e861b102e 0x187462282cb0c12 0x20bc2e281c1103e 0xa64133808f00ee))) (q (q (w 0x311440b87dd1596 0x12e6165860914b6 0x99a4b8c40312e1 0x6341324c518156) (w 0x183c25c861518ab 0x2b2c52d829918a2 0x182462288170fba 0x1dc5aa44b98596)) (q (w 0x8c44c58267031a 0x182440b81c10972 0x31143ee8acb0596 0x9ac0c58c2c8973) (w 0x24542a7481784ce 0x280430c49158842 0x2b2e26c861494b7 0x185a622c3150c19))))) (q (q (q (q (w 0x14dc62bc61b0192 0x2b45804c598a6a 0x317629a84f498b7 0x317e5b58b6d1855) (w 0x12640d48b2f102d 0xaac5c14c618316 0x7ac2a885cd035a 0x1594265820b0efe)) (q (w 0x168c2ef85570ac2 0xa402280410b92 0x174c22885c50bca 0x10a41aa88df0bba) (w 0x174c22885c50866 0x174c22885c51362 0xfd4213838c8417 0x82c18e88c71707))) (q (q (w 0x10ec2ec8439061e 0x234c58888ba8417 0x170a631c5d906ca 0xc3c2f0844513f6) (w 0x2c441fb83d30786 0xa2c2ec838d063a 0x244c2ea844d0b8a 0xf4e10585e308b2)) (q (w 0xf4c6318b111155 0x11342e289130516 0x11742f2820b0baa 0xf4e28589f68417) (w 0x113c2e983c111f1 0xfda489c20b0ba2 0x171446389131622 0x113c229843b0ba6)))) (q (q (q (w 0x176410585d111f2 0x137426d87f48417 0x244e36881728feb 0xa52588c69d02e5) (w 0x138c3704c638596 0x1e041694c6589ce 0x31a606885f498cf 0x12da635c2cb0efd)) (q (w 0x31b62a281b509c6 0x20f2637c5450529 0x36c634483d8a82 0x26404885d298d3) (w 0x5f4293849098e3 0x87429182568923 0xb2c291887898e7 0x35c06d85e690f3))) (q (q (w 0x112c226860c98eb 0x1824049867098ef 0x24c32c4c798b9a 0x5ca63dcc710b96) (w 0x5f43734c7d8d9e 0xefc57f4c7f8cd2 0xcbc19b86fe95ff 0x320e03a85029903)) (q (w 0x25ca642c4530705 0x26412c49738596 0x32261658292990f 0x1644247850911f5) (w 0x12fc49548fb8a5e 0x3c454283c50552 0x32360df87509917 0x216a647c3d50f15))))))) (q (q (q (q (q (q (w 0x74c0fc485b82fa 0x4f41754c9198be 0x6da64ac2731927 0xb2c14882930036) (w 0x8cc5998266836f 0x2cce03a8b32992f 0x208a1bac37509a9 0x1cb2411c4e9007a)) (q (w 0xec427b4c998062 0x326e16884b889ef 0x322264ec2cb0acd 0x16c0084c9f81a2) (w 0x5f4370433b8676 0x1dfe0f6877f0cc6 0x1a82650c9c70de1 0x85a651c4e909c6))) (q (q (w 0x132c56d4ca58342 0x18c0d1821695b7 0x4f430a4ca780ca 0x8c42814ca98bb6) (w 0x32b603e897e9957 0x32be18a84e50701 0x108a466c16d1199 0x75c0324cb18a8e)) (q (w 0x5d45fe4cb383ba 0x6b40e181e902ce 0x32de01482d6996b 0x159c1bd88550d31) (w 0x1ad45d582cf0052 0xdee245876b068a 0x1dae5ab899f17d1 0x12bc35d853706f5)))) (q (q (q (w 0x143c297437b8962 0x11d42ce856f095f 0x3064297447589e2 0x11d631486ad08ea) (w 0x12c633882310ed5 0x1aec29a853b0d6e 0x19c45eb8a3a8ed7 0x267e29a853b0d6e)) (q (w 0x28ee0508045025d 0x2eae285850f0ae9 0xaac1598c370ce1 0x19c411a8be897af) (w 0x14d429d899f0d6e 0x1524297499f8d76 0xa3265cc2e90a93 0x2f440c38b6b131e))) (q (q (w 0x18fc0e08c4903f2 0xb3c64d8bd50ce2 0xe944b34cbb8596 0x1eec09f89af0b62) (w 0x1a624b3c60f0f4a 0x259c51d879d0f7e 0xa042e982ed0266 0x159c17482750f8a)) (q (w 0x1acc35c876f08da 0x267c35a84d90916 0x1efe359846d17ae 0xabe2a082af0ae9) (w 0xabc2bac82f0ce1 0x1efe3df86ba855f 0x1dbc3998c0512cd 0xba413787c50266))))) (q (q (q (q (w 0x122c35986b505da 0x3844df4a3b88da 0x4cc3998967197b 0xaac245876f05de) (w 0xaf42f982b30ce2 0xa0441785d292cf 0x259c65fc26f0f8a 0x28ec35d82b30ce2)) (q (w 0x1ae435a86b308da 0x1dac3e282e892cf 0x259c3df848b08da 0x1dbc2a486ba8ed7) (w 0x1ae435a84a30916 0x174a3dfc76b12ce 0x1f14140827b055e 0x1dac3df826f04fe))) (q (q (w 0x1ae431486ad12ce 0x1ae43b78474855f 0x29cc3dd44758d76 0x1efe2b3876b8f4a) (w 0x1dbc236815b180a 0x174c3e2826f0d66 0x8442d884750502 0x1364251820d041e)) (q (w 0xabc35a86b90916 0xabc104863f133e 0xabe35a86b308da 0x130c60981db0af1) (w 0x256c60c44758382 0x32ec15749678a12 0x183a157c46d0d66 0x86c12b8115197a)))) (q (q (q (w 0x4cc2f985010cb2 0xaf4338850912ce 0x271c29782ef0556 0x183a08ac6bb05d2) (w 0xa4c06781130f3a 0x4cc28485010436 0x1e7615989450a9a 0x1d3451dc0771255)) (q (w 0xa042e9879d0ce2 0x45413782750f8a 0x32ee35d86b90ace 0x32f621983fd08d5) (w 0x44c0fd803f0c1d 0xbac1488293035a 0x8d43384cc18566 0x1424280821b1982))) (q (q (w 0x14dc2518a0b0a5e 0x22740fd4cc18d76 0x1eec1208043068a 0x301426585371416) (w 0x1f1414085d302b6 0x8442d88cc104de 0x122c3b78cbb0402 0x14dc35c84a309be)) (q (w 0x12c244ec6bb0996 0x45425b87c5036a 0x18fc104837b0ace 0x122c3b7846d113a) (w 0x128c23786b709be 0x1aec26585370d72 0x2fa208ac6b5055e 0x256c118875b0496)))))) (q (q (q (q (q (w 0xb2c3388c9b17aa 0x12c603b874c86f7 0x11bc35b837b0229 0x6e208ac46d055e) (w 0x307c25841b9802e 0x2cbc58042af9256 0x1f143a6c18d0963 0x45435889c704de)) (q (w 0x32d42614cc18ce2 0x15bc0d782d4996b 0x290c13787c504f6 0x330431f84dd138e) (w 0x1ab4338853b0566 0x454238859d0c52 0x1ae216ac6b90d6a 0x6e40f64cc1997e))) (q (q (w 0x6545fe817503d2 0xba415c82bb0ade 0x11d431f84dd1982 0x18a435682d5051e) (w 0x15fc35986b108da 0x1ad408a84710b3a 0x6e65ab8264832b 0x196410d81770b21)) (q (w 0xabc35b42d58a02 0x15fe35c87790a2e 0x1ad423a82090c7d 0xad452286b496af) (w 0x83453f8bab04f6 0x18a435686b51486 0x11c42ce81950d72 0x82435a42b5822a)))) (q (q (q (w 0xad45ab86708b3b 0xad60ca86b308da 0x11b40c682330371 0x18fa0dcc1150d62) (w 0x145c35b81b90b3a 0x65415a86b90ef2 0x142c2878b78832b 0x834107854d0373)) (q (w 0x159a15ac5370996 0x11b42a68c190f3a 0x132c26b82b30a6e 0x1ae414085d304ea) (w 0x7e22cec9c7032a 0x1ae257acbfd15ea 0x1ab435a859d056a 0xacc0ca81150c52))) (q (q (w 0x259c2a6459d8ce2 0x14dc23682e90f8a 0x654265859d0d72 0x2ff40b38c6096af) (w 0xad45ab4b79831a 0x45431486ad0d6a 0x32ea15ac1950d72 0x1ab460c81b9094e)) (q (w 0x1ae429b846d0c52 0x135c08a82b50576 0x10125abc1950996 0x19642c982590162) (w 0x12643cc856f02ea 0xf2425084a5094e 0x1ab417185310a5e 0x454358846d0c52))))) (q (q (q (q (w 0x132c35c85370a96 0x1f1417786b516ae 0x1abc23686b116f2 0x167415a82b90576) (w 0x6e2058c115032a 0x142460c896705aa 0x45423686290d5a 0xde408b845485ab)) (q (w 0x162c4c281ed086a 0x15bc2b5832f02ea 0x129c2358499092e 0xff41e484a1094a) (w 0x4cc17185310a5e 0x10cc26b856708da 0x18fc16a85370a96 0x1ae435a84cb0162))) (q (q (w 0x167415a82b90576 0x18a408a86b1032a 0xbba058c6870d5a 0x167435c80b1197e) (w 0xb5601f8abe8163 0x1e941a2843d1879 0x6b416a8567096e 0x84431f85b10af2)) (q (w 0x1ad426b84cb0412 0xaac15e85f30a6e 0xad405881950b3a 0xad611482a48163) (w 0x69457a43c981ca 0x1de43cc818d17fa 0x454358846d080b 0x11560ca80b1095a)))) (q (q (q (w 0xba4252c52b0a99 0x18fc10486b9094f 0x14dc33882b308aa 0x65435a84cb0162) (w 0x1abc5bc877888ab 0x2c408a86b108da 0x237449544b788aa 0x1ae43bc85170d6e)) (q (w 0x12b42368455096e 0x2c635d80b1032a 0x65624c8bcb17f9 0x2f541678b790c7d) (w 0x454358846d0d5e 0x2c605882cb0ce2 0x297a08ac98f105d 0x6a4258445581c2))) (q (q (w 0x12c63cc818d17fa 0x5d413680a70ed5 0x159c148848f0436 0x1dbc26181ad0162) (w 0x12c435884a309b2 0x19c44cf8bd70d72 0x30642a644b788ea 0x267c25b84c91976)) (q (w 0x128c26c876f17ae 0x12de35c84b10d62 0xd14219842b0d55 0x24fc51683ab083a) (w 0x1adc60c85670c42 0x12dc3598537113a 0x1ac426c876f0162 0x107635d86b90962))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(5,10847005300604660940839),(9,515043509127709532471063355532),(12,14942200505962955137030),(23,3800452661534907310087),(48,53199082463666751791022216),(66,990894734506721437),(88,14362107990),(100,1094503917570736158),(132,990895282853224588),(133,1058466322915647630),(138,102816619372607),(147,118209916428351),(155,5756068777307792465944),(178,14905419600110310195234),(193,4353895520541424107599),(194,10847144912192706764806),(201,8486322025807343861928),(202,1040455770481934478),(219,737849139562564882072722587692),(220,2535600817310809674953263623241762),(228,2028404386888390116774549011906566),(232,1058470170803519662),(250,100067437764751),(257,14905419600110645796898),(261,121506236194840),(271,34458075451054643992690728),(272,1378164162030895155),(288,113813010899089),(290,1089984367642452046),(294,102265185591326),(324,1026938926702100680),(325,14630510679),(343,133605830910135),(346,103366643851418),(354,12685099164),(355,7969714099905612644415),(361,95663820357678),(362,842269348257308817),(363,409860003831472142),(367,4612095880082298912797),(384,122408203798455938494070850),(396,517963990832963654),(397,12027664488512367419398),(409,837753099548024890),(413,114910240563337),(414,1094503917571219657),(415,119308287082633),(419,2332724719933924086383570313297926),(422,12175328519691929477130),(431,133604085973038),(438,1067478470241165512),(442,15906209933),(445,1094498968626970687),(446,6693467548053696636604553487810630),(452,65289927300507802853957782),(464,1026937277300465809),(470,2028466291749516060052333485178886),(471,133605831172274),(484,103366643851421),(487,15638077608),(489,4612235524110098858013),(498,309521584070567438007627341874),(511,517964540790104138),(512,101167351095319),(514,70730683861149036546744439),(524,990912328639324365),(525,4612235521359708913693),(526,559613582040637789955915497520),(527,100616455323807),(543,1026942225773822109),(548,4243246591742388658238),(554,932347937874485393),(557,8080642293664194969750),(568,194620672491619),(569,194621209362531),(570,129207784399023),(572,15705358563),(573,16242229475),(574,16242262243),(582,4243246590093725286470),(584,4058752127206894788655),(594,37783433413512129942093881),(595,309521886523491368485767315504),(596,15638249640),(597,15638003880),(599,4612231018860465553461),(600,127008761110703),(604,10603716638),(605,68723436568618),(616,36875705900513246224801823),(617,15906717868),(618,15906472108),(635,302093037177474007727421743159),(642,1094498968359288949),(646,170161456641856318416019719584051129450530),(649,16443654324),(650,16443408564),(676,37783470306999727336955960),(692,125358889861273),(693,14315123789751604543522),(694,1823994135250550790),(697,14647165183078376472610),(698,7896035226494706565178),(699,3186983),(700,12617998506),(701,3318091),(703,1017931176080236630),(704,968374535870169230),(705,1382641371768242182),(706,16443482301),(707,299617156988200271335037263919),(708,824246703410585742),(712,66524144877606),(714,391843406298734618),(715,4612167936026263937053),(716,414381198463688735),(719,396364600662482975),(720,517972787932676158),(724,8375353294700285845542),(784,4280162597888548659282),(798,6309335972843594014818),(801,531483586009358398),(804,15638143153),(895,1094495120471548102),(896,1053963273782280396),(897,126457662546031),(898,1035906536960811024),(899,125359158403281),(900,113813011112078),(901,1089995918286594247),(902,15436464239),(903,279253966376927249),(904,28413114347620815381717014),(905,409860003831472150),(906,103366643826839),(907,986402131606118542),(908,1058459725644292241),(909,463043376393134016744292761661),(910,508940846511685649),(911,545000433883349047),(912,1094503917638443206),(913,1026940026482163865),(914,544999334170386520),(915,12215238719),(916,544969642993778713),(917,7342556307352741281895),(918,423355959239426062),(919,8486326530506415726742),(920,36876185524866912287866959),(921,4501537040870480265278),(922,118761685827607),(923,6161744005855139651682),(924,1058466873409683663),(925,1040456873416392902),(926,1094495670428688586),(927,8523422700980246069390),(928,8412692695292820635790),(929,133603012305049),(930,8523418188582915293334),(931,8966158066798841749654),(932,8966104026902922125513),(933,1058448728514674830),(934,127005942538415),(935,6309281903255759478822),(936,1094478076094898346),(937,508940846511808544),(938,85769423659067),(939,10738720910),(940,65892212958506342685278240),(941,133603280773279),(942,8670739917045080899614),(943,977382832086106228),(944,279253966443978769),(945,100617260548135),(946,279256166004138009),(947,128657491705979),(948,12483739711),(949,1058470171608596575),(950,15435948139),(951,15436791927),(952,120960977617055),(953,391843406298734606),(954,111611974123661),(955,12215115830),(956,14362787959),(957,15436529783),(958,1040440377856114857),(959,4746653354682745509547569660157966),(960,12483674175),(961,113812742217870),(962,96217938968721),(963,126457998663854),(964,562984042241654832),(965,16443408569),(966,4169459590705384341542),(967,36574359983911165934223398),(968,4464643552723061112888),(969,544997684231733304),(970,562984042241654816),(971,7490080713748104462364),(972,1044962122311065775),(973,118208171548814),(974,22199076392477652135979458644308140990627205005360),(975,932341340871843994),(976,119309226336310),(977,32989308649504),(978,119861130018911),(979,1094498966547349654),(980,119859250683962),(981,117658147061855),(982,1058470170937868475),(983,1026942225773895887),(984,1040449725382910154),(985,544987784935637017),(986,563002183981989917),(987,125358554357967),(988,117658348388447),(989,117661569892447),(990,98416962281626),(991,581900130668855055117900955710),(992,14362312823),(993,113261912449102),(994,117659958689849),(995,1040432131183337622),(996,932341891634380959),(997,563016481593065532),(998,963869287847886934),(999,98967590600828),(1000,117660227395642),(1001,117658348347422),(1002,119309226680439),(1003,100066162303006),(1004,113260301770782),(1005,103366643802285),(1006,12215107647),(1007,87971601793177),(1008,102815075917977),(1009,133606032556210),(1010,16309330098),(1011,986391133402873998),(1012,120411020517526),(1013,1058448728581857446),(1014,1062978718233223343),(1015,932341340804694166),(1016,118208238706842),(1017,1094504467595583658),(1018,5866749241205663326232),(1019,120410952958111),(1020,1094503917571162290),(1021,36876480672772091640733722),(1022,963865988372881454),(1023,7674777888649368551568),(1024,125908443971679),(1025,8966176092744169619654),(1026,4612208499212188868637),(1027,128653464559646),(1028,1040432130981970062),(1029,1053955573106466846),(1030,10469482555),(1031,4612217506412718964798),(1032,1035930179346415677),(1033,1089973374874959933),(1034,134706080940236),(1035,69823878640316744065187990),(1036,119857371611231),(1037,113260301844575),(1038,117658348355679),(1039,8929278060856559296542),(1040,16309330130),(1041,355810761995763743),(1042,118761685950614),(1043,14430150809),(1044,15704383591),(1045,133055269232743),(1046,102816686727318),(1047,102816686727321),(1048,15704899695),(1049,129206173802669),(1050,1094493471136932041),(1051,562984042040131613),(1052,1053945129088696474),(1053,4464643554371254550553),(1054,4243030393119402549274),(1055,12416630957),(1056,4612235521361185693788),(1057,36876591452328370553446455),(1058,37783433377478385053810730),(1059,102816753819802),(1060,247607957051759260403119505414),(1061,1049405241550602296),(1062,86869271273502),(1063,102816283836477),(1064,128649974456375),(1065,7637866377304058322998),(1066,1035945575932575886),(1067,563012083009683516),(1068,37783433413511580656222258),(1069,299617156619161784526542594073),(1070,1053944579131490446),(1071,97310940299296),(1072,103908010033184),(1073,6161743979463638966294),(1074,10201014327),(1075,36876480744837932821069866),(1076,133603280773274),(1077,990912328639144095),(1078,4464643554371321651225),(1079,33249260347934903160397838),(1080,544969643463671840),(1081,279255616248348701),(1082,427874403951575069),(1083,1058448728581857422),(1084,517946396499173414),(1085,36876591447815424003498039),(1086,120410953302203),(1087,116009215451290),(1088,120960977617083),(1089,103915594293390),(1090,96218677321870),(1091,36876296268389994524532783),(1092,7785075503138874343474),(1093,6604465837232668205094),(1094,103908009967648),(1095,1089950282781990928),(1096,1058466323049865370),(1097,6899884008967600799776),(1098,508958988453543953),(1099,11678122033),(1100,9664077871),(1101,4464621029226829250616),(1103,1103448437078949944),(1104,129207382008015),(1105,14765744330),(1106,113812742348942),(1107,8412683686994054316182),(1108,1035946125889749142),(1109,118211393167510),(1110,118210788810902),(1111,119307683184790),(1112,35667370430758767548620847),(1113,129207314784410),(1114,1026942225773920456),(1115,129207314825421),(1116,4464643554372999766072),(1117,8412710711340798935190),(1118,936862535503962271),(1119,114909636640910),(1120,990912329042026706),(1121,118211594494102),(1122,99517681959056),(1123,125358889951436),(1124,118761685475478),(1125,37783433413511580656353362),(1126,12416557208),(1127,120410617782426),(1128,1026938926232289430),(1129,1026942225236975816),(1130,125359158419656),(1131,100059383775257),(1132,116009215451286),(1133,121510464577686),(1134,128657021952174),(1135,121506706440334),(1136,7969961829225159319755),(1137,8375371309099063795786),(1138,563009333425307708),(1139,120410080493719),(1140,8560329705972183711912),(1141,126456253759655),(1142,1035928531555958934),(1143,1035928531287408799),(1144,125908712800351),(1145,119860592836703),(1146,36574175471427834958241839),(1147,981897980679020598),(1148,981897978665754648),(1149,4928925150844233405804474259660838),(1150,1094477526070509718),(1151,119861130412127),(1152,125908444364895),(1153,1094477526070542490),(1154,1103450636370542652),(1155,963883579619401744),(1156,8412683683694915084441),(1157,117661569515615),(1158,126458401571015),(1159,427872754080096273),(1160,4464621024824554364945),(1161,1053941280395296874),(1162,4929066278124774800297141605990426),(1163,563012079787941905),(1164,119311374598343),(1165,1094495120471548054),(1166,133605831188693),(1167,1094498968963555482),(1168,32438814482449),(1169,12550660249),(1170,1058466322915647686),(1171,65893172346856601891029021),(1172,391847254522282009),(1173,1094498968359362743),(1174,133056142303399),(1175,101167352160406),(1176,129207784677578),(1177,1058449279075868826),(1178,8634067138824709456076),(1179,986391685037965471),(1180,563009333156601885),(1181,8670992143371883397274),(1182,71032767710572707816292511),(1183,563012083009732682),(1184,62871485144761566481203340),(1185,3468253615829677195286),(1186,68723436552224),(1187,3948017612972643049501),(1188,4501487493027436552234),(1189,134702725243050),(1190,2914864804417272758289),(1191,3468253615829677219862),(1192,1040449725517127830),(1193,1094503917571113162),(1194,133605831123122),(1195,4501550550020094935102),(1196,716156463458951310),(1197,1099011914909311159),(1198,986376289995956366),(1199,69823399119559065651757167),(1200,3468343687822224572433),(1201,1094503914618085530),(1202,133605092802710),(1203,68312204856963839812345942),(1204,126455716888743),(1205,113812809629815),(1206,3800425643785434161174),(1207,5718882510104550432793),(1208,4612231017210057261081),(1209,563014831990095931),(1210,87971601817753),(1211,133605160050871),(1212,544997684231815238),(1213,10671595673),(1214,36876591452328370553708631),(1215,118761685926067),(1216,4612217503662866128958),(1217,87421510402081),(1218,8560329705974331457736),(1219,36574359983911165934452806),(1220,8375353294700285845574),(1221,1094477526137757862),(1222,544997684231733273),(1223,12416393279),(1224,1040450275608510671),(1225,544999332425162777),(1226,87421510426774),(1227,8117288055794293751948),(1228,508936997617008665),(1229,8486475169637500305608),(1230,8486466158589753508040),(1232,1058466323251216591),(1233,118209178165311),(1234,4353823445353052389407),(1235,73752592536779443454320793),(1236,463043377573797678560181608462),(1237,8486470664938361307336),(1238,118210788794518),(1239,1058470171944542412),(1240,14698496159),(1241,116010826260658),(1242,1044962122311065769),(1243,4243246589543365197883),(1244,133605831114962),(1245,4612194984015730270287),(1246,837768498281513018),(1247,846779545021571226),(1248,113261912383542),(1249,8707921672962785788108),(1250,102815075917974),(1251,68723436617776),(1252,4353683833214512390166),(1253,7489941095562720534610),(1254,4501501001627026833463),(1255,4612217502013598588990),(1256,8634058125577939419334),(1257,102816216899757),(1258,1058448728716075162),(1259,4612167953620597465117),(1260,8375384821547146109007),(1261,120960977641626),(1262,4501550550019490693175),(1263,1022385842474016842),(1264,127008090284233),(1265,95668317429823),(1266,1094503917571096746),(1267,101167352135839),(1268,133603012305055),(1269,3210012722241076453390),(1270,1094501717474140319),(1271,8375371313497647243346),(1272,37782879889577884168896591),(1273,3468402267056396263453),(1274,810743601982406719),(1275,563017031415988253),(1276,563017031415980061),(1277,563016481593057309),(1278,1058466873409659034),(1279,100616052662426),(1280,4612231017211802476632),(1281,1026942225773961431),(1282,1053963822531436699),(1283,4612231017211601076286),(1284,101708986712096),(1285,4612217505313006010430),(1286,995408229805039670),(1287,972895731106177177),(1288,8375371313497579864114),(1289,7785440296906305273947),(1290,563016481593196636),(1291,14497276102),(1292,1089999768255258822),(1293,8117414171977224265882),(1294,824258249557745814),(1295,8966176092744169717970),(1296,1094504467595583690),(1297,972895730301067417),(1298,120960977617053),(1299,990912325283471514),(1300,1094495670428696791),(1301,1040450275608510665),(1302,4612231017211802509404),(1303,133605831098555),(1304,127008761258150),(1305,16443408573),(1306,73450951463264434129682638),(1307,120960977658043),(1308,133603213525146),(1309,1094498966815826071),(1310,129207382008013),(1311,15772377293),(1312,932346290217803935),(1313,563016481458577449),(1314,36574359997423614486315057),(1315,837769594638655542),(1316,972878685320454280),(1317,101708986810400),(1318,601709892008019875145216278732),(1319,102816619479190),(1320,65288783422205408773849233),(1321,6457126115804482863136),(1322,133605831172279),(1323,8412701699742960402574),(1324,1094478076094898330),(1325,47757182105795063532159006),(1326,16376553698),(1328,129207784661194),(1329,1044962122311327951),(1330,932333094467485841),(1331,134156727582907),(1332,1058466323519676623),(1333,120960977592525),(1334,118761685950623),(1335,1103511116020621519),(1336,127008090284239),(1337,129207784661199),(1338,8412701696994047139994),(1339,508940846780244000),(1340,118761685901513),(1341,1040445877025063113),(1342,1026938926232305817),(1343,15089945614031377539106),(1344,1026942225639629000),(1345,133605361270938),(1346,133605361270971),(1347,8006855317922267128010),(1348,1058460275534569670),(1349,133605160050838),(1350,70730683825120790760251596),(1351,8634058129426297249993),(1352,828762948696793241),(1353,1103498469220696214),(1354,73145841820828837337333790),(1355,563016478035976224),(1356,6604483882421463040082),(1357,133605428519069),(1358,1040450275608486039),(1359,127008023109787),(1360,1040456873416532166),(1361,128655075172406),(1362,517963990832963606),(1363,14315123789751940145186),(1364,122407096840658888262115334),(1365,125359158263965),(1366,102816485294234),(1367,819754099772031030),(1368,133605831155925),(1369,1094503917571219669),(1370,1035927981598785678),(1371,1044962122311000233),(1372,124807925784691),(1373,12214255646),(1374,87421711761550),(1375,102815008792718),(1376,936862535235526815),(1377,8634058125027915120782),(1378,8670987648019868377263),(1379,133605831172283),(1380,932341891634348177),(1381,1035914783298019358),(1382,1040428282691272873),(1383,66498447071048940483936400),(1384,36876185524866912287842330),(1385,3357586662186302021646),(1386,8523422699330979070151),(1387,783705504160907320),(1388,52230829309984),(1389,4612194984015730008111),(1390,69823878784448976383066262),(1391,6161707950666083065870),(1392,47757182110298662420856861),(1393,1094498968695120082),(1394,36876296263881447094837295),(1395,279256165400182801),(1396,453136230334535913870138818642),(1397,279256165937053721),(1398,427874403884441625),(1399,103915862720668),(1400,4353710854812276563990),(1401,846779544954421390),(1403,8634112156677162000526),(1404,1035948325248549014),(1405,1094498968963571890),(1406,563012079787966481),(1407,8966144560948835467414),(1408,1040432681274695830),(1409,932345739924988058),(1410,6161743979463571816470),(1411,16443449524),(1412,1040455772025569454),(1413,129207784546474),(1414,508958988453486609),(1415,1040450824827379878),(1416,927840490828922958),(1417,1040455773166624934),(1418,8080516164286922604572),(1419,8523422700980582056135),(1420,8523413693780991590574),(1421,8929205985121787617370),(1422,4169392032862683004953),(1423,125908511481958),(1424,1058470169796755610),(1425,508967234186854414),(1426,8523422703179806228630),(1427,118761685672086),(1428,120410684514446),(1429,7489927593561005318186),(1430,309521584070567438007828676663),(1431,101167352037527),(1432,12349530278),(1433,16376553623),(1434,87971601784974),(1435,711647911263723535),(1436,1089990964712218714),(1437,28412671625756449282711574),(1438,396364601467789343),(1439,842261101920100502),(1440,837756402579406875),(1441,986391134678106271),(1442,120407261962393),(1443,4612231017210325721117),(1444,56826413414915290053197854),(1445,810742502202261534),(1446,4612194984015260254237),(1447,563012083009675293),(1448,8412557569709665771688),(1449,4464634545523806167096),(1450,1094503367748239538),(1452,102815008735374),(1453,102815008759950),(1454,977347647512674360),(1455,69520872336584250657857686),(1456,1040455773099507878),(1457,114910240571529),(1458,14698143897),(1459,1094503917571063974),(1460,1094503917638443174),(1461,102816753819818),(1462,101716571013289),(1463,32342566113845914739662862),(1464,12214329398),(1465,846779546430947482),(1466,842269349196808334),(1467,87421443293326),(1469,118208238706845),(1470,1094501167718318230),(1471,118210050654367),(1472,6899884020519520125071),(1473,66801232180508277658476742),(1474,1053962723422486682),(1475,119858981978175),(1476,118208171557006),(1477,12215115839),(1478,1491007),(1479,833262699832221838),(1480,103366643826845),(1481,819754099772031039),(1482,100066027626524),(1483,1058470170803527855),(1484,36876296268389995665547306),(1485,12214829119),(1486,1053962723153674399),(1487,133053121708095),(1488,121510666248348),(1489,8043343424920832655420),(1490,120960977436859),(1491,120410080772283),(1492,134156727500955),(1494,8633787863964255625246),(1495,36574359983911165934452774),(1496,125358554357905),(1497,995405479415865374),(1498,1053944579802652841),(1499,65289410570967669760229521),(1500,990912328639144093),(1501,1035946675981107400),(1502,15638143144),(1503,7933045794488340832286),(1504,8523413685532976595112),(1505,71032915316044996990574763),(1506,1058472916629209118),(1507,1058432781501906974),(1508,1058432781971808286),(1509,128104850071694),(1510,968376736504078478),(1511,1053962173465305230),(1512,102816686727327),(1513,8634098642579275219111),(1514,117659958689855),(1515,8670933581179403288637),(1516,37783433147766762685849629),(1517,65288783476248604570755208),(1518,7600878243190485016591),(1519,4501523517975896342554),(1520,495422350444281870),(1521,1035941172315086919),(1522,62126165450784),(1523,4501537039219601948703),(1524,133605830852786),(1525,1058466322848276625),(1526,833234654701289501),(1527,73450914556265487358607560),(1528,8670996655768945770638),(1529,851281496925184150),(1530,100616052662429),(1531,133602945056927),(1532,70730646931632093518160014),(1533,515045623493308057539496787994),(1534,127008760987814),(1535,111611974221965),(1536,515044415822092257841722302606),(1537,126452159619177),(1538,101167351988383),(1539,96218006151313),(1540,4464621029225151324198),(1541,100616052662414),(1542,824246703410593945),(1543,8707921672960638042284),(1544,995364245246730300),(1545,129207784276138),(1546,1089997561312190569),(1547,98967590600824),(1548,1089988765688963158),(1549,7932924208294122405951),(1550,968375087236792473),(1551,1094498966815842487),(1552,73450877460089516103991465),(1553,1026942225639727261),(1554,36573806464478319221088278),(1555,16242221173),(1556,1089970077414260853),(1557,124806650757288),(1558,8412557571359201657000),(1559,36876591447820373215297586),(1560,133049028092016),(1561,981870489063325789),(1562,819723859510845494),(1563,129205234262191),(1564,1099011914909573335),(1565,544759811656337896240399081514),(1566,990912328102273181),(1567,563012083009683485),(1568,9002956961759147999262),(1569,102816283967639),(1570,7600770183740147687454),(1571,842260002139488286),(1572,129207784317098),(1573,1040432131183337627),(1574,37783396492999086157029405),(1575,4464630029828476837910),(1576,118209849516210),(1577,103366643867802),(1578,1040432681274720431),(1579,1040418382992457758),(1580,1040418383730794526),(1581,8523364137141049614495),(1582,4612217506962810355762),(1583,8375664084311025746090),(1585,549472143847800858),(1586,128658296397871),(1587,102266259095598),(1588,981870484633411611),(1589,481917598943272974),(1590,486447588594638895),(1591,3947882487940049616922),(1592,963853886832238615),(1593,4243030392569445408790),(1594,711654509138894875),(1595,113260301639771),(1596,7896044219949998620695),(1597,963870386016215063),(1598,1035926881885814886),(1599,1035927977906790439),(1600,1094495120404390089),(1601,134156727763095),(1602,4058639521273291726862),(1603,35666521691354353029660703),(1604,549472143847866394),(1605,8966176086144348250290),(1606,8966176069101918019757),(1607,16443449529),(1608,68613513974664914764382374),(1609,279256166004154393),(1610,279256165937045529),(1611,134156727550135),(1612,3468199572634148716561),(1613,1294399),(1614,549504033107984443),(1615,4501275802401721540637),(1616,1053900590880849968),(1617,128656685785135),(1618,101716705263788),(1619,62870562861605474578579596),(1620,1035914785915191329),(1621,1099011913835569335),(1622,14497276083),(1623,3800452665383265624078),(1624,3468402267055859392538),(1625,8744693534779314937998),(1626,39216992813908485714838331666505007151),(1627,644064778452729887),(1628,309522188754941766344410333232),(1630,114359947468889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12de2848a5d1831 0x1e922b7cbd705d1 0x6b415380e101d2 0xaf42f98567096a) (w 0x19c4174858b8556 0x135c2658593938e 0x2c42b786b30a6e 0x10743e286bb0ef2)) (q (w 0xba41378b30883b 0x130c0d681e902ea 0x30622b7c4dd0992 0xa042e9854d0f3a) (w 0x14ec2b3853b05d2 0x15bc35c825109ba 0x86c548876a8adf 0x1adc29a84f50ace))) (q (q (w 0x15bc3388967055e 0xba413782810ba6 0x1ae431f84dd0162 0x1adc15786708adf) (w 0x26fa2cec5350a76 0x1efc357c0e1029a 0xacc15e86710be6 0x18fc26e856f0556)) (q (w 0x1324253456f8b3a 0x1ae431f84dd196a 0x19c4159876f0b3a 0x15be20e856f0afe) (w 0x59c0ba874f1825 0x27f22bfc8e90932 0x1e943dd843d01d2 0x128c2bf86b08b3b)))) (q (q (q (w 0x16742b385490942 0xaf433885f30d5e 0x137417489c70556 0x1ae43e287790c7e) (w 0x152620e86b30ade 0x162c26585370a99 0x2c456d867112ce 0x137429b84cb0d72)) (q (w 0x15be2a4841d0c7e 0x2fa22bfc2ab0af1 0x6b44ad82311296 0x2c456d84b50ce2) (w 0x1adc265853709ba 0x18fc2b786b90a2e 0x164a2b7c549083a 0x18fc26e80b10f8a))) (q (q (w 0x15242658537083a 0x1aec2b787790ade 0x15262c386b0883b 0x293c2b7c07313a9) (w 0x9bc1744587845e 0x13d410d82650b17 0xacc35c874f9832 0x6342aa80b10d76)) (q (w 0x19c435b84d90d62 0x1efe04e826c8f3b 0x11dc0c685870f39 0x1e7635984d90d62) (w 0x1aac33882311915 0x14d429c853b0d6e 0x6343a786b6913b 0xacc29d80b108ee))))) (q (q (q (q (w 0x44c307474f8d76 0x174c10d80a10526 0x9bc140826504d6 0x123c0ba894505d2) (w 0x1d3c089c6b10946 0x2c429d82b30ace 0x161a149c6bb0d72 0x5d42c3474f831a)) (q (w 0x1d3c35884a3091e 0xa4c33886b90162 0xa4e31f86b30f3a 0x87427a8c190d71) (w 0x161e35b85550162 0x86c15182ab05d1 0x1ae43e28c1909ea 0x2c42c386710382))) (q (q (w 0x11dc35b85550cb2 0x1acc20e84d90d62 0x161e20e82930c7e 0x14ec35b8c191085) (w 0x1f144e3474f8d76 0x1abc2ce479d8d76 0x167615582bd0be6 0x1aec2b3884385d2)) (q (w 0x1ac42518cb892cf 0x259c29a86b708ee 0x1e7433886b90f8a 0xa4c2c3841d0d76) (w 0x183a149c6b3083a 0x5d405081ed022e 0xa0413282670ba6 0x86c4a282e904de)))) (q (q (q (w 0x2c435b8c1909ea 0xacc26e85670d72 0x11dc08941178d76 0x1aec05882b3022e) (w 0x44e26e85670d72 0xa04133809d0ba5 0x86c17486b904de 0x2c435b8c1909ea)) (q (w 0x1aec338859d0d72 0x5d42c5898a822f 0x11dc35884a3091e 0x44c338859d022e) (w 0x137405885670d72 0x44e35d889d0d76 0x2c43a788430ce1 0x152208bc6b90d76))) (q (q (w 0x1ae43e2811708ee 0x196426e80b10ace 0x1ae208bc41d0226 0x1ac40be848f0946) (w 0x45c29a86b708ee 0x2c435d81130cb2 0x2f92089c4dd083a 0x44c149411784de)) (q (w 0x145c35c41138d66 0x11dc3b742938d6e 0x44c35985498526 0x2c42c94113883a) (w 0x161e29b84cb09ae 0x15d22c9c18d165d 0x174c3a6863f15b6 0x161c13787c50502)))))) (q (q (q (q (q (w 0x12b423c80b10d72 0x22022bac41d0226 0x15d435d4587878a 0x153429586b88aeb) (w 0x154c26582b3138e 0x10c42e452b8d76 0x14ac338459d831a 0xaac2a984a68a57)) (q (w 0x6b435c87790ea2 0x135c05884cb096a 0x1aec2a984ad08fa 0x107408985750a56) (w 0x306411685008227 0x90429784bf0a12 0x6f43e287cd0d72 0x7f40fd818d0312))) (q (q (w 0x136c35886990086 0x18fc10084d909da 0x44c10885b10412 0x1d3c32c441d8d66) (w 0x1ae2276c6b90162 0x1dac4b9452b8a5e 0xa042e9815b180a 0x1ac4251852b04de)) (q (w 0x18fc60c84ed0962 0x44c10885b10412 0x14ba2bac6bb0d72 0xfc096474f896e) (w 0x14ec25b854c8ed7 0x1d3c27786bb0ce2 0x82431f84b10f8a 0x1aec15986b90226)))) (q (q (q (w 0x2c24744b78ce2 0x15f40db400b930e 0x143c28085730436 0x2a0dbc53b0a12) (w 0x2e2b585770946 0x6dc29584ef84f6 0x2c431486ad04a2 0x44c104820f041a)) (q (w 0x10742ba86bb0566 0x6de35c84a30d66 0x128c0db87c50e9d 0x19c435c84b70d62) (w 0x228c06d86aa836f 0x183c3e58433052a 0x1adc0d684bf007e 0x63423b81f903fa))) (q (q (w 0x107400544b78a76 0x834104820f0d72 0x1ab431480b10226 0x13bc35c84a3095e) (w 0x1ab412884b70d62 0x83410080b10c52 0x16c4104863f041e 0x1ae435981130422)) (q (w 0x1aec33882b3083a 0x2b2434c400b836e 0x261c247831302ea 0x1eea257c4a30162) (w 0x7f41bc84b7807e 0x12bc0ba81810636 0x128c0588987091e 0x8042878a7f0b1a))))) (q (q (q (q (w 0x8442d882090c7e 0x11dc35889730cb2 0x2c0db86b309da 0x1ae420e86bb0ce2) (w 0x14bc35686290226 0x13b423b86b10946 0x19c40db800b0f8a 0x1532005c6b90d66)) (q (w 0x1adc60c8535148a 0x18fc0c684770f8a 0x60635d86b90412 0x5d40c08baf0d61) (w 0x7042bc81f90556 0x804058800b08ea 0x1acc08982090c7e 0x12c2005c41d0d72))) (q (q (w 0x2c3bc876f0a92 0x44c104863f0d66 0x60626b89728017 0x7ea0dbc043096d) (w 0x132c50581b70c7a 0x2c26b80b10a6e 0x18fc10082110b62 0x6de35d81130412)) (q (w 0x44c10484050c7d 0xa3c0db800b095a 0x233218dc1b70ede 0x2cc40e382330f7e) (w 0x11e43bc818d03f2 0x804147831b08fa 0x12b408982090c7e 0x1dba18dc1b70016)))) (q (q (q (w 0x1e2a202c7790962 0xa343be8325060a 0x2ccc04e8043048e 0x6343a68a4f03fa) (w 0x11f423c82350ef2 0x6dc18d8671080a 0x18fc2d8800b095a 0x44c10082090422)) (q (w 0x44e0788a388017 0x174a005c00b0d69 0x326c13782811522 0x27520dbc00b17aa) (w 0xb2c338823101d6 0xb3c31f8bd51936 0x29c527431b8016 0x326c20ec18d080b))) (q (q (w 0x18fc165867117aa 0x11d2247c00b059e 0x19c418d848f08f6 0x2c167863f0596) (w 0x123e05388fc8637 0x19c41bd8479031a 0x18fc5ea8c9b0596 0x2a421bdc00b059e)) (q (w 0x6dc5a944af931e 0x12c462e86b10436 0xdec35b847d1832 0x18fc18d86b50d72) (w 0x157c05882cf17aa 0x7dc5ac400b8016 0x2e00586ba8163 0xbaa0dbc3c50a05))))))) (q (q (q (q (q (q (w 0xdee159831b8596 0x1e9225bc4330a9d 0x2bf2276c7bb06aa 0x36c64444ef827e) (w 0x152613a837a8a57 0x29aa2b5c02903f9 0xadc64445738876 0x15f615b8b4c8aeb)) (q (w 0x2aaa2c6c1750b21 0xb2c5ec4591801e 0xb2c41e46298a76 0x1e7610887a28e9f) (w 0x25123dfc21d1911 0xb2c52547c58412 0xb2c148483d8566 0x210e01e81ee8523))) (q (q (w 0x183a2c6c58d1461 0x75c262489d98f6 0x6b440449678396 0x267e16589b6930f) (w 0x26d24dbc5451939 0x90c13249b58352 0x61c5984265847e 0xd601a8be093fb)) (q (w 0x180a522c28317b5 0x1b8252fc5ff0a16 0xbaa414c76d1052 0x14e43614a7f84ea) (w 0x9d42f54a918a6e 0x2b6e29a86c69593 0x2bd628d85210df1 0x1dca110c5830441)))) (q (q (q (w 0x1dcc30f45838066 0x20dc2f34afd8cd6 0xaa40e682c8965f 0x15c406e4b4d854a) (w 0x14e448a40dd800a 0x245652f85308ae3 0xfba5a9c8370c01 0xb4a5abc2f305ee)) (q (w 0xa40ba81e503fa 0x58411041e58402 0x18640648aca82c3 0xff459e4221900e) (w 0x2b6e29c8ada9597 0x2cf629b85350dd9 0x3725bcc2bd0be1 0x269201bc0370076))) (q (q (w 0x269610d803b8a52 0x1dca5d5c4d70d89 0x135c3514baf8052 0x14fc37d4bd589c2) (w 0x1a7a56dcadb0d96 0x1b3a5ebc4e909ce 0x121434e898509ca 0x19aa5ecc483060e)) (q (w 0x14943304c5d8a6e 0x6840fe4c618a52 0x32d610981fa9917 0x2f743034cb98376) (w 0x219446b85ca97bb 0x31ec04a85c491af 0x9f40b243e187c2 0x8540c381fc84fb))))) (q (q (q (q (w 0x21be273886e9977 0x7ba65fc2750ea5 0x1b640b94cc18052 0x1a6c2a186a09987) (w 0xd61038034998b 0x331e27484dd0d45 0x33262df82750b55 0x81e17682eb040e)) (q (w 0x185a665c5950cc9 0xaf437b4ccd8c86 0x34c3624ccf8bfa 0x9d441b4cd18bfa) (w 0x335632185fa99a7 0x335e3038a7f0c39 0x22c266cc2bd0f95 0x3442ca48b1862a))) (q (q (w 0x337662b861499b7 0x2cc266fc53b0d95 0x78c16b4ce18316 0x36c1598945052a) (w 0x9bc13541e38a8e 0x7b4177829582ea 0x17ac28e860099c7 0x1aac04c865a99cb)) (q (w 0x2f860d68be099cf 0x333a674c5390cd5 0x20c23a9c2eb0ea6 0x19f2675c70d08ee) (w 0x412676c6f70a76 0x6741354cef8042 0x337e2a38cde99e3 0x2942679c5170d49)))) (q (q (q (w 0xb440f14a51850a 0x10062008c8883c7 0x2b4a67ac13903c5 0x1bc0634ad38272) (w 0xa4e57a829299ef 0x2bd62938523178d 0xd1e21183470841 0x2f1e37b85370dd5)) (q (w 0x2a4436585430de1 0x1bdc29c86c49523 0x33ee13a82e899f3 0x33f616082bf1695) (w 0x33fe35084cb0d45 0x1a9a564cac90c01 0x305a680c65704ea 0x1962681caaf04ea))) (q (q (w 0x318663086b10a4e 0x20ac35885210dc9 0x341616782ec9057 0x341e30e85190c29) (w 0x342616181d90209 0x5ca678ccf10195 0x148c3034d0b8396 0x147c3304d0d8c36)) (q (w 0x14f43784d0f8a46 0x1b2428e865a9a23 0x1bbc2a186c89a27 0x345e29d867a9a2b) (w 0x34662a285370d05 0x346e33e81b50dd5 0x3476335851d0df9 0x347e30b85370c3d)))))) (q (q (q (q (q (w 0x3486337803d0c11 0x1ea2691c5410c35 0x2bd430347a999be 0x26f429d87ce95eb) (w 0x150429d86fa99bf 0x1a0c29a867e9a4b 0x14743404d259a4a 0x14e42d94d278ca6)) (q (w 0x34ae29c86c09a53 0x1a9a694cd290b81 0x147437a4d2d8a36 0x194a698c6651a5f) (w 0x5ca699c65b0a8e 0x150c5684d358daa 0x34de35f817295a3 0x1a6269cc51b0f99))) (q (q (w 0x146c3554d2d9a5a 0x146c2f94d3b8d92 0x146c37a4d3d8c02 0x33fc2a84d3f8d6a) (w 0x346468b4cff8d52 0x35061aa81d09a2f 0x2cf659e8d110df5 0x344668c8d170de1)) (q (w 0x314268ccce108f5 0x29bc3c54d438466 0x351624a83fa94df 0x1a026a3caa107f1) (w 0x1b926a4c6790a32 0x1be26a5c5170a32 0x145c2df4d4d8a3e 0x281c3794d4f8b7a)))) (q (q (q (w 0x2c7c6a34d518dee 0x1c942fc4d478646 0x1a0c0da86f09aa7 0x2c7c5508a9c9aab) (w 0x351a54ec48b0646 0x1e1c1fb4d478916 0x352c6a686e69aaf 0x353624284969a97)) (q (w 0x23b26a8cd510de9 0x356e0558d59845e 0x1a9a6aec5170de9 0x147c3714cf399e6) (w 0x20b26afc6f30a3f 0xc8c1fc4d618156 0x35960da8c629ac7 0x3072497c09d125d))) (q (q (w 0x2cc267bc0a519ee 0x8c45c841918322 0x359e29a87ce9723 0x1aea6b4c5f702e5) (w 0xd4c5304d6b8a6a 0x35b6290860e94c3 0x1ad26b7c5190d9d 0x426b8c6e30a4a)) (q (w 0x12a678c0cb19e2 0x2b4095812f153e 0x35d607689fe9ae7 0x28124f9c3ab13e5) (w 0x7741ba4a0586ca 0xdd60568c1a83bb 0xf821e4c2bf0791 0xb2c14b43e184a2))))) (q (q (q (q (w 0xb7e16582de852f 0x32ba60dc2cb18dd 0x150c4a44c6f889e 0x1c5603a87149293) (w 0x20ea643c529190d 0xb3464a483b8a36 0x32be167870e992b 0x6e25f9c24317e5)) (q (w 0x14fc27b416382c6 0x13de16c886e8373 0x326201ac4e90069 0x1394458486f827e) (w 0x326616c8cbe9163 0xba23bfc2cb0efd 0xb344384cbf859e 0x2cee2298b3a90e3))) (q (q (w 0x219a610c1691841 0x12e466b486789be 0xd1e29f834699af 0x321a6bbc47709fd) (w 0xb2c6394c8785b6 0x2b462258ad098e7 0x6e20b1c48102c5 0x149445841b98a52)) (q (w 0x1dfe632877e9163 0x219a6bcc2dd1675 0x112c1a348678a7a 0x35ee0e581c4868f) (w 0x16fa6bec17504c5 0x305a6bfc5b10a36 0x311430a4d399a72 0x19e418a866e988b)))) (q (q (q (w 0xcce19986709b03 0x17b26c1c0d70c05 0x16926c2c673086e 0x4dc2e2413b8276) (w 0x186409a85fc826f 0x4dc09a813a9b0f 0x4ee5ab8686826b 0x1faa5abc1db1825)) (q (w 0x142c60a47eb830e 0x6345fe4c159806 0x1b8c27286a29b13 0x362e2b387038e06) (w 0x297a6c6c50b0bc9 0x2c6c2a8854d086e 0x14d437b4b1b8a9a 0x1be429a86fc9b1f))) (q (q (w 0x14bc059852c9b23 0xdd2028c39900a2 0x128c63e40b3845e 0x352c69a8c290a5e) (w 0x1cd618887348a5b 0xefc45b88c71335 0x2a7654e8d469b27 0x31aa6cac0cf1299)) (q (w 0x28ac1874d97807a 0x36660478d789457 0x17fc33f85970dd9 0x6d463a8c628b2f) (w 0x187c30b8611056e 0x366e68886090bce 0x1a7a6cec91d1371 0x5042d34d9f89c2)))))))) (q (q (q (q (q (q (q (w 0x4d609a81370bce 0x4de33e84d90cf1 0x18224deccbb1379 0x150433e4d239a46) (w 0x222610d88889b43 0x368e63a8c690c21 0x1cda6d2c1271809 0x11b431e473788da)) (q (w 0x369e18889788c7b 0x36a637a84d90dcd 0x23f26d5c0ab0fd1 0x27fa397c2310e5e) (w 0xb3c325414b8296 0x53e0a787e08c97 0x9b24acc03f12b1 0x2f841544dad80fa))) (q (q (w 0x2040aa80c29b5f 0x36ce0558a4e9b63 0xaa26dac1550205 0x36e60e08db7845e) (w 0x1cde13687370a0d 0xcfe063833f0185 0x1b1239bc4a30e6d 0x18a6ddc67d0a8e)) (q (w 0x8cc4764dbd801e 0x1b2429c86fc9b7f 0x370e1aa88549b83 0x371637785370df9) (w 0x20ea6e3c0b31935 0x1e1c216483b8502 0x26ce03e89b29b93 0x27a428183d90f15)))) (q (q (q (w 0x367c3704dcb8466 0x2f8c29d8d809b3f 0x137c27286a09b03 0x137c30b4d9f9b3e) (w 0x1ec2834dcd8c2a 0x14ec3544dcf80f2 0x934690803d1ba3 0x35f61378d7c9ba7)) (q (w 0x1aca6eac0ab15fd 0x1a6a6ebc61708a2 0x31de63b861108a6 0x376637e87b30bc9) (w 0xf8e2b083e30919 0x186c40f884d0e4a 0x1df6118877c891b 0x1b3c36a8c270e49))) (q (q (w 0x231c6eec6dd1bb7 0x114c34e4ddf87fa 0x114c34f4de18c26 0x4f42e84de38c2a) (w 0x186422986a29bcb 0x7fc0d08b509bcf 0x114c2e84de983fa 0x2cbc30f4deb8b8a)) (q (w 0x37b6145800a965f 0x37be360844d0c29 0x37c6365844d0c3d 0x37ce309844d0d7d) (w 0x37d6360844b0d3d 0x37de362844b0d45 0x2ce26fcc44b0b65 0x14c459cc2450896))))) (q (q (q (q (w 0x37f623c8a549bf7 0x37f41aa80731505 0x8cc1e287369507 0x207422886190c2a) (w 0x15846df80450016 0x2a0c6fe8dc30aba 0x27fc230842c8e6f 0x1cdc3dd83c501da)) (q (w 0x187c22986a88e6f 0x22dc46389769507 0xefc4108a5508f2 0x113430c47378e6e) (w 0x11343024dbf8d8a 0x1edc1c646058c82 0x17126e1c40707e6 0x20626fec5d5089a))) (q (q (w 0x140c1fe85090e4a 0x37fe11983c312ee 0xe6c3db83b5114d 0x36fc6ff8dee9c03) (w 0x1e2a6ffc7371bda 0x27a42818e03880e 0x381611983c312ee 0x1cde6ff87371bda)) (q (w 0x296e30a8a5b0c35 0x37fe35884510c29 0x381e35a84510c31 0x207422884a30919) (w 0x37fc39b800b091b 0x11bc49f4e099c0e 0x11ec5398e089c17 0x38263dd87a50e6e)))) (q (q (q (w 0xa264558289114d 0xa22455c8e10855 0x377a470c34f1bba 0xff447088a30876) (w 0x2ac1e08dab1152 0x1b1a470ce090e6e 0x37bc5008a5b089a 0x9b252dc3fd1b7e)) (q (w 0x296c6568a170e56 0x37c439b855d0ac2 0x36fc2518e090156 0x113430b472b9bde) (w 0x23843954a5b8d86 0x1b72395c8e11032 0x1b6436886df145a 0x114c35248e18daa))) (q (q (w 0x185c22986a09bbb 0x37766ee861a9c13 0x3836363844d0c35 0x1532500ca010db1) (w 0x15842594e0f8aae 0x3b44ed4e118aae 0xd9e1b388a293b7 0x1a9a3d9c7b30ba1)) (q (w 0x3722709c6b9089e 0x372639580ed1606 0x1cac70ac4611ae9 0x1ecc3534dc99b92) (w 0x306402847b3889e 0x1ae434c85d30946 0x241c10887b30d62 0x4cc0a881530052)))))) (q (q (q (q (q (w 0x29c0768d750262 0x242c39587370aba 0x2b457c40519b92 0x1463958dc900a2) (w 0x37b234cc2bd11c9 0x22bc6ab46b180a2 0x2d7a3d9c0ad1606 0x23b41368467030e)) (q (w 0x1ecc03d807907ee 0x1ac6358872b015a 0x15744798b391171 0x2b445489b304de) (w 0x1ac447f8df51bee 0x14639b872b00a2 0x19ba358c0ab15f1 0xbac59782b308a6))) (q (q (w 0x1cae54185650502 0x1cde337844b0ce5 0x1ece365844b0d51 0x23962288c6d0ce1) (w 0x158447288870c11 0x6343fe48878aae 0x1cc03c826d18da 0x144440842d0c12)) (q (w 0x228c2768dd7068a 0x237444348e58f4a 0xf1423e84b10ffa 0x13b46eb84cb11ca) (w 0x1ee422888a3068a 0x381c02887a50016 0x114434c85e68ffb 0x24946eb84cb0016)))) (q (q (q (w 0x10f43dc830f063e 0x1ff4219843b0872 0x1eec40087a51c0e 0x353455047fd80a2) (w 0x225c50489b2910f 0x2c0c3b8813302a6 0x1ff42b280ed1aea 0x23966f687fd1c2a)) (q (w 0x54c2e88911120d 0x113c485813302a2 0x2a846ba88fe9543 0x1ff4005844f0d4e) (w 0x2ac4b247fd91ca 0x1cec4b2c47d11cb 0x29c420588c71512 0x1442458b1f0646))) (q (q (w 0x11f439d4af98ffa 0x1822581c3bf07e2 0x36aa597c66f08a6 0x4d25afc7fd08ce) (w 0x63439582170026 0x99c13688cd0316 0xda4055807901ce 0x2c0c51b842d0856)) (q (w 0x103420588c71bd6 0x1ff40288b5f08d6 0x4d657c881b1bc2 0x231a395c46d1195) (w 0x4d45af846b147a 0x4d657c8de10ffa 0x206c6f38a2d1c11 0x24c2581cddd147b))))) (q (q (q (q (w 0x142c5818b5f93de 0xfd46ee83ab084e 0x231c18783210dfe 0x10cc21d84391506) (w 0x15746f0881b026a 0x2be43fe80510aae 0x2b44578daa826b 0x4d609a87fd01da)) (q (w 0x2254581cdf90b5d 0xa040998df702a6 0x23cc63b815111f2 0x11aa636caf9026a) (w 0x2ce46368c050ebe 0x4d44798c770aba 0x31dc3fe8e0515f2 0x2b446d8af9026a))) (q (q (w 0x2be43fe813518ee 0x17c422585f4826b 0x153a3fec8370ebf 0x118c6d548db9672) (w 0x31dc3dd8af9826a 0x19c4228860898db 0x231c1d989908ce3 0x2c7c09a839b0f6e)) (q (w 0x20626a6c0510916 0x155c2ae8a9d0e56 0x231c4c883ab1c1a 0x4d41cd848b163e) (w 0x35346f8805118da 0xe14451472b98da 0xe7c028847d0e76 0x4d463688010f4a)))) (q (q (q (w 0x35361d589ee8e77 0x142c39d8739135e 0x2c40e84510c36 0x31b41cd85570aba) (w 0x1cac3dc87a5026a 0x115c53880508e57 0x20043d74457826a 0x31b409a84570f4a)) (q (w 0xed44c844578e56 0x122c58f87b7118e 0x4d4636839b00a2 0x11b4708472b88ae) (w 0x1eac1a284cb14aa 0x2684216842b1bae 0x381c3db87af0772 0x115c39587a51002))) (q (q (w 0x107a22bc13518da 0x2ec4395cd73031a 0x115c09a840708ca 0x115a232c8f100a2) (w 0x11a409a473b91b2 0x2be423283f70e76 0x2342232c457015a 0x11941cd8b1f0646)) (q (w 0x4d4028848b015a 0x26d4670405188ae 0x115c2348d7488cb 0x1460288ded026a) (w 0x14430384530cad 0x2cbc51b87ba826b 0x115e45c8de288a7 0x2b6239dc55d16b9))))))) (q (q (q (q (q (q (w 0xacc39d846b0266 0x114c39dc2750a16 0x4d46ee881b1506 0x106620c893488a7) (w 0xf043d5c8c10f75 0x114e22987bb08c6 0x31ca468c34f118d 0x9d45964af98122)) (q (w 0x1442288607165f 0x2a741a78dde98db 0x2a1c2154d5788fa 0x355e2298d57150f) (w 0x355c49283f10e71 0xf044604d5788a6 0x114432c4d579aae 0x186a6b9c0510c0e))) (q (q (w 0x31b430d4dc988a2 0x31b6005867108a2 0xc7c18783cb1101 0x185459688870ce2) (w 0x2194228848d0c36 0x35cc23e800b1c0e 0x114c2b9881d0ad2 0x12366ab87b91002)) (q (w 0x1234276c4ed1145 0x2c54152448d9aae 0x86c17582ab057a 0x31b413a861b07ca) (w 0x4cc3dc881d08a2 0x35cc246846b0016 0x376a1f2c5651aae 0x231c24186dd153a)))) (q (q (q (w 0x1884367448d87fa 0x1edc36c8c270da2 0x1eda310c3ab0766 0x1ce44d783b30906) (w 0x18844554b158736 0x123458a847d153a 0x123622983e50736 0x1ee460c850b1b91)) (q (w 0x1edc1dd88808c43 0x114c24683e51002 0x1144597861a87cb 0x35cc1f2800b0ce2) (w 0xf96246881d0f72 0x114e2d884510b4d 0x144303844d0cb5 0x37bc251871e891b))) (q (q (w 0x15746df8a9d0b63 0x142c2468c770f4a 0x11f41f28e0d1032 0x2c561a888c68e3f) (w 0x2cbe2d887b114e2 0x31dc3d2855d1b7e 0x2064285848d1be6 0xf946f8871f1c1a)) (q (w 0x37cc46387a48e3f 0x2a746a689909833 0x38343d285570aba 0x30661f28c1918ee) (w 0x11362d9844d0b4d 0xe6c6df8c190b61 0x157440c850b0e3e 0x37c42468e0d18ee))))) (q (q (q (q (w 0x24fc6f343e587ca 0xf941df842b068a 0x24d418489b908da 0xf941df8e091506) (w 0x16c446888c08b63 0xf941df842b1042 0x16c64718ab08857 0x15742b28863161d)) (q (w 0x155c2b085b08e3f 0x1c7c3c98dfe8b63 0x15a41f085b1061e 0x9d44518345069e) (w 0xf940058e070996 0x375c6b988010f76 0xff421587b9103a 0x114c0ac85e68b63))) (q (q (w 0x4cc2b28895106e 0x11443dc8e0708d6 0x35cc40e82750016 0x19c45dc85e68e3f) (w 0x84444a89c7028a 0xe8c3db84530772 0x2c22882750e3e 0x20743dc85b11c0e)) (q (w 0x10ac3dd88011ae6 0xf8444e442b87ca 0x22dc46387aa87c3 0xf941df88210e72) (w 0x10ae21584ed0856 0xc8c443834513bd 0x226c6f744538f62 0x37c46df845309db)))) (q (q (q (w 0xff42068dfd04ee 0x206452d848d18ee 0x141a229c42b0f4a 0x29c423c83c3195a) (w 0xf943d28c7708a6 0x86c28244538856 0x15742b282570a5e 0x11e440c84a304ea)) (q (w 0xed404789911bde 0x1edc7008dbf118e 0x37cc63b84530736 0xf9421587a5091a) (w 0x1ec413b84ec88a7 0x103458a8dfd09db 0x36fc40c848d07fa 0x1e9463b8df308a6))) (q (q (w 0x262428345058856 0x15742b083f700ea 0x14145388def0946 0x1e946df881907ca) (w 0x10ac63b838d0622 0x10ac3d283e50786 0x124455a86048b63 0x141c188838b097e)) (q (w 0x16c41e18cad07ea 0x14145388def0946 0x1442b088191b7e 0x114c1f287a5091a) (w 0x1232229c42b18ee 0x1416215881904ea 0x31dc22983a30899 0x1d846fe444d8856)))))) (q (q (q (q (q (w 0x1414226809f0422 0x37cc2298e011b7e 0xf9421587a518ee 0x9d440d43e58aca) (w 0x37742198a3c8857 0x4d2226c3e51506 0x109c5af41358856 0x155c2ae83f50756)) (q (w 0x142c21d8de1118e 0x115a215c3e51506 0x379c285842b0642 0xc3c22681351036) (w 0x15746f08ddd1506 0x4d61f284390876 0x10ae20586dd061d 0x180432782bd1a09))) (q (q (w 0x26bc470444d8dfa 0x29c418e847b061e 0x10ec21984591706 0x14b436e44538872) (w 0x115e0b8816b02de 0x4d61f284530269 0x26e46f384a31311 0xc441908de31036)) (q (w 0x1584463830f0dfe 0xf9421d84390aba 0x114e09a83bf1042 0x20844638749061d) (w 0x10ec09a8453077e 0xf9209ac3e50872 0x179a09ac13508ba 0xf9421e85f308a2)))) (q (q (q (w 0x9d46b94451826a 0x22e46ff4453826a 0x4d470386210aba 0x11f442584968a0b) (w 0x114c282831f124a 0x1eec3d7855d0c42 0x10e421d8801061e 0x4d440e813507ca)) (q (w 0x125e22c83e488a7 0x132c22884330d31 0xf9409a87b91c0e 0x37fa228c1351bae) (w 0x254c236831112f2 0x11441aa89af124a 0x20043d7843b1c0e 0x207422987bb07ca))) (q (q (w 0xd945464135826a 0x28b46df44518f62 0x383440c843314b6 0x114e09a83e51be2) (w 0x142c246855d165d 0x36fc40c8df31be2 0x38343d28c7708a6 0x114e1f2845d026a)) (q (w 0x128c282c55d0a5d 0x2a04276820a8b63 0x123463b83fd081a 0x37cc6df87a51032) (w 0x26e2246c13507ca 0x11e448e84ed8786 0xf942468a710c0b 0x4d43d2845318ee))))) (q (q (q (q (w 0x4d463b87a5151e 0x24c2246c3e508ba 0x188648e89b911a6 0x125c1e18da707e9) (w 0x188423684771bde 0x20646f983e51b7e 0x4d424684530f4a 0xf94205883487cb)) (q (w 0x4d463b87a508a6 0x159466782ea826b 0xf9609a814d0266 0x1a0c229c0ef137d) (w 0x4d4155880d057a 0x125e0a285a2891b 0x4d2338c14315b1 0x37c4cb4699973a))) (q (q (w 0x37ea38fc75f0042 0x2c0a3a4c3fd0aba 0x37dc20688f9161a 0x159415e87648ec3) (w 0x1ecc20688f90ecb 0x23c446387610e3e 0x1ddc23388650d32 0x1a66206813500a2)) (q (w 0x119c38fc7f70269 0x1e4e13b87648ec3 0x37d43d2c3c3143d 0x23c420383fd1136) (w 0x23dc20688f904ee 0x37dc3a488f300a2 0x23dc47988f904ee 0x103402886990ec2)))) (q (q (q (w 0x112e22586c28d33 0x1a623a4c7650ebd 0x112c350469988b2 0x14413a87768897) (w 0x4cc3da4761826a 0x1eae58685c08ecb 0x4d40a983e50eca 0x1d962858e0e87cb)) (q (w 0x17843dcc4cb057a 0xf942ee85e50bbe 0x170a1f2c13502a2 0x1eee2fe85a5161a) (w 0x246c091c1230859 0x54c3dd83e5077e 0x4d4235814d02a2 0x153a1f2c6990ec2))) (q (q (w 0x30e43ddc2bd184e 0x120c24486df0bee 0x10ec21c843d061e 0xf962ab83e50866) (w 0x31c23583db1169 0x9bc46b80a302a2 0x200636e813500a2 0x11ac099814d16a5)) (q (w 0x200446a81350aca 0xf94400c6dd0dfa 0x48c1fb43e58d32 0x1d843da4123826a) (w 0x1ed634c846b0266 0x1cec45980ef0bd9 0x1ed42fb85ff061e 0x4d40a680510eee))))))))) (q (q (q (q (q (q (q (q (w 0xf9423581230766 0x21d4341473b8d32 0x180c18788b301de 0x4cc3b0873b0dbe) (w 0x48c1d98135029a 0xefc34c83e508d6 0x1cee34c846b0246 0x155c36f87bb0bed)) (q (w 0x287c4cd47b5861e 0x10f43da83bf1042 0x1cec219843b0872 0x1a64400869907ca) (w 0x4cc0a687fc87cb 0x9d409a856508d6 0x1ecc479805111ee 0x37da39dc3e50d32))) (q (q (w 0xaf4219844b10ae 0x1ecc39d8aab0ebe 0x266a225c3e511e2 0x188423b87b58786) (w 0xf94478873b0d32 0x2364507444b8896 0x112c46d46998146 0x10cc555875f057a)) (q (w 0x23c447987b30e76 0x24d21f2c55707ca 0x4d2225c3090772 0x23fc09a8b9d1542) (w 0x1aa239dc3e50016 0x384a3afc00b089e 0x174239dc3e50e76 0x276c18747bb8806)))) (q (q (q (w 0x235439d8a3f0ffb 0x4d41f2890111fe 0x50c0a385a487cb 0x54446b88368e77) (w 0x4d402885650266 0x1b1a40cc6011003 0x142c61886ed169e 0x16c42fc481b94be)) (q (w 0x206c2a782bd199e 0x3ac57b45b18aae 0x11456083f30fde 0x16d240ec13500a2) (w 0x5440a985d91222 0x17e2431c1350266 0x21d636086e9169e 0x4d444ec0a91515))) (q (q (w 0x16c245ac4671167 0x1bdc36285b1886e 0x206c29748c18bfa 0x1eac2f2452f8aba) (w 0x230443a84a30a5e 0x1bc42d886c28a5f 0x1bd2297c52f0bf6 0x1bf43778601169e)) (q (w 0x22d429785b18d92 0x54c233886514e2 0x1ddc1f2814d02a2 0x22ba3d5c051026a) (w 0x206e09a80a9153e 0x101c40d847909d9 0x4d2276c3e51166 0x9d429748758d32))))) (q (q (q (q (w 0x14be02881350eee 0x4d40968a05071d 0x10429785b0916b 0x11ac5558875116a) (w 0xf9454e87ab026a 0x170a297c4ed08fa 0x30546184497892e 0x14ce2ae85310a66)) (q (w 0x16c62dd81470bbd 0x4d409783f30e81 0x2a7429943f3880e 0x4d43bb886508fa) (w 0x243c327487580a2 0x10443a85e30b7e 0x103440e886507e6 0x11f454e852f07fa))) (q (q (w 0x4d43bb83e509da 0x2082276c7ab00a2 0x2802297c8b307e2 0x274429788e1197a) (w 0x1b7436f8b1f0daa 0xf943d584ed0616 0x17044fb85a489db 0xa22297c557111e)) (q (w 0x22f41a885578152 0x1d9432847ab826a 0xa946d782ab0c9a 0x132465680eb112e) (w 0x13040e880290082 0x4d42b08351071e 0x4d23b2ca7108f6 0x1d9422645578aae)))) (q (q (q (w 0xd441c78041112e 0x53409987ab0aae 0x2a41fb807b0256 0x1b7a226c1351166) (w 0x1afc36e86d913f6 0x4ac0a6844d0bee 0x22cc05483f700f6 0x5f44084765826a)) (q (w 0x15842b282e903da 0x4d41af8b7f01be 0x2dfc0e84561912e 0x104457856108f6) (w 0xfcc45e8dc30052 0x219440d8467162a 0xf942768765081a 0xfce02881350eee))) (q (q (w 0x1b7458f889b0da9 0xff4206886507e6 0x14427687770eca 0x48a1f9c3e5026a) (w 0x235423581238782 0x298c29644ed87e6 0x121436e8d031872 0x120c0b5848902de)) (q (w 0x2a1a296c05102e2 0x14b446a84ed11a2 0xe3a1f9c3e507e6 0x49609a842f024a) (w 0x1ff2276c3c50ee1 0xf9409a88d50ae6 0x14b61f9800b0516 0x237c2b0c0770859)))))) (q (q (q (q (q (w 0x23a407680450fde 0xa2c1f2813500a2 0x5ac24183f30016 0x115a3b2c52d090a) (w 0x4d222bc4271042 0x11bc1f147ab89da 0x115c3d586d91402 0x1d94367899d0946)) (q (w 0x1b544d78d030da2 0x5bc18586dd0dbe 0x14b40b8848302d6 0xf941f9800b0516) (w 0x102c4f043e380a2 0x22ca1f2c3e311fe 0x2ce428243f38816 0xf946fa84a307e6))) (q (q (w 0x23fc47987611bee 0x11344e843e587c6 0xc0c005840b063a 0xf9414583e3060e) (w 0xfce29785be87cb 0x102c1f284610245 0x1cec177412387c6 0x4d409187f6889b)) (q (w 0x113c2f8412387ca 0x53440084578be6 0x4d4091875f0a0b 0x14be0ea80268a5b) (w 0x82a3b0c06300ce 0x1ddc13a8671168a 0x14421e8457091a 0x48c2968e13026a)))) (q (q (q (w 0xf9409a84ed07ca 0x1adc22786a4891b 0x10f466c84568ce3 0x48c70983e50866) (w 0x19bc0778a268ecb 0x1ddc2278275165a 0x123433887650016 0x384c1f2813500a2)) (q (w 0x1236091875f0a5a 0x5340998911199d 0x53415e85a5026a 0x3762296c13502a6) (w 0x1d962e086f70422 0x4cc2b2852d05d5 0xf9423084ec8a5b 0x4cc3b247ab826a))) (q (q (w 0x1d9609a815302a2 0x14418f8ac11611 0x1ff624683e3026a 0x17842ef87b90b85) (w 0x5440a6852d0bba 0x1eac3b28819026a 0xf94230812506aa 0x54446b814d091a)) (q (w 0x82a092c051026a 0x1442b288d7089a 0xf142168897087a 0x1041f28ac101da) (w 0x4d41f1831f0722 0x2d1409a444d891a 0x1134296c12507ca 0x11e41e289b8889b))))) (q (q (q (q (w 0x11341f283e3060a 0x1d961aa89b0889b 0x12341f28135089a 0x1ff4492847c889b) (w 0x12341f283e3063e 0x2c2018533089a 0x193a091c44d0246 0x3bc0968045163a)) (q (w 0x180457681430d02 0x235c09186690dea 0x494246813500a2 0x48e10583e5087a) (w 0x4d409180ed144d 0x48e296812507ca 0x195a092cb170dfd 0xf8e0288659089e))) (q (q (w 0xf962e8844f0ba5 0x1a0a226c273106d 0x17b433d867d187e 0x14b622e8122891b) (w 0x23e458188651619 0x23dc09a815102a6 0x22cc47f453380a2 0x2c345818bb1080e)) (q (w 0x9dc47888ff0246 0x37dc479805111ee 0x23e420688b28ba7 0x2ec22e9c8ff0ba6) (w 0x4d45868b0314da 0x2d7447888ff0246 0x14447b855d04ee 0x193e20686988abb)))) (q (q (q (w 0x174c59c855d11f2 0x23cc47f81350a66 0x2a409a45339bee 0x235c44a455d91fe) (w 0x22ca2e9c051015e 0x48c1cd8659918e 0x2c323d5c5330d33 0x197c36a85b504ee)) (q (w 0xe8c02887ab0dba 0x32a3d5c1230a66 0x103405181510022 0x5c40b585d9050e) (w 0xe8c09a80510d32 0x14cc3d58123073e 0x174e0a385d28d33 0x16dc51684171c15))) (q (q (w 0x16e42d985c10b7a 0x2a741d185d30b7e 0x48c299869908fa 0x105c36a8556882f) (w 0x105e09185330736 0x11f454e839b1bbd 0x2d3c2ef45d38246 0x170c2f285d50bba)) (q (w 0x1eae09a814d02a2 0x14cc091839b0aad 0x4405180ca8aaf 0x5c40b585d9050e) (w 0x174c20b87ab0aae 0xe8c09a80510d32 0x2c2998123073e 0xd6c1c944178516))))))) (q (q (q (q (q (q (w 0x53440085fc8aaf 0x235420c45d3826a 0x105c0918c81077e 0x174c38f84168d33) (w 0xcbc1fa45d38dee 0x235c58683f28e3f 0x2ec419789090416 0xdac21c843d11aa)) (q (w 0x48c09a80510866 0x82e34c85d3082e 0x48c217836306b1 0xf0420c43f3882e) (w 0x82e20b81230416 0xea409a81530fed 0x48c10583070616 0x1ebc091420b882e))) (q (q (w 0x231c1d988aa8753 0x48c1cf839b061e 0xea610584170752 0x11409680ef15ed) (w 0x11bc43188f50c8a 0x30e46618a630d9e 0x1b7432f86d10daa 0x5ac244816f090a)) (q (w 0x82c1d481710906 0x82e20b813500a2 0x19ba1d4c6d5061d 0x245c4834419965a) (w 0x2cb4338844b1762 0xf8c20b812304ea 0x113c337820b1202 0x3bc071800b08ae)))) (q (q (q (w 0x14b420b813507e6 0x1d7c105890b1c26 0x276c09a420b8416 0xe7c1d4852d082e) (w 0xea6091820b0736 0x159413a82110f11 0x174e4ed87b687e7 0x19da34cc1350246)) (q (w 0xe8c34c85b507e6 0x82c29684170246 0x4d402887770752 0xea436e85d28753) (w 0x105c09a820b0246 0x1b7c2e943a98a5a 0x4d410581230752 0x4b21d4c52d082e))) (q (q (w 0x10bc1c38385114a 0x105c09a83a901de 0x82e091820b0a5a 0x19c422782770831) (w 0xf8c3af800b1c26 0x9dc3a487b2870b 0x2c0a1c3c05111ee 0x101c1758bb1028e)) (q (w 0x23c447f81230aca 0x14602888f704ee 0x23e458181470f39 0x21c03f42779bee) (w 0x15741db80df195a 0xe1c02882771762 0x1ecc09181350566 0x23e447988f111fe))))) (q (q (q (q (w 0x208432c40518e6e 0x82c39e83bf06a6 0x384c3c983e284ef 0x9dc3af8a9b08ae) (w 0x9dc1f2852d00a2 0x1fda13bc0510a5a 0xe1e091813508d2 0x9de13b8051070a)) (q (w 0x14413b838707c9 0x23fc2348b7e80a3 0x9de02881350246 0xaa45d881c10095) (w 0x4b405480751202 0x48c22f84390256 0xe16105813501de 0x1d7c43f85050269))) (q (q (w 0x3bc1c2842d070e 0x146028813504ee 0x118c23480a90711 0x2c13bc123026a) (w 0x228a1c2c0510516 0xd544d7848311aa 0xe7c1cd820b070a 0x1302028c12300a2)) (q (w 0x4d21c2c483090e 0x146299805116ca 0x228a09ac00b04ee 0xd544d784830f5e) (w 0x1441cd81350516 0x125a028c20b0246 0x50c2f641238e76 0x147433141358b9a)))) (q (q (q (w 0x9de02885668417 0x1bc43548ad10d95 0xe1e6c186ca8517 0xe265ea84db0dd5) (w 0x10841cfcba30d85 0x19e21d4c0510516 0xa2a1f1c65309ee 0xeac1d4428b870e)) (q (w 0xbaa1c3c08f07ee 0x4e42d243a991ae 0x2442ec43e5827e 0x333430643f38cbe) (w 0x14426844178c22 0x1a9c28c869e8833 0x115e0288730889f 0x31aa22fc2b319fd))) (q (q (w 0x50c2fa44698412 0x4e42fa44978baa 0x4f42e144c18c22 0x1416672856689a3) (w 0xe7a296c05112e5 0x147450545338566 0x1bba2aec6a70cae 0x27cc4cd420b8416)) (q (w 0x14416589808acb 0xdc448e84468b4b 0x190a2daca3508ee 0x24438945d399ca) (w 0x19c62368d9c8cb3 0x27c234cc8211455 0x111458b473180a2 0x339441083f50886)))))) (q (q (q (q (q (w 0x132c39889390756 0x1cde2198d310416 0x1cda22fc43308bd 0x1ea42d2845f12ee) (w 0x10cc2998605051e 0x2f541c486a088bf 0x272a22fc45f0a67 0x26e449885a58756)) (q (w 0x10cc3818477123a 0x284c4a9473780a2 0x32723a4c051143e 0x1d7e028828f0f52) (w 0x16d44cd89f30bf1 0x1d7c28c84331742 0x1e26028845f0e6e 0x287c2d2c5a512a5))) (q (q (w 0x14421986d50dc6 0x10cc2d286988f27 0xb2c28645a580a2 0xcb4316868d0d9a) (w 0x10cc2d286cf1556 0x11143c9828f0f52 0x1d7c28c87890886 0x18b6159845f0e6e)) (q (w 0x2e842da85650c01 0x144316845f0866 0x16944bb877a8acb 0x1d7c2b28443088a) (w 0x32722b2c45f0e6e 0xc4c1be45a580a2 0x28d40b286c10af6 0xe5c26484cf0a1e)))) (q (q (q (w 0x14342a8854f05fe 0x12b416584331486 0x136c31586bd0d12 0x1ea402882b30d36) (w 0x159436486c5051e 0x149c32b42ff88be 0x8442db43138d3e 0xe5e5d6861886fb)) (q (w 0x117e37185270cc9 0xbfc21985b50515 0x190c3a486f08517 0x4f4389450d8dbe) (w 0x29405685e50c3e 0x3474286450f811e 0xc841fc850f0a1b 0xa2c22184451556))) (q (q (w 0xa3c3d482cb0866 0xbfc36586a90dbe 0xb2c4ab86fc8517 0x1aa426d828f0f52) (w 0xa2c02886e90dee 0x1cc4368428b85fe 0x134609c84d085ff 0x1b8a145c4590515)) (q (w 0x4fc2d7450f8a32 0x121447445658c1a 0x2c022bdc48302d6 0x14408d45af9496) (w 0x143e28786f48c5b 0x1b36040809f0189 0x169218dc2b10635 0x35bc36e47378a8e))))) (q (q (q (q (w 0x1d7e2a384188e93 0x2c223c4c0511285 0x1e7623b87938642 0x13442e281430bcd) (w 0x34c66a85f08f57 0x1dec3ee84170842 0x2de4354442180a2 0x1bc44a3861e8f67)) (q (w 0xd2442247b9857a 0x1ecc3dc86030bf6 0x333c1558579035a 0x14cc2198b8d0752) (w 0x12345488b7f12ee 0x116423084330516 0x1f745bf87aa8fbb 0x10cc145848d08c2))) (q (q (w 0x2a441c3811a8fbb 0x34c282411b80a2 0x14cc5488cd70236 0x58c49f411b80a2) (w 0x21c41a48841041e 0x180c30085fb0576 0x283466787b30f72 0x2a442198b8d0236)) (q (w 0xfe424a87a68237 0x46c11880a504da 0x46e491840d0916 0xeac2108c1f19ed) (w 0x118408d84791336 0x10342238a911742 0xa2c24687dd1246 0x30fc30c411b8866)))) (q (q (q (w 0x58e09c861f0c2e 0x58c2f885d30bf5 0x12541934163971a 0x29413683f90f4e) (w 0x248c08d81630462 0x10cc24687dd081a 0x22ea08dcba10516 0xc241e683d91906)) (q (w 0x26aa08dc11b061a 0x16d43da4163879a 0x46e22c811b1742 0x29da186c1390c05) (w 0x28c4e24327859e 0x4e40a186110baa 0xaf4219839e8147 0xe1e08d86cb0bea))) (q (q (w 0xc9a1cfc133064d 0x1fb41af839f0146 0x1b14223837106ca 0xaf41c385b502c6) (w 0x46c36586730bea 0x362a051cba10516 0x2d4208dc0510ef6 0x58e15382a50456)) (q (w 0x6341afc0ab04d9 0x14408e43718462 0xe1e11a8838823b 0x110c2228c230d31) (w 0xeac33889ba873f 0x19ec341867d0e62 0x33fa210c4330cde 0x159a246c0510e36)))))))) (q (q (q (q (q (q (q (w 0x123422bc4570416 0xeac299843309fa 0x86c2c6450580a2 0x1a9c32b848d1556) (w 0x2aaa246c4330d3a 0xbfc2b3c45913c2 0xeac282848d0a1a 0xdc422c8b8d0d32)) (q (w 0xdc622284430866 0x1aa4350855d0d45 0x1c9c22b848d80a2 0x1441d585330866) (w 0x2aac1cf832112ca 0x2aaa1cfc3710906 0xbfc1cf83710f26 0x10cc393848d0a1a))) (q (q (w 0x26e41d58371088a 0x2e4217fc443073e 0xe7c17f895b0b0a 0xdc6072886885ff) (w 0x28c54882ff0841 0x1afc2b342ff8516 0x1b7217fc0a305fe 0x33c08e439f8a3a)) (q (w 0xbfe17f86048843 0x1a04329876913b9 0x25dc028867d09b6 0x1ea433b80a31846) (w 0xbaa22bc28b0cde 0x3ec51c448d8afe 0xbfc0e080a306e2 0x1882282c45701f7)))) (q (q (q (w 0x143623b857b0f3a 0x141439382ff0236 0x157613a88fa8237 0x19ac37e8c0302fa) (w 0x46c29c8cf90dd2 0x1dec381872705a6 0x14417f85050a1a 0x141661189768237)) (q (w 0x28c08d82310fca 0x128c2ae411b88ae 0x1c0c36286c102fa 0x2aac07d879d0c82) (w 0x19cc35f82ff0146 0x1b2432d8d130516 0x1afc28240fb8236 0x28e08d80fb0146))) (q (q (w 0x258207dc03d0239 0x5142d3411b80a2 0x2f94351428b8bce 0xa2e1f2828a85ff) (w 0x1be2122c2450d4d 0x19a21f2c51d0a46 0x115e1f286670a2e 0x141635384e10ddd)) (q (w 0xfa208fc051023d 0x14409043e980a2 0x108e02884228243 0xfba1f6c05107d9) (w 0x1441f543ef80a2 0x1096028842487d7 0xe021bfc05106fd 0x1441c1438180a2))))) (q (q (q (q (w 0x1436028872c8707 0x281a2bdc051101d 0x1444a7457f80a2 0x16d602889cc8b1b) (w 0x267a017c051005d 0x14416945d380a2 0x18160288a0a85a7 0x11222d0c0510b41)) (q (w 0x1444db444980a2 0x19c60288c668c43 0x260234cc0511961 0x1444e7471b80a2) (w 0x60602881808e5b 0x7922b8c0510ae1 0x14443741e580a2 0x1e7602889568f27))) (q (q (w 0x3542399c0510e65 0x1443fd47b380a2 0x4ee028813a8f6b 0x1092028c0510e21) (w 0x137c13b4711819e 0x1f760fd82d28f73 0x19fa3f6c0d10239 0xf8430347fb98d6)) (q (w 0x2541f543e198f6 0x200604a83ec8ffb 0xe02407c34506fd 0x1b642b347358e6a) (w 0x20662af82ee9023 0x1c7240dc37b0cfd 0x1d34169471d84de 0xa408f481d84de)))) (q (q (q (w 0xc9c40e82ea9043 0xd7c0558b26903b 0x11f2431c3e50cce 0x84c0fc8b61037a) (w 0x21d60a38cae90df 0x199c2af858b1809 0x4cc176488f87ca 0x1bca447c55f111e)) (q (w 0x82437948958422 0x16f43c2889b8c9a 0xf9433380ad112a 0x2dfc40948958526) (w 0x352a409c15317ea 0x225444788130e56 0x1cae1f286670526 0x4cc0a887290bc1))) (q (q (w 0x1be42af88950e56 0x17fc15e86fa8e53 0x1c3e09f870e8e57 0x6844da87eb08f9) (w 0x2c0413688cd185a 0x1c3c16980ab031a 0x157c36c85e10502 0x199c1498d4b0df2)) (q (w 0x1c3e394861b07ca 0x294409c18d149d 0xa4c6a583e50cce 0x223c573864c911f) (w 0x157c38781570e56 0x1ca430d8d4f027e 0x3444a686a48e1f 0x2944d685ff0646)))))) (q (q (q (q (q (w 0x4fc6a5855f02ae 0x186c1f286670526 0x322a395c67f0e52 0x8f44a8828d0092) (w 0x634580826d1b5a 0x223c657864c911f 0x1ca430d813f1a96 0x199c14985e10502)) (q (w 0x2ac6a786f907ca 0x353c387872b111f 0x1c3e1f286670526 0xf94333888f0525) (w 0x33c438e86f28e57 0x29420689ad0642 0x353c09f870f0e56 0x199c1498d4b0abe))) (q (q (w 0x1c3e394861b07ca 0x824169818d10c5 0xa4c379840d0abe 0x1c761f286671a96) (w 0xfdc6a5818d1b59 0xf9433380a5081a 0x2b7c6d6472b8526 0x1c74395864d007a)) (q (w 0x26b41fb83230d4a 0x156c2af80a5081a 0xf9433382931a96 0x226a38ec7290c36) (w 0xf943338d4b031a 0x1ca430d813d1032 0x1be438e85e10502 0xf43c186a48e57)))) (q (q (q (w 0x1bc13648198052 0x47c067808f020a 0x11ac4638021023a 0x157c36c81591022) (w 0x186c09e870f1a96 0xa4c38e85e10e52 0x204639583e50cce 0x4f42af88370df5)) (q (w 0x1be414087290c36 0x1c742f088110bfe 0x157c39a811e9023 0xe8c20386a50ab6) (w 0x1cd640883951762 0x4f438786d90052 0x1c742f087290c36 0x1b6439a48118526))) (q (q (w 0x1ca430d813d0e1e 0x1c76149871d0bc2 0xf440c83230d49 0x330c112835e8e6b) (w 0xb4c65d81fd0426 0x1cac408871d0e6a 0x352c1f286670abe 0x1c3c394861b0526)) (q (w 0x1c3e055882487cb 0x27f238ec08f0a19 0x9e413e47298342 0x240cb81c884f3) (w 0x4740f681eb0036 0x2542004c23b023e 0x2417641978782 0x1e1c454400985de))))) (q (q (q (q (w 0x8ee1378cae8393 0xba213ec03d0011 0x15b40b28271055a 0x5dc0bd81af0366) (w 0x5de16681ed03d6 0x9da0bdc05b0189 0xf9413b41af89ba 0x7ae03a824e8367)) (q (w 0x482127c7070199 0x40403442718052 0xb7401e8120855b 0x35606a842285bb) (w 0x9da383c33b0189 0x25ec2ff472b95b6 0x16f409f81450c36 0x7b46be86668e6b))) (q (q (w 0x19fc104817705d2 0x1e4014864d0f02 0x4bc095895901d6 0x1a4c36b84db0136) (w 0x25d42ff82bd0c66 0x204637d81330e6a 0x1d5a40cc073025d 0x204435287578082)) (q (w 0x19fa408c7350266 0x1d426c82a50b4a 0xc7c08080f90dca 0x2aac1f2839100c6) (w 0x19fa412c1330db2 0x82403985a51352 0x10c326807509ba 0x20961f288250052)))) (q (q (q (w 0x2094431c0810189 0x116422e8c9b0266 0x10f456d8aab001e 0x204430d81390bfe) (w 0x9da412c6d90e6a 0x2094352888f89b6 0x4e42ff843d15b6 0xf94408861b1936)) (q (w 0x4242ff48118de6 0x1bec17482ab057a 0x225604e8db0904b 0x2c0408681d3194d) (w 0x225405c80bd00b2 0x4e4602861a912b 0x4cc23588950bfe 0x1be413a866704de))) (q (q (w 0x13640d948959022 0x2cf451f8ada914b 0x1b642b488a51157 0x30145c648a58de6) (w 0x22be0998c9b131e 0x209445288950dc9 0x2044099846b115e 0x4e459a861a912b)) (q (w 0x225401080550bfe 0x4cc408846b0ad2 0x131437648958db2 0xa432687fb0386) (w 0x26c0978959029e 0xda42ff81390c36 0x15a409980210046 0x14ac363414f8db2))))))) (q (q (q (q (w 0x86c03c88cf0cfe 0x99c4d9882f0c36 0x9d41718667180a 0x22bc05c80c1104a) (w 0x1be444a814f00d2 0x4cc23585691156 0x4820a7c6d91022 0x90c13386670132)) (q (w 0x33c07280790586 0x204084810503b6 0x14ae0398104898b 0x7740148081098a) (w 0x24bc67d8666898b 0x2f4661810d0556 0x18c659800d0182 0x326c09c85ff098a))) (q (q (w 0x103435b86f90c36 0x2044235814f03ba 0xaf458d41dd8266 0x1be40ee89750bfe) (w 0xd9c26488ab0df6 0x11ac36c8569029e 0x5ea0a7c1331022 0x26c097812b00da)) (q (w 0x77603980c482f7 0x31c1ef82430a25 0x174086807300f6 0x3320eec08b03ba) (w 0x414155805d0b16 0x17fc0ee808b020e 0x5ec30d8c9b0272 0x4cc0a784631762)))) (q (q (w 0x17fa0a7c6d91022 0x5ec30d813903ba 0x204409984631762 0x5d4643417b8db2) (w 0x12ac580849d0cce 0x10c00680c11232 0x17fc010806500d2 0x1cc4ac861b0272)) (q (w 0x1adc45587330dca 0x11ac20685690826 0x80409983e502f6 0x1bcc10482d305ce) (w 0x53c17086d91022 0x41405e806882f7 0x11ac2b4802103bb 0x6cf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231586822),(4,18278913346429783726443083795324461070),(5,1753174),(9,515043509127709532471063355532),(12,14942200505962955137030),(23,463914747386011655),(26,43433863757841),(27,1825612478804273427332050008104975),(29,391843957598208031),(40,3357586677029776121878),(48,53199082463666751791022216),(66,990894734506721437),(81,1094496220117393614),(88,6899870507521614798998),(89,968376736504078399),(100,1094503917570736158),(106,4501419935183594037259),(110,222849156487367541195838406662),(125,2914864812663677116442),(132,990895282853224588),(133,1058466322915647630),(137,133605361148074),(138,102816619372607),(139,101712409255968),(141,355801964828868625),(142,279240771163602958),(143,279240771163570190),(144,279240221072211982),(145,85772108693537),(146,601708682971479263127449272524),(147,118209916428351),(154,837755302798901281),(155,126456320352314),(157,117655663566870),(165,824246153520562321),(167,8928913262140654485537),(176,34456821090472030252384262),(177,73450656103665879947215002),(178,14905419600110310195234),(187,2231312664358993809855627514888206),(189,8928922273740036653089),(192,563014832191529019),(193,4353895520541424107599),(194,10847144912192706764806),(200,1035929081647317160),(201,8486322025807343861928),(202,1040455770481934478),(203,1040451924875927702),(215,549504033309048879),(217,1089938187684266046),(219,134156727836850),(220,4280162589091381600311),(228,8486470661088258408598),(232,1058470170803519662),(238,36558171682005433899783182154179158156),(241,4612095878432226017311),(242,34088149114895),(245,9002857885867424538772),(250,100067437764751),(257,14905419600110645796898),(259,6715263395265505517600),(261,128655075237994),(271,34458075451054643992690728),(272,133601266884638),(285,101707979948049),(288,113813010899089),(290,133054732345422),(294,102265185591326),(295,564567458777234886729130999944),(306,103916131229862),(312,644048833655029782),(315,67078129041470),(316,14905419602859089215513),(318,18278913378617434190195930382331019295),(324,1026938926433665174),(325,86871888756769),(328,549472143847866410),(329,16242098295),(330,100615380738087),(331,549471593488007194),(342,547232368480420023590592848008),(343,133605830910135),(346,103366643851418),(354,12685099164),(355,7969714099905612644415),(361,11677450286),(362,842269348257308817),(363,409860003831472142),(366,355810211166109718),(367,562999985160208413),(383,927784407950286880),(384,122408203798455938494070850),(390,85770228736031),(393,1035941176207663182),(396,517963990832963654),(397,32439351377949),(403,62126433886240),(409,963872585039945786),(413,114910240563337),(414,1094503917571219657),(415,55616786528941771532173456),(419,2332724720236450689190755142156294),(422,12175328519691929477130),(431,118209782366374),(435,4624934146120503018517854132838545),(438,1067478470241165512),(440,133603280773277),(442,968374537145278527),(445,68723436617760),(446,1035907086716551217),(447,495439944778072078),(448,495439944778039310),(449,495439394686681102),(450,15772459210),(451,1094503364862263450),(452,128656685785167),(459,1053929182612791326),(463,15368904759),(464,1026937277300465809),(468,819738699226382368),(470,2028466291749516060052333485178886),(471,133605831172274),(484,12550840477),(487,15638077608),(489,4612235524110098858013),(496,963870386419859479),(497,69520097636323618739052558),(498,16241320050),(500,531473140380483654),(501,531473140380483606),(502,531473140380385302),(503,531472590289027094),(505,1031424380426772503),(511,517964540790104138),(512,55617339760076063580045335),(514,102816619479199),(523,70730204155700336661086238),(524,4501419935184131153951),(525,4612235521359708913693),(526,1040434330542137503),(527,100616455323807),(528,698092029250625550),(529,549489738181591066),(530,549489187821797402),(533,977399330868134008),(543,1026942225773822109),(548,517974437468495934),(549,8966171583096624423118),(550,4611965271843002359833),(551,126457662595150),(552,70730683838633239379574991),(553,986391685037818015),(554,932347937874485393),(555,16241836151),(557,8080642293664194969750),(559,126456051982448),(562,127008761110697),(564,508965585724760078),(568,194620672491619),(569,194621209362531),(570,129207784399023),(572,15705358563),(573,16242229475),(574,16242262243),(582,842266592967852064),(583,1094477526070509727),(584,4058752127206894788655),(587,981870490875019297),(594,37783433413512129942093881),(595,309521886523491368485767315504),(596,15638249640),(597,15638003880),(599,824256599015235647),(600,127008761110703),(603,995364245313847356),(604,10603716638),(605,68723436568618),(608,981871590655082529),(616,85772107784223),(617,15906717868),(618,15906472108),(630,133605428519071),(631,563012079787958289),(635,463901001410535438),(642,128656685858927),(646,17594266599438),(647,15436013680),(649,16443654324),(650,16443408564),(655,126451824091248),(661,8117288054694379421836),(662,68727396483131),(663,112162065580173),(665,15705161839),(676,563016477834666016),(683,8634058125027982229646),(686,601675433452665210669491478566),(688,120960977158295),(690,927828394321231905),(691,1040456873080971421),(692,125358889861273),(693,96768768655375),(694,1823994135250550790),(695,1058448728716075159),(696,73448811145479500027363354),(697,14698537165),(698,4612235490020875804698),(699,3186983),(700,12617998506),(701,563014832325771326),(702,4612194984015260246045),(703,563016481593212990),(704,968374535870169230),(705,3210089283434741751825),(706,16443482301),(707,133605428519099),(708,824246703410585742),(709,101708986810416),(710,265729972281516054),(712,8412710679451136041097),(713,1040432681274695831),(714,391843406298734618),(715,599233708037462934546846965791),(716,414381198463688735),(718,70730683775565250262589585),(719,396364600662482975),(720,63229100089406),(722,67078129041467),(724,8375353294700285845542),(727,69822218379288214858334240),(728,83572548304929),(730,549499633517707319),(745,63229301415995),(770,563014832191529022),(784,64878568890427),(788,562982392370028573),(790,279240771163602966),(798,8375591992078008942699),(801,531483586009358398),(804,15638143153),(805,11677859903),(807,118208238706841),(812,3357573164031870754841),(824,12483674158),(844,414381198463688730),(855,103366643671197),(856,1035948325248549047),(870,7969961801733878521992),(895,1094495120471548102),(896,1053963273782280396),(897,15436726383),(898,1035906536960811024),(899,534853269544185811960295751823),(900,113813011112078),(901,1089995918286594247),(902,15436464239),(903,118761685950647),(904,698125018559299658),(905,409860003831472150),(906,12617998487),(907,986402131606118542),(908,1058459725644292241),(909,563014831990071358),(910,83015275634702),(911,972895731106586825),(912,1094503917638443206),(913,1026940026482163865),(914,544999334170386520),(915,12215238719),(916,100617193644201),(917,1089990964510834750),(918,563014831788646462),(919,8966153550553756844182),(920,4612167954171159003215),(921,549504033309384766),(922,1089955232127795233),(923,64878568759355),(924,1058466873409683663),(925,85771570913305),(926,1094495670428688586),(927,8523422700980246069390),(928,8412692695292820635790),(929,133603012305049),(930,8523418188582915293334),(931,8966158066798841749654),(932,15436914807),(933,1058448728514674830),(934,127005942538415),(935,517946946456313882),(936,1094478076094898346),(937,702595630488739872),(938,85769423659067),(939,113810192195729),(940,65892212958506342685278240),(941,133603280773279),(942,8670739917045080899614),(943,414381199000559647),(944,62871669612204502599975048),(945,100617260548135),(946,129207314800799),(947,128657491705979),(948,12483739711),(949,788217906391629969),(950,15435948139),(951,15436791927),(952,120960977617055),(953,391843406298734606),(954,111611974123661),(955,12215115830),(956,14362787959),(957,15436529783),(958,8966158060200966676649),(959,70730646769417284110114830),(960,12483674175),(961,113812742217870),(962,96217938968721),(963,126457998663854),(964,265729972281491478),(965,16443408569),(966,4169459590705384341542),(967,36574359983911165934223398),(968,4464643552723061112888),(969,25840603807761),(970,562984042241654816),(971,7490080713748104462364),(972,1044962122311065775),(973,118208171548814),(974,549505682375499838),(975,932341340871843994),(976,119309226336310),(977,32989308649504),(978,8966176092744169742548),(979,1094498966547349654),(980,14631256187),(981,86871888822305),(982,1058470170937868475),(983,1026942225773895887),(984,1040449725382910154),(985,133048424054846),(986,4501523518525920698394),(987,125358554357967),(988,549504032906731582),(989,7600743172038122463310),(990,98416962281626),(991,4501523500931586908186),(992,14362312823),(993,113261912449102),(994,563012079788089376),(995,1040432131183337622),(996,932341891634380959),(997,563016481593065532),(998,963869287847886934),(999,98967590600828),(1000,117660227395642),(1001,117658348347422),(1002,119309226680439),(1003,100066162303006),(1004,113260301770782),(1005,103366643802285),(1006,792727002435534894),(1007,87971601793177),(1008,102815075917977),(1009,133606032556210),(1010,16309330098),(1011,986391133402873998),(1012,120411020517526),(1013,8670811988390934077609),(1014,2287661995112265916430),(1015,932341340804694166),(1016,118208238706842),(1017,1094504467595583658),(1018,5866749241205663326232),(1019,120410952958111),(1020,1094503917571162290),(1022,4353827965996921970713),(1023,7674777888649368551568),(1024,4353827965996116664345),(1025,8966176092744169619654),(1026,4612208499212188868637),(1027,128653464559646),(1028,1040432130981970062),(1029,1053955573106466846),(1030,10469482555),(1031,914291202865094670),(1032,1089992616127119393),(1033,1040434330542137494),(1034,134706080940236),(1035,69823878640316744065187990),(1036,87971601801358),(1037,8929061869933241499680),(1038,8523219982912189857824),(1039,8929278060856559296542),(1040,644048833722179606),(1041,355810761995763743),(1043,14430150809),(1044,15705358447),(1045,133056343752823),(1046,102816686727318),(1047,102816686727321),(1048,15704899695),(1049,129206173802669),(1050,1094493471136932041),(1051,562984042040131613),(1052,1053945129088696474),(1053,66528238821401),(1054,101713214660640),(1055,12416630957),(1056,4612235521361185693788),(1057,33248374904214966652682271),(1058,37783433377478385053810730),(1059,102816753819802),(1060,247607957051759260403119505414),(1061,1049405241550602296),(1062,86869271273502),(1063,102816283836477),(1064,128649974456375),(1065,7637866377304058322998),(1066,1035945575932575886),(1067,563012083009683516),(1068,37783433413511580656222258),(1069,299617156619161784526542594073),(1070,1053944579131490446),(1071,97310940299296),(1072,103908010033184),(1073,7969714102104837243016),(1074,10201014327),(1075,517972787932512298),(1076,133603280773274),(1077,990912328639144095),(1078,4464643554371321651225),(1079,599232802376341099175820443793),(1080,66524144861216),(1081,279255616248348701),(1082,30789479899153),(1083,1058448728581857422),(1084,517946396499173414),(1085,36876591447815424003498039),(1086,120410953302203),(1087,116009215451290),(1088,120960977617083),(1089,103915594293390),(1090,96218677321870),(1091,127008761389254),(1092,7785332210516859183202),(1093,6604465837232668205094),(1094,103908009967648),(1095,549504033309188158),(1096,1058466323049865370),(1097,6899884008967600799776),(1099,11678122033),(1100,9664077871),(1101,133052584837169),(1102,133605160050847),(1103,1103448437078949944),(1104,129207382008015),(1105,14765744330),(1107,8412683686994054316182),(1108,1035946125889749142),(1109,16242024571),(1110,118210788810902),(1112,3837386685927263756335),(1115,129207314825421),(1116,4464643554372999766072),(1117,8412710711340798935190),(1118,936862535503962271),(1119,114909636640910),(1121,118211594494102),(1122,99517681959056),(1123,125358889951436),(1124,118761685475478),(1125,37783433413511580656353362),(1126,12416557208),(1127,120410617782426),(1128,8412701705241391390923),(1129,1026942225236975816),(1130,125359158419656),(1131,12215058489),(1134,128657021952174),(1135,121506706440334),(1137,8375371309099063795786),(1138,133605092802743),(1139,120410080493719),(1140,8560329705972183711912),(1141,126456253759655),(1142,1035928531555958934),(1143,1035928531287408799),(1150,1094477526070509718),(1153,1094477526070542490),(1154,1103450636370542652),(1158,126458401571015),(1161,1053941280395296874),(1162,73145768015836494453735452),(1165,1094495120471548054),(1167,1094498968963555482),(1168,32438814482449),(1169,12550660249),(1170,1058466322915647686),(1171,65893172346856601891029021),(1172,391847254522282009),(1173,1094498968359362743),(1174,133056142303399),(1175,101167352160409),(1176,129207784677578),(1177,1058449279075868826),(1178,8634067138824709456076),(1179,986391685037965471),(1180,563009333156601885),(1181,8670992143371883397274),(1182,71032767710572707816292511),(1183,563012083009732682),(1184,62871485144761566481203340),(1186,68723436552224),(1188,481939042305957930),(1189,134702725243050),(1190,2914864804417272758289),(1192,1040449725517127830),(1193,1094503917571113162),(1194,133605831123122),(1196,788217356233130129),(1197,1099011914909311159),(1198,986376289995956366),(1199,69823399119559065651757167),(1201,1094503914618085530),(1203,129206173704365),(1204,126455716888743),(1205,113812809629815),(1206,3800425643785434161174),(1207,5718882510104550432793),(1208,4612231017210057261081),(1210,87971601817753),(1211,133605160050871),(1212,544997684231815238),(1214,36876591452328370553708631),(1215,118761685926067),(1217,87421510402081),(1218,8560329705974331457736),(1219,1040432130981740587),(1221,1094477526137757862),(1222,544997684231733273),(1223,12416393279),(1224,1040450275608510671),(1225,544999332425162777),(1226,87421510426774),(1228,508936997617008665),(1229,8486475169637500305608),(1230,8486466158589753508040),(1232,1058466323251216591),(1233,118209178165311),(1234,806192165813674015),(1235,73752592536779443454320793),(1238,118210788794518),(1239,1058470171944542412),(1241,14161477815),(1242,1040455771153162409),(1244,133605831114962),(1245,4612194984015730270287),(1246,460569009612024922585177374778),(1247,846779545021571226),(1248,113261912383542),(1249,8707921672962785788108),(1251,68723436617776),(1252,4353683833214512390166),(1256,8634058125577939419334),(1257,102816216899757),(1258,1058448728716075162),(1259,4612167953620597465117),(1260,8375384821547146109007),(1264,127008090284233),(1265,95668317429823),(1266,1094503917571096746),(1267,101167352135839),(1268,133603012305055),(1269,3210012722241076453390),(1270,1094501717474140319),(1271,8375371313497647243346),(1274,810743601982406719),(1275,563017031415988253),(1276,563017031415980061),(1277,563016481593057309),(1279,100616052662426),(1281,1026942225773961431),(1282,128657693171867),(1284,101708986712096),(1287,972895731106177177),(1288,8375371313497579864114),(1290,563016481593196636),(1291,14497276102),(1292,1089999768255258822),(1293,8117414171977224265882),(1294,824258249557745814),(1295,8966176092744169717970),(1296,1094504467595583690),(1297,972895730301067417),(1298,120960977617053),(1300,1094495670428696791),(1303,133605831098555),(1304,127008761258150),(1305,16443408573),(1307,120960977658043),(1308,133603213525146),(1309,1094498966815826071),(1311,15772377293),(1312,932346290217803935),(1314,65288746582760457151651976),(1315,837769594638655542),(1316,972878685320454280),(1317,101708986810400),(1318,601709892008019875145216278732),(1319,102816619479190),(1320,65288746528717261354746001),(1321,6457126115804482863136),(1322,133605831172279),(1323,8412701699742960402574),(1324,1094478076094898330),(1326,16376553698),(1327,1089956879851757596),(1328,129207784661197),(1329,1044962122311327951),(1330,932333094467485841),(1331,134156727582907),(1332,1058466323519676623),(1333,120960977592525),(1335,1103511116020572345),(1336,127008090284239),(1337,129207784661199),(1338,8412701696994047139994),(1340,118761685901513),(1341,1040445877025063113),(1342,1026938926232305817),(1343,544969643799273504),(1344,1026942225639629000),(1346,133605361270971),(1348,1058460275534569670),(1352,15705260155),(1353,1103498469220696214),(1354,73145841820828837337333790),(1355,563016478035976224),(1356,6604483882421463040082),(1357,133605428519069),(1358,127008761372879),(1359,127008023109787),(1361,128655075172406),(1362,517963990832963606),(1363,14315123789751940145186),(1364,122407096840658888262115334),(1365,125359158263965),(1366,102816485294234),(1367,819754099772031030),(1369,1094503917571219669),(1370,1035927981598785678),(1371,1044962122311000233),(1372,124807925784691),(1373,12214255646),(1374,87421711761550),(1375,102815008792718),(1377,8634058125027915120782),(1378,8670987648019868377263),(1379,133605831172283),(1380,100066027577372),(1381,977328953398583327),(1382,1040428282691272873),(1383,66498447071048940483936400),(1385,409861653031788558),(1386,8523422699330979070151),(1387,783705504160907320),(1389,16242131067),(1390,69823878784448976383066262),(1391,6161707950666083065870),(1392,47757182110298662420856861),(1393,1094498968695120082),(1394,36876296263881447094837295),(1396,453136230334535913870138818642),(1397,279256165937053721),(1399,103915862720668),(1400,4353710854812276563990),(1401,846779544954421390),(1402,1058445978594369566),(1404,4243016880121228550169),(1405,1094498968963571890),(1406,6715326479746960982030),(1407,8966144560948835467414),(1408,1040432681274695830),(1410,6161743979463571816470),(1411,16443449524),(1412,1040455772025569454),(1413,129207784546474),(1416,927840490828922958),(1417,1040455773166624934),(1420,8523413693780991590574),(1423,125908511481958),(1424,1058470169796755610),(1425,508967234186854414),(1426,8523422703179806228630),(1428,120410684514446),(1429,7489927593561005318186),(1432,12349530278),(1433,16376553623),(1434,87971601784974),(1435,711647911263723535),(1437,2914864812663677116438),(1438,16242262139),(1439,842261101920100502),(1440,837756402579406875),(1441,986391134678106271),(1442,120407261962393),(1443,4612231017210325721117),(1444,56826413414915290053197854),(1445,810742502202261534),(1446,842272098311438490),(1447,563012083009675293),(1450,1094503367748239538),(1451,1067482319471222954),(1452,102815008735374),(1453,102815008759950),(1456,1040455773099507878),(1457,114910240571529),(1458,14698143897),(1459,1094503917571063974),(1460,1094503917638443174),(1461,102816753819818),(1462,101716571013289),(1463,32342566113845914739662862),(1464,12214329398),(1465,846779546430947482),(1466,842269349196808334),(1467,87421443293326),(1469,118208238706845),(1470,1094501167718318230),(1471,118210050654367),(1472,6899884020519520125071),(1474,1053962723422486682),(1475,119858981978175),(1476,118208171557006),(1477,12215115839),(1478,1491007),(1479,833262699832221838),(1480,1094478076094898333),(1481,819754099772031039),(1482,100066027626524),(1483,1058470170803527855),(1484,36876296268389995665547306),(1485,12214829119),(1487,133053121708095),(1488,121510666248348),(1490,120960977436859),(1491,120410080772283),(1492,134156727500955),(1493,119854217388122),(1495,644062579161038879),(1496,125358554357905),(1497,995405479415865374),(1498,1053944579802652841),(1499,65289410570967669760229521),(1500,990912328639144093),(1501,1035946675981107400),(1502,15638143144),(1503,7933045794488340832286),(1504,8523413685532976595112),(1505,71032915316044996990574763),(1506,1058472916629209118),(1507,15704481904),(1508,1058432781971808286),(1509,128104850071694),(1510,968376736504078478),(1511,1053962173465305230),(1512,102816686727327),(1513,8634098642579275219111),(1514,13825335403),(1515,126457662529583),(1516,125908444364911),(1517,65288783476248604570755208),(1518,7600878300365559554063),(1519,4501523517975896342554),(1520,770176012641493006),(1521,1035941172315086919),(1522,62126165450784),(1523,4501537039219601948703),(1524,133605830852786),(1525,1058466322848276625),(1526,833234654701289501),(1527,73450914556265487358607560),(1528,8670996655768945770638),(1529,103916131229846),(1530,100616052662429),(1531,133602945056927),(1532,70730646931632093518160014),(1533,515045623493308057539496787994),(1534,127008760987814),(1535,111611974221965),(1536,515044415822092257841722302606),(1537,126452159619177),(1538,101167351988383),(1539,96218006151313),(1540,4464621029225151324198),(1541,100616052662414),(1542,824246703410593945),(1543,8707921672960638042284),(1544,995364245246730300),(1545,129207784276138),(1547,98967590600824),(1549,481918149437243418),(1550,968375087236792473),(1551,1094498966815842487),(1552,8966171564952333508777),(1553,1026942225639727261),(1554,36573806464478319221088278),(1556,1089970077414260853),(1557,124806650757288),(1558,8412557571359201657000),(1559,36876591447820373215297586),(1560,133049028092016),(1561,981870489063325789),(1562,819723859510845494),(1563,129205234262191),(1564,1099011914909573335),(1565,544759811656337896240399081514),(1566,990912328102273181),(1568,9002956961759147999262),(1569,102816283967639),(1570,8486430102296889712670),(1571,842260002139488286),(1572,129207784317098),(1573,1040432131183337627),(1574,37783396492999086157029405),(1575,4464630029828476837910),(1576,118209849516210),(1577,103366643867802),(1578,1040432681274720431),(1579,1040418382992457758),(1580,1040418383730794526),(1581,8523364137141049614495),(1582,100063813394486),(1583,8375664084311025746090),(1584,126458199982199),(1585,549472143847800858),(1586,128658296397871),(1588,981870484633411611),(1589,481917598943272974),(1591,463918595744325646),(1592,963853886832238615),(1593,517946396499173398),(1594,711654509138894875),(1596,7896044219949998620695),(1597,963870386016215063),(1598,1035926881885814886),(1599,1035927977906790439),(1601,134156727763095),(1602,4058639521273291726862),(1603,391843957598109727),(1604,549472143847866394),(1606,8966176069101918019757),(1607,16443449529),(1608,68613513974664914764382374),(1609,279256166004154393),(1610,32989040074777),(1611,134156727550135),(1612,544997681010171936),(1613,1294399),(1615,4501275802401721540637),(1616,1053900590880849968),(1617,128656685785135),(1618,101716705263788),(1619,62870562861605474578579596),(1620,1035914785915191329),(1621,1099011913835569335),(1622,14497276083),(1625,8744693534779314937998),(1626,788225053955334286),(1627,644064778452729887),(1628,842269349196734606),(1629,824254950418817166),(1631,32989107322927),(1632,5276264235127957438502),(1633,1089970077414260850),(1634,1053962173397557326),(1635,13825335343),(1636,100065222270992),(1637,6715119293819445829658),(1639,10469900349),(1640,981870488190181403),(1641,4612230988070851444765),(1643,819741997626818590),(1645,3209999211442194341917),(1646,711631420401696798),(1647,837768498281513083),(1648,127005942538409),(1649,453131393155247674991562719246),(1650,100066028085276),(1651,8043744286519219970071),(1652,100063813263414),(1653,133605897912431),(1654,12483256432),(1655,66498483964537087903039633),(1657,133054732361806),(1658,4612095878432226009117),(1660,14630740080),(1662,6973711525362110013470),(1664,113261912113209),(1665,819754099772031033),(1667,126454441369630),(1668,544750745893543643508466991252),(1669,1026919682966642856),(1670,1089971175985963038),(1671,126456051982451),(1672,15704998011),(1673,119858982215770),(1674,128657491189880),(1675,128655343722619),(1676,1089995916742942889),(1677,1053944574902657067),(1678,12214829175),(1679,128653464657950),(1680,7600896314764337471503),(1681,1089973375009251358),(1682,16241868923),(1683,102266796171322),(1684,119856432111632),(1685,1035947769452257382),(1686,117661569572942),(1687,7986872375),(1688,12214788208),(1689,981886985562972214),(1690,98967590600816),(1691,981883686357368922),(1692,963869287847886967),(1693,119861129699418),(1694,117658214129692),(1695,14362271856),(1696,8670987648569691291822),(1697,133605092688055),(1698,8523418197380820164758),(1699,1040455773166624918),(1700,126456320417850),(1701,16242229367),(1705,69518990556991509095972892),(1706,1053944575707963435),(1708,1035930730914758806),(1709,1035946124346056878),(1710,7986897008),(1711,133056342974576),(1712,118210050850999),(1713,1040450275608486038),(1714,4501487472134567878682),(1715,810742502201974899),(1716,810742502202245148),(1717,117655999504470),(1718,963857189662777374),(1720,126458199466096),(1722,120408805474463),(1723,1099011915513651410),(1724,355810211233259542),(1725,128654740144299),(1727,117657408823312),(1728,8486430117692468551751),(1730,8043618171438351753274),(1731,711654510547968025),(1732,1040455771018879144),(1734,684613671666475032),(1735,8255332464),(1736,16241352824),(1737,601709891971126388097375912136),(1738,5718846481307531468817),(1739,3947959048583220944927),(1740,680086977596620831),(1741,70730204065628346663690270),(1743,128658297176175),(1744,102262836715632),(1745,981871590654828571),(1746,968374535937318975),(1748,15436021871),(1749,120411020517559),(1750,116010759012502),(1751,56523849801488973494083598),(1753,118210050842790),(1754,56825306493165181198278796),(1755,102816619511962),(1756,1058448729051619482),(1757,119859250684016),(1758,62871558931738411075223692),(1760,14630740088),(1762,15704481912),(1763,118210050842687),(1765,1094496219580260511),(1766,1053968767246000158),(1767,16309305499),(1768,113257952690235),(1769,7600896314768699547663),(1770,8966144560948835704986),(1778,927825091356794911),(1780,68915671633582329186009230),(1793,134704738787513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c6618057171d 0x41c02e801f019a 0x118c5d8808b020a 0x186c09c85ff06ce) (w 0x824169817b0ed6 0x1bcc0a7820105c2 0x1cd440881330db2 0x19fc15586ae803f)) (q (w 0x15e37d89c705d2 0xb3c33f82d50c99 0x301c169414f8596 0x1bcc14080570412) (w 0x17fc0a781330df2 0x186c0a385bd0286 0x7e00f85e1027a 0x321202bc2cf04ed))) (q (q (w 0x2f94379414f807a 0xb5615e832682f7 0x7fc261892d0721 0x15a170c1c10086) (w 0xcc4492432789ba 0xa41c14337866e 0x13260a68b3e898b 0x310a35bc8470519)) (q (w 0xec41f74735845e 0x209656183928ff7 0x225607880771709 0x15c21c0c3990701) (w 0x36e423c4571886e 0x63403b80731256 0x10f416448a59316 0x22ce0e08ab4915f)))) (q (q (q (w 0x293a45ac46d1291 0x7346db48c18316 0x127a46cc0ef18a6 0x36945c648db831a) (w 0x14fe29f827691c3 0x23c60e981d900d1 0x18b2479c4370f69 0x3ec16948f58f56)) (q (w 0x23e61a4842491ef 0xea47dc6990cf9 0x1f2444b403b843a 0xd145ef47c98402) (w 0x2406158874e91ff 0xf8a483c3110705 0xffc33943e38efe 0x14f413b477f8cfe))) (q (q (w 0x242641081fc8a7b 0x9da393c72705a5 0x1ba2485c2cb0a82 0x34b413b490f9a56) (w 0x12360e0848c9223 0x245e29984770e05 0xe0a0dec1bd1969 0x9da1f3c12107ce)) (q (w 0x14e45f349199936 0x250e3bc8276923b 0x4724a3c44519dd 0x5b410b49498052) (w 0x14dc13b494f82d2 0xe441a78ad492af 0x24924b0c3a1071e 0x9da4b2c30f063e))))) (q (q (q (q (w 0x138413b497389ae 0x2606067842292f7 0x5ca4c4c1c50545 0x21224cbc2c1057e) (w 0x306c00b80070362 0x5e165862d023a 0x4120d8c07513a9 0xeb41f4436f86de)) (q (w 0xe441988a80875b 0x31ac3754849871e 0x26a608e8618933f 0x43c64d813910e5) (w 0x34d4121826690e7 0x26ae0c386d5185a 0x326c09c8bed04cd 0x1bdc14d80eb0c32))) (q (q (w 0xa6e4d582c10bfa 0x1bcc37b88290af5 0x1e142dd49b19abe 0x17f409c81450c32) (w 0x1a8c5b786c4936f 0x1fbc35a802911b2 0x26c464d80b30262 0x240c23d84c30dd6)) (q (w 0x26ac0ed81cd0536 0x314c14dc18d0dc6 0x6ec151807911b3 0x30c44fb49ab8536) (w 0x1bdc1238a670dea 0x33e421b882d0bfa 0x26ac69a80f10d8a 0x17f414d86f7030e)))) (q (q (q (w 0x34d214dc8d901ca 0x90c0fc8b6d03a6 0xa6e14d8a4e91b3 0x26ae14182851a69) (w 0x37a24d8c0a70535 0x326c04786d51042 0x177c4d88619027a 0x20864d5829b04c2)) (q (w 0x326c09e896f108d 0xd7c05386b50c32 0xa6c12f82611042 0xa8a410c9ab0bbe) (w 0x97c41081bb11b2 0xa6a12fc29b04c2 0x11e449548218e6a 0x7044c5818d00ee))) (q (q (w 0x97c452829a91b3 0x1bac29e86f2914b 0x164c414453d914a 0x97e14d825f0a7a) (w 0x97a29ec1c11041 0x1ad4290853d1936 0x2294379829b0156 0x19a12fc29b014e)) (q (w 0x23ea14dc3670b22 0x10cc21e86c50792 0x2244a3856908d6 0xa6c10a82131a6a) (w 0xe8c1208043068a 0x4e42dd85df0bfa 0x1b54099813f027a 0x36c423867c8537)))))) (q (q (q (q (q (w 0x10f400786c517b6 0x251c2b4846b1556 0x4e414d85fd0112 0x1e7c1d186191a6a) (w 0x1b0426c85a48537 0x2ccc408877f07fe 0x2c42382470f52 0x29140628bdb0ef6)) (q (w 0x10f4007831f063a 0x15a423584331556 0xd140b98089128e 0xe8c02183910482) (w 0x3c013806286cf 0x8f403f453d86ca 0x2dc0f54591818e 0x35dc17082c50b22))) (q (q (w 0xe441ad88270652 0x9c05bc0630086 0xc3c1ec83db02e6 0x14f426a88d511a6) (w 0x10c12083651092 0x7ae14d83670746 0xec403f822d003d 0x24bc3ea83e90756)) (q (w 0x18c06080bd0172 0x1c5c1b481730982 0xff420685690016 0xa6c1b381eb08d6) (w 0xe4418882410f3e 0x31a0f5c3a30086 0x1c640e0856916d6 0x201c09c85fa8537)))) (q (q (q (w 0x1f5413b42c589ae 0x2a4420683290f8e 0x28145e7846b058a 0x1e403689b70536) (w 0x326c079807302e6 0xe8c02183910482 0xb862b4846a858b 0x18421b3c429069e)) (q (w 0xfa618c83ed19ce 0x7a214c2750d01 0x1f5428183e987d2 0x8fc125892f00f6) (w 0x84031810d0182 0x116420685690016 0x10c1c8831107fa 0x2241d1824106ce))) (q (q (w 0x3e46de8aaa8113 0x5cc044846b01f3 0x7ac59a8367058a 0x22602182410746) (w 0x3cc039806d0535 0x11ac502817301f2 0x3e61d180430482 0x16540f5c8710c39)) (q (w 0xb163d082768537 0x5cc49787d50536 0x2a44031800b0182 0x10342b4835106d2) (w 0x10c12080cf01f2 0x3e664d80890746 0x7aa14dc7d50589 0x24bc0f5c29b0b3e))))) (q (q (q (q (w 0x18c00580c102e6 0x15a41a883691522 0xc4412083fd081a 0x2241d180430722) (w 0x201c13b429b9936 0xf6c05b42c59936 0x111c01388d307b2 0x2de1b280430a7a)) (q (w 0x2aac0078a0917b5 0xd940b984d5016e 0x90407c829b08d6 0x85410980890746) (w 0x2352044cc9b0402 0x15a4235843d0a7a 0x22205bc3a3069e 0x10c10980b7166a))) (q (q (w 0xff40f540898482 0x4e42f540b79936 0x3e61fe859f016e 0x7a46aa857b0b2d) (w 0x325c135829302ea 0x4342bc8d9b01f2 0x74c05c80c1017a 0x329c03183110396)) (q (w 0x20c454882010722 0x145420683a30016 0x326c1698411129e 0x7d424e83e28173) (w 0x3e60148201013a 0x7ae548829304ed 0x8cc14dcadf04d9 0x30c0d0828703d6)))) (q (q (q (w 0x326c324820101f2 0xf8a0f5c029081a 0x140c0fa847d093e 0x1bc05f807104ce) (w 0x8042bc80f903d6 0xa420885150c92 0x204072894681f3 0x3e40e982c30592)) (q (w 0xe2c6bd80590ad2 0x326c41882d30172 0x2a041a88369129e 0x1d5c04484130ad2) (w 0x17d42cc85ec8173 0x13043ac40f98bce 0x1caa0f5cc9b0ce6 0x33d433e41f59936))) (q (q (w 0x186437b85fd0d8a 0x74c2bc81f509ba 0xa4c2978ca70396 0xf6441383291aee) (w 0xd6c55588d3061e 0x326c169846b06ca 0x3340ea8ca48397 0x2e84007808100c6)) (q (w 0x1d5c044838b0396 0x72e1d180b908d6 0x314652809d107d 0x20422341d5819a) (w 0xe4402c81d507b6 0x2e423583650396 0x108a05cc0890746 0x3e60f580f901a6))))))) (q (q (q (q (q (q (w 0x2740ea806f0535 0x263c652883f05a6 0x3c0318a490052 0x20c421e88d50a5e) (w 0xd541a7856908d6 0x22410083a30172 0x72e03c84308173 0x25a404e878704da)) (q (w 0x292418f8ca5107e 0x164451845911aa 0x2241d1838f071a 0x20c456f41eb8172) (w 0x329441f896704da 0x754035806f0196 0x756169820108b2 0x10341fe83e9016d))) (q (q (w 0x11dc56d82931a32 0x329426981990932 0x24341bb81d7042e 0x10342b486490016) (w 0xc4464d81d508d6 0xa4020805900aa 0x8041d1838f071a 0x1560f580b90112)) (q (w 0x19f2044c1390c01 0x12ea05bc6c501b6 0xa427b40b9835a 0x75e29185a483ab) (w 0x12720f5c4031001 0x6bc16941f5831e 0xd9e04c83ee8537 0xdfa16dc2db0971)))) (q (q (q (w 0x23745c2437f89b6 0x5545db43e381e2 0x15542ac827c87d3 0x7ec0cc874a84fb) (w 0x3ac3b541998382 0x40e07281028847 0x15542ac84211b5d 0xa0c69b44218412)) (q (w 0x128c2484447850a 0x12762ac811e8923 0x127e141822304cd 0x1782297c70d04ed) (w 0x1fea29ec5e50a6a 0x82437b4591862a 0x165e191800a8b27 0x9da2ccc1c10985))) (q (q (w 0x146439946498a2e 0x19e429d86e88e2f 0x1cae38182768e33 0xc3a3acc54704ed) (w 0x1dfe1d383a30d3a 0x1fee0cd884702e5 0x482400c18d16c1 0x1e7a16dc10f05b6)) (q (w 0x18e2408c0451032 0x206625c82cb01d6 0x2d32410c0a70c6d 0x314c1178bf313c6) (w 0xb2c31c88210256 0xb3425c88190c6e 0x1ddc25c4639859e 0x26043f74819859a))))) (q (q (q (q (w 0x22f41a28559014e 0x212607587ee9043 0x1fbc42480ed0ce5 0x2084452c0a70596) (w 0x11405388be9043 0x18e425c88191042 0x208421b88a49043 0x208631c84b91032)) (q (w 0x229640c80a70971 0x4bc0a68b590bd9 0x1141658821114a 0x1a0a410c6390972) (w 0x208405382cb1092 0x208631c84b91032 0x12e416580eb0cdd 0x212625c81311042))) (q (q (w 0xb2c3378b810c71 0x3ac117826d1042 0xb2c410866f1092 0x206405388190972) (w 0x43c64d46398972 0xd8c1c846398c72 0x2d0464443638726 0x2066047858c8727)) (q (w 0x9da200c4010c59 0xc8c47248218c72 0x325c3fd826c9093 0x240c0e682311666) (w 0x2296655807b14b2 0x307a3cec5390f39 0x1a9c22784a30b52 0x5d434f87030d46)))) (q (q (q (w 0x32ac23b88dc889f 0x98411887c712b6 0x1d1c1fd8910917b 0x13741f188dd198a) (w 0x18e411887c705a6 0x76c3f948bf8d46 0x5cc45f81bf191a 0x66c22788bd048e)) (q (w 0x1c52227c69d04c2 0x183245ec735039a 0x29c3a188bf9bca 0x2364169820905da) (w 0x1a8c31c82ab0e6a 0x1c54118844f04ce 0x113e118844f04ce 0x18e40538c930c19))) (q (q (w 0xa142e887150556 0x90c39a81cd1622 0x23f44c5826f0e2a 0x1f4c302444f889e) (w 0x1f8e61587e291cb 0x8c448181cd0ff6 0x155a47dc2430336 0x220c39787f9092a)) (q (w 0x66c1238c2b09f6 0xc2413688fb01e2 0x99c24188a50f16 0x1c1c23544fb8462) (w 0xf5427d82eb0266 0x23ec2c2806d0f16 0x91c146826f0556 0x99c0cd8483114a)))))) (q (q (q (q (q (w 0x209227dc23104da 0x1cbc67584951982 0x323407881ad05a6 0x13ec52c87510fb6) (w 0x120c45282471856 0x9b4133819b02ea 0x8c41338c1f0462 0x12fc660885489f7)) (q (w 0x62c16981c519d6 0x2ac4c588d902ea 0x22f46158735035a 0x28ec24188a50496) (w 0x11a2abc4fb0e2a 0x12fc42a899d0746 0x9da383c1c508ee 0x4cc08f82210fa6))) (q (q (w 0x10c0148a91159e 0xc243838de90382 0x161428a8587060a 0x92c5a6855704c2) (w 0x1cc053806b117a 0x120c05588a50e6a 0x13ec04787151476 0x113e1188639089e)) (q (w 0x99c13688fb14b1 0xf421044fb8462 0xe8c1d989348843 0x236413343b39762) (w 0x1c1e49486168aaf 0x26242ab82471149 0x5b43688b3d0ea2 0x2a441e28caa8e5f)))) (q (q (q (w 0x1cbe59e872f0496 0x240a452c29d1071 0x2a4459e88a501e2 0x373c6258478914b) (w 0x177247dc8a5167a 0x9bc14286171926 0x6ec46c8913014e 0x229447d84fb1206)) (q (w 0x1cbc59e85590556 0x29c38386b2914b 0xa1447e835f0bba 0x6ec2ab8913030e) (w 0x33c3a8872f0ab2 0x155e59e88a514b2 0x6b42aa8843089d 0x1d4438a88fd02ea))) (q (q (w 0x22942ac855705a6 0x3ac30b4557967a 0x2cf44528a590aae 0x1cd445e81c48aaf) (w 0x1dc4958479031a 0x2cf44c58267167a 0x1c1e3f181728d67 0x17940538c931a3d)) (q (w 0x90c0e68707050a 0x156439a87150556 0x9bc2ab8537167a 0x3c454845578d66) (w 0x344459e855709f6 0xefc6a284788aaf 0x82468d46b395f6 0x17745a28d1e8e0f))))) (q (q (q (q (w 0x3bc21188388e5f 0x4e40a2861f0b82 0x10f42c344238266 0x2cf421186030fc7) (w 0x2cf2211ca911a22 0x1f8e5488d110fc6 0x17ec09c81430e5d 0x4cc21185370fc6)) (q (w 0xde41c444239522 0x10ae203842a8713 0x24ba397c3a50efd 0x37c0a5477f8506) (w 0x1f8e0ac89468297 0x1fb20a7c4e9029d 0x136c1c047ed8596 0x1e3e26c878e8703))) (q (q (w 0x152421c51710b1 0xb3c3c6405582b6 0x21664b686388f1b 0x2dfa452cc250c71) (w 0x148429f48bd8266 0x105e25c84168a7f 0x1d4a103c2cf040d 0x138448e4753859e)) (q (w 0x16be16585ae91f7 0x338a004c2d10011 0x14643c742d1859e 0x210e29a88428f1f) (w 0x7223c6c4dd0f19 0x70459041c98156 0x23ee29088fa91fb 0x3e22aec5270ab9)))) (q (q (q (w 0x165400540f9821e 0x2a440788d10921b 0x244e62e86629223 0x1bf42ac82751125) (w 0x244c4888d110846 0x244441c48938aae 0x17ea48ec1df1a22 0x156415f86ef19a6)) (q (w 0xa3c06e49298a6e 0x2a44347862f082a 0x26424e802b005a 0x34442ab89130846) (w 0x3d42ca88930a6e 0x24441528929169a 0x108c2ab89131a22 0x92c0db402b9126))) (q (q (w 0x344448882a51522 0x854484402d967a 0x108c01681730312 0xa940e686d10132) (w 0x155c48989110552 0x156448e82d31a22 0x224c29b802b0b72 0x2a441d78b3c8057)) (q (w 0x14c2015c02b08f2 0x1c8c377802d90ca 0x10b41ec812507fa 0x244c2a98911119e) (w 0x142457d84790fca 0x2c54883bf0a06 0x37659e85570056 0xff4391802d0df9)))))))) (q (q (q (q (q (q (q (w 0x233c21683d9024a 0x1f9448985531222 0x140c2848afb08f2 0xac0058a91077e) (w 0x37429b8b3d0aae 0x21ac2c285028057 0x347c6888937167a 0x2a441e28a910056)) (q (w 0x1514336402b967a 0x9d4303402d8d1e 0x3d60f28c8681bb 0x2bfa0f2c2010ad5) (w 0xdb41c743af81da 0x31143c7436d8e12 0x183c30e86190c2a 0x4cc08387aa8847))) (q (q (w 0x1516674865a893b 0x1a022abcd09020d 0x9da2b5c5cd0502 0x36c47c462f8a3a) (w 0x224e1e18a2e8e13 0x194a06ec0dd0c39 0x9d437a44298852 0x9da484c66511f3)) (q (w 0xacc64a49118056 0x186410885a6923b 0x24ae0aa86cc9253 0xbba391c7230d99) (w 0x9da497cc9b01ba 0x196433e49359a0e 0x186401e86a2928f 0x17b415e8682929f)))) (q (q (q (w 0x14e430f480d901a 0x139437349678c22 0x8d40db44e58d4e 0x13e410d87c6836f) (w 0x25a6278846d08f6 0x25b637b84d90dd1 0x25be32985410ccd 0x19da4c0ca470cd5)) (q (w 0xb4a4c4c6bf0a8e 0x2542ed499d8412 0x60e0c183eb0cc2 0xfae2f2853b0b99) (w 0xbaa4d8cdd10cdd 0x5bc66f49b7901a 0x17024e2c17102d6 0x180a4e5c5ad0a76))) (q (q (w 0x18724e6c5ed0a76 0x2b44e7c5c50502 0x276e1378267183a 0x2d2a3a8c1c50ea1) (w 0x186a4eec213042a 0x347c29a875d0226 0xa3c0ef861f12ce 0x30a4f1c24d13bf)) (q (w 0x1d4037829916da 0x66c127810693e3 0x184c0fe80e50102 0x1844ee800d00ce) (w 0x1864ee800d02ce 0x185c2b486cd11c9 0x39404089d50fc6 0x184c25c82c913e2))))) (q (q (q (q (w 0x93e006861f02ce 0x190c3088b2b174d 0x6b4527860d0fae 0x201c1cb804303ee) (w 0x1842bc87150c2e 0x4cc30c824f186e 0x18630f89e30972 0x1bc50a84330939)) (q (w 0x3941b882a50c36 0x187c1cb87ab0c3a 0x9cc44589d4849f 0x7e430380e502ea) (w 0x77c3ae87eb15ea 0x12d224ec28f0972 0x6b4449881f072e 0x185c30f80e50552))) (q (q (w 0x18546e682c117a6 0xafc4ef8cfd0312 0x95412c821b07c2 0x181c30a82730a4e) (w 0x12e40ba81870312 0x33f415f89dd093a 0x224c5b044b58b8a 0x1f4c1af87d68fd7)) (q (w 0x222e25c8276903f 0xa64021880b103e 0x127425a81f903fa 0xafc67e89dd13be) (w 0x93c24ec5c50f56 0x12d659e8276849f 0x24ca405c7d31115 0x1eac24e824f01ca)))) (q (q (q (w 0x20fc0c68934849f 0x2a5224ec7d90972 0x3c430884370ae2 0x95410d8b4d019e) (w 0x20bc30380dd0fae 0x18740218175093a 0x179c25c8cb903f2 0x2d2c4ef861f0376)) (q (w 0x310212ac2ab049e 0x10dc39887cb0756 0x215c2198c3a893b 0x184407882a9035a) (w 0x185c68f8397093a 0x187430c861f0556 0x2a522b8c7d90c1a 0x184403d84370a06))) (q (q (w 0xaac2b889d501e2 0x30022b8c61d0c3e 0x15c41d182410086 0x9540b6823f0496) (w 0x300212ac1330bce 0xe8c12080431972 0x2ffc01183588ae3 0xd7446a8ba48047)) (q (w 0x30dc3098069001e 0x1cc41d283588e63 0x8e61b85710046 0xaf421b88570c31) (w 0x187c61b86110c2e 0x179c12a8023174e 0x182011c133049e 0xa8a030c24f02d2)))))) (q (q (q (q (q (w 0x186c11585010c7a 0x187c2a68509109a 0x1f6430b8d1f072e 0x13d212ac61f057a) (w 0x343430d8535109a 0x11b410d82230456 0x9543ae8c130546 0x84c14781df0c3e)) (q (w 0x88e309805513ba 0x7c413287d704ed 0x127462341f18972 0xaa430b861f0c3a) (w 0x15430687d903e2 0x92c11f82ab0c26 0x186a0f8c9dd1a3e 0x275430f87cb1752))) (q (q (w 0x95421b8c4684ab 0x187c0f889d50c3a 0x88c155823f0496 0x93c2f3802313ba) (w 0x347c445402380c2 0x33f41e48b4883e3 0xb7a030c0610046 0x21245aa4223843a)) (q (w 0x341a127c2330786 0x93c3eb40c98192 0x49468340c98192 0x235421d84390816) (w 0x1f4c30980c90146 0x95611082770193 0x2b82132c4dd0a7d 0x179c30f8bb30866)))) (q (q (q (w 0xe5e30d86131556 0x127625c87330c31 0x12e45d98255072d 0xdf626c837c84ab) (w 0x19ea2a6c4a31161 0x326a30bc67d09ae 0x31d42f64127824e 0xd2434c463d81a6)) (q (w 0x31a431e86728d33 0xcae19583428c7b 0x10020dac1b50d41 0x4fc2d5473184de) (w 0x207e09f85b28ebb 0x22c062807707bd 0x16ec09f800887bf 0x18c436986911132))) (q (q (w 0x215e01e8ad28da7 0x1aac364883b0ba9 0x17f46a986008d57 0x186409c85fc9077) (w 0x2b2409c80dc9117 0xd241f3842491cb 0x150e01e8c9b0a86 0x24d630e84030b89)) (q (w 0x27766a58b7d0edd 0xaa4efc2810b85 0x312a115cb3d0456 0x11dc6e749e38466) (w 0xed420483f693e3 0x27ce1da8ae28813 0xcde5348337061d 0x27f615481bf0ff5))))) (q (q (q (q (w 0x124a500c91f1371 0x1862249c17d09ce 0x181a502c5bb027e 0xec43af475d8eba) (w 0x2acc19e830e8ebf 0xeec21f8a24867b 0x21fe06f887e940f 0x282601582351679)) (q (w 0x113a505c0db0849 0xc40044a0d86f2 0x16f6349861b0b7a 0x1ab21e5c3cb0189) (w 0x11fc35e86d712fa 0x1ba223fcadb0902 0x207c308448193f6 0x14be0ef852e8d5b))) (q (q (w 0xc62dd80310c31 0x207e2f1813d0c39 0x19f20e8c35103a1 0xf441e5497d86f6) (w 0x2b6c4ad89888797 0x175429c85e493f7 0x1cd414e88e69427 0x283459e8adb06aa)) (q (w 0x3c46db47358e2a 0x2856460847a91cf 0x5cc50a8a610f59 0x6fc1c28c5317e6) (w 0x2b6c1aa873511ce 0x2b6c0788a0d167a 0x1cd66928385941a 0xf142818a6f04cd)))) (q (q (q (w 0x1ea439a82330056 0xe143d44735870a 0x1dc0398890870b 0xe1639a83850f5b) (w 0x1cd659e82330055 0xffc2604385870a 0x2e841cb811d003e 0xa42b4846b0866)) (q (w 0xe4400588cd02b6 0xde431c816f0ffe 0x184c09c85f6872f 0xe9c1d28a7c87ff) (w 0x1ffe1ff87ab0516 0x24c441484510a65 0x1f4136892d04ee 0x26b464d801f0a2e))) (q (q (w 0x14e41fb88d30112 0x11ac05288d50982 0x10343ff830d07fe 0x10344bb81330f56) (w 0xc8435844518f56 0x11ac228831d1742 0x1ffc05289ad081a 0xcaa228c7ab0266)) (q (w 0xcae026818d0952 0xcac1c5884b0685 0x1d84281801f0a16 0x1c428d826d0862) (w 0x1bc036826f0f16 0x32c18680891742 0x3c528846b018a 0x4cc18183050826))))))) (q (q (q (q (q (q (w 0x1144005828b0f56 0x1fc067839680db 0x3e2195c8ed0ff2 0x31c137832b045e) (w 0x10c18789d107b6 0x1e0c1a288d306ca 0x23542198385071a 0x1dfc0b9806d08d6)) (q (w 0xffc3d5828b14a2 0x210a07cc4510266 0x24c4418432b8436 0x130a1a1c38b0086) (w 0x1946598831039e 0x24b429f83430f8e 0x7c1d8832b04da 0x2c64d83cd0e8e))) (q (q (w 0x1304044830d00aa 0x1dfc0b9846b11aa 0x1eac099828b14a2 0x1b407c832907fe) (w 0xd0c29f41cf88a2 0xec4195826d125a 0x11440058c9b003e 0xd0e260828b061a)) (q (w 0xd0c119874514b9 0xc3c28a8365071e 0x22407c8329039e 0x4cc23588d50efe) (w 0xffc3d5806d08a2 0x1a4060826681f3 0x8cc07c856906e6 0x15404e83a30266)))) (q (q (q (w 0x73e1ff87ab0516 0xcac03f882f01e5 0x1a41d880bd0182 0xdcc1e380890982) (w 0x1b42b4841111aa 0x1144005813301f2 0xc3402a809d0746 0x7c14587ab07fe)) (q (w 0xc6426040f3839e 0x73e005801f14d6 0x73c11987450f4d 0x1eac04e83110652) (w 0x1d0c50c8190839f 0x1a400680c10956 0x1e0c54483690086 0xff42b481cf071a))) (q (q (w 0x15407c806d01e6 0xffc3d58133013a 0x1b614583a308a2 0x136c044851b1231) (w 0x2392079c10f0bfa 0x3e63d5826f105e 0x17e20c8c6050bf5 0x135c26c85fb1aee)) (q (w 0x73e1ec83cd04ee 0x17b42b8826505a5 0x9962f886390ebe 0x2354539870b1249) (w 0x21042fd82650982 0x7c29a808914be 0x1541d184330266 0x13442fb828b061a))))) (q (q (q (q (w 0x2922132c5f10bce 0x3c0348027107e 0xe8c22c88d50876 0x15a2013c5f700aa) (w 0xe8c013846b14d6 0x2ef40fa40278bee 0x19400680430716 0x167a0fac36900d2)) (q (w 0x17e40fa838d0622 0x18e41fe85690e2e 0x17dc2f880550746 0x90414d41f58bd6) (w 0x2e840e7830f06ca 0x17d429c81f508d6 0x18e40998089004e 0x17dc145830d0746))) (q (q (w 0x1b42f5852909a2 0x222013c5f10bce 0x99429a846b03ea 0xc340368027003e) (w 0x4cc14584d10746 0x17e2013c5f10bce 0x137426c82d3031a 0x27545778932839f)) (q (w 0x17d43cb8a8483eb 0x99629a85390bfe 0xa6e10082090fb9 0xb4c194c209197d) (w 0xd0e0b488c48657 0x28021b2c0a51601 0x2b221b4cdcf078a 0x9a1b9c26f1366)))) (q (q (q (w 0x4cc09585e701e6 0xa9440682eb01e7 0x1e9c51985fd172a 0x17cc1de80771b9e) (w 0xdcc03e85010786 0xdcc29c860286e7 0xbaa1b9c3690bea 0x17f4079880d1592)) (q (w 0xb2c11980751b9e 0x17d411a85ed0a8e 0x14544f985f306d2 0xdcc283822d09fe) (w 0x12640d48bfc81e7 0xd040d584aa8353 0xd060538c9a8357 0x3d617780f50ee5))) (q (q (w 0x17e439982651399 0x3cc30285fb08ee 0x17d454289cc84cb 0x12fc08943738a72) (w 0x273429c85f506e6 0x99426d827701e6 0x13ea079c6030322 0x326c0758113814e)) (q (w 0x64616585ed172a 0x2ac1e1874707f5 0x14646728d3d0bf2 0x3ce300819101e6) (w 0x646175884f136d 0x2032079c0f30bf9 0x326a132c2ab054a 0x17c21b9cb9506ea)))))) (q (q (q (q (q (w 0x136426d85f914e2 0xfdc03d819086eb 0x32b462880ab04de 0x99438a88c88323) (w 0x2b244db82eb0556 0x64665683730322 0x26dc07a89230bcd 0x100c2e18ac90bd6)) (q (w 0x18041fe81910be6 0x17b440685ae84cb 0x73c2fc85e9149e 0x27413b84d909ba) (w 0x14d42fe851704ca 0x170c07985ff0c06 0xff40c885f30806 0x248c2f641cf8c02))) (q (q (w 0x170c0e782cb1936 0xff40c885f30806 0x20442f441918c02 0x136c26e85f1004e) (w 0x73e0c881330bfa 0x73c00583750bf9 0x22f43d541cf87fa 0x18042e184030016)) (q (w 0x211c06341918322 0x99603d8071169a 0x2d321b9c8471699 0x20e132807f0106) (w 0x17fc28b857b0c05 0x73e0e7860101e6 0x17b40c881151719 0x293a08ac1cf0596)))) (q (q (q (w 0x20b446680eb0ff6 0x145c4ef89148323 0x45430080f30bfe 0x263c4178b94839f) (w 0x73e16585ed039e 0x35a411781bb0551 0x127c416828501d6 0x27f441c4265814e)) (q (w 0x3ac117882f149e 0x64405385f704ca 0x26da0c8c0a70bee 0x29c0e7812b0266) (w 0x99630089df0322 0x1f1c2fc87170bf9 0x1804132837580f2 0x17fc2f68541039e))) (q (q (w 0x9960c880a701e6 0x29c0e783750c01 0x15040538265132a 0x3cc2ff81910bda) (w 0x17f426e857e8323 0x6442f482658c06 0x73c07985ff0c02 0x17fc13286008323)) (q (w 0x2452132c1cf01e6 0x180407985ff0a2e 0x6445648375822a 0x2c0452f883a8323) (w 0x9bc4ef8ac9013a 0x454079860106ea 0x180c3e285fc86eb 0x2b2441785e90bda))))) (q (q (q (q (w 0xdd4300826f13be 0x3cc2ff8517122a 0x1e0a1bac1150c02 0x17c401380430b2e) (w 0x9942bf85e909b6 0x180c52f85fd1076 0x18040c883750516 0x73c08a80f30bfe)) (q (w 0x26843db896481e7 0x29cc23684f30756 0x25c42e141158ae6 0x2d5c261419193be) (w 0x1b7405483ae839f 0x14a4005852307ca 0x1a6437742658a3a 0x27cc3d243758d02))) (q (q (w 0x14a4005851d0dba 0x1dec29183e508ee 0x235c18d439784a2 0x1a0406f8ce50f36) (w 0x4c4097813301d6 0x94428e85290016 0xebe294800b0152 0x2a41e1890707f5)) (q (w 0x1a9c1a480290ab6 0xf943bd83af13da 0x1bbc294800b0a46 0x994689851d072e) (w 0x147430e826584a2 0xa5e0d68296872f 0x11e21d7c71f1335 0x9443bd43c78f5a)))) (q (q (q (w 0x6345fb847c87b7 0x274c62f44519936 0x19fc59881c103f2 0xb2c0c6845108ee) (w 0x3ac1c34451971a 0x11443c0864d08ee 0x19321c3c2cf1936 0x11461678781055e)) (q (w 0x127e31c837916c1 0x49c62d44a9831a 0x13fe0c68b6109a3 0x326c5c6838708a2) (w 0x13fa1c3c63906f2 0xdca228c63906f2 0x127c27fc25d01d6 0x2f4464d84510f02))) (q (q (w 0x2cc64d84510f02 0x127e64d84510f02 0x326a2b8ca9904cd 0x15c4574878109fe) (w 0xec4236855f0a72 0x127c3c08dc70c7e 0x326c0538387059e 0x2c1d8896889ff)) (q (w 0x326c053855f0a72 0x326c24f84ff09a2 0xb3464d8777070e 0x127e23e8450870f) (w 0x6340708db9091e 0x6345fb849e891f 0x12a623b84a8893f 0x11441d880a712d1))))))))) (q (q (q (q (q (q (q (q (w 0x2c24f84a90cfe 0x157c16584d1091e 0x29c264878088a3 0xe1c64d853908a2) (w 0x5345fa4387971a 0x2c605882a888a3 0x2e3224fc22f149e 0x1daa254cc9b08a2)) (q (w 0x54460644d182a6 0x98c0fb813089ff 0x8bc1548b4d108e 0x326c25480eb1936) (w 0xb3464d87770682 0x15b413c82f08683 0xd2c06a42798422 0xe6429c802f04f2))) (q (q (w 0x5442d685cd0c72 0x19d43128c9b02a6 0x133c09982cb0cda 0xe1c33c85390aa2) (w 0x203420a8d850bda 0x19f416583410952 0xcca017c2cb0682 0x263433e40d582a2)) (q (w 0xbc6d286810666 0x17341c386790ed2 0x9e664d83410596 0xbc63b4898f13d1) (w 0xff4163806f095d 0x2846d2800b0632 0xbc4165867f1936 0x3694005831504f2)))) (q (q (q (w 0xd0433c8769005e 0xe1c64d86390596 0xb3c6ac8726805f 0x164431f42798f02) (w 0x18e42af808f1346 0xe1c01782cf0c8e 0x9e6017838704f2 0xb3c39381130c99)) (q (w 0xbc64d82790f02 0xbc3c08c9b01d6 0x1a040c086ee805f 0x6061f286048227) (w 0x2e1213cc02f04ed 0x1dc24f42c780fa 0x1bec01786c7170a 0xb34333863906f2))) (q (q (w 0xb3c32689d51936 0x19fc07582cb0cfe 0x19fa178cc9b0596 0x2e7c17882cb045e) (w 0x2b6a0d9c1b305e3 0x1f41a0cb3d1122 0xf964188276870f 0x5ee00f817b0c99)) (q (w 0x17840bd82810df1 0x127e59e81b282f7 0x12a632684dd0de5 0x17fa257c8ab0ad1) (w 0x16f2267c43d05aa 0x7c32686d70c66 0x154608784a91136 0x11ac1d1827d0d49))))) (q (q (q (q (w 0x1a4c319855102b6 0x12bc00f864d0dae 0x6cc44d86d902f6 0x3bc3ef427d8952) (w 0x5ec13e861b02a2 0x12a40d98d2515b6 0x7c37d86f3099e 0x193425481b315b6)) (q (w 0x6ce07f80cc82f7 0x10c20eec15503b9 0x1d42b7427d901e 0x127e24f84a982f6) (w 0x1bb424f84d70de5 0x1d34333449f8952 0xbc4175826f04ea 0x19fc37d82b302f6))) (q (q (w 0x12be29d82768953 0x1f1a107c20f043d 0x123440d421f847a 0x9d400f817b05e2) (w 0x15461cd8a88899f 0x1bec17881810dd9 0x12a437c41818de6 0x133c37c401f803e)) (q (w 0x317a254c6fb0cce 0x324458044cf83a6 0x70424f84a9031a 0x30dc0bd801f08ea) (w 0x7e0c0817b003e 0x1bca0c0c04516c1 0x349224fc6f90e2e 0x11ec0bd8b3d08ea)))) (q (q (q (w 0xbc424f417b803e 0x7e0bd801f0dca 0x7e462a84cf0545 0x274466417b831a) (w 0x7120e3c6b7038e 0x136c2ef41c583be 0x363439242f18ba2 0x17543ce85e4893f)) (q (w 0x1ec41f885db116e 0x176446383511512 0x12a62e886390bc6 0x137c31c89570bc9) (w 0x178c2ed85190bba 0x13c423e8a9c899f 0x20822b7c5d1099e 0x133c3d8834f1522))) (q (q (w 0x231c2e884070f6e 0x21242e845718bb2 0x15c426b85de8b23 0x7c2c885cb0a3a) (w 0x178c2ee84cf0ade 0x177c26c84a8899f 0x133c1a887b10bb6 0x176446385d10f6e)) (q (w 0x127c00f44a9880e 0xbc38b449f8bc6 0x364c2ea85e51426 0x176420583fd093e) (w 0x178c2ed84a906f2 0x15fc00f449f8bbe 0x12a42ef84db0bc6 0x200c1f88a1e899f)))))) (q (q (q (q (q (w 0x101c20585d9099e 0x326a24fc5e5093e 0x127c267c46711c2 0x15be1048d96893f) (w 0x14dc4bd8211094d 0x2ed43a644a78996 0x804104801305a6 0x14742e584a5138e)) (q (w 0xacc2ee84cb0a6e 0x168c01082770b9a 0xacc49c85c3094e 0x14dc27085e30b9a) (w 0x1df2253c5dd0996 0x256c2818c2b07e2 0x2e4451982c1057e 0x147400f85cb0462))) (q (q (w 0x13842f182770a2e 0x2d3c2e185e50a6e 0x1764463840b094e 0x118c26784a9080e) (w 0x17742f285df08ce 0x145c30243f1893e 0xd1447189b88817 0x102c00f873d077e)) (q (w 0x14dc26583f10baa 0x133c22c85e50bbe 0x177427085e3080e 0x17721f8c4a9093e) (w 0x146424f84a78c0a 0x17941f885db0bc6 0x31521f8c4cf0bbe 0x371c2e5449f8436)))) (q (q (q (w 0x12a616582cd0b9a 0xa402283810ba1 0x1e1418885a3179a 0xfc42e580ad07f2) (w 0x11d425343818bbe 0xfe4188897908da 0xe041cb84a907e2 0x177c2f285e3021e)) (q (w 0x1cb44ea85dc894f 0x358c2e8807d01d6 0x2a41fb84a70bb6 0x12a41f885e5072e) (w 0x9da1c0c381021e 0x29c46ad44a78a46 0x13dc2ed44cf8096 0x1724104804b14e2))) (q (q (w 0x133c2e580290bbe 0x2a402780eb0262 0x2dfa027c3f10702 0x13e02785a302a6) (w 0x17421c0c4d70c41 0x136426d85db14e2 0x173c2e38176899f 0x54c02541778bae)) (q (w 0xfdc3c3812b14e2 0x17341f881770b96 0x1fd401480a9009e 0x170a0bbc1df0bbe) (w 0x4ac2d1814d1242 0x12a40bb82d309a2 0x13e054804f0b9a 0x2a42ef82110262))))) (q (q (q (q (w 0x4a4104804e82ef 0x168c3c281530b92 0x13e05485df02ee 0x13c1f880a91191) (w 0x145c267852c809f 0xfc400f85e50bc6 0x9da094c5cd0bbe 0x172a0bbc4a907d6)) (q (w 0xfc42f1851d12ee 0xfc426781770252 0x23c47a41298bbe 0x12a41f8891b087a) (w 0x178a0bbc04f0b8a 0x113c2e582770a3a 0x5dc50980a306f2 0x12a42ef83f1099e))) (q (q (w 0x1f2c2f141778252 0x15c62f2801f0866 0x20d4051417782ee 0xfc42ec843d1556) (w 0x25fc4ea88948b23 0x23c2e88b3b05a6 0xefc48d88d5063a 0x1eac06985d50dfe)) (q (w 0x13c2e285d90b86 0xfc425480cf0252 0x5de0bb85710b22 0x5dc15e85910b85) (w 0x11bc4dd431d8bca 0x59455483468ae3 0xf40f6817902fe 0x177423a85c90412)))) (q (q (q (w 0x11ec2e887030ae2 0x7c2b38a790bb6 0x2aac2ea832d063a 0xaec15c85c3087a) (w 0x171c2f28177057a 0xfc42ec85d70b9e 0x13c2e284a90bbe 0x284a0b2c4330252)) (q (w 0x12c20bbc53d1452 0x172c2ed82d313b2 0xdfc28e8519007a 0xecc2ea83490c0a) (w 0x17641d183a50ba2 0x59402785c50952 0x17942ef84ad0bc6 0x5fe4bb801e82f3))) (q (q (w 0xaf41d482b98816 0x11ac09981590b86 0x17942ef84a902f2 0x5e62f183f102ca) (w 0x7e41fc89771259 0xb4c23a81c10156 0xaee17682010412 0x5642e182bd0752)) (q (w 0x177c25481290266 0x5e42ee83f10bca 0xed43fc83ae863b 0x133c324801f0462) (w 0x172a196c1770bbe 0x177c267832d0c5e 0xe8c5d885e302ee 0x5e42ee831d08d6))))))) (q (q (q (q (q (q (w 0x4a425483f10bb2 0xaec2ef417982ca 0x177215dc5e5057a 0xaf41d482bb0572) (w 0x11ac09981590b86 0x12a40948179072a 0xfc40b285e50bbe 0x365452c41798bc6)) (q (w 0x192400f42b9889e 0x84443885cb0572 0xaac09f85e30bbe 0x133c108813f05da) (w 0x5dc0bc85a30bbe 0x13c2e2812902ca 0x7a094c4a907e2 0xb940f4416596ce))) (q (q (w 0x844a0417798c6 0xa420bcc39d06c6 0x78610e887903c2 0x7a0f4c4e30a59) (w 0xcc353429195f6 0x25433240338b7e 0x24409442b98bbe 0x1bda172c3e10577)) (q (w 0x141c00f431d8c52 0xaee15d8c70865b 0x18741bc86391291 0xaac1bc863914a6) (w 0x22407580cf0af2 0xd1e07280eb0c3a 0xd8e56d87f90055 0xa4022811f0c39)))) (q (q (q (w 0x294a1bfc3790c72 0xdfc15583790c72 0xd1c11782a0873b 0x2c140ff43a9873a) (w 0x19a41bc863906fe 0xe74150821b0752 0x4fc1bf439d868e 0x10c2df80450c3a)) (q (w 0xe1c13b437f910a 0x18e437384d90552 0xd1c37a8a3906f2 0x1f44a886b88753) (w 0x2c0433482a90132 0x2db41bf808f0752 0x22141a380450c3a 0xe7404c86b886ff))) (q (q (w 0x18740c9808912a2 0x19a43f781d30582 0x8bc03a807d182e 0xd1c2bc82a9155a) (w 0x28e422b419386fe 0x36ca1cec19306ff 0x240c1498d4b031a 0x64e1a38193073a)) (q (w 0x1dec3b780ab13b9 0xe766d98292868f 0x64c1a3818d13c6 0xece1ea8a328753) (w 0x1e42bc83f70a06 0x115c3bc83c300e6 0xdfe1bf83a98752 0xdfc481818d0739))))) (q (q (q (q (w 0xdfe1d48193068e 0x64c272839d84ee 0x19a41668a391b22 0xe721d4c2a9045e) (w 0xe76364802f0a72 0x1a9c1ce84db0de9 0x1bf40e0839d8326 0xdfc44786f487e3)) (q (w 0x12a60e081930d4e 0x1f443584610255 0x305c44180750092 0x2ab415482a70326) (w 0x19a21f8c1c107e2 0x2bbc64d82cd091e 0xa9c1f881670952 0xea423b8d910552))) (q (q (w 0x2dd460b43f18382 0x123e0e08aad0332 0x2b7404487730d71 0x1d4334807d0c3a) (w 0x7e41f8818d007e 0x74c160839d11fa 0xea436e8c170dfa 0x7041548aad054e)) (q (w 0x2b6a1cec48f0052 0x1f4166827704fa 0xaa41bf8db90cd2 0x6945b4848f0052) (w 0x1bd41cc84db0312 0xea456682150b7e 0x7040c986a7073a 0x394044811c834b)))) (q (q (q (w 0x3ac30e80cf0052 0x6940758c9b034a 0xea40fb8a4e84fb 0xe6611780a70f8e) (w 0x326c07582cd0cd2 0xe660758398873b 0xea628288690969 0xe741d482991221)) (q (w 0x9f4022850501d6 0x43c1cc8669072e 0x2e1403e8b428753 0xfc432186c887e3) (w 0xe6433483970752 0x3ac087839d0dde 0xe6613e80450d4e 0xf1435c8449003d))) (q (q (w 0x1bbc0788b850782 0xea613e8505073a 0xfc62df813f0c39 0x1de2247ca39003d) (w 0x204062892b013a 0xa4c6d984568953 0x12d445a87ea896b 0xdfc1a381ad03ee)) (q (w 0x1bbc1d486c90d4e 0x14141ce827704fa 0xd1e13e83a91a2a 0x1c521bfcb7d003d) (w 0xfd41fd85030766 0x71a1d4c2350786 0x278c3be874d013a 0xea43bc876f1026)))))) (q (q (q (q (q (w 0x64c0fb84b504fa 0x113c4b541c7868e 0x7dc1bc84b5038e 0x21a20e3c3470326) (w 0x373c28089551466 0x4fc3b943b3846a 0x1ae41bc844f0cd2 0x224a25ac5bf0c3a)) (q (w 0xa425a832308f2 0xd1c021839904fa 0x26409f811e896b 0xde430e844f0cd2) (w 0xa425a83a90d72 0x10c2df8399073a 0xa0c0b943a9868e 0x178c1178263050a))) (q (q (w 0x1b7404c80930cd2 0x1ee43734263811e 0x1bbc13186b91626 0x6ec1cc861d073a) (w 0xd1c504819303ee 0x9f41d4847d038e 0x18741f8811e838f 0xe641a38043038e)) (q (w 0x11aa0e3c029073a 0x1f4c064840d0ffe 0x4e407940c98266 0x3263d580c904c7) (w 0x93401180f90655 0x3241458c9b04ee 0x187c15e86190442 0xb4a011c0f304c6)))) (q (q (q (w 0x14dc2f240c993aa 0x14dc35040f98bba 0x14dc370427d8d52 0x9f418a8be30657) (w 0xea60178682873b 0x1a0c33d86050cf9 0x12d609f85b687e3 0x133e2d3813d0b45)) (q (w 0x133c0a3813f0b89 0x13962778672899f 0x232a277c2b30e9d 0x13342a545058762) (w 0xd2c2124435886a 0x1fcc00f40d981b2 0x133612285308697 0x7a1dfc3bf003d))) (q (q (w 0x8b400f4227844e 0x141e288801e845b 0x7a280c501003d 0x11dc00f45038a06) (w 0x8d611a801e88ef 0x7a23ec4f108f9 0xed400f44fd89fa 0xee61dc801e876b)) (q (w 0x7a1dec3bd003d 0xf0c00f43c5878a 0x8c6118801e8787 0x8da288c4f10a25) (w 0x8cc00f423789e2 0x144e3ad801e8467 0x7a23dc4f108f5 0x26e400f4531923e))))) (q (q (q (q (w 0x152e50f801e8a7b 0x7a2b8c721003d 0x255400f459193d2 0x167e510801e8b2f) (w 0x7a2d1c6ff003d 0x2a1400f45a794ba 0x16f654d801e8b6f 0x7a2e1c953003d)) (q (w 0x293400f45c7958e 0x175e434801e8b93 0x7a2f0ca67003d 0x2fa400f45e9983e) (w 0x17d65f7801e8be7 0x30c22ffcc39003d 0x13c4614461b89e2 0x18ce4ad801e8c53))) (q (q (w 0x7a31fc98b003d 0x246c00f46439842 0x193657f801e8c8f 0x7a333cb33003d) (w 0x161c00f467f93ca 0x1a4e3a1801e8b0f 0x7a110c221003d 0x13c4149469999d6)) (q (w 0x1a96278882a8527 0x352a35bc4f10f65 0x13c467946b989e2 0x1b5e2788d248d8f) (w 0x7a36ccd93003d 0x295400f46e19b96 0x1bb66a1801e8dcb 0x7a379c4f11a45)))) (q (q (q (w 0x373c00f46f99baa 0x115e27884568df7 0x7a051c0a3003d 0x112c00f437186e2) (w 0x1bfe39e801e8897 0x7a385cb91003d 0x49400f416382c6 0x15762ae801e824b)) (q (w 0x91238fc89d003d 0x13b400f424589e2 0x1c86481801e89db 0x7a396c4f110dd) (w 0x2da400f473391b2 0x1d0e52c801e8e7b 0x7a227c44f003d 0x1acc00f44fb89f6))) (q (q (w 0x1d162788ada8d67 0x7a3a3c4f11679 0x212400f475b8fca 0x1d863be801e8ebf) (w 0x7a3b4ca29003d 0x13c44b747518ea2 0x93e127801e8efb 0x7a3c3c893003d)) (q (w 0x27c400f41b7836e 0xcf619e801e8f2f 0x11fa3cdc9ed003d 0x320c00f447f89e2) (w 0x1e962788a148f3b 0x7a3d3c963003d 0x102400f47ad93e6 0x1ec64f1801e8813)))))))) (q (q (q (q (q (q (w 0x7a1a0c4f10681 0xda400f42af855e 0x1ece5fb801e86d3 0x7a1c3c4f1070d) (w 0x8c00f43b38766 0x7e48b801e8047 0x19f2266c4f10999 0x331c13b44f18eaa)) (q (w 0x2e1c0178b9a8f73 0x1f7e16682768fbb 0x7e23f2c3bf1709 0x2b141fd8ab910be) (w 0x4cc3f782cd08b6 0x1f42bc82ab16fe 0x1fae05480eb0552 0xaac3f5885105d5))) (q (q (w 0x2dfc09982cd0af2 0x1fbc29987de8fd7 0x1fac0e080eb0152 0x92407e82c88fd7) (w 0x175c1e181bb00fe 0x2dfc3f5848f046a 0x2323f5c0eb0152 0x2ec1eb80fd0492)) (q (w 0xa94046c3f700fe 0x3f61668a7e8177 0x1f415282ab068e 0x4c45bf81330fde) (w 0x1332124c0eb0152 0xe6413a827709c2 0x4c416683f707fa 0x2ea1ccc0eb0fde)))) (q (q (q (w 0x1fac1248399046a 0x2ee07580a916fe 0x8d42eb83c30119 0x148c046c0a916fe) (w 0xa8205dc0eb0176 0x293c13781f710c2 0x1ddc6b080b3045e 0x2a45bf81310266)) (q (w 0x116a059c0eb0176 0x1e9c4ea874500fa 0x3ac0548b7f1412 0x3b459240b38166) (w 0x9260998b7a8177 0x1cec027840d1191 0x4ac097803f0492 0x9da027c1330152))) (q (q (w 0x1d1413b412f88ae 0x158c27182d28493 0xb4c01786408733 0xea433943d78ca2) (w 0x2eac36143a98596 0x1336290827688b7 0x158e334857f0cd5 0x19a45b887a10afd)) (q (w 0x148412446418cd6 0x19462bd866a8493 0x196a16ac2d50bd5 0x4e455d473b8e36) (w 0x6cc23547f38bd6 0x1f8c2b441b38ad2 0x1fcc32f80730feb 0x20409980c3019a))))) (q (q (q (q (w 0x1e428147f98fe6 0x1e2c407c07b1007 0x2fc3f987e30c82 0x2aba05fc3090ff2) (w 0x15a2409c1a10486 0x218a05fc65f017e 0x1fcc05f81330136 0x20865d8846a9037)) (q (w 0x106207fc08b01fe 0x199c00586530762 0x196c29c809f0e2a 0x11ac2198101087a) (w 0x3143358bb10f16 0x4cc32f87f301fe 0x12a4503873a8833 0x1fcc3358b8d0cbe))) (q (q (w 0x195c26d83050266 0x1064221846b0746 0x4cc40d86070cca 0x106605f87f90fe6) (w 0x1fcc09984430a55 0x12a63fc80b50832 0x36d441f881300d1 0x4cc32f80731762)) (q (w 0x106425480b50fe6 0x4cc05f88630ff2 0x28cc40740698fe6 0x19040ee8411021a) (w 0x14c555846b017a 0x4cc32f805b00b2 0x14e034800f0fe6 0x31a02cc243050d)))) (q (q (q (w 0x4cc032846300e6 0x8fc03d8502816b 0x11ac55786410496 0x16405a805f03a6) (w 0x4cc029800d01ee 0x1fcc034800f1556 0x2f441040538cbe 0x1660078aab0116)) (q (w 0x2aac010805d05c1 0x14c082405f801e 0x2aac02c805f021a 0x3c3f981330cbe) (w 0x1ddc3ae405380d2 0x6840d9405380a6 0x3403180670042 0x15a407f80c480c7))) (q (q (w 0x4f430340698042 0x14e02985cb0eee 0x194c02987950cd5 0x1de422b80a2816b) (w 0x1ddc64d8650817b 0x198433284d91a1e 0x1ddc64d8562817f 0x6207fc9c101ef)) (q (w 0x36c3898bdf000e 0x11d42cd865305ae 0xec4279846d08e2 0x29c408a800b0cb6) (w 0x1954311866b186a 0x1ddc30380530cbe 0x155405f848b0c82 0x135c55180ff0ab6)))))) (q (q (q (q (q (w 0x3dc33284dd0c6e 0x318c0d6829a800f 0x1994159853b128a 0x14c06d82d70052) (w 0x194c3bb8c9b0c0e 0x2fe21e85bc8033 0x19ac00c865b000e 0x3de21e85448033)) (q (w 0x198207fc3531879 0x136431b847508ee 0x45633284dd1546 0xdc20d9c47708e9) (w 0x1ddc64d8053111a 0x199410880070032 0x28cc41388d683bb 0xf0c28182ab05d6))) (q (q (w 0x14c3bc823506e2 0x1c00c87771936 0x4543bb8c9b04ee 0x60a08ac0070032) (w 0x11ac1fe84130b92 0x195c0058bb1061e 0x214c1d583bf0772 0x196c61e8bb906a6)) (q (w 0x154c07b85391226 0x7742d58159022a 0x197c00380190cd6 0x3de3b9800a8033) (w 0x1b2208ac31b0be1 0x9da0c1c60101ae 0x6bc30c41dd85b2 0xb8626e81d68487)))) (q (q (q (w 0x10462df81450c01 0xa4437d80750c99 0x18da20cc65f0827 0x32140148bdd10ba) (w 0xd3c1a986570d66 0xcc43d083d5061e 0xfec32385030622 0x3b403980790c0e)) (q (w 0x1bfc21683450b0e 0x280a198c3bf0cbe 0xf1a1eac3310cbe 0x191c20c83bf1322) (w 0x16342f543c787aa 0xf54039864688c7 0x1e9c2c686528953 0x17ac64d8b3b0c6e))) (q (q (w 0x12a405486070032 0xf54323808f00a6 0x12da254c3c70cae 0x10fc2f582b71226) (w 0x106423c83210cd6 0xcc432f83d50b46 0xcc4284879c8663 0xf5432383bf0ca6)) (q (w 0x191c25488950952 0x83a198c3c707aa 0x15d405a827b041a 0x19ac4c08669128a) (w 0x642f580d10cca 0x194c16580530cba 0x8365e58172816b 0x19f2107c23f046d))))) (q (q (q (q (w 0x12144c243c789b6 0x1d2c23e43d5860e 0xf5624183d48833 0x2bca0c0c1810329) (w 0x12a6075857903ee 0x14ae23e80450329 0x14ac0ba82590eed 0x235c29083790c72)) (q (w 0x4c40d8808f16b6 0x1074005804501d6 0x27543de81f48363 0x6c45b0847d01d6) (w 0x7dc0758b72883b 0x10dc49181908a57 0x51453f41918f96 0x151633586030b82))) (q (q (w 0x142c0c889230d55 0xd1c3ee800b0a8a 0xaac4cb823f1686 0x7dc1ea81730a56) (w 0xfc20e8189031a 0x2d6c46b403f8362 0x2e1409987dd05d6 0x2d6414e8077025a)) (q (w 0x217c155887703f6 0x3ac09681330556 0x13320c8c1b11716 0x8fe29987471716) (w 0x8fa1a3c4a90e95 0x6441a3800b0362 0x8fe1a486c88323 0x20020c8c03f0321)))) (q (q (q (w 0xfc0c8818d0832 0x23044fa403f8362 0xb4c0538817108e 0xf5c07787270c8a) (w 0x20dc2fb403f807e 0x314a0d8c13302ae 0x1b7a1a3c701115e 0xd1a1eac6bf005e)) (q (w 0x18e41bc830b01de 0x19dc24384830b32 0x5ac5c989f50596 0xf5464d816f02e2) (w 0x137c13c87ce868f 0x1e643688c7d0d4a 0x5ac0b885990166 0x1afc243848502de))) (q (w 0x120c24486330e8a 0x1b5428b81ae84f3 0x122431983470dba 0x122431987450906) (w 0xd1c13c82d30906 0x4f3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787965338231586822),(3,12214755382),(4,2231312664358587945449511297736718),(5,1753174),(9,515043509127709532471063355532),(11,145657469730896578290034604044681839108122),(12,12215099446),(15,124808395112559),(17,86871888511009),(19,47758325767883441664434204),(21,15704932475),(22,128655343706179),(23,8389353535),(24,711647913478316047),(25,927820696128839695),(26,43433863757841),(27,1825612478804273427332050008104975),(29,4243142982560129671199),(31,69823362131476081516896302),(39,118209245339681),(40,3357586677029776121878),(41,12214255649),(42,1026934526373470353),(43,67078129041455),(44,68914675383286714151870601),(47,68914675383286713883402377),(48,6899870500373311791134),(49,564563528292473525247224717454),(52,564549020739884762881879810184),(54,7637776292119451017247),(65,534846620821112814623561818262),(66,990894734506721437),(68,85769960300575),(70,968376734893424754),(81,995415378846400626),(88,56523849896095909200216214),(89,118210050777247),(90,837769593899892767),(91,981886980864598043),(92,94016633266226),(93,8523422703179806269590),(94,995415378242224247),(95,14698127474),(100,8670811985640677687342),(106,7896044221599736078394),(108,4501415426636499902475),(110,100066161795102),(121,1277980),(122,3210012722792375779359),(123,963800558974787598),(124,128653062004760),(125,2914864812663677116442),(126,66524480462880),(127,8670960626971792859293),(129,6936818032816577216652),(132,990895282853224588),(133,1058466322915647630),(137,8633913964754291834993),(138,7600761162795118428192),(139,101712409255968),(141,355801964828868625),(142,279240771163602958),(143,279240771163570190),(144,279240221072211982),(145,85772108693537),(146,571997215002210520882378014834),(147,14429921343),(148,14429650968),(151,819722210109145150),(154,837755302798901281),(155,126456320352314),(157,117655663566870),(165,100615985537169),(167,355825057190502431),(176,34456821090472030252384262),(177,68915708536074926610923634),(178,1058472919313989746),(187,2474726337194673706901767180263450),(188,62569475050789542951002254),(189,69823841746828046554751146),(191,118761685704818),(192,8523413693229088161951),(193,981870488727281691),(194,10847144912192706764806),(200,571992982581097104582607364211),(201,932347938948333688),(202,1040455770481934478),(203,1040451924875927702),(204,1058448728514699406),(210,1058448728514576504),(212,127008761127078),(213,1908873),(215,549504033309048879),(216,8449333949420009930808),(217,1058472918575865970),(218,8634004010904221769771),(219,134155116961906),(220,4280162589091381600311),(222,1058442131310518414),(226,128654404575279),(227,102816082419832),(228,1035946125621125294),(229,120410617757875),(231,129207784415402),(232,8670987641972487307438),(234,644071375254192175),(235,549502383840256055),(238,549504033107664943),(240,302092128416821739677337133103),(241,4612095878432226017311),(242,96218407903247),(244,563014831788482607),(245,4464643538427195088921),(248,1053929182143037470),(250,8670811983992618975386),(257,14905419600110645796898),(259,819734301045547040),(261,128655075237994),(262,8597209658031483486350),(263,851282596369686643),(271,8523229028602338467990),(272,86869069914142),(273,4612203982416274448413),(275,100617462112370),(277,128655411290235),(278,12148170866),(280,102816619585650),(281,12282388594),(282,12550824050),(283,837769598330101875),(285,101707979948049),(287,981850696645730379),(288,113813010899089),(289,5829720631322104684574),(290,113257550340174),(292,981847948068053054),(294,102265185591326),(295,1053960524197716082),(298,121509457936414),(303,102816619552880),(305,10469253151),(306,10671284279),(312,644048833655029782),(315,67078129041470),(316,1031444173986128031),(318,128656685883470),(324,1026938926433665174),(325,86871888756769),(328,1017933926738837618),(329,14362271859),(330,100615380738087),(331,770182610449481754),(333,765690009562366001),(342,547232368480420023590592848008),(343,124257364795506),(346,103366643851418),(348,819738702582046743),(349,83566574952471),(354,1053929182411538462),(355,1053962723153830042),(360,55313890766013748052492302),(361,11677450286),(362,55011880739628704281780256),(363,409860003831472142),(365,247715023680618510),(366,355810211166109718),(367,562999985160208413),(368,4501523530068645044271),(370,6715326495137976279063),(376,113259899117592),(383,927784407950286880),(384,122408203798455938494070850),(390,85770228736031),(393,1035941176207663182),(396,517963990832963654),(397,32439351377949),(398,504435597214212125),(403,67078129066031),(404,62126433959983),(405,1053968765031506022),(406,124258908258418),(408,986406528108871734),(409,963872585039945786),(411,8670996655769617293516),(413,114910240563337),(414,8671010171516301705330),(415,55616786528941771532173456),(416,945869731537051763),(417,12148154512),(419,1876031),(421,1062978720179241074),(422,12175328519691929477130),(431,118209782366374),(433,1040451374784331899),(434,8523364137141049614489),(435,4353823459647710224415),(436,15168397426),(438,8744783628215493673102),(439,66498631741153310279942292),(440,103366643654770),(441,842274847090507930),(442,70729023176733765600403482),(445,68723436617760),(446,1035907086716624945),(447,1035946125620854898),(448,64878770217019),(449,495439394686681102),(450,13893034107),(451,932343539492151411),(452,15704383567),(457,460561452939969891843472580658),(459,7986405406),(460,11677851755),(462,8634112167668318134343),(463,15368904759),(464,1026937277300465809),(468,14631256127),(470,160629894382547443879281153818676974141446),(471,8486475169637500330190),(473,15168135282),(474,118211795902578),(476,120410819158130),(478,14295916658),(479,120410953375858),(481,14430134386),(482,14698569842),(483,102262031114298),(484,12550840477),(485,7859263322892843270280),(487,15638077608),(489,4612235524110098858013),(491,14631157806),(493,15436013623),(495,604181238061297173290005241992),(496,963870386419859479),(497,1053962723153895598),(498,1053937978504560702),(499,2231280483056645078669690939850766),(500,65289410557456870878118033),(501,102264782938136),(502,531473140380385302),(503,531472590289027094),(504,1053944575305433146),(505,1031424380426772503),(511,125904685858849),(512,3732416490000810971946652512018458),(514,102816619479199),(516,968391028141899890),(517,4612231017211802509374),(520,85771571626017),(521,1026944974553014386),(523,8634058124475138752542),(525,4612235521359708913693),(527,100616455323807),(528,463043376430113066134853124127),(529,8486466157486952202270),(530,549489187821797402),(532,102266795671609),(533,119311441690744),(538,4612235521361185562701),(543,1026942225773822109),(547,8043613682685285965914),(548,517974437468495934),(549,8634067138824910782578),(550,4611965271843002359833),(551,102816619053134),(552,12282224797),(553,986391685037818015),(554,932347937874485393),(555,12214788211),(557,128657491091546),(559,126456051982448),(561,55011880442358691805782038),(562,127008761110697),(564,508965585724760078),(568,194620672491619),(569,194621209362531),(570,129207784399023),(571,129208120270962),(572,15705358563),(573,15436898419),(574,15705333875),(575,981902374430728293),(576,8486047272690070020125),(582,8670811983985236181024),(583,102815746965618),(584,36574175502955779451183151),(585,4353895526037841174575),(587,981870490875019297),(590,711635819253522462),(591,1040432681274695731),(594,37783433413512129942093881),(595,549502383840280631),(597,15638003880),(599,563014831989833787),(600,127008761110703),(602,1035907085977788447),(603,995364245313847356),(604,10603716638),(605,68723436568618),(608,981871590655082529),(610,644075225155715142),(612,102815008792726),(615,86871620321313),(616,96217939001489),(617,15906717868),(618,15906472108),(626,65893319920804791843020817),(630,120960977199218),(631,563013179299782682),(632,102265051283517),(635,463901001410535438),(637,842273745968218226),(638,124808731189362),(639,100615985512601),(640,134155586650226),(641,134154512908402),(642,309521886523486868736846815319),(643,134704470073458),(646,17594266599438),(647,15436013680),(648,16443146355),(649,103366643671154),(650,16443408564),(655,126451824091248),(662,68727396483131),(663,1035894992423862319),(664,1017933926604423282),(665,15705161839),(670,124259042738290),(671,517974436394754110),(673,3204893096527730084613490517205018),(676,563016477834666016),(677,8671010171515966210162),(678,36574175471421786570547247),(680,129206509478086),(683,66497783078335928956305556),(686,36574212396444478840692774),(688,120960977158295),(690,927828394321231905),(691,1040456873080971421),(692,125358889861273),(693,102264782405689),(694,1823994135250550790),(695,4169446089253156413471),(696,1058473471284658290),(697,14698537165),(699,3186983),(700,12617998506),(701,563014832325771326),(702,4612194984015260246045),(703,563016481593212990),(704,968374535870169230),(705,3210089283434741751825),(706,16443482301),(708,824246703410585742),(709,101708986810416),(710,265729972281516054),(712,101167351980146),(713,8321900591),(714,391843406298734618),(715,124259109585010),(716,1062978719843836079),(718,70730683775565250262589585),(719,1062978720179503218),(720,63229100089406),(722,67078129041467),(723,16376414322),(724,8375353294700285845542),(727,69822218379288214724108320),(728,83572548304929),(730,549499633517707319),(731,120410080764018),(734,120960977182834),(737,1058472919716937842),(739,124259512311922),(745,63229301415995),(747,103366643630194),(752,134153036587122),(756,1017916332539568242),(761,124256894992498),(762,71032952232058840738758770),(767,1099002568590942322),(770,563014832191529022),(779,128655343607866),(781,66528306159728),(784,64878568890427),(788,810742502201925747),(790,279240771163602966),(791,549505682375163959),(793,1099002566443196530),(796,639039),(798,8043618172539943247899),(799,842274297670320242),(800,119309226369078),(801,8633918500793740501106),(803,986407080079573106),(804,549505682711101502),(805,11677859903),(806,8412701704137785655410),(807,118208238706841),(812,3357573164031870754841),(819,16375799922),(824,12483674158),(831,1058472919582457970),(841,101167351930994),(844,124806247628911),(854,981871589849776161),(855,103366643671197),(856,1035948325248549047),(857,70730241089731879131857010),(859,63229435691070),(860,15436013683),(867,113257684557902),(870,7969961801733878521992),(873,5313166756862910259214),(875,12483256435),(876,581901340111458274521409716338),(880,995410978652020850),(882,124259512279154),(886,118209849516146),(889,837756400364838942),(892,8412701704139731845234),(893,15167873138),(895,990912328974811250),(897,15436726383),(898,1035906536960811024),(899,1053944570674798635),(900,36876185511350615042121759),(901,846779546565058674),(902,15436464239),(903,118761685950647),(904,698125018559299658),(905,409860003831472150),(906,12617998487),(907,549505682576826430),(908,126456320450662),(909,563014831990071358),(910,83015275634702),(911,118761685508210),(912,842273747041992818),(913,68916704736807853516595336),(914,544999334170386520),(916,100617193644201),(917,1035941172181123134),(918,571992983282041853086264336499),(919,116562259484750),(920,3711983033578405399428735969779738),(921,56524071293057989585592434),(922,15704973435),(923,64878568759355),(924,1058466873409683663),(926,1058473471284396146),(927,8523422700980246069390),(928,8412692695292820635790),(929,846779546565034098),(930,14630740083),(931,15704481907),(932,15436914807),(934,127005942538415),(935,517946946456313882),(936,70729097265501268822294642),(937,85765665447968),(938,85769423659067),(939,113810192195729),(940,531485235276660795),(941,15369388146),(943,1040449725315604594),(944,8523287577596651708530),(945,100617260548135),(946,129207314800799),(947,128657491705979),(948,990912329042026610),(949,788217906391629969),(950,15435948139),(951,15436791927),(952,120960977617055),(953,391843406298734606),(954,111611974123661),(955,12215115830),(956,14362787959),(957,15436529783),(958,837769594504372278),(959,12282405017),(960,12483674175),(961,113812742217870),(962,96217938968721),(963,124259243876466),(964,265729972281491478),(965,16443408569),(966,62125561430054),(967,544997684231585830),(968,4464643552723061112888),(969,25840603807761),(971,129208119681138),(972,1044962122311065775),(973,1040449725315407986),(975,932341340871843994),(977,32989308649504),(978,8375664083211111284851),(979,1058448728514576498),(980,14631256187),(981,86871888822305),(982,124259244089458),(983,1026942225773895887),(984,1040432130981847154),(985,100616455315570),(986,4501523518525920698394),(987,125358554357967),(988,927808601366970415),(989,7600743172038122463310),(991,4501523500931586908186),(992,14362312823),(993,113261912449102),(994,563012079788089376),(995,1040432131183337622),(996,932338592025542705),(997,563016481593065532),(998,963869287847886934),(999,98967590600828),(1000,117660227395642),(1001,117658348347422),(1002,119309226680439),(1003,100066162303006),(1004,113260301770782),(1005,103366643802285),(1007,67078129041463),(1008,102815075917977),(1009,923324245609709713),(1010,8634062633025789968498),(1011,986391133402873998),(1012,120411020517526),(1013,532370740631857067337764913207),(1014,265729972281516046),(1015,932341340804694166),(1016,118208238706842),(1018,68916778312111667065028753),(1019,120410952958111),(1021,8412557572458243481754),(1022,4353827965996921970713),(1023,968388829454237729),(1025,134154512719986),(1026,4612208499212188868637),(1027,128653464559646),(1028,1040432130981970062),(1029,963857189864063006),(1030,12483526717),(1032,113811198836895),(1034,134706080940236),(1036,680075981473701917),(1038,8523219982912189857824),(1039,86871620124705),(1041,355810761995763743),(1042,1053962173465280654),(1043,14430150809),(1044,15705358447),(1047,102816686727321),(1048,15704899695),(1049,129206173802669),(1052,1053945129088696474),(1054,101713214660640),(1058,37783433377478385053810730),(1059,102816753819802),(1062,86869271273502),(1066,1035945575932575886),(1067,3357663239873715494941),(1068,463919145969770518),(1069,299617156619161784526542594073),(1070,1053944579131490446),(1073,7969714102104837243016),(1074,10201014327),(1075,517972787932512298),(1078,4464643554371321651225),(1080,66524144861216),(1081,32439351369757),(1082,30789479899153),(1083,1058448728581857422),(1084,517946396499173414),(1085,36876591447815424003498039),(1086,120410953302203),(1087,116009215451293),(1088,120960977617083),(1089,103915594293390),(1090,96218677321870),(1091,127008761389254),(1092,7785332210516859183202),(1093,86871888494625),(1095,549504033309188158),(1096,1058466323049865370),(1099,11678122033),(1100,9664077871),(1103,1103448437078949944),(1104,129207382008015),(1105,14765744330),(1106,4464575984432314523670),(1107,8412683686994054316182),(1108,1035946125889749142),(1110,118210788810902),(1112,3837386685927263756335),(1113,8671005645374336917646),(1115,129207314825421),(1116,4464643554372999766072),(1117,8412710711340798935190),(1119,927828394858102817),(1121,118211594494102),(1123,125358889951436),(1125,37783433413511580656353362),(1126,12416557208),(1127,120410617782426),(1128,8412701705241391390923),(1130,125359158419656),(1131,12215058489),(1133,1040455772025577647),(1134,128657021952174),(1135,121506706440334),(1139,120409074098346),(1140,8560329705972183711912),(1141,126456253759655),(1142,1035928531555958934),(1143,1035928531287408799),(1144,7674696810111240904840),(1145,37783433386475137605541914),(1147,6419822756108494430234),(1148,7516659767),(1149,309519770386672096487546535967),(1150,1058470169796796570),(1151,7489927596308643373082),(1152,517946396431851546),(1154,1103450636370542652),(1156,12214730809),(1157,64878904459323),(1158,963800558974787610),(1159,126458467934310),(1161,128655075270710),(1166,562982392705572889),(1169,12550660249),(1170,1058466322915647686),(1171,65893172346856601891029021),(1172,86871082672158),(1175,819741996821512222),(1176,129207784677578),(1177,1058449279075868826),(1178,711652309981650974),(1179,986391685037965471),(1180,563009333156601885),(1181,8670992143371883397274),(1182,71032767710572707816292511),(1183,563012083009732682),(1184,62871485144761566481203340),(1185,963870384003596350),(1186,68723436552224),(1187,56219183092610572371615769),(1189,134702725243050),(1190,2914864804417272758289),(1191,927828392173494287),(1192,1040449725517127830),(1196,788217356233130129),(1198,986376289995956366),(1199,69823399119559065651757167),(1200,69823878784447326914224270),(1203,119857371635742),(1204,562080092648846046909522927698),(1206,15436054639),(1209,549504033309417534),(1210,87971601817753),(1212,544997684231815238),(1214,837738257684299808),(1217,87421510402081),(1219,1040432130981740587),(1220,125908712636539),(1223,12416393279),(1225,544999332425162777),(1226,87421510426774),(1227,1026924631440031901),(1228,508936997617008665),(1230,95665095426097),(1231,8633580662093150281742),(1234,806192165813674015),(1235,73752592536779443454320793),(1236,5829675564537491963918),(1237,833266547921461360),(1238,118210788794518),(1239,1058470171944542412),(1240,113262180917326),(1242,1040455771153162409),(1246,460569009612024922585177374778),(1247,846779545021571226),(1249,8707921672962785788108),(1250,15369453691),(1251,68723436617776),(1252,4353683833214512390166),(1253,102264246067216),(1255,86871619608606),(1258,1058448728716075162),(1259,4612167953620597465117),(1261,968374537144442910),(1264,127008090284233),(1267,101167352135839),(1269,3210012722241076453390),(1271,8375371313497647243346),(1275,563017031415988253),(1276,563017031415980061),(1277,9003042556544374202491),(1279,100616052662426),(1281,1026942225773961431),(1282,86871083188257),(1283,1026941125859541149),(1284,15705006203),(1285,4501415426636164587551),(1287,972895731106177177),(1288,8375371313497579864114),(1291,14497276102),(1293,8117414171977224265882),(1294,824258249557745814),(1297,972895730301067417),(1298,120960977617053),(1304,127008761258150),(1305,16443408573),(1307,120960977658043),(1311,15772377293),(1312,932346290217803935),(1317,101708986810400),(1319,102816619479190),(1323,8412701699742960402574),(1329,1044962122311327951),(1330,932333094467485841),(1336,127008090284239),(1337,129207784661199),(1338,8412701696994047139994),(1340,118761685901513),(1341,1040445877025063113),(1343,544969643799273504),(1352,15705260155),(1353,1103498469220696214),(1355,563016478035976224),(1358,127008761372879),(1359,127008023109787),(1361,128655075172406),(1362,517963990832963606),(1363,14315123789751940145186),(1364,122407096840658888262115334),(1365,125359158263965),(1366,102816485294234),(1371,1044962122311000233),(1372,124807925784691),(1373,12214255646),(1374,87421711761550),(1375,102815008792718),(1378,8670987648019868377263),(1380,100066027577372),(1381,977328953398583327),(1382,1040428282691272873),(1383,66498447071048940483936400),(1387,783705504160907320),(1390,69823878784448976383066262),(1394,36876296263881447094837295),(1397,279256165937053721),(1400,4353710854812276563990),(1402,1058445978594369566),(1404,4243016880121228550169),(1406,6715326479746960982030),(1408,1040432681274695830),(1410,6161743979463571816470),(1411,16443449524),(1412,1040455772025569454),(1413,129207784546474),(1416,927840490828922958),(1420,8523413693780991590574),(1423,125908511481958),(1425,508967234186854414),(1428,120410684514446),(1432,12349530278),(1435,711647911263723535),(1440,837756402579406875),(1441,986391134678106271),(1442,120407261962393),(1443,4612231017210325721117),(1445,810742502202261534),(1446,842272098311438490),(1456,1040455773099507878),(1457,114910240571529),(1458,14698143897),(1462,101716571013289),(1466,842269349196808334),(1467,87421443293326),(1469,118208238706845),(1471,118210050654367),(1474,1053962723422486682),(1476,118208171557006),(1483,1058470170803527855),(1484,36876296268389995665547306),(1488,121510666248348),(1495,644062579161038879),(1496,125358554357905),(1498,1053944579802652841),(1500,990912328639144093),(1501,1035946675981107400),(1503,7933045794488340832286),(1504,8523413685532976595112),(1505,71032915316044996990574763),(1506,1058472916629209118),(1507,15704481904),(1508,1058432781971808286),(1514,13825335403),(1515,126457662529583),(1516,125908444364911),(1518,7600878300365559554063),(1520,770176012641493006),(1521,1035941172315086919),(1522,62126165450784),(1525,1058466322848276625),(1528,8670996655768945770638),(1529,103916131229846),(1530,100616052662429),(1532,70730646931632093518160014),(1533,515045623493308057539496787994),(1534,127008760987814),(1537,126452159619177),(1538,101167351988383),(1540,4464621029225151324198),(1541,100616052662414),(1543,8707921672960638042284),(1544,995364245246730300),(1549,481918149437243418),(1550,968375087236792473),(1553,1026942225639727261),(1559,36876591447820373215297586),(1561,981870489063325789),(1563,129205234262191),(1566,990912328102273181),(1570,8486430102296889712670),(1572,129207784317098),(1574,37783396492999086157029405),(1575,4464630029828476837910),(1577,103366643867802),(1578,1040432681274720431),(1579,1040418382992457758),(1580,1040418383730794526),(1584,126458199982199),(1585,549472143847800858),(1586,128658296397871),(1589,481917598943272974),(1591,463918595744325646),(1593,517946396499173398),(1596,7896044219949998620695),(1597,963870386016215063),(1598,1035926881885814886),(1599,1035927977906790439),(1603,391843957598109727),(1604,549472143847866394),(1607,16443449529),(1609,279256166004154393),(1610,32989040074777),(1612,544997681010171936),(1613,1294399),(1615,4501275802401721540637),(1616,1053900590880849968),(1617,128656685785135),(1620,1035914785915191329),(1622,14497276083),(1627,644064778452729887),(1628,842269349196734606),(1629,824254950418817166),(1631,32989107322927),(1635,13825335343),(1636,100065222270992),(1637,6715119293819445829658),(1639,10469900349),(1640,981870488190181403),(1643,819741997626818590),(1645,3209999211442194341917),(1646,711631420401696798),(1647,837768498281513083),(1648,127005942538409),(1651,8043744286519219970071),(1654,12483256432),(1655,66498483964537087903039633),(1660,14630740080),(1664,113261912113209),(1665,819754099772031033),(1667,126454441369630),(1669,1026919682966642856),(1671,126456051982451),(1672,15704998011),(1673,119858982215770),(1675,128655343722619),(1677,1053944574902657067),(1678,12214829175),(1679,128653464657950),(1680,7600896314764337471503),(1683,102266796171322),(1684,119856432111632),(1686,117661569572942),(1687,7986872375),(1688,12214788208),(1689,981886985562972214),(1690,98967590600816),(1692,963869287847886967),(1693,119861129699418),(1694,117658214129692),(1695,14362271856),(1696,8670987648569691291822),(1699,1040455773166624918),(1700,126456320417850),(1710,7986897008),(1712,118210050850999),(1713,1040450275608486038),(1714,4501487472134567878682),(1715,810742502201974899),(1717,117655999504470),(1718,963857189662777374),(1720,126458199466096),(1722,120408805474463),(1724,355810211233259542),(1727,117657408823312),(1728,8486430117692468551751),(1730,8043618171438351753274),(1731,711654510547968025),(1732,1040455771018879144),(1735,8255332464),(1740,680086977596620831),(1743,128658297176175),(1744,102262836715632),(1745,981871590654828571),(1748,15436021871),(1749,120411020517559),(1750,116010759012502),(1753,118210050842790),(1756,1058448729051619482),(1757,119859250684016),(1760,14630740088),(1762,15704481912),(1769,7600896314768699547663),(1793,134704738787513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a1eac2b30dbd 0x9da20cc4890906 0x1e64367441d868e 0x107426e84d905a6) (w 0x1b541a384850906 0x132c2528cbe8953 0x303c3e786dd0da2 0x1214241879905a6)) (q (w 0x19dc1ea8347090e 0x12a40b7817102d6 0x267436a82791312 0x12a436a87491b12) (w 0x5ac24182791312 0x82436a4279868e 0x31ac4e186d0894b 0x18cc34e8677007a))) (q (q (w 0x1b7469c851714c6 0x12240b5848302e2 0x121c242830b02de 0x120c3cc82d3094a) (w 0x9e45a58347090a 0x1d240b8816f02d6 0x1b442cc82d284f3 0x121c24184df09ce)) (q (w 0x120c319874504ee 0x31f413c83470912 0x12a60b5817102de 0x9dc266c4d90da9) (w 0xd1c254898909bf 0x5ac0b78c7d04f2 0x120c4fd44a982e2 0x1b5426e82770912)))) (q (q (q (w 0x9e4254879905a6 0x9e61a384850906 0x5bc0b581711a05 0x14ae64387cc8953) (w 0x5bc0b58171081a 0xfdc03880c68a8b 0x23c1f985450362 0xa1c254834704b2)) (q (w 0x9e432f86dd0a3a 0x5c40b7816b0f9e 0x9e4254865f0a56 0x6c60b7817102d6) (w 0xa1e35f85390dbd 0x197c36e851d0839 0x14ae13c828707e7 0x120c26684990d9d))) (q (q (w 0x5d42958499890a 0x103450741b18362 0x1b3c02788e88a8b 0x9e42418485099a) (w 0x6c4309852b02d6 0x33c1ea87be809f 0x2f640c8879f0cee 0x5bc099804f0832)) (q (w 0xa1c0d886130cbe 0x121426686cf11d2 0x14ac0b582790906 0x64443c8676809f) (w 0x5bc254865f0832 0x12640ba81b10c26 0x121426686cf11d2 0x14ac0b582790906))))) (q (q (q (q (w 0x19dc1ea8a7e850f 0x13c14380b30833 0x14ac26686cf11d2 0x197c36e81b10c26) (w 0x5ac242848304f2 0xf54175404f868e 0x1b7413a83470cee 0x1e6466382d28363)) (q (w 0x120c26686cf163e 0x192436e4279890a 0x17fc6b3834704f2 0x5c4241804f0912) (w 0x30f213cc16f02d6 0x166458f843d06b2 0xaf416988b90bee 0x21c417584a50daa))) (q (q (w 0x145c1a384870616 0x18a43e784a90dba 0x17fc13c865f0362 0x5c4241804f0912) (w 0x1b5213cc16f02d6 0x120c2cc86d109ae 0x1b3c4748419090e 0xd1c2428483099a)) (q (w 0xa1e12886dd02d6 0x1d6a1acc34714fd 0x5bc0b58d67134a 0x1abc5a5827702e2) (w 0xd6415582bd0bee 0x1b7414381b10f9e 0xd1c12885290952 0x5c40b782790f9a)))) (q (q (q (w 0x133422441b182d6 0x1e642cc8c7d0da2 0x1f341a38487090a 0x120c244863304f2) (w 0x5ac0b881b10cbe 0x6bc36a428782de 0x14841a3828705a6 0x18cc6b382790f9a)) (q (w 0x6c432f84830912 0x6be0b7816b02e2 0xbb2143c43d1771 0x6bc33b83d5068e) (w 0x31f429284de86b3 0xd6425282d30f32 0x6c432f81af19be 0x121424182790f9a))) (q (q (w 0xd1c0b7817102d6 0x1e641cf865e835f 0x1214241841d0e92 0x13c6ba83fe8363) (w 0x20ba13cc1af0266 0x41c2ab82ab0b16 0x4f42ec80e70102 0x6bc0998d751696)) (q (w 0x5ac1a382d3094a 0x9e421e816f02e2 0x6be0d8804f07e6 0x135c34e89af0da1) (w 0xc2c24186d509b6 0x153463e41b1809e 0x1b544d7869d0bea 0x197c2cc86dd05a6)))))) (q (q (q (q (q (w 0x17fc31986d10f9a 0x6bc6b389c50a6e 0x120c02787cf0362 0x12141858489060e) (w 0x5bc0b8816b090e 0x56c235404f868e 0x225c176416b8746 0x5c60be8c8682df)) (q (w 0x6be36284d90d81 0x140a0d8c9450f81 0x1b5c13b42799466 0xc2e027830e860f) (w 0x1eda187c04f114d 0x13c4634347809e 0xe7e027874086b3 0x152a1eac04f0ad1))) (q (q (w 0x13c0b943f3809e 0xffe027843e82e7 0x295a20cc04f0e7d 0x13c56e441d809e) (w 0x11260278bb0887f 0x22ea241c04f0f5d 0x13c3264485809e 0x122602786d8890f)) (q (w 0xa2224cc04f14e9 0x13c37c4289809e 0x12a602788d0894b 0x4920b1c04f02c5) (w 0x13c46a4125809e 0x137e0278c22899b 0x265a292c04f1555 0x13c02a452b809e)))) (q (q (q (w 0x152e0278d0a80ab 0x1fea1d0c04f0741 0x13c1b64563809e 0x15a6027896086db) (w 0xcf22bac04f17e1 0x13c503433d809e 0xcde02783368b0f 0x2ea2b3c04f0acd)) (q (w 0x13c3fa40bb809e 0x16602780588b17 0x18a02fc04f00bd 0x13c0344063809e) (w 0x1666027872280d3 0x280a209c04f0825 0x13c10645a3809e 0xb8c4d282a4809f))) (q (q (w 0x139c66e420d8556 0xb8e25c82d30732 0x15ea2d5c0610515 0x1a5a25cc61f0972) (w 0x15ee17c82f5127e 0x16fe34380990275 0x172617b82f91195 0xbd4338839915c9)) (q (w 0x19b4256802d05f2 0xffc07381068733 0x17661598a7e8b97 0xbdc17c854110f5) (w 0x17d629d86968be3 0x17de17b82f51415 0x17da2ffc09f0c8d 0x184e34485f78a8e))))) (q (q (q (q (w 0x227a314c5f70c15 0x124c31d44a18942 0xbe417984928c67 0x149e34685270927) (w 0x18ce17c82f30c65 0x24fa31bc9790d29 0x1a5c34882f905ea 0x77626e81dc8c8b)) (q (w 0x9dc324c5350d2d 0x148c34884dd05b2 0x124c346464d8c76 0x18ce2a986328927) (w 0x1a5c29c85c70d11 0x1934319868d08ee 0x18ea2e3c6450d1e 0x1a1a0eec69103ba))) (q (q (w 0x11dc0ee85290f0e 0x19342e385270d1e 0x1a52293c63b0c8a 0x1d6434445c78a3a) (w 0x11dc249463389ba 0x18ec16c86330826 0xe64347866d0d22 0x171c2f885270b8e)) (q (w 0x77216cc5270cda 0x17d416c86870a52 0x35020eec5270cda 0xbcc31b42d988ee) (w 0xbe6346869105f2 0x7740d985f50cd9 0xb411a802a8733 0xb617c86490732)))) (q (q (q (w 0x1a221ccc9730d1d 0x1fbc06780ed084a 0x16fc09d860b011e 0xb40ee82f705ea) (w 0xc8c2a883588927 0xbe4249852794e2 0x17c423e88868be3 0xbe42498a710646)) (q (w 0x136c01687de8927 0x124e34884930d0a 0x33c06b8abd0bdd 0x17dc212860b01af) (w 0x173a2f7c2f705ea 0x182c047809516ee 0x104c34385bf0276 0x11dc01685ef0d12))) (q (q (w 0xbe424981b30cda 0x136c1c1802903ba 0xbd417985f10d0a 0x1a4401683990d22) (w 0x11dc209402d859a 0xb62e3802c812b 0x195409dc4770dc9 0x15ec34741dd805a)) (q (w 0x77617c869103ba 0x23c17cc71109f5 0xbd4179851b07de 0x1a54016865505ee) (w 0xe660ee86890a72 0x195417b82f505f1 0x1a2434b8539005a 0xa0464942f983ba))))))) (q (q (q (q (q (q (w 0x1c542e7860b0556 0x1a1c17c80a5015a 0x195434b802f0732 0x1a540ee8689005a) (w 0xbf417983ac805f 0xc00086270d16 0x146c0ee868905f6 0x182c38884fe8003)) (q (w 0x420185cf0bee 0xb432a82f705ea 0x1a24017866d0a8e 0x6343869503ba) (w 0xbc33681dd0c25 0x8cc3af88ec8007 0xc30580ad008a 0x4342802d0caa))) (q (q (w 0xbd4388858085f3 0x151c016865505ee 0x774344802f0cda 0x1a2431482f90002) (w 0x6017866d03ba 0x19b40ee80d70d11 0x1094001860b005e 0x19b42a382f705ea)) (q (w 0x13140ee8689005e 0xbcc348800109b6 0xac464f400185ea 0xbbc0f2811e8007) (w 0xe7a017c26f005b 0x35e1918a71080e 0x1a5434b85170b91 0x600086490002)))) (q (q (q (w 0xe420eec0f11b71 0xd5c40a84c303ee 0xc0c18285c30b4e 0x15c40cf84ab079e) (w 0x67e23b8b0902ca 0x70c119816d0be5 0x67c0c68477055e 0x8cc2cb416582ca)) (q (w 0x2c2c40a85a683cb 0x67c0f281650696 0xc7c1ab416588ee 0x11dc585867f0616) (w 0x59c5e0419f82ca 0xe2c26a8c4903f6 0x19fc1a5823306ae 0x165c18281651616))) (q (q (w 0xc2a0cfc477033e 0xc920f2c31f06a2 0xc0c179c3f30786 0x59423b81e51386) (w 0x13c55b41e58b3e 0x8b45e181c302e6 0x270c1c582350466 0x79418283090b2e)) (q (w 0x67c0b284770b3e 0x12f418485c2809f 0x5920e1c19f009e 0x170a0b2c1c305e6) (w 0x67c02784bd0606 0xbce0b4851483cb 0x7dc0e882af031e 0xdb423b85a70616))))) (q (q (q (q (w 0x13c25e81e502ca 0x2ff2027c1c3033e 0x70c02785a705e6 0xafc15a404f88ee) (w 0x4c0e9821682cb 0x67e12f867c8027 0x1b5c3a281dd0e8d 0x43c690811c8387)) (q (w 0x70c16983850a82 0x77621e846a83a3 0x187c09c81c311ed 0x33c07280ef0c06) (w 0x1aa436b87450ab2 0x10fa0e1c535070a 0x7240f2c3c10156 0x77c0e187450393))) (q (q (w 0x11242354217870a 0x85c6dc82d2855f 0x1b5c3a385590386 0x1f42428a368387) (w 0xd4c36b82a900ea 0x1b5c07887470e8a 0x1d1436b887d0e8a 0x1b5c43e8744842f)) (q (w 0x24409e8d78856b 0xbce04f8484857f 0x28dc1e082bf0bca 0x70416981c30cd6) (w 0x85c1a985590dae 0x1d1415a83550d52 0x22a20e1c5350e8e 0xad41aa83c10176)))) (q (q (q (w 0x70c30f87450e8e 0x70c30f80a90a6a 0x2ab40b941c38a6a 0x6660e0819916ea) (w 0xc2423583a3159d 0x145458383dd0b0a 0xad60558196842f 0x1fc215fc1430c05)) (q (w 0xbd63d4813301c2 0xbd417bc13d0c3d 0x2f8c0f542bf857e 0x1bf42a982bf0d76) (w 0x38c43f842c857f 0x180c30f82f5887a 0xbe60998143027a 0x180c6948455057d))) (q (q (w 0x1d140278143028e 0xbdc17c8a910f52 0x1da445b8358857f 0x282468842f9877e) (w 0x1cf4250850085f7 0x86c0ba802b08ee 0xbf628e825704b2 0x11dc1e187ad07e5)) (q (w 0x1bd42ec867c8697 0x15a1b6c6f70cca 0xe660ef870d0ef6 0xe7e005808f0831) (w 0x358a1d6c1e705dd 0x2642ef800b081a 0x47c332808f0122 0x14bc4848057075a)))))) (q (q (q (q (q (w 0x4f422a8618823f 0x192a1d6c5df0b62 0xda21e7c2cb033e 0xccc42c43dd88ee) (w 0x35d464d43f38016 0x109616682cb0ca6 0x11564c7823d0519 0xea21f6c08f07d9)) (q (w 0x20343e543a9884a 0x15ac3c844258d06 0x124e2af82cb0d02 0x35664d82cb01a9) (w 0x354136831507d9 0x49c146823d0016 0x54433c86390abe 0xb2c3298c9b0752))) (q (q (w 0x229400543ed859a 0xfb4135808f015a 0x173416686530cf2 0x1a0464d83a902a2) (w 0xc4460443ed8596 0xff406a80ad07f2 0x1a041f681750926 0x326c1d481510cf2)) (q (w 0xb341658653079e 0x2cc422a87c681ab 0x3540c68c9b014e 0x1e0416682cb0ca6) (w 0x61c5da8b3081ab 0x3543c082cd0ca6 0x72c33943a98596 0x2c25f83b10f8e)))) (q (q (q (w 0x49c5b68477014e 0x326c1d48b31136a 0x194c3c080d5030e 0xfca0e5c2cd0596) (w 0x9ac04780a1015a 0x194c06a81871936 0x19e41658781059a 0xf3a135c2cb015b)) (q (w 0xa1419986790926 0xb2c06a82cd0ca6 0x72e0e5826b024e 0x194c06a81870f65) (w 0x1e0464d82cd0596 0x19e44b4818084d7 0xccc13580a70926 0x157c2ac8285024e))) (q (q (w 0x1e0406a81871936 0xb341658653079e 0x194c67080d4824f 0x49c05682cd0596) (w 0x36b2056c1cb0596 0x3540c38c9b014e 0x1e0416682cb0ca6 0x279c11780ad815a)) (q (w 0x3ac05640d59936 0x101464d41279936 0xaa40564181815a 0x9740588c9a8397) (w 0x2b406a818104c2 0x7342b140b1824e 0x2c40e583d7126e 0x354093818104ba))))) (q (q (q (q (w 0x1ddc05682cf1936 0x9dc056cc9b059a 0xbaa06acd9f0163 0x2b412b41278e62) (w 0x72e69882768303 0x55c36681a7018d 0x26a212bc081081a 0x1f1c169425d815a)) (q (w 0x14cc0cb882884c3 0x2b427882ea832f 0xb2e2788c9484d7 0x18646c380910f11) (w 0x165435a42cd8cfa 0xc7618e8618859f 0x39c33e821d0bfa 0xea633280ed01e2))) (q (q (w 0x1e5c375802b1ac9 0x19f403c80cf0e9e 0xf3e07380f109e2 0x1e5c3758d1b1835) (w 0x3c4278867d019e 0xf5e05682d301ce 0x2c43f681e70f45 0x186406781d11aba)) (q (w 0x3c427885fd0cfa 0x199407380ed1116 0xb4c1eb80ad079e 0x77c47641d1815a) (w 0x99c1378872879f 0x19f430c807900e6 0x39c07685fd01e2 0x2b46d0827687af)))) (q (q (q (w 0xd5414b84c687db 0x368406788290e06 0x1994078867d043a 0x36840eb847b07ae) (w 0xf5c33280f10cfa 0x1ce41b5810a83af 0x191c1bf8479066e 0x1ec03c80730522)) (q (w 0x18640678029059e 0x75c1eb866501da 0x3b430c80cf023a 0x39c0eb8023015a) (w 0x94c644410b81da 0x13c433e862d04d6 0x19943cb802b015a 0x33c0e887c70752))) (q (q (w 0x1864078807900e6 0x3b4073888b0216 0x74668d82d28217 0x75e08584a51a7d) (w 0x75c29081e50d69 0x75e697810b0cca 0x35c422f851f0949 0x20e20ebc1d70216)) (q (w 0x21b437a41e584be 0x10f4165425387fa 0x2a404f85df0c32 0xf14085842d090e) (w 0x17f4445858c852f 0x17f44458cda8597 0x10b430c867d087a 0x1ad41e2810b066f)))))))) (q (q (q (q (q (q (q (w 0x2d142ef4297852e 0xdae09985fd0286 0xdaa1d4c7b905a5 0x42c1e2842d087a) (w 0x242437b82b305d6 0x2b414b82510cfa 0x140c1598904852f 0xdae37b83c50466)) (q (w 0xdaa14bc2970cc9 0x10b4219867d19da 0xa5e1e282970216 0xa5c11a893b0659) (w 0xcb608583c50862 0xa1c2fe89f70ded 0x140c2848a090866 0xa5c11a832d085a))) (q (q (w 0xe4a14bc10b078a 0x155a196c67d09e2 0x8940378155087a 0x55c19f436b8216) (w 0x59c05682eb04de 0x7fa1c9c07500de 0xe4c69a81870172 0xacc1b58a050092)) (q (w 0x19f410d832d0dee 0x2e611282971b42 0xacc21987cb0de9 0x17f40aa86f70aae) (w 0x331c4a786d30006 0x42c30c80b905a6 0x368433e806f0436 0x13fc0568225052e)))) (q (q (q (w 0x54418e40038216 0x186205cc67d0bfa 0x4cc05c81490b06 0x199435185bb067e) (w 0x5542c685fc8173 0x172c16541558266 0x1bc0aa80c3001e 0x186404c861900ea)) (q (w 0x1bc10d80b912b2 0x83c332867d00ea 0xa5c11b823d02d2 0x36840eb80030752) (w 0xe05686b5052e 0x2bc205cc5b50d69 0x86c0eb86650572 0x2b400185df0d6a))) (q (q (w 0x61e1bd86f682ab 0x2d8425f8b6d0519 0x1c0c580818d0862 0x42c13b86a30712) (w 0x368403e807503ae 0x5541128003052e 0x36840eb83a9015a 0x1c0a001c0ad052e)) (q (w 0x9dc03e8075087e 0x36840eb810b0006 0x9da001c0ad052e 0x368403a81d7032e) (w 0x42c0018891052e 0x9da0aac0ad00fa 0x2b414b8da103ae 0x42c03e88911052))))) (q (q (q (q (w 0x2c040c681a8832f 0x346c25d86f6841f 0x224433e820f05a6 0x7a437b4225815a) (w 0x18620f4c6eb0cfa 0xcdc33242378596 0xb4c3f786b5044a 0x86c0eb819703d2)) (q (w 0xc448847d00ea 0x55414b807d0216 0x2b41f24003815a 0xf4c14385fc82ab) (w 0x65e4408433052e 0x1bda0f4c2871115 0xe1c0cbc6f5032e 0x1f4001810b052e))) (q (q (w 0xb2e1e986f4844b 0xc7630c894f13d5 0x65e03e81970005 0x65a18ec0ad0639) (w 0x3220cbc2971b1e 0x326056838909d2 0x1862196c3470719 0x10c0228a050ee6)) (q (w 0x19941a2841d0052 0x1bac0f2883910ce 0xa5c371847b14e6 0x1ad408582a9035a) (w 0xfbc188832c866f 0x42c21883ab0776 0xcb630c809903ae 0xd1c1c881f71461)))) (q (q (q (w 0xeec1f7830b0622 0x1ad404c81d70756 0x2ebc1c841f7869e 0x186414384831116) (w 0xdae18f84cc867f 0xcb40fb8881067e 0x11f40dd803f0c32 0x42c0ef89d50552)) (q (w 0x65c33286b5052e 0xd1c1b5838c865b 0x42c218842f0776 0xcb41128838867f) (w 0xcb6085833f06aa 0x36840eb8a111a81 0x79219fc3ab052e 0x22441f2436b845e))) (q (q (w 0xa5c085834103ae 0x75c1f24387815a 0x224414b83410713 0x1b8c41485d2871b) (w 0x19f414b810b1122 0x6341c5885c8727 0xdac1c9838711b6 0x42c448847d0862)) (q (w 0x36841c44387852e 0x22421c5c0ad052e 0x874085838b067e 0x1b8a19fc2970cfa) (w 0x28143b9438b8936 0xea6213841c8727 0xe2a1ebcb0510b9 0xe4423781750672)))))) (q (q (q (q (q (w 0xfbc18884f904b6 0x1ad41d581d70132 0x1dc3f786190782 0x11f403e802b0dd6) (w 0x2b414b810b0aea 0x83c61786e28717 0xeac0eb838b0cca 0x1f401586eb00ee)) (q (w 0xa5c085857508fa 0xd3e1dd834f0616 0x83c1c5c5a10dc5 0x15d423e86eb00ee) (w 0x2b401482970216 0x219c0fb86e2841f 0x19f415481f7835a 0xd3c1078665043a))) (q (q (w 0x186403e83c1068a 0x11f437580770fde 0xa5c08580290aea 0x42c01483a9085e) (w 0xea41a7842e841f 0xd140fb434f8216 0x87433e842f0552 0x1fbc30c83c100fa)) (q (w 0x11f437583a900ee 0xd3c14b810b0aea 0x19943e3838a83ef 0xa5c2ba86eb03ee) (w 0x2b403b810b00fa 0xd3e30d86f483ef 0xea6056876d04ed 0x11ec1d48a730dd5)))) (q (q (q (w 0xa5c0eb83850f8e 0x19921d4c07700fa 0x7dc02183a90726 0x42c3f78619041e) (w 0x7de1e086b500ee 0x42c023857511b9 0x7dc0b7420f83ee 0x1f410789370556)) (q (w 0x2ebc2ba4393815a 0x1043f343a991ba 0x34d43d2893087cb 0xd5447388a1039a) (w 0x42c0f28c5317e6 0x79603e8077052e 0x10f43f183d502d5 0x18641d4888b075a))) (q (q (w 0x1c403b810b07ca 0x19940fb83c10d6a 0x260c1c941e583ca 0x1dc08581e5041e) (w 0x83e085898283cb 0xcfe0f281f7067d 0xb4c0148b290061 0xb4a018c0ad03ee)) (q (w 0x99a1c9c0ad133e 0x11c332820f0476 0x22641c98575067e 0xb4c03e80770216) (w 0x16ec0f2867d03ee 0xe22018c0ad0062 0xa5c0f28da103ee 0x2d0412e4047815a))))) (q (q (q (q (w 0x11ec18f84991116 0x350449280290082 0xe8402383550aea 0xeec0fb81e50062) (w 0xe34018c2970216 0xf5a023c0ad0216 0x75c3f78045011e 0x11c08580311122)) (q (w 0x2b414b867d043a 0x19f447c8c72808f 0x2be20f2c297011e 0x1fc04085df04e6) (w 0x186433e829703ca 0x42c0188003008e 0x7de5a082cc83cb 0xb3a107c8290b49))) (q (q (w 0x11f41a0820f153a 0x222c5a0867d1122 0x75c023861903ca 0x11e14b810b0062) (w 0x11c3328031070d 0x4cc40881e8808f 0x1b8a0f2c0470062 0xa5c3758867065a)) (q (w 0x10c41a2889106d6 0x89415481ad0062 0xbaa0f4c0470216 0xcda0f2c0ad03ca) (w 0x9cc2ef82f3065a 0x233c15282ab03ca 0x22441b586651102 0x894023810b0062)))) (q (q (q (w 0x79458c838a83cb 0x1bac14b847d06d6 0xc408580471122 0x2baa018c0ad03d2) (w 0x363c14b4047815a 0x75c08580c904ee 0x65c05680310d46 0x1b8c38185d28193)) (q (w 0xbc62a41e58cfa 0x35e416981e5031a 0x1a8c2ef8093027a 0xfb2017c0ad0d6a) (w 0x79614b80c903ae 0x7a63818cc704c1 0xa5c017809d03ca 0x65c30c80c90062))) (q (q (w 0x2b4395402f815a 0x1a602f8068832f 0x7640348775085d 0x55c21e8107020a) (w 0x8dc21e85610102 0x766064867d0216 0x2be2107c0ad0b69 0x7642ef86651212)) (q (w 0x19f401786650132 0x1ad430c82970192 0x76605681e8805f 0xc841fa834f04a5) (w 0x177c33281f707fe 0x233c21f82f30156 0xf040f28703085a 0xa5c0eb810b005e))))))) (q (q (q (q (q (q (w 0x1ad2017c0c90062 0xbc04782b90176 0x31cc01881e50e06 0x19f414b80af04e6) (w 0x177a085c6650192 0x42e017810b16ca 0x324053800303b1 0xe017803103ca)) (q (w 0x1fbc0b7402f8216 0x20c4027870c8063 0x42e04d89948193 0x5be188846d1611) (w 0x9bc07580df04d5 0x346a0ebc07904ce 0x7640bb853f009e 0x256402082d311d6))) (q (q (w 0x1ad40eb81450b76 0x99c136854502ea 0x17f46dd867d0d8a 0x3ac06f807916ee) (w 0xbc08580cf00f6 0x1bda0a2c0ad0136 0x17f401786c5086e 0x1b120ebc10b01be)) (q (w 0x151435a41e58f6a 0x1c0c299879703ca 0x3ac6dd807b019e 0x75e0eb810b005e) (w 0x1ec0eb85450171 0x42c01780eb1b76 0x2e605681450cca 0x14a40178dbb04ed)))) (q (q (q (w 0x88c3cb41d7815a 0x1b140eb870d1062 0x12ba0ebc67d005e 0x1ad454f82650e1a) (w 0x2e440886f703ae 0x17f4075867d02a2 0x514332810b01be 0x6b43e440b9815a)) (q (w 0x5160c687b28217 0x4cc0a6844d0bf9 0x13c37b85331022 0x177c01781450cca) (w 0x67a0ebc0ad0172 0x19f20f2c5fd0636 0xa040f288b30636 0x177c0a685fd0dea))) (q (q (w 0x4cc41480450172 0x75e0eb87031022 0x3220f4c27310e9 0x264a0ebc02f03ae) (w 0x19940fbc6f50c36 0x534112c9ff0447 0x177c0eb86b501be 0x8942ef42378172)) (q (w 0x8960a981d70172 0x1e141698757198d 0x2b40a9822500e6 0xdcc13342258d6a) (w 0x2b4018423b845e 0x1c0c2d7804a8063 0x8ec33e84f10062 0x16ec0a080a70262))))) (q (q (q (q (w 0x8942fe80b90bbe 0x75c35a8223046e 0x318a018c0b90bbe 0x2b42aa82ed0216) (w 0x7dc33281d909e2 0x1cc03c80eb0cfa 0x16ec0a08031019e 0x1ad411b85fd044a)) (q (w 0xc60eb80b90bbe 0xe3c20c83511051 0x1144af870c8217 0x2a4144839b0216) (w 0x2d1c37b41418062 0x27fc0a686f50bfa 0x7641698079033e 0xbc3628141198e))) (q (q (w 0x2b401880a903ae 0x1d3c15b86f68447 0x2dec09585fd019e 0x1fac33e80a903ae) (w 0xc42aa855b17aa 0x331c16982230cca 0x9cc0c341d7815a 0x1fac33e81d70266)) (q (w 0x177c6638bd505a6 0xc42ad85550172 0x50405682230cca 0x8cc64785028063) (w 0x5061e1871f0b22 0xbc36280310e6d 0x1144332418784ca 0x51456b4187830e)))) (q (q (q (w 0x1bd42878d5d0502 0xc439b828f09e2 0x2e40c386c50bbe 0x30120ebc0ad005e) (w 0x50c0eb81531496 0xa3c05c85df09e2 0x2e605681870bfa 0x1b142a380310395)) (q (w 0x2e605680b9005e 0x9da0c3c0ad10b5 0xc40e5c02f19f2 0x35740464031815a) (w 0x2e433e80eb1a7e 0xaac02340318062 0x10341fb4047827a 0x1ad404f83c3011b))) (q (q (w 0x2b469781ca8173 0xeb402180628397 0xef41a380f5140a 0x1a640b982170a06) (w 0xecc2eb82c1003e 0x72c07282350792 0xc430c82511212 0x17c032401f815a)) (q (w 0x1561d1805500ce 0x18e381804f0a65 0x177c502827100a9 0x2dc1598c950c5a) (w 0x186404c801f0cfa 0xbc0e580630062 0x140a00fc0ad0dee 0x3941e485d7042e)))))) (q (q (q (q (q (w 0xb5c4e4867d0436 0xc430c802f0d8a 0x19f2032c2511212 0x35c41488b300a2) (w 0x47c16980650052 0xf0c2ef82bb027a 0x1b1400f86b50172 0x34bc12880310c32)) (q (w 0xbc0e580630aaa 0x91c281401f815a 0x66c46683c31a6a 0x24c133826d0d6a) (w 0x8cc0188619011e 0x380c28140518bbe 0x8cc1e1817f0dda 0x324159819e80cb))) (q (q (w 0x34fc056827705d6 0x1bdc67c828100ca 0xbc2ef813d0dea 0x7c33280310c32) (w 0x1ec27d897c80cf 0x1bdc04e82330a06 0x5fe033801f0cca 0x1f8c2c583e90615)) (q (w 0x2814281807b077a 0x8cc0bf80810062 0x1994349826f013a 0x318a0bfc067003e) (w 0xaac419888303a2 0xe8c084867d06ae 0x17c19d80cf01ca 0x31403f846b0022)))) (q (q (q (w 0xc1418483bd07b2 0x204119878b160e 0x5fc1428283013a 0x199434989ab19f2) (w 0x2b40178067003e 0x17e48e867c803f 0x18b404980650d69 0x177c05680310c32)) (q (w 0xbc0188619016e 0x19600f81570266 0x113c0d6803505a5 0x194072872104be) (w 0x2b400f81590b76 0x39402385d6806b 0x55c01a86650bbe 0x251c0188619003e))) (q (q (w 0x55c2ef80350cca 0xbc362801f0266 0x49a00fc0310c32 0x186405b801f0e8a) (w 0x2b433e802f0062 0x1bd201ac67d0566 0x177c3628aa50806 0x7c017808f013a)) (q (w 0x99c160856280cb 0x8bc0728c53149e 0x41a032c03500ca 0x2040ab89ab0582) (w 0x214146406781ca 0x56443a85ba80ff 0x9bc03385df00fe 0x23b46b0818b0ace))))) (q (q (q (q (w 0x19435a80ab1b66 0xd4117825f05a6 0x1ada01ac6f7015a 0x23c2032c0ad03b2) (w 0x1941d1816b0182 0x1e407282c304ce 0x20400f81050212 0x1dfc099809d00d2)) (q (w 0x281430c813d0bbe 0xfa2032c031006a 0x2814032852508b2 0x4f42ef809d0102) (w 0xd60188619006a 0x19940188acb0c31 0x1b1400f83b1006a 0x11741564065805e))) (q (q (w 0x11ac1ef844880cf 0x3406681a100ce 0x360ab82c11a6a 0x20438a80690205) (w 0x594288800d02ae 0x36040801f01ca 0x3433e80b709dd 0x19940188619005e)) (q (w 0x3600f86f7006a 0x19620680650d69 0xdbc235400d801a 0x940814079888a) (w 0x153c16982ab0fb6 0x186437a861b0f26 0xbc00f87450062 0x2b3c21986f70b76)))) (q (q (q (w 0x34040806500f2 0x264056815701ca 0xc430c80350cca 0x19f44848c72804b) (w 0xc430c8099004a 0x9601a8665003e 0x95c00883351359 0x1e604f80118d9a)) (q (w 0x3403280250d6a 0x11c152400d82ae 0x960188619195a 0x137c17582ab1435) (w 0x1bdc02f80e5004a 0x1960fb86b4808f 0xd433281f7003d 0x11a03fc00d0bbe))) (q (q (w 0x1fc35a8909027a 0xd433280310c32 0x11e056800d0bbe 0x1bdc02f80e50049) (w 0x199400685df08ce 0xc430c8047006a 0x19f410e8180804b 0x9403240478a46)) (q (w 0xd4332800d0bbe 0x10dc165400d803e 0x342fe86c50dee 0x199200fc02f0e8a) (w 0x2bc64a862d00a2 0x8c017861919a2 0x346678031003e 0x1f1c34c4025815a))))))))) (q (q (q (q (q (q (q (q (w 0x2743bf85f30e36 0x23b201ac0ad0466 0x1a4c01a826f03ca 0x146c6658233013a) (w 0x1bdc01285df0172 0x334400f80230dea 0x186401786c5001a 0x2b4316400d8062)) (q (w 0xd604f83f6804b 0x7ba028c0ad03d9 0x2b4177405f815a 0x1fe05682ec80cb) (w 0x472042c0ad05d1 0x2b40904093815a 0x2e60568258815f 0x96a060c0ad05d5))) (q (q (w 0x2b42bf40cd815a 0x41e00083008207 0x15b2002c0010009 0x2b44a6411d8002) (w 0x49e05682d28243 0x2a5a0acc0011551 0x2b43024165815a 0x586000816082d7)) (q (w 0x1c5a01bc001006d 0x4004417f815a 0x67e056853e8013 0x5a0e5c0ad1039) (w 0x2b447d40018002 0x746056848c802f 0x18ba0ebc0ad0801 0x2b41f341d9815a)))) (q (q (q (w 0x7b6056829a83cb 0x5da07ac0ad01e9 0x2b41f84177815a 0x7de056888e83df) (w 0x102a07dc0ad01f5 0x2b41214217815a 0x4be056812e8447 0x922112c0ad060d)) (q (w 0x2b44a14237815a 0x90e05688568477 0x129a016c0ad0059 0x2b417e4249815a) (w 0x966056836c84a7 0x47a12dc0ad0a5d 0x33c01240ad815a 0x9766bc8126823f))) (q (q (w 0x1862130c0e50e41 0x23c01242658062 0x1c0c0d9853284d7 0x9de087863c84e3) (w 0x7aa036c10f00d9 0x14a406641eb8a36 0xa5e08782e48513 0x12420c3c519030d)) (q (w 0x146c282429b89b2 0xade28b80b0855b 0x150a0c8c0b30321 0x1f5c16242cb89c2) (w 0xb3629080b0858b 0x2c2167c20100fd 0x165455142d38d72 0x26455142e58162))))) (q (q (q (q (w 0x135c2fd42e9900e 0xbb63a380b085d7 0x14a177cd110161 0xe0432942f38492) (w 0x10b217ec6630cca 0x13a40584301877e 0xc2609f85c0860f 0x170400780710189)) (q (w 0xf54099830b027e 0x17403d8104865b 0x11ac186813f0b82 0xcb41e683cb07a2) (w 0x1761ea861f0266 0xaac0e681ed0109 0x9bc0d3805b0f9e 0x3142358247021a))) (q (q (w 0x269c03486f7018e 0x4cc186808b0886 0x1ea4058405b8c3e 0x1741ea805a80d3) (w 0x187a02dc61f0612 0x218c186405d8612 0x4cc185805d001e 0x16e02d83d50c3e)) (q (w 0x187c02d813d0bc9 0xf4067809280b7 0x1a0c2278d9909f6 0x1f3c0e6870a80bb) (w 0x9844178283050a 0x43c09e80230bca 0x41615580c08117 0x1d42086c05d024d)))) (q (q (q (w 0x73613781a7820a 0x13ea0f6c0a70f8d 0x2334050828381d6 0x11e411881ed039a) (w 0x6ec0bd40a18bd2 0x17a423c8231021a 0x73634180a10c3e 0x6343e3808f0059)) (q (w 0x7340d384790462 0x17a413780a10c3e 0x41415140a18d06 0x8c402e81270382) (w 0x176050826f0d06 0x28630f80a70505 0x43202ec68300ba 0x47c390410d851e))) (q (q (w 0x8c4133808f0e66 0x176147805d021a 0x29c02e82830c3d 0x28202ec05d0c3e) (w 0x9202ec05d0116 0xa4049408b81a6 0x4363b780b08143 0x2c20d3c56f024d)) (q (w 0x1dbc03441cd8e8a 0x1e2c349833283db 0x10b434084390e4a 0x14241e280cf01a2) (w 0x11c2ca839e8463 0x14cc0584047816e 0xc261c280b08507 0x2ea073c0e701e5)))))) (q (q (q (q (q (w 0x136c1a740a98152 0x136c36240bb848a 0x136c354432d8d36 0x87c58043338dee) (w 0xcde6808064843f 0x2219dc74d024d 0x49c01e80098412 0xd1607d8126867f)) (q (w 0x2c21a3c17500a1 0x4cc3fb434f849a 0xd5e0be80b886a3 0xdae14785230449) (w 0x49a1b6c523064d 0x8f4281436f864e 0xe5c058423d848e 0xdce54880b0848f))) (q (q (w 0x2c21c0ccc70161 0x137448543878386 0xe2e1e188028713 0xbb21c6c3db0161) (w 0x217409343939a1e 0x7fc0d0854a873f 0x103401a41a183fa 0x28921d0c3c10f56)) (q (w 0xf041d083a9887a 0x4cc32743a186a2 0x2dec0a180f2875b 0xeb61d681290266) (w 0x1ffa186c30d0c3d 0x44c37e43bd875a 0x11241ac870e8227 0x141c2ab43c1874a)))) (q (q (q (w 0x1d4281808700e6 0x11241ac83b507ee 0xe941d081330146 0xf041794087877a) (w 0x1cbc41388be85e7 0x21c00f82f309b6 0x95c5b14087875a 0x1034099809f0d9a)) (q (w 0x315c09f85b884af 0x133c12b828a85e7 0x21e1d6808704af 0xeb404383a304ad) (w 0x11ac53c8524810f 0x133c145840d04af 0x149413143a58266 0x4cc2358a7904aa))) (q (q (w 0x49a1dac3ad010e 0x10341da43bd8086 0x5a40b382c2876b 0x5e408480430026) (w 0x4e18184450042 0x1eac009835904ad 0xeb409983a5076a 0x28cc3334257810e)) (q (w 0x841bf81090587 0x28c235840706b2 0x4cc04382570742 0xb4c1d684cf0f56) (w 0x1662051c2570e06 0xc0c5d08a17066a 0x4cc206846b1776 0x28c12b80870742))))) (q (q (q (q (w 0xc2c03d8cee8147 0x27c040882707ee 0xc0e20783e884af 0xc0c292840d04ad) (w 0x206040809f0266 0x4cc040840d0021 0x4e412a4011813e 0x10344f080f308d6)) (q (w 0x21c1d681330022 0x98c12a40118146 0x4cc23589e10ace 0x2060518087075a) (w 0x134a12ac4db0019 0x13c1ae837703b6 0x22fc08482550206 0x207c26f80210026))) (q (q (w 0x4a4040835905ee 0x28c00887ab099e 0x4cc1d083ad010e 0x344421e82f88023) (w 0x443d586d70f52 0x441a887a88027 0x1da2009c0130043 0x4401187a9087a)) (q (w 0x1b5c009840d0042 0x3c29240118022 0x1c423580c50106 0xfdc224807b00fa) (w 0x44099809f104e 0x1e4145400f881a 0x3e099840d001e 0xedc2248c1108d5)))) (q (q (q (w 0x132009c3f70786 0xcd44a0806703e6 0x11ac292810114f2 0x4c03b83f50552) (w 0x39465682a50556 0x207c09482f70022 0x3c3d584cf0266 0x13612a80b08043)) (q (w 0xe8c1d788bf06c6 0x14c143851d0042 0xaac00980ab00ee 0x440728cad054a) (w 0x133c17b8133103e 0x4e00781290f56 0x1ac09e8bbf0161 0x1c428185170386))) (q (q (w 0x1f8c03783c9160e 0x44072801306b2 0x133c3d5881f0252 0x4fc06e400f801e) (w 0x2dfc00740139992 0x22007c1330022 0x2044093401189ba 0x142c7834c8043)) (q (w 0x19e6cf82ec800b 0x49a035c1bb024d 0xa4c058407996ea 0x20e4b380b08103) (w 0x2c2043c37b0c3d 0x744093409f8ece 0x3160cc81268147 0x49a080c2530161))))))) (q (q (q (q (q (q (w 0xacc0e541038366 0x6664eb85ea8213 0x2c20d9cb97024d 0x4dc05841bb8de6) (w 0x1b2c27285b283a3 0x57402f41db8c22 0x67c00541f382be 0xa1e00c85ea84af)) (q (w 0xbde33284d90cc1 0x72a181c49d0c29 0xbac2fe43358562 0x6860d08b0085d7) (w 0xd3637b84d70de1 0x251205ac0990169 0x318405843519252 0x7ee0fd812686bb))) (q (q (w 0xd8e02f870700a1 0xdde27b82e7190d 0x6860c6821f0341 0x94049808f0052) (w 0xe9615b86808743 0xeb633484ef0df9 0xacc389808f0b5d 0xed66c283d2875f)) (q (w 0x95a1d6c0db0759 0xb5c04780290832 0x152435443b78e26 0xf0633786a70cae) (w 0x78e0f183af024d 0x23c10f43af8d52 0xf3605080d68797 0xd141e8c0db0741)))) (q (q (q (w 0xe84093434581b6 0xf461e8836e8743 0x19f21d0c0fb0741 0x115c33783d383ee) (w 0x195c27786a887af 0x1a0428b83d287b3 0xb5a1e9c7450cde 0xd141d740338066)) (q (w 0x13bc37b43af87a6 0xebc1eb80db0cca 0xebc22b81f70e8a 0xf5c06d83d90e8a) (w 0x1b221d7c745075e 0x1d141d7832d056e 0xebe137874c856f 0x11f41e9c4bf1011))) (q (q (w 0x90612084b10086 0xebe10883af00c9 0x137409382410b5a 0xadc3a2867d074a) (w 0xf5e0558418874b 0x2a74215855108f9 0x145c1498a710646 0xadc1db83a48647)) (q (w 0x9041d785c0876f 0x78c1db84dd024e 0x78e15b83a5001a 0x1b140e582b30d95) (w 0x11a0f1c3a503c6 0x199433e8909196e 0x192023c1e3056e 0xaec0c040658422))))) (q (q (q (q (w 0xe961d686808303 0xc4400583b106cd 0xe8c021839101ae 0x326409380650b5a) (w 0xe9422b86530852 0x11e15b81e3008e 0xc461d28275000d 0x1904206821d0301)) (q (w 0x1654003418194e2 0x115c18881810016 0x78c15b804701b6 0x60603286c4808f) (w 0x10c06b8ce718e5 0x326409381810b66 0x1b24362865b04ea 0xadc0f180470ce6))) (q (q (w 0x1a8c12a81cc808f 0x606023800f0526 0x41c08e83170631 0x10d406c84710b36) (w 0x1a0c2858017055a 0x19d4312866f0d02 0x3c12b40178762 0x91427940d9808e)) (q (w 0x136c09384b108da 0x1d141d880d909ba 0x11c00782930016 0x127c27a41078302) (w 0x12c4396846d088e 0x78e1498745031a 0x9bc598803d068d 0x78c09382090652)))) (q (q (q (w 0x175436582b30a16 0x1a6c33986c90d5a 0x4f40878107065a 0x41e0c08047001e) (w 0x2c426d82450371 0x3c0058293002e 0xcb41b58672802f 0x6040838053002e)) (q (w 0x5e02387450916 0x86c083c09d0f8d 0x90423684cf09f2 0x36426e81270962) (w 0xa4c3a2810f001a 0x3c00583b1002e 0x5bc1f740d9808e 0x10c341850b09e6))) (q (q (w 0x1a042d685cd00aa 0x14c0098c7282df 0xe8c0218bfa8303 0x36c17081270302) (w 0x26400f802702de 0x43c1d880d900a6 0x4fc00581330e8a 0x3c149813d0272)) (q (w 0x36600b8379008e 0x10c09384dd046d 0x130435685d500aa 0x4f400b80d90d8a) (w 0x11c099800f0016 0x35c0054017821e 0xb5c38980290132 0x2dc1d08258808f)))))) (q (q (q (q (q (w 0x68409340d98d46 0x60623b84b082df 0xd942b541a1824e 0x9740c6802d04de) (w 0x13f4046828c83c7 0x87c3e381a9176a 0x22046c18d1602 0x23c04681271a42)) (q (w 0x19d431287d103c6 0x13c03180d9021e 0x1aa2004c345002e 0x19bc0e581e38566) (w 0x27a004c0d90012 0x5c0318009009e 0x13c055808c8013 0x1a6c0588d3b067e))) (q (q (w 0x364004862b0d7a 0x5c027876700c6 0x56c20482ae8013 0x1c4c2f1808f0faa) (w 0x1de433480330cb2 0x17ac2be866a8067 0x349c019851d0032 0x2c41058d13017a)) (q (w 0x13c3b380d90012 0x1f42004c01700c6 0x32dc06b40338ebe 0x23633e8d3f00c7) (w 0x2f60e582b30df9 0x2f428d83cd0015 0x5c046803301b6 0x1d7c69d40338012)))) (q (q (q (w 0xce00480170066 0x2361c2818106dd 0xe1406bc6170161 0x5c006808d07a2) (w 0x3660198009070a 0x2c2046c08d0d89 0x5c046818188b6 0x3640198009070a)) (q (w 0x1de40318d268067 0x18e01980091a26 0x35a046c017009d 0x366046876700c6) (w 0x210fc0470cd1 0x6433185eb0562 0x9ec13f865d0c46 0x17aa000c0db04ea))) (q (q (w 0x402380190636 0x2404680d9043e 0x1d9c0c040018066 0x5c0318001009e) (w 0x53c18b81588003 0x12c42cd81270596 0x132c259846d08e6 0x1d9c33d86830692)) (q (w 0x19bc33e84db009e 0x3c005848b0c4a 0x260008017021e 0xacc014898718c5) (w 0x1c2437b812703ca 0x1a8c37583490596 0x36c007800b021e 0x2172019c5330a8e))))) (q (q (q (q (w 0x8cc1364047831a 0xa4057808f00c7 0x36c027818d008e 0x3282023c0170012) (w 0xb74028808f052a 0x3592057c6a1007a 0x82405782cb03c6 0x14cc0198047024e)) (q (w 0x242a380db009e 0x5c087800f0016 0x8cc08340098002 0x175402786c3034e) (w 0x2434d86730d8a 0x26000813d002e 0xce0078779013d 0x4004808d0a66))) (q (q (w 0x11e007823a8013 0x16740148469024d 0x1f4440f86ef00aa 0x2c099851b1afe) (w 0x34046813f001e 0x400480170046 0x1d8c028409f821e 0x49c1048233013a)) (q (w 0x185c02a859d0052 0x1702057c5ad0b9a 0x36609f85b902d6 0x1774650826f0d25) (w 0x5e41ad838e820f 0x41c635802900aa 0x16741d181270412 0x3404f80af01b2)))) (q (q (q (w 0x43c0118133011a 0x409e813f002e 0x10c064409f8012 0x28142ef804700aa) (w 0x4f408780230266 0x2be0218054808f 0x404f808d0065 0xbcc05785dc8067)) (q (w 0x11c01984d70192 0x2404f808d0ece 0x40118133027a 0x7da000c017021e) (w 0x19bc36b86810a2e 0xf4c25840098cfa 0x5e014803d024e 0x1bd2019c0cf0741))) (q (q (w 0x115c023c54103ee 0x27e2588126811b 0x6e0c2801b00bd 0x72a02fc13b0001) (w 0x2f437a40af901a 0x10f421240bd8d02 0xcc21740d98866 0xfe2019c66f01b2)) (q (w 0x168c19080f31032 0x228c00084cd087a 0x2f600080bd0066 0x2f41a983591b55) (w 0x11c34040bd8002 0x3441d040478d4e 0x72c351410781e6 0x421e880d020e)))))))) (q (q (q (q (q (q (w 0xa4c02380331146 0x10b2019c001017a 0x23c067818d1b5a 0x4428683a1024e) (w 0x19bc33e801701b2 0xa4c02386750c4a 0x5e0198001017a 0x150405e82930099)) (q (w 0xf2c5884047802e 0x12439482130a1a 0x12fc40481f90052 0xdbc08784b1031a) (w 0x5c2a080470d46 0x5e05e82930066 0x1a02019c80d01f9 0x1992023c6a7011a))) (q (q (w 0x10343f4404d83ee 0x9d4639808f0576 0x11c0048001000e 0x136c1124007802e) (w 0x115c337867d008f 0x2c426d802e811b 0x5c046854108ae 0x340401d402f8002)) (q (w 0x2c046802f0cae 0x17c003c017000e 0x194c21480f4802f 0x1bf429d81f6805f) (w 0x3f4231403b8dea 0x40202fc03b101a 0x136c12c408d84ea 0xec02f8019011a)))) (q (q (q (w 0x1de400580b5005e 0x1c00b84770826 0x1e00b83c10002 0x228c266848314f5) (w 0x4003801786aa 0x15940238a04800f 0x177a017c00f0526 0x161c224403b808e)) (q (w 0x10f41ea846b074e 0x11c01d88be808f 0x3cc09e8133005e 0x28fc149810f0272) (w 0x22840008007001e 0x1c09c80f3087a 0x2fc079402f8002 0x4003803b8272))) (q (q (w 0xcd43404007805e 0x11e54e8080805f 0x17e37784d70de9 0x2360ae878d0c61) (w 0xcfa05ac00705f9 0x1b6c31a86f50962 0x2c423e85170d8e 0x1c29980070e8e)) (q (w 0x10ec2d18124817b 0x1e2c13440d98872 0x2ac119838b0d66 0x2ae06c844b0602) (w 0x1f4469f81090f81 0x2f400380ab0203 0x14cc00382ef0002 0x82402840ab800e))))) (q (q (q (q (w 0x5da028c67d1a42 0xd8c088803d036a 0x146299810f00a2 0x1440ba846517f9) (w 0x11f425881270e8e 0x8a028c0ab000e 0x14401d40bd817e 0xc22028c0ab0002)) (q (w 0x12c40aa40ab8526 0x1c23e83850646 0xbc69e410780a2 0xbe005851b1a7e) (w 0x2c430b87ed05d5 0xc7c1c88029005e 0x1c21e8483099a 0x402882b5070a))) (q (q (w 0xc2415a8100805f 0x16ba080c00100a2 0x63442e80290e3a 0x203408086171062) (w 0x41c01785bd000e 0x2fc036402f8002 0x40288107005e 0x1d1c22b8282805f)) (q (w 0x1b6017800700a3 0x23c15d87d50c8d 0x36418080cf004a 0x1b401787790662) (w 0x1c29982ef0002 0x406021856880db 0x2d2083c4a90dfd 0x1a0a05ac02f08ae)))) (q (q (q (w 0x1a0433d867d042e 0x44a088c0070213 0x31cc089c90904ea 0x2c05a80990222) (w 0xbc23e8457153a 0x8ea05ac00700da 0x2d468883311546 0x4460008007005e)) (q (w 0x36653880d9020d 0x41e02f85490699 0x3643bc80d70162 0x468880b50222) (w 0x1b6036802f000e 0x42205ac7470505 0x2643bc811318e6 0xbc029800f0016))) (q (q (w 0x1b401d800700da 0x1ae417640018002 0xee00082d2805f 0xba036c6b903a1) (w 0x1b5c01d402f9052 0x36636b806c81af 0x1b5c000896d0075 0x42621e88a08077)) (q (w 0x1ae43408da90a59 0x1b629a806c8223 0x10c02a893901e5 0x2514275837d02b6) (w 0x29cc26c81af0bb6 0x44423d8281003e 0xdec414870d0e06 0x401d806d01ae)))))) (q (q (q (q (q (w 0x46a480b08077 0x2c428c86e88087 0x1ea4036c0010dfa 0xec05f860281af) (w 0x2fe34180d101ae 0x75a068c77b0161 0x89c50e411184de 0x25e423686e48227)) (q (w 0x1bdc358800b062a 0xe1437486fd1362 0x1b406b803b0002 0x1794206864680db) (w 0x23c04c80910016 0x35c036866b004a 0x302036c03b017e 0x1ea402140bf8222))) (q (q (w 0x2dc02c81da81af 0x10340ab80c70196 0x17540528277021e 0x1b24060826f0502) (w 0xacc05f82b301b6 0x7b403687a901ae 0x43d480d10002 0xdc118850280b3)) (q (w 0x6f466f8227078a 0x46c01489cb1976 0x189420a8ced0a1a 0xe14358866f0cf2) (w 0xe14337825d1a2e 0xd8400e8004806f 0x46404b8c6f0706 0x1ac40058d81006e)))) (q (q (q (w 0x14dc33c8625082a 0x1212002c3850cde 0xefc17c88b704d6 0x16402180051a2e) (w 0x76000803b00da 0x49c08981bd1379 0x4840148dd31396 0x940478c790126)) (q (w 0xe143378005003a 0x1b400080431a2e 0x1608780590076 0x408680cf0949) (w 0x1429d80590076 0x12dc17c401d80da 0xa4428184790a12 0xefc29d8c890436))) (q (q (w 0x14ec00e810d0566 0x1b401d8001000a 0x10f4019400580b2 0x1a0401d80590602) (w 0x7606780050ca6 0xeac1aa8d8107dd 0x26421e842d085e 0x2c0588d170066)) (q (w 0x16403680cf003a 0x194c00086810ef6 0xde012801d800a 0x244323840d0b99) (w 0x16401d8037011e 0x7448680050ca6 0x1dec29680050ca6 0x16000806d000a))))) (q (q (w 0x760028001026d 0xde000896d0009 0xbda021c23d02e5 0x20f413340598a92) (w 0x1641198713011e 0xec00081af1b52 0x1b601b801d000a 0x23c03b811f1121)) (q (w 0x10e45498502816f 0x2dc45183c50466 0x20a46d4805906aa 0x7401b806d0e06) (w 0x1601d8001000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,14698340464),(2,12482510879),(3,129208119935007),(4,113262180851770),(5,1753174),(6,112),(7,1761313),(8,34155843964615892427595790),(9,819742003264167969),(11,129208120205519),(12,12215099446),(13,48851360162708150259918018994363260934),(15,942192),(16,113810192195630),(17,86871888511009),(18,17594266632214),(19,47758325767883441664434204),(21,15704932475),(22,6457108054124959883286),(23,15705358451),(24,1302640),(25,837755300718501920),(26,118761685926041),(31,69823362131476081516896302),(33,945857638117474418),(35,8523413689377240277102),(38,819722210310217782),(39,129208120197234),(40,128656686366835),(41,12214255649),(42,7637672708778065272974),(43,67078129041455),(45,918821195469520929),(46,102816619135090),(47,15704457327),(48,6899870500373311791134),(49,100616455241842),(50,62126165327889),(51,1053968770467283059),(52,119859250643054),(53,102815948431406),(60,842268248410013742),(63,4026925088),(64,117655932395630),(65,981871588105109534),(66,4026990640),(67,711601180475916318),(68,85769960300575),(69,409845160357371926),(70,3154460707),(73,17594266632206),(74,1058472920723677298),(79,127008761110574),(80,78617229123610),(81,1058448720527736864),(84,127008291610783),(85,963884131992625262),(86,512562186890476939752652406815),(87,8523233532200287608864),(88,8188248174),(89,118210050777247),(90,128656685842547),(92,531455546046595094),(93,113257550340207),(94,120407127375905),(96,4026990624),(98,1058448727105191982),(100,119858445303919),(102,531454995955236886),(106,1053968770467315830),(108,126456320385082),(110,100066161795102),(115,14698111004),(121,1277980),(122,391843957598060575),(123,963800558974787598),(124,128653062004760),(125,355810211233259546),(126,66524480462880),(127,8670960626971792859293),(128,8523382166934332498065),(129,1058472918575366190),(130,12684034080),(131,1053903339659911200),(132,129207314800797),(133,64987437582178814188961903),(134,126458199490670),(137,824258247879999602),(138,7600761162795118428192),(139,101712409255968),(142,222653386407942),(145,85772108693537),(147,1425454),(148,14429650968),(151,100063746351214),(154,837755302798901281),(157,1058472920723415154),(160,118209782210674),(162,1040432130981879922),(165,100615985537169),(176,4206118886174890213382),(177,6936818041063652671602),(178,68727597342752),(183,1040432129304018990),(184,3800421123141765816351),(185,12081004712),(189,69823841746828046554751146),(191,67078330392679),(193,981870488727281691),(195,4464575984431777832985),(200,69822365984779753204473971),(201,932347938948333688),(202,1040455770481934478),(203,126457662619766),(204,450657327019011344221692411935),(207,63229301317719),(208,1058472918306930734),(210,1058448728514576504),(212,127008761127078),(213,1908873),(215,126458467835994),(216,963835745158955040),(217,1058470170803527726),(219,134155116961906),(220,4280162589091381600311),(221,6862900429039982198814),(225,14429413491),(226,128654404575279),(227,102816082419832),(228,8080642291466648273050),(230,119854687215726),(231,129207784415402),(234,644071375254192175),(236,67078330368055),(238,986407079609893021),(240,302092128416821739677337133103),(244,30239724085265),(245,544983388365709337),(247,128655343665210),(248,1053929182143037470),(249,60476293931022),(250,8670811983992618975386),(253,96768432914478),(257,14905419600110645796898),(259,819734301045547040),(261,128655075237994),(262,56522964056005322836549663),(263,67077591982135),(272,86869069914142),(273,711635819253063710),(274,102262501171310),(277,128655411290235),(278,12148170866),(281,12282388594),(282,12550824050),(283,119854485848151),(285,117659958984814),(287,981850696645730379),(288,8523328107793737719923),(289,409870999954382877),(291,67077591719966),(292,67077927714871),(294,102265185591326),(295,1053960524197716082),(297,69820004526785198222139414),(301,126452025442351),(303,102816619552880),(304,842273747042017394),(305,10469253151),(306,917534),(312,927844339320504431),(316,954878582408495218),(318,128656685883470),(321,128656685875318),(323,12214255644),(324,391843407506751510),(325,86871888756769),(329,14362271859),(331,819738698756382743),(333,4464621029225151258671),(342,37783433413509930248003671),(343,990910679505698961),(348,819738702582046743),(351,558513977450307609),(353,116560917356658),(354,1053942378967023646),(355,1053962723153830042),(357,391221394537554136215129939994),(358,67077927714903),(359,11878760480),(360,55313890766013748052492302),(361,126452025417838),(362,55011880739628704281780256),(364,71032915284523648158122098),(365,247715023680618510),(367,562999985160208413),(369,783713204232380446),(370,579410949011887460852303126554),(372,8633895968497119977495),(374,128650780237934),(376,113259899117592),(377,70730683554865774146175009),(378,120407261962397),(380,1058466873409724530),(381,1917051),(383,927784407950286880),(385,1035914783902056478),(387,67078128787503),(389,14228750536),(390,86871888592929),(391,968389382498779286),(393,1035941176207663182),(397,32439351377949),(398,62265509385731685428355104),(401,127007485517939),(403,67078129066031),(404,62126433959983),(405,1053968765031506022),(406,119860592762970),(408,986406528108871734),(409,13825441903),(411,927841584031334432),(413,127005942538286),(414,1058472920589369458),(416,945869731537051763),(417,12148154512),(421,129208120172658),(423,837756400029253662),(424,5829819714361996083230),(427,4353895502947090292758),(430,1035945574254198894),(431,118209782366374),(435,4353823459647710224415),(436,15168397426),(438,549502384041549871),(440,103366643654770),(441,128657491148910),(442,70729023176733765600403482),(443,255041944258718492997242314766),(445,68723436617760),(447,1035946125620854898),(448,113257885909039),(450,13893034107),(451,118205419774062),(452,531487985532100655),(454,126452025376823),(457,1053968768856645742),(459,7986405406),(460,126456052006959),(462,8634112167668318134343),(463,1053944578527313966),(468,14698561693),(473,15168135282),(474,4422025854443397514377411166683165),(476,120410819158130),(478,113809185431598),(479,120410953375858),(481,14430134386),(482,14698569842),(483,102262031114298),(484,12550840477),(487,1035928531555762223),(490,14564294809),(491,1040449725315604622),(493,15436013623),(494,129208120205426),(496,963870386419859479),(497,1053962723153895598),(501,102264782938136),(520,85771571626017),(523,8634058124475138752542),(525,4612235521359708913693),(527,100616455323807),(528,463043376430113066134853124127),(529,8486466157486952202270),(532,102266795671609),(548,14228791441),(551,102816619053134),(552,12282224797),(553,986391685037818015),(555,12214788211),(557,128657491091546),(570,129207784399023),(571,129208120270962),(572,15705358563),(573,15436898419),(574,15705333875),(575,981902374430728293),(576,8486047272690070020125),(580,71032878391039900127920242),(583,102815746965618),(587,981870490875019297),(602,1035907085977788447),(604,711633620028997662),(608,981871590655082529),(612,102815008792726),(615,86871620321313),(616,96217939001489),(630,120960977199218),(637,842273745968218226),(640,134155586650226),(641,134154512908402),(646,17594266599438),(649,103366643671154),(659,129208120172751),(661,103916399558813),(664,1017933926604423282),(665,15705161839),(670,124259042738290),(678,36574175471421786570547247),(686,36574212396444478840692774),(690,927828394321231905),(696,1058473471284658290),(697,14698537165),(698,1058466322848104590),(699,3186983),(700,12617998506),(708,824246703410585742),(713,8321900591),(714,391843406298734618),(715,124259109585010),(724,8375353294700285845542),(725,6899870500374049988638),(728,83572548304929),(731,120410080764018),(747,103366643630194),(752,134153036587122),(756,1017916332539568242),(767,986407080079597682),(784,64878568890427),(799,842274297670320242),(800,119309226369078),(801,8633918500793740501106),(854,981871589849776161),(855,103366643671197),(860,15436013683),(875,12483256435),(880,995410978652020850),(889,837756400364838942),(893,15167873138),(897,15436726383),(898,1035906536960811024),(901,846779546565058674),(902,15436464239),(906,12617998487),(908,126456320450662),(910,83015275634702),(912,842273747041992818),(922,15704973435),(929,846779546565034098),(930,14630740083),(931,15704481907),(937,85765665447968),(938,85769423659067),(944,8523287577596651708530),(946,129207314800799),(947,128657491705979),(949,788217906391629969),(951,15436791927),(952,120960977617055),(953,391843406298734606),(955,12215115830),(956,14362787959),(957,15436529783),(958,837769594504372278),(961,113812742217870),(962,96217938968721),(967,544997684231585830),(968,4464643552723061112888),(973,1040449725315407986),(975,932341340871843994),(979,1058448728514576498),(980,14631256187),(984,1040432130981847154),(985,100616455315570),(989,7600743172038122463310),(992,14362312823),(993,113261912449102),(994,563012079788089376),(997,563016481593065532),(1001,117658348347422),(1003,100066162303006),(1004,113260301770782),(1008,102815075917977),(1010,8634062633025789968498),(1015,932341340804694166),(1019,120410952958111),(1022,4353827965996921970713),(1026,4612208499212188868637),(1027,128653464559646),(1029,963857189864063006),(1030,12483526717),(1039,86871620124705),(1041,355810761995763743),(1042,1053962173465280654),(1044,15705358447),(1048,15704899695),(1052,1053945129088696474),(1058,37783433377478385053810730),(1059,102816753819802),(1062,86869271273502),(1066,1035945575932575886),(1074,10201014327),(1080,66524144861216),(1083,1058448728581857422),(1086,120410953302203),(1089,103915594293390),(1090,96218677321870),(1092,7785332210516859183202),(1096,1058466323049865370),(1110,118210788810902),(1112,3837386685927263756335),(1113,8671005645374336917646),(1121,118211594494102),(1126,12416557208),(1131,12215058489),(1134,128657021952174),(1135,121506706440334),(1143,1035928531287408799),(1145,37783433386475137605541914),(1150,1058470169796796570),(1151,7489927596308643373082),(1152,517946396431851546),(1157,64878904459323),(1159,126458467934310),(1161,128655075270710),(1169,12550660249),(1171,65893172346856601891029021),(1172,86871082672158),(1175,819741996821512222),(1177,1058449279075868826),(1178,711652309981650974),(1182,71032767710572707816292511),(1189,134702725243050),(1192,1040449725517127830),(1198,986376289995956366),(1210,87971601817753),(1212,544997684231815238),(1225,544999332425162777),(1228,508936997617008665),(1240,113262180917326),(1247,846779545021571226),(1251,68723436617776),(1253,102264246067216),(1255,86871619608606),(1258,1058448728716075162),(1259,4612167953620597465117),(1261,968374537144442910),(1271,8375371313497647243346),(1276,563017031415980061),(1279,100616052662426),(1282,86871083188257),(1297,972895730301067417),(1305,16443408573),(1311,15772377293),(1312,932346290217803935),(1319,102816619479190),(1330,932333094467485841),(1336,127008090284239),(1337,129207784661199),(1352,15705260155),(1358,127008761372879),(1359,127008023109787),(1361,128655075172406),(1363,14315123789751940145186),(1366,102816485294234),(1371,1044962122311000233),(1372,124807925784691),(1373,12214255646),(1375,102815008792718),(1378,8670987648019868377263),(1380,100066027577372),(1382,1040428282691272873),(1383,66498447071048940483936400),(1402,1058445978594369566),(1406,6715326479746960982030),(1420,8523413693780991590574),(1425,508967234186854414),(1428,120410684514446),(1435,711647911263723535),(1441,986391134678106271),(1442,120407261962393),(1443,4612231017210325721117),(1446,842272098311438490),(1456,1040455773099507878),(1458,14698143897),(1462,101716571013289),(1467,87421443293326),(1469,118208238706845),(1471,118210050654367),(1474,1053962723422486682),(1476,118208171557006),(1484,36876296268389995665547306),(1506,1058472916629209118),(1507,15704481904),(1508,1058432781971808286),(1515,126457662529583),(1518,7600878300365559554063),(1520,770176012641493006),(1522,62126165450784),(1525,1058466322848276625),(1529,103916131229846),(1530,100616052662429),(1532,70730646931632093518160014),(1537,126452159619177),(1538,101167351988383),(1541,100616052662414),(1550,968375087236792473),(1561,981870489063325789),(1563,129205234262191),(1566,990912328102273181),(1570,8486430102296889712670),(1574,37783396492999086157029405),(1575,4464630029828476837910),(1577,103366643867802),(1580,1040418383730794526),(1584,126458199982199),(1586,128658296397871),(1591,463918595744325646),(1597,963870386016215063),(1599,1035927977906790439),(1603,391843957598109727),(1612,544997681010171936),(1617,128656685785135),(1620,1035914785915191329),(1628,842269349196734606),(1635,13825335343),(1643,819741997626818590),(1651,8043744286519219970071),(1654,12483256432),(1664,113261912113209),(1667,126454441369630),(1671,126456051982451),(1672,15704998011),(1673,119858982215770),(1675,128655343722619),(1678,12214829175),(1679,128653464657950),(1683,102266796171322),(1686,117661569572942),(1688,12214788208),(1689,981886985562972214),(1695,14362271856),(1696,8670987648569691291822),(1699,1040455773166624918),(1710,7986897008),(1712,118210050850999),(1717,117655999504470),(1718,963857189662777374),(1722,120408805474463),(1724,355810211233259542),(1727,117657408823312),(1728,8486430117692468551751),(1735,8255332464),(1743,128658297176175),(1745,981871590654828571),(1748,15436021871),(1760,14630740088),(1762,15704481912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567623 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x761df88c30911 0x1b8a01bc00f0219 0x17e465480550e0a 0x4fc099810f096a) (w 0x1201dc7030272 0x3201bc001006e 0x1ea401b803b09b2 0x1bf202cc0050002)) (q (w 0x2f2036c6810a76 0xdc08780590dae 0x2fac5024037800a 0xec26c870d1052) (w 0x43c02c80370e06 0x2c2000c0050002 0x76434040059a1e 0xee3dd86a6806f))) (q (q (w 0x198a02cc3c70cdd 0x14a448540b7809e 0x1a9a05ec00f0016 0x58205fc6f509b6) (w 0xe406680b90472 0x94286801502fa 0x963ec81ba802b 0x63a01cc31503d5)) (q (w 0x70409340c783be 0x12e0ef804a8197 0x49a066c1f9024d 0x7fc09340d183fa) (w 0x36e0c6812681af 0x49a086c1df0e19 0x6240934045808a 0x46610a81268223)))) (q (q (q (w 0x49a08dc1df1061 0x2214093411f9106 0x4960ef88dc8243 0x49a09bc1df1631) (w 0x2db4093414f959a 0x55e562812682ab 0x49a0acc7ef024d 0x1e14093415b9482)) (q (w 0x5865f5812682bb 0x23ba0b5ccb9024d 0x77c6a0417783be 0x58e0b1812682f3) (w 0x49a0c0c1df1071 0x30dc09341858ed6 0x63649981268313 0x49a0c7c9d5024d))) (q (q (w 0x1e7c09341a791fa 0x6f612f8126836b 0x49a0e0c1df07c5 0x21dc09341cb956e) (w 0x186030812683a3 0x49a0ebc7a7024d 0x11d409341db8f62 0x7960fa812683c7)) (q (w 0x49a0f5c4d1024d 0x5ec09341a5834a 0x71e0e3812682f7 0x49a0c9c193024d) (w 0x2cc0934195832a 0x6460c881268167 0x49a0f6c1df05c5 0xb409341f58b56))))) (q (q (q (q (w 0x7260ef81c8805b 0x49a0fbc8b3024d 0x77c0644145828a 0x7e613881268193) (w 0x49a0efc1df05b1 0x40409341fd8482 0x49e007800a8203 0x6e20bcc5a902f1)) (q (w 0x4cc01041b9909a 0x84e0cf865a83ff 0x96a0a4c1490041 0xc6c300421587b6) (w 0x87e3aa80fc842f 0x89e13a831b0c05 0x38e02280e30ae9 0x93430c817f0c29))) (q (q (w 0x37c0f5417f8002 0x53401040df8b5a 0xcc086870303d7 0x272a019c17f071a) (w 0x1963d4816100ca 0x2c3fb846105f1 0xfac03289b10072 0x1ea436b8ced16ca)) (q (w 0x3264676406584ea 0x5fc019871900ca 0x38c0b081228067 0x5fc0ff803280cb) (w 0x26c2071c3db032e 0x2d141f580650072 0x4cc07187190f52 0x1960bf8033024e)))) (q (q (q (w 0x5e43d440e3842a 0x5846c0829a82c3 0x1c64676817d0946 0x49c1ed810d01c6) (w 0xe32019c0650066 0xcc03680331b52 0x185426c86188067 0x18643e2861e80cb)) (q (w 0x9cc048802c80db 0x1c1cb80248123 0x2032012c0330a4e 0x21c4060821101be) (w 0x94434084290cfa 0x37e0a68b7a8183 0xcb405f8b470665 0x30406f80f30162))) (q (q (w 0x149c01280a90e8a 0x960198007072e 0x2a608481b90c21 0x24042f340c18016) (w 0x1f6406080171b46 0xe5c30486f30162 0x3060128033000e 0x17b400b83b50d05)) (q (w 0xe5c058805903d6 0x1a040608033000e 0x53417a40598dae 0x38e13a811481bf) (w 0x2fc07184db043d 0x1742071c01701be 0x313a01dc03b0ffa 0xec26d85df0572)))))) (q (q (q (q (q (w 0x2fc19683b112ea 0x242c128814d0042 0x85c1bd82268077 0xb7c37e403b8076) (w 0x1b2405f81491592 0x38c01d886504ea 0x30402c821d1216 0x2c0198007072e)) (q (w 0x49a012c251004a 0x130201dc7d90152 0x1f6401d80170372 0x1c1cb86090376) (w 0xee01281270066 0x4cc01d80210011 0x2f40124009804a 0x264c17840598012))) (q (q (w 0x2a605f89750176 0x3cc5b2814305e1 0x3ca05ec1330042 0xcb405d8333100a) (w 0x2402c80a9017a 0x49c099803b0042 0x137401b4009804a 0x271a012c0090cfa)) (q (w 0x137437b82b303c2 0x9d436b80251216 0xcc0038009072e 0x1a041c486f4804b) (w 0xcc0038397004a 0xf7402740078012 0x960cd81728013 0x1e01980070011)))) (q (q (q (w 0x2132004c0ed02b1 0xd4430f40338002 0xee0008806806f 0x7ba02cc11b0161) (w 0x2a61288d27000e 0x99205dc001048d 0x344405d40bd8002 0x41c05fc0070177)) (q (w 0x2fa054c0070152 0x1792060c0070076 0x14ca071c5c1028e 0x4cc00380bf0042) (w 0x17f2010c0c10152 0x2ea054c5df0286 0x1e01080070236 0x1dda010c045073d))) (q (q (w 0x9bc19d40bb800e 0x306053816e817f 0x2092004c0a70011 0x455d40ed97f2) (w 0x341c1814107800e 0xe1408ac0010213 0xe141694149820e 0xe6c0854161820e)) (q (w 0x23fc42a410b861e 0x6bc03d810b0016 0x114004838502c2 0x41c0538159019e) (w 0x66c02140098292 0x56c3d9807b119a 0x29c0ac8b770012 0x260838149008a))))) (q (q (q (q (w 0xda021c0451815 0x40d0860903fa 0x30201bc009020e 0x41c0048037008a) (w 0x24a41de80d0806f 0x187c159807f0402 0x41c06d80010c12 0x36c01b80210012)) (q (w 0x27ba01bc009020e 0x184404f80330762 0x40d080170fa6 0x49c00781330086) (w 0x1c01b8053070a 0x440540338012 0x14c1c2800f0076 0x840198007006e))) (q (q (w 0xdc02980db0066 0x21a004c0070012 0x341c1934021817e 0xb4a019c0010c32) (w 0x240838385021a 0x29c11983ce806f 0x41c00483850066 0x5043b74033806e)) (q (w 0xe145e48222806f 0x1c004861d0c0e 0x93c3e9403b8002 0x187430c83270a2e) (w 0x2401d8607070a 0xc9a01dc001000e 0x22021c0070efa 0x13b2043c38500b2)))) (q (q (q (w 0x199205fc3c50dc2 0x10e00380090086 0x12b402181df016d 0x10e0198009000e) (w 0x10c33184e30c41 0x10e00480070ca6 0xe140048327003d 0x77c02740b78086)) (q (w 0xcc00480b70183 0x2a021c043010e 0xcc28b851b0f36 0x302043c0430076) (w 0xcc00485270526 0x93c0d840b78086 0x2dc37a83230412 0x10c04386810cd2))) (q (q (w 0x260198009000e 0x50c02085890bc5 0x2fd404386010822 0x2402981330076) (w 0x1b43044009800e 0xee6b683268067 0x362021c521064d 0x1ae400487031216)) (q (w 0x454000824c80db 0x1b405f80ba810f 0x1dec02640b7810e 0x2400386571a66) (w 0x1c0c034404d816e 0x13401b80b70012 0xca01bc08700da 0x54c6ba40338002))))))) (q (q (q (q (q (q (w 0x534025895c809b 0x1824010803680d3 0x8600080070c0e 0x2ec01b8451015d) (w 0x84018802100db 0x21e0a88c048043 0x82057c13b009d 0x86006806d0066)) (q (w 0x400787d3069d 0x8400080090fb2 0xce053815c8003 0x13c036c5210449) (w 0xcc663804d024e 0x840298001006e 0x49a05bc009000e 0xca205dccc7059a))) (q (q (w 0x52c043826f101a 0x8402980010066 0x30cc1ba4087800e 0x146c69687c10306) (w 0x21c09a84970162 0xcc66380b70ece 0x3c004814b009a 0x840298001024e)) (q (w 0x36c20f4033800e 0x12c2c4404d8266 0xdc02680090266 0x8400380530002) (w 0x1b409340878066 0xdc0268009198e 0x8400380530002 0x1a6034804e80db)))) (q (q (q (w 0x178a05bcd170161 0x2dc28d8d7f028e 0x1b409180e300d2 0xcc0268cc7010e) (w 0x3c0048001006e 0x1c0108053024e 0x1e1478001817a 0x2600083550b6d)) (q (w 0x41aa81b308f6 0xce0eb80008043 0xaa201bc8290725 0x2026c001058e) (w 0x6fc00040698452 0x21e065800080db 0x205bc2350001 0x3a400040bd81e2))) (q (q (w 0x3060778000817f 0x2065c29f0001 0x3ac00040d181c2 0x386072800081b3) (w 0x2071c2a30001 0xa9400040e5854e 0x3ae154800081d3 0x2077c2a10001)) (q (w 0x8bc000406b80d6 0x41e14c800081e3 0x2085c2c10001 0x1f84000410d853a) (w 0x4d64918000822b 0x209dc93d0001 0x49400041419296 0x50e55f8000824b))))) (q (q (q (q (w 0x20a3c48f0001 0x26fc00041498af2 0x5462eb80008297 0x20abc1570001) (w 0x1e4000415b8bc2 0x576527800080f3 0x20b0cb7f0001 0x17a4000416f908e)) (q (w 0x5fe31f800082f3 0x20c1c6430001 0x5ac000419b8792 0x6866b0800082d7) (w 0x20d7cc530001 0x1c2c00041b186e2 0x6e635780008367 0x20b1c1630001))) (q (q (w 0x60400041bb969a 0x6fe61e80008303 0x20ebc7210001 0x63400041898312) (w 0x63e0c78000831b 0x20d3c1a70001 0x14ac00041df88a6 0x6f60de800083c3)) (q (w 0x20f5c7430001 0x1c5400041c18382 0x28e051800083df 0x20fec44f0001) (w 0x13ec00041d183a2 0x846210800083ff 0x2030c0610001 0x8ac00042158ec2)))) (q (q (q (w 0x6de0db8000842f 0x20f1c1e30001 0x69400041e583ca 0x8761d98000834b) (w 0x20bdc17b0001 0x71c000421f955a 0x64e0c98000838f 0x2112cb430001)) (q (w 0x64400040b38166 0xfe01f80008323 0x207fc0ff0001 0x83400042278992) (w 0x7d60fa8000841b 0x2081c1030001 0x21f4000422984c2 0x7de0fb80008457))) (q (q (w 0x2062c0c50001 0x7e4000405d80ba 0x6289800083f3 0x5ca003c0070029) (w 0x87c03c80158242 0x1bbc42286fc80f3 0x8be23c83688243 0xbe1bc802f03f9)) (q (w 0xb4a07ac27501e9 0x732118cd9f0e6a 0xdca11ac8290ef6 0x8fc37742399052) (w 0x2c2090c1210d4e 0x2dc071423d8056 0x24c01481f681c7 0x37405141f7819e)))))) (q (q (q (q (q (w 0x67c30840a383ee 0x8fe039837e81bb 0x5aa06ac77b01a9 0x364019416b877a) (w 0x11406280ec8483 0x8401b40ed8166 0x1dec0438066848b 0x69c0264067848a)) (q (w 0x136122847b00ce 0x19e21c83b90859 0x11e20d3c021045d 0x19c1df853d0066) (w 0xe741b38912848b 0x2c3bd80d51a3e 0xcc5c283ab048a 0x78a026c04d034e))) (q (q (w 0xde01b80d588f6 0x41e0838a330a01 0x1dcc67380d3050d 0x34e005850d0126) (w 0x195a0d3c0370065 0x198c2f5866b13ae 0x8e2122c65b0032 0x136026877b034e)) (q (w 0x35411a41a7817a 0x6740664235834e 0x7dc026419d8346 0x68c03280828347) (w 0xdca010c0210ef6 0x1dec4148065834e 0x28c02640218042 0x2c2ca8244809b)))) (q (q (q (w 0x1346cf80648147 0xca010c77b0042 0x384011404d81aa 0x13406a802100cb) (w 0x16c03b83a88043 0x8423c821c80b7 0xcc1174021846a 0xce01b80210182)) (q (w 0xcc01080d901d9 0xdc120802081db 0x2a44059835c806f 0xdc6cf80330042) (w 0x3540fe402181da 0x132019c02106f2 0x25e43644037817a 0x65c4878539062a))) (q (q (w 0x1740fe876f0016 0x55c236847b047e 0xcc01081bd006e 0x1cd40584033809a) (w 0x84019802e806f 0x840198231005f 0x7ac2cb8106809b 0x11e4010804d0466)) (q (w 0xb4c0eb40d58066 0xbc6cf873501aa 0x1bea010c0210066 0x840198479009a) (w 0x24c01480d68043 0xce22b823c805f 0x3d4403404d831e 0x2c0268aa300be))))) (q (q (q (q (w 0x63c23e8021153a 0x1c40808ace809b 0x8421e83a90776 0x7d409c802680e3) (w 0xde42b98071004f 0x1ab2038c133001a 0x4440ca83bd033e 0x1ac010819b02e6)) (q (w 0xef42dc40d588fa 0x135c088813f032a 0x66c06a8173100e 0x341bc806b004e) (w 0x840c7847d00e2 0x8454e800b009a 0x9e2013c18f08fa 0x9e2026c067078a))) (q (q (w 0x1c653883c3080e 0x6405880fd00bd 0x1de4155818f0056 0x116a06ac0e900e2) (w 0x2c411082e90116 0x63c01580d501e6 0x3a403887790016 0x17741de80548117)) (q (w 0x88426b813d05e6 0x22c09980230162 0x3402680710ef2 0xac010802701d2) (w 0x14cc0194027831e 0x8f2019c18f004e 0x344a026c18f0a66 0x1f0c3f284cb1732)))) (q (q (q (w 0x1de46988d1d0416 0x63c299802b009a 0x3ac0d680270066 0xce3a3812e804f) (w 0x9d4016404d810e 0x2a8c02f880705d2 0x1a40b98111009a 0x1ac0108a9d0016)) (q (w 0xa0c043847d004e 0xb6043874708ae 0xef4026c0c3099d 0x72c0ca81a90356) (w 0x1a403a81730222 0x11f4035802100de 0xb41418133010e 0x9c04384570e8e))) (q (q (w 0x19aa016c027016e 0x78407980fd124e 0x3f400c405f8556 0x224402f816703ca) (w 0x1f40c682ab034a 0x10cc3e58afc80bf 0x335a034c00b085a 0x12541fd806901a6)) (q (w 0x6940b981d3019a 0x63415580c50052 0x78c03a821f00fa 0x1a60108027005a) (w 0x1240348119029d 0x9c01080c500be 0x3f4551405f805a 0x64c07282ab0162)))))))) (q (q (q (q (q (q (q (w 0x17c3a38457005a 0xa2a02fc05f00a2 0x1e40b983bd0216 0xb402f80e5043e) (w 0x42c131806080d3 0x87c03c81730092 0x17c016806901ca 0x1bc03a804c8093)) (q (w 0x53c0aa819d0232 0x8402f81330092 0xb40a3802d004e 0x195c0cc865a804f) (w 0xb630386630cd6 0x187c426841b0bcd 0x201c06e40498c22 0x16545518212809b))) (q (q (w 0x2a7400580bd009a 0x11f401380cf0042 0xac22b8283010e 0x17e04380270196) (w 0x38407981390099 0x17c0938087017a 0x2f4013405f804e 0x21c01582e480d3)) (q (w 0x18444fc861e80df 0x2c3bc850900de 0x2f454f815b01e6 0xac08680cf0362) (w 0x17c04380270196 0x275c689406f8042 0x24401640718f86 0x3474038820a80f3)))) (q (q (q (w 0x1e43eb841680e3 0xfec24a840d0252 0x1bec039807b07ee 0x9c08680bd0362) (w 0x17c0378021010e 0x17c03781f90476 0x21c01380cb0056 0x1e60fc80b080df)) (q (w 0x17c03781b10045 0xb2202fc027021a 0x3341de81d30686 0x1e0c10c406f81ae) (w 0x2ae405081d1023e 0x73c024806f0222 0x1d1407081890556 0x9c0678021017a))) (q (q (w 0x1cc456406f80be 0x33c0178ab900e7 0x38403781570092 0x1d14155802700be) (w 0xa4069402f80d2 0x1bc16781d080df 0x1d141558049005e 0x52401380e100d2)) (q (w 0x313432d402f80be 0x165433286630cd6 0x2c07080f3009a 0x33c0108193153a) (w 0xbc23e805f004e 0xbe017805100d2 0xab4024c0bd0981 0xc34044846d0a6a))))) (q (q (q (q (w 0x384145806103c6 0x1360178127004e 0x3cc18688f30091 0x1d1c09380cf01c2) (w 0xbe0178027009a 0x50428084950f05 0xef406b8015045a 0x2840fd401582d6)) (q (w 0x33c05e8a91058a 0x17c0178103004e 0x74c16440498042 0x54024834301c6) (w 0xbc02f802701c2 0x1cc05140158042 0x1bec155849519ae 0x5402f80cd0292))) (q (q (w 0x33c010802f0206 0x1c40584049804e 0x24bc07080f303f2 0x2a4400a80490402) (w 0xbc0818027017a 0xbc01380650042 0x21c078817a802b 0x54013c09f08fa)) (q (w 0xc14161402f8042 0x5bc0b98215064a 0xde40bf806303d6 0x8cc1af806b03fa) (w 0x8cc0bd81db01b6 0x8400a809f005e 0xbe29082ec802b 0x2a024c10b01c9)))) (q (q (q (w 0x3f40e3404d846e 0x1ddc0a882ab0286 0x54010806b0322 0x4cc0da807880a3) (w 0xbec059877900a2 0x540358191010e 0x64405b81bb0042 0x14600a802100d6)) (q (w 0x116022811f01c9 0x5243bb82ab01f9 0x2d400a8051034a 0x2cc01f80450ef2) (w 0x116010801500a2 0x4cc0c281350245 0x2cc01f8049008a 0x51c00a802100a2))) (q (q (w 0x1dc0ac403f80a2 0x85c125850300f2 0x644081822d02c6 0x8401f816902da) (w 0x36400a80b30ef2 0x84013803f802a 0x8400a803f028a 0x86687825b002b)) (q (w 0x1ba460188b10d51 0x35ac29a8d8f0cd6 0x208c35340278386 0x29cc013403f98fe) (w 0x9e23d87450e8e 0x1160e187731ad5 0x8600a80270041 0x52013c15f0119)))))) (q (q (q (q (q (w 0x10c3324049864e 0x35e400a40438016 0x331c291838680a3 0x2c202fc0f7002a) (w 0x17c30f806198b2 0x842918015198e 0x1aa429a81d880bf 0x17c00a803d0d4e)) (q (w 0x1940f3833680cb 0x17e00a805f007a 0x187c3068c59060d 0x148c010801500be) (w 0xa405e857480bf 0x1163a28747008a 0x52032c4dd0159 0x114124406986da))) (q (q (w 0x148c00a806500be 0x1a2022c05f008a 0x114010861f18b2 0x42022c0450c32) (w 0x54332865d0c46 0x114303801517ba 0x1904538804280bf 0x17c00a866b0a6a)) (q (w 0x842010c0450042 0x2f40e4404381e2 0x10c3544045802a 0x5419380150a6a) (w 0x8402282930006 0x62c03681728007 0x99c13680eb02de 0x7c08b81a08087)))) (q (q (q (w 0x204022c021002a 0x5466380030e8a 0x2f9407889da8007 0xc30c8021002a) (w 0x35b466384b880bf 0xe00a800300be 0x6a02fc71d05a1 0x80c553811d0aee)) (q (w 0x187a00dc1f3040a 0x82402f40658a6a 0x2544236888880d3 0x10e1c28d470086) (w 0x164c00d81650de9 0x5c23f805f0022 0x33c021800b012e 0x14340478093004e))) (q (q (w 0x842458251002a 0x1a46ae40118006 0x4601080150022 0x4401483d70155) (w 0x602008c0030042 0x11a00bc01501e2 0xc008838508fa 0xc1c282d30042)) (q (w 0x137400f40118042 0x4600a80110037 0x5430c80450075 0x840018011070a) (w 0x4611b81268007 0xc29a8a3f00b5 0x4e400a80f30176 0x49c29081cd0006))))) (q (q (q (q (w 0xbb400a8cc70006 0x49c2908015198e 0x98c001401f8006 0x6fc1aa81248043) (w 0x5401083a9087a 0x6c008401f803e 0x46001801f002a 0x88c00a401b80ca)) (q (w 0x4400181270a42 0x2f8411240038036 0x540258b888023 0x2fcc077401b8006) (w 0x7bc46b8104803f 0x4dc1c940218136 0x8aa013c01508fa 0x54c0b0403b86aa))) (q (q (w 0x4aa00dc0030036 0x1dc021c04b02a6 0x82400840459652 0x31c5b0803117ae) (w 0xa409d81bb02d2 0x54c095812d00ea 0xc00a801b008a 0x4402588de8023)) (q (w 0xc00a80450ee2 0x29c02181308023 0xc00a80110053 0x54663804c8023) (w 0x27fa008c0110036 0x89a00dc00302a6 0x2fd400880030042 0x460018011029a)))) (q (q (q (w 0x12010c15314c9 0x1601d87450a4e 0x1b9c36084810bf1 0x149c01d800509ce) (w 0x1d940014005802a 0x140058521039a 0x137401840058022 0x160018015000a)) (q (w 0x140dc82ab040d 0xc0088021002a 0x1b45f982c8800b 0x6bc0758451014e) (w 0x16001800501e2 0x540028ca30065 0x4600180150052 0x11f409b8c65004d))) (q (q (w 0x9e0088005002a 0x9c0058005005d 0x16e40f48662804f 0x5401384e30bba) (w 0xc0088021000a 0xa340e2801e8023 0x99c1e7818b119a 0x4407880a702ba)) (q (w 0x160018015000a 0x14008c1350005 0x37c19480a8800b 0x235c0a582ab002a) (w 0xc00281330036 0x1d141c040118022 0x49c29080150022 0x14099812d0082))))))) (q (q (q (q (q (q (w 0x12c00a40118006 0x4cc0018011025a 0xc9c2d8401b800a 0x6c03b8341022a) (w 0x4ac0938521002a 0x4400180050266 0x52001c00301b2 0x33c0ff400597ca)) (q (w 0x546bc8093011e 0x5401e800303fa 0xbfa008c00303fa 0xc5e2801500a2) (w 0x14c419e82ae8037 0x133c05f843d01fe 0x13c23b81330046 0x235c00d801f8006))) (q (q (w 0x86001834b07c2 0x9e2e282730c0d 0xcc42f582430cb5 0x35e414b8c7b0032) (w 0x1a014c003002a 0x195c34f8313052e 0x8400a80030052 0xf8400e8082800f)) (q (w 0x18540be80b9011e 0xc003860715ea 0x76010801517ae 0x1e00e8007004d) (w 0x318446b83571951 0x1c007805307c2 0x2ba003c0150042 0x2f94006401d8006)))) (q (q (q (w 0x273c00286188043 0x177a002c0070022 0x13a401e813d1646 0x8a40d6801503fa) (w 0x24d43c840278006 0x32a40138619139e 0x49c011876f103e 0x1c00e8005001e)) (q (w 0x2f7428640058006 0x9f402b40078a52 0x9e00a8ca31af2 0x52014c0f90161) (w 0x266400640218042 0xcc400c802c805f 0x540028003005e 0x14013402d8252))) (q (q (w 0xf84003802d07c2 0x1e00a802d0016 0x14c294813d0051 0x146518007024e) (w 0x266430c4007802a 0x9e30385c5002a 0x9c0938d1f041d 0x1465180070c0e)) (q (w 0x6cc2f34007802a 0x17403f82ab057a 0x3c00682090022 0x9e0038003002a) (w 0xc0fe80fb0029 0x177416585d48053 0x49c09e813901ce 0xc0fe80150052))))) (q (q (q (q (w 0x140038017019e 0x1c39a80271016 0x1600a80051946 0x82003ca33036d) (w 0x19c003401791ae 0x4cc00180c103be 0x1a6c01c86c8800f 0x49c15f890f0a72)) (q (w 0x2f5c08783970162 0x15342ed4021802a 0x842e885e30bbe 0x13c00a8127000a) (w 0x140018017000e 0x704003c0050eee 0x1de41b94021802a 0x1c6518017001e))) (q (q (w 0x1d4a003c021002a 0x7fc13380d104de 0x1c0018233002a 0x1c00280a7000a) (w 0x5406c81808043 0x5da013c0030466 0x4cc0138015003a 0x1600280070042)) (q (w 0x141bc81fd002d 0x11dc53940078006 0x6416a866a802f 0xc00440198cca) (w 0x9e1298dc48043 0x3e42ee84e30475 0x7f40078015003e 0x4f4001800506f2)))) (q (q (q (w 0x5c4654401f800e 0x14c0938015003e 0xde40fe800711ae 0x32a200fc003000a) (w 0x171430f8061030e 0x207c3bc801f03da 0x1c007812700a6 0x141bc81fd002a)) (q (w 0xaac00040078006 0x235c0068209010a 0xc1bc81fd002a 0x1ba2000c005000e) (w 0xc04a40058656 0x6c6bc8d00800f 0xc7400a401b802a 0xa622080fe803f))) (q (q (w 0x370200dc0990035 0x326401f402d9932 0x7e00a801f0412 0x2c00b801b0031) (w 0x1e0018015000e 0x4001840d0bfd 0x5400f8018802f 0x1c00b800b0012)) (q (w 0xb400640078006 0x1c02780150732 0xf0c01a40098006 0x15a005c0030002) (w 0x1984273866b0a72 0x13c3bd80090cb6 0x1e0018015000e 0x5f401080170845)))))) (q (q (q (q (q (w 0x181c0018bc50c2a 0x2bd40418015000e 0xc00a800703da 0x31140ba878e800f) (w 0x5c04e860f00c6 0x18740fe83790002 0x7430a80030c32 0x740088d070106)) (q (w 0x5400381fd09d2 0x27400040078006 0x99c08980248013 0x8a4036800900c6) (w 0x2600080030466 0x159459b8c6f0969 0xcbc1ca84490ae2 0xd5418581dd0672))) (q (q (w 0xa40df806707aa 0x4cc00a843d017e 0x1c0118001024e 0x33c106400d8006) (w 0xf410482db010a 0x1b9c34f86e304ea 0x13c00a81270132 0x8c0048053001a)) (q (w 0xdda00bc0070006 0x660be8127007a 0x1a8c00dc4a30ab9 0x5c0be80190d4e) (w 0x14c00680150192 0x1c00180230012 0x214070820c802f 0x1b9c37182750412)))) (q (q (q (w 0x13c093800900a6 0x15200cc0150006 0x321c00982e703aa 0x3400b801902fa) (w 0x240938053002a 0xc00380230266 0x5f400d400d8002 0x2f1430a86190c3a)) (q (w 0x24029800d03da 0xc00a80070046 0x371464c8bc6800f 0x3613a8dc48013) (w 0x400182850305 0x244c00480148027 0x10340054009800e 0x2402c400b8002))) (q (q (w 0x2c3bc8007002a 0xc00680268013 0x14c09385290162 0x1c00a80090236) (w 0x2409380530132 0x86c0be82888017 0x1c00a802b000a 0x2409380530132)) (q (w 0x14c29480b10016 0x2409380070236 0x14a408d81f1002a 0x54004812700a6) (w 0x260088005800e 0x2e05f81e103d5 0x7f42748007006d 0x3600a8003000a))))) (q (q (w 0x3469f851b0241 0x8a400981ad0016 0x2400781270046 0x1c27483790e6a) (w 0xc00281fd002a 0x18c24a81788013 0x10340528c1d1446 0xe00182330002)) (q (w 0x186400187d30091 0x2400380050e6a 0x1439a80090212 0x8135000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h32 h67 h69 h73 h95 h96 h112 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1182,Z2231,(R Z3959 u124 124)⟩,⟨(R u73 Z486 73),(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),(R Z4063 u124 124)⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z717⟩,⟨Z937,(R Z1983 u167 167),Z3553,Z937⟩⟩,⟨⟨Z288,(R Z1260 u9 9),(R Z2299 u173 173),Z3981⟩,⟨Z544,(R Z1494 u95 95),Z2647,Z4109⟩,⟨(R Z750 u143 143),Z1780,(R u63 Z3030 63),(R Z750 u143 143)⟩,⟨(R u82 Z1007 82),Z2044,Z3866,(R u82 Z1007 82)⟩⟩,⟨⟨Z335,(R u82 Z1323 82),Z2364,Z4024⟩,⟨Z611,Z1534,(R (R Z2747 u119 119) u125 125),Z4127⟩,⟨Z788,(R u98 Z1841 98),(R u63 Z3137 63),Z788⟩,⟨Z1064,(R u73 Z2103 73),(R Z3917 u126 126),Z1064⟩⟩,⟨⟨Z400,Z1375,(R u128 (R u112 Z2477 112) 128),Z4044⟩,⟨Z647,(R u32 Z1614 32),(R u63 Z2820 63),Z4153⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u63 Z3244 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1130,Z2170,Z3937,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1191 32),Z2253,Z3965⟩,⟨Z497,(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2587 82) 98),Z4083⟩,⟨Z721,(R u98 Z1739 98),Z2965,Z721⟩,⟨Z950,Z1991,Z3639,Z950⟩⟩,⟨⟨Z300,(R u73 Z1267 73),Z2311,Z3995⟩,⟨(R u73 Z551 73),(R (R Z1499 u95 95) u125 125),(R (R Z2695 u120 120) u124 124),(R Z4113 u126 126)⟩,⟨(R Z772 u111 111),(R (R Z1796 u67 67) u97 97),(R u63 Z3037 63),(R Z772 u111 111)⟩,⟨(R u82 Z1011 82),(R Z2060 u120 120),Z3900,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u82 Z1331 82),(R u63 Z2394 63),Z4029⟩,⟨Z615,(R (R Z1552 u96 96) u126 126),Z2753,(R Z4131 u124 124)⟩,⟨Z804,Z1866,Z3184,Z804⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3922,(R u18 Z1081 18)⟩⟩,⟨⟨Z405,(R Z1391 u123 123),(R u128 (R u112 Z2481 112) 128),(R Z4048 u124 124)⟩,⟨Z654,(R (R (R u32 Z1628 32) u64 64) u160 160),(R u63 Z2826 63),(R Z4157 u126 126)⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3317,(R u82 Z907 82)⟩,⟨(R Z1151 u151 151),(R Z2191 u171 171),Z3943,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1202 32),(R u112 Z2262 112),Z3971⟩,⟨Z518,(R Z1469 u157 157),(R Z2619 u179 179),(R Z4095 u120 120)⟩,⟨Z726,Z1746,Z3001,Z726⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3668,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z308,Z1274,(R (R Z2328 u111 111) u125 125),(R Z4009 u120 120)⟩,⟨Z572,(R u32 Z1503 32),Z2719,Z4118⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1827 98),(R (R Z3094 u64 64) u188 188),(R (R Z776 u95 95) u111 111)⟩,⟨Z1032,Z2076,Z3907,Z1032⟩⟩,⟨⟨(R Z378 u136 136),Z1341,(R u63 Z2401 63),(R Z4033 u126 126)⟩,⟨Z621,(R u63 (R u32 Z1563 32) 63),Z2789,Z4144⟩,⟨(R u112 Z810 112),Z1881,(R (R Z3201 u64 64) u190 190),(R u112 Z810 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3928,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u32 Z1395 32),Z2511,Z4054⟩,⟨(R u73 Z663 73),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2912,(R Z4161 u126 126)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3445,(R u82 Z914 82)⟩,⟨Z1156,Z2198,Z3949,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1234 u96 96) u120 120),Z2281,(R Z3977 u120 120)⟩,⟨Z531,Z1478,(R (R Z2642 u119 119) u123 123),Z4103⟩,⟨Z735,Z1765,(R u63 Z3023 63),Z735⟩,⟨(R u82 Z997 82),Z2021,Z3765,(R u82 Z997 82)⟩⟩,⟨⟨Z317,(R u18 Z1290 18),(R u112 Z2356 112),Z4018⟩,⟨Z600,(R u32 Z1513 32),(R Z2726 u181 181),(R Z4122 u124 124)⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),(R u63 Z3127 63),(R u32 Z780 32)⟩,⟨Z1048,Z2096,Z3913,Z1048⟩⟩,⟨⟨Z385,(R Z1366 u155 155),(R u128 (R u112 Z2473 112) 128),Z4039⟩,⟨Z633,(R u63 Z1571 63),(R u63 Z2811 63),Z4148⟩,⟨(R u112 Z818 112),(R (R Z1901 u69 69) u97 97),(R u63 Z3240 63),(R u112 Z818 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3933,(R u82 Z1119 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1406 32),(R (R Z2537 u81 81) u97 97),Z4059⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R Z2938 u185 185),(R Z4165 u124 124)⟩,⟨Z924,Z1958,Z3496,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3955,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1184 32),Z2233,(R Z3960 u126 126)⟩,⟨(R u73 Z488 73),Z1423,(R u98 (R u82 Z2577 82) 98),(R Z4064 u126 126)⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z718⟩,⟨Z938,(R Z1984 u167 167),Z3560,Z938⟩⟩,⟨⟨Z289,Z1262,(R Z2300 u173 173),Z3983⟩,⟨Z545,(R (R Z1495 u95 95) u125 125),Z2652,(R Z4110 u120 120)⟩,⟨Z751,Z1789,(R u63 Z3031 63),Z751⟩,⟨(R u82 Z1008 82),(R u112 Z2046 112),Z3895,(R u82 Z1008 82)⟩⟩,⟨⟨Z336,(R u82 Z1325 82),(R u112 Z2368 112),Z4026⟩,⟨Z612,(R (R Z1548 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),Z4128⟩,⟨(R u32 Z789 32),Z1850,(R u63 Z3138 63),(R u32 Z789 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2106 73),Z3918,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z401,(R Z1388 u95 95),(R u128 (R u112 Z2478 112) 128),Z4045⟩,⟨Z648,(R u32 Z1618 32),(R u63 Z2821 63),(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R u63 Z3245 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1132,Z2175,(R Z3938 u124 124),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1192,(R u112 Z2254 112),Z3967⟩,⟨Z498,(R (R Z1445 u96 96) u124 124),Z2594,Z4087⟩,⟨Z722,(R u98 Z1740 98),Z2966,Z722⟩,⟨Z952,Z1997,Z3641,Z952⟩⟩,⟨⟨Z302,Z1268,(R (R Z2323 u111 111) u125 125),Z3997⟩,⟨(R u73 Z554 73),Z1500,(R (R Z2699 u120 120) u124 124),Z4114⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1798 u67 67) u97 97),Z3075,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2064,Z3901,(R u82 Z1012 82)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u82 Z1332 82),(R u63 Z2396 63),(R Z4030 u120 120)⟩,⟨Z616,(R u63 (R u32 Z1557 32) 63),Z2755,(R Z4132 u126 126)⟩,⟨Z805,Z1867,(R (R Z3198 u64 64) u190 190),Z805⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3923,(R u82 Z1103 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1392 u95 95) u123 123),(R u112 (R Z2483 u111 111) 112),(R Z4049 u126 126)⟩,⟨(R u73 Z656 73),(R (R (R u32 Z1629 32) u64 64) u160 160),Z2863,(R Z4158 u120 120)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3321,(R u82 Z909 82)⟩,⟨(R Z1153 u151 151),(R Z2193 u171 171),Z3944,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1211,(R u112 Z2267 112),Z3974⟩,⟨Z519,(R Z1470 u157 157),(R Z2620 u179 179),Z4097⟩,⟨Z728,Z1752,(R (R Z3013 u124 124) u126 126),Z728⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3732,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z309,(R u73 Z1277 73),Z2329,Z4011⟩,⟨Z585,(R u32 Z1504 32),(R Z2721 u181 181),Z4119⟩,⟨Z777,(R u98 Z1828 98),(R (R Z3096 u64 64) u188 188),Z777⟩,⟨Z1037,Z2091,Z3908,Z1037⟩⟩,⟨⟨Z380,Z1344,(R u63 Z2402 63),Z4034⟩,⟨Z622,(R u63 Z1566 63),(R (R Z2801 u120 120) u126 126),(R Z4145 u120 120)⟩,⟨(R u112 Z812 112),Z1886,(R u63 Z3237 63),(R u112 Z812 112)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3929,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1400 32),Z2512,Z4055⟩,⟨(R Z668 u69 69),(R u34 (R u1 Z1663 1) 34),(R Z2933 u185 185),(R Z4162 u120 120)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1949 98),Z3488,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1158,Z2205,Z3950,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1235,Z2283,Z3978⟩,⟨(R u73 Z539 73),Z1479,(R Z2643 u119 119),Z4104⟩,⟨(R Z747 u143 143),Z1768,(R u63 Z3024 63),(R Z747 u143 143)⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),Z3773,(R u82 Z998 82)⟩⟩,⟨⟨Z318,(R u18 Z1299 18),(R u112 Z2357 112),Z4020⟩,⟨Z604,(R u32 Z1515 32),Z2732,(R Z4123 u126 126)⟩,⟨Z782,(R u98 Z1838 98),(R u63 Z3128 63),Z782⟩,⟨Z1051,(R u73 Z2097 73),(R Z3914 u120 120),Z1051⟩⟩,⟨⟨Z386,(R Z1367 u155 155),(R u112 Z2474 112),Z4040⟩,⟨Z634,(R u63 Z1572 63),(R u63 Z2814 63),(R Z4149 u124 124)⟩,⟨(R u112 Z821 112),(R (R Z1903 u69 69) u97 97),(R u63 Z3241 63),(R u112 Z821 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3934,(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1407 32),(R (R Z2538 u81 81) u97 97),Z4060⟩,⟨Z707,(R u34 Z1714 34),Z2946,(R Z4166 u126 126)⟩,⟨Z934,Z1973,Z3498,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3956,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1187 32),(R Z2245 u48 48),Z3963⟩,⟨(R u73 Z491 73),Z1428,(R u98 (R u82 Z2583 82) 98),Z4079⟩,⟨Z719,(R u98 Z1736 98),(R Z2962 u123 123),Z719⟩,⟨Z941,Z1985,Z3613,Z941⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u73 Z1264 73),(R Z2302 u173 173),Z3985⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),Z2664,Z4111⟩,⟨Z752,(R (R Z1794 u67 67) u97 97),(R u63 Z3035 63),Z752⟩,⟨(R u82 Z1009 82),(R u112 Z2052 112),Z3896,(R u82 Z1009 82)⟩⟩,⟨⟨Z346,(R u82 Z1328 82),(R u112 Z2370 112),Z4027⟩,⟨Z613,(R (R Z1549 u96 96) u126 126),(R (R Z2750 u119 119) u125 125),(R Z4129 u120 120)⟩,⟨(R u32 Z791 32),Z1852,(R u63 Z3139 63),(R u32 Z791 32)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2109 73),Z3919,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z403,(R (R Z1389 u95 95) u123 123),(R u112 Z2479 112),(R Z4046 u120 120)⟩,⟨(R u73 Z650 73),(R u32 Z1620 32),(R u63 Z2823 63),Z4155⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R u63 Z3246 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1135,Z2183,(R Z3939 u126 126),Z1135⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1197 32),(R u112 Z2256 112),Z3969⟩,⟨(R Z511 u66 66),(R (R Z1446 u96 96) u124 124),(R Z2615 u179 179),Z4091⟩,⟨Z723,(R u98 Z1742 98),Z2977,Z723⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3651,Z961⟩⟩,⟨⟨Z305,(R u73 Z1271 73),(R (R Z2325 u111 111) u125 125),Z4005⟩,⟨Z557,(R u32 Z1501 32),Z2700,Z4116⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,(R (R Z3092 u64 64) u188 188),(R (R Z774 u95 95) u111 111)⟩,⟨Z1023,Z2065,Z3902,Z1023⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u82 Z1334 82),(R u63 Z2398 63),Z4031⟩,⟨Z617,(R u63 (R u32 Z1560 32) 63),Z2767,Z4141⟩,⟨(R u112 Z807 112),Z1877,(R (R Z3199 u64 64) u190 190),(R u112 Z807 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3924,(R u82 Z1107 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1393 u95 95) u123 123),Z2488,Z4051⟩,⟨(R u73 Z657 73),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2866,Z4159⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3325,(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),(R Z2195 u171 171),Z3945,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1214,Z2276,Z3975⟩,⟨Z522,(R Z1471 u157 157),Z2636,(R Z4099 u124 124)⟩,⟨Z731,Z1763,(R (R Z3017 u124 124) u126 126),Z731⟩,⟨Z970,Z2011,Z3750,Z970⟩⟩,⟨⟨Z310,(R u73 Z1280 73),Z2337,(R Z4013 u124 124)⟩,⟨Z594,Z1507,(R Z2722 u181 181),(R Z4120 u120 120)⟩,⟨Z778,(R u98 Z1829 98),(R u63 Z3125 63),Z778⟩,⟨Z1038,Z2093,Z3911,Z1038⟩⟩,⟨⟨Z382,(R Z1363 u155 155),(R Z2404 u48 48),Z4036⟩,⟨Z627,(R u63 Z1568 63),(R (R Z2805 u120 120) u126 126),(R Z4146 u120 120)⟩,⟨Z814,Z1892,(R u63 Z3238 63),Z814⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3930,(R u82 Z1114 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1401 32),Z2513,Z4057⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R Z2934 u185 185),(R (R Z4163 u120 120) u124 124)⟩,⟨Z917,(R u98 Z1950 98),Z3491,Z917⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),Z3951,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1248,Z2287,(R Z3979 u124 124)⟩,⟨(R u73 Z541 73),Z1481,(R (R Z2645 u119 119) u123 123),Z4107⟩,⟨(R Z748 u143 143),Z1777,(R u63 Z3025 63),(R Z748 u143 143)⟩,⟨(R u82 Z999 82),Z2041,Z3774,(R u82 Z999 82)⟩⟩,⟨⟨Z320,(R u82 Z1316 82),(R u112 Z2359 112),Z4022⟩,⟨Z606,(R u32 Z1516 32),Z2736,Z4125⟩,⟨(R u32 Z783 32),(R u98 Z1839 98),(R u63 Z3135 63),(R u32 Z783 32)⟩,⟨Z1053,(R u73 Z2100 73),Z3915,Z1053⟩⟩,⟨⟨Z392,Z1369,(R u128 (R u112 Z2475 112) 128),Z4042⟩,⟨(R Z643 u9 9),(R u63 Z1573 63),(R u63 Z2815 63),(R Z4150 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u69 69) u97 97),(R u63 Z3242 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3935,(R u82 Z1121 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1411 32),(R (R Z2539 u81 81) u97 97),(R Z4061 u120 120)⟩,⟨Z709,(R u34 Z1715 34),Z2958,(R (R Z4167 u124 124) u126 126)⟩,⟨Z935,(R Z1979 u167 167),Z3521,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2223,(R Z3957 u120 120),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u32 Z1190 32),(R u112 Z2250 112),Z3964⟩,⟨(R u73 Z492 73),(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z4081⟩,⟨Z720,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z720⟩,⟨Z948,Z1988,Z3632,Z948⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1265,Z2307,Z3989⟩,⟨(R u73 Z550 73),(R (R Z1497 u95 95) u125 125),Z2665,(R Z4112 u124 124)⟩,⟨Z755,(R (R Z1795 u67 67) u97 97),(R u63 Z3036 63),Z755⟩,⟨(R u82 Z1010 82),(R u112 Z2055 112),Z3897,(R u82 Z1010 82)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u82 Z1329 82),(R Z2380 u126 126),Z4028⟩,⟨Z614,(R (R Z1550 u96 96) u126 126),(R (R Z2752 u119 119) u125 125),Z4130⟩,⟨(R u32 Z794 32),Z1854,(R u63 Z3140 63),(R u32 Z794 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2111 u97 97),Z3920,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z404,(R (R Z1390 u95 95) u123 123),(R u128 (R u112 Z2480 112) 128),Z4047⟩,⟨(R u73 Z651 73),(R u32 Z1623 32),(R u63 Z2824 63),(R Z4156 u124 124)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z906 82)⟩,⟨Z1139,Z2185,Z3940,Z1139⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1200 32),Z2258,Z3970⟩,⟨Z512,Z1447,(R Z2616 u179 179),Z4093⟩,⟨Z724,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2978,Z724⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3665,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z307,(R u73 Z1273 73),(R (R Z2326 u111 111) u125 125),Z4007⟩,⟨Z565,(R u32 Z1502 32),Z2712,Z4117⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1826 98),(R (R Z3093 u64 64) u188 188),(R (R Z775 u95 95) u111 111)⟩,⟨Z1025,Z2070,Z3906,Z1025⟩⟩,⟨⟨Z353,Z1337,(R u63 Z2399 63),(R Z4032 u124 124)⟩,⟨Z618,(R u63 (R u32 Z1562 32) 63),Z2768,Z4142⟩,⟨Z808,Z1880,(R (R Z3200 u64 64) u190 190),Z808⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3926,(R u82 Z1108 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1394,Z2499,Z4053⟩,⟨Z660,(R (R (R u32 Z1631 32) u64 64) u160 160),Z2872,(R Z4160 u124 124)⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3328,(R u82 Z912 82)⟩,⟨(R Z1155 u151 151),(R Z2196 u171 171),Z3947,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1230 u96 96) u120 120),Z2278,Z3976⟩,⟨Z530,(R Z1473 u157 157),(R (R Z2641 u119 119) u123 123),(R Z4101 u126 126)⟩,⟨Z733,Z1764,(R u63 Z3019 63),Z733⟩,⟨(R u18 Z972 18),Z2017,Z3756,(R u18 Z972 18)⟩⟩,⟨⟨Z315,(R Z1283 u81 81),Z2339,Z4017⟩,⟨Z599,Z1510,(R Z2724 u181 181),Z4121⟩,⟨Z779,(R u98 Z1836 98),(R u63 Z3126 63),Z779⟩,⟨Z1046,(R u73 Z2094 73),Z3912,Z1046⟩⟩,⟨⟨Z383,(R Z1364 u155 155),(R u112 Z2472 112),Z4038⟩,⟨Z628,(R u63 Z1569 63),(R u63 Z2808 63),Z4147⟩,⟨(R u112 Z816 112),(R (R Z1900 u69 69) u97 97),(R u63 Z3239 63),(R u112 Z816 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3932,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1404,Z2525,Z4058⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),(R Z2935 u185 185),(R (R Z4164 u120 120) u126 126)⟩,⟨Z922,Z1955,Z3495,Z922⟩,⟨Z1167,(R (R Z2219 u111 111) u123 123),Z3954,Z1167⟩⟩⟩,⟨⟨⟨Z287,(R Z1259 u9 9),(R Z2297 u173 173),(R Z3980 u126 126)⟩,⟨(R u73 Z542 73),Z1490,(R (R Z2646 u119 119) u123 123),Z4108⟩,⟨(R Z749 u143 143),Z1778,(R u63 Z3029 63),(R Z749 u143 143)⟩,⟨(R u82 Z1000 82),(R u112 Z2042 112),Z3854,(R u82 Z1000 82)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),Z2362,Z4023⟩,⟨Z607,Z1532,Z2745,Z4126⟩,⟨(R u32 Z785 32),(R u98 Z1840 98),(R u63 Z3136 63),(R u32 Z785 32)⟩,⟨Z1058,Z2102,(R Z3916 u124 124),Z1058⟩⟩,⟨⟨Z398,Z1370,(R u112 Z2476 112),Z4043⟩,⟨(R u73 Z645 73),(R u32 Z1607 32),(R u63 Z2817 63),(R Z4152 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u63 Z3243 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,Z2166,(R Z3936 u120 120),Z1129⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1412 32),(R u34 (R u18 Z2551 18) 34),Z4062⟩,⟨Z715,(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),Z715⟩,⟨Z936,(R Z1982 u167 167),Z3525,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),Z2226,Z3958,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
