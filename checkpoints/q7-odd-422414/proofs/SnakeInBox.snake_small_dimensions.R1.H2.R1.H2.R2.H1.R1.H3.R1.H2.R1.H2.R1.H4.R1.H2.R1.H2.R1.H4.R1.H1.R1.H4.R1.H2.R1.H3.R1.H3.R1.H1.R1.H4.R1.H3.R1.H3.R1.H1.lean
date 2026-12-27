import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16912449603) (lf 90119) (lf 90119)) (lf 1876137) (lf 1062963875027697804) (lf 1024059)) (node (lf 43432789794823) (lf 3288670225) (lf 6241820693) (lf 3522881)) (node (lf 47830836371463) (lf 8120639541) (lf 1585320401323098192) (lf 3342715)) (node (lf 720662262378037388) (lf 811075) (lf 16980517101) (lf 136350046027806))) (node (node (node (lf 9597689991) (lf 15369764960) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 62127843434569) (lf 139104597409980)) (node (lf 6420178585566483398790) (lf 32439284424723) (lf 118761685926086) (lf 3490127)) (node (lf 1253401) (lf 3959840795) (lf 958565) (lf 126453501706256)) (node (lf 10671579279) (lf 127007486189767) (lf 132507057856721) (lf 16241279011))) (node (node (node (lf 92919001325703) (lf 136355548954736) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 132506252353741) (lf 3424537)) (node (lf 1812111379) (lf 4094074931) (lf 136903762043093) (lf 3490145)) (node (lf 32437673631771) (lf 4094074909) (lf 127558852591782) (lf 126454038577176)) (node (lf 2214830097) (lf 14027399367) (lf 134156727763122) (lf 16644423800))) (node (node (lf 13624270987) (lf 12684992683) (lf 14430150867) (lf 3309867)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3375473)) (node (lf 6862900449933387776138) (lf 1532079) (lf 136904835670185) (lf 136349911810076)) (node (lf 1008894837821472912) (lf 1695947) (lf 9298276040563618513076) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 131955220676686) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 1504246261309063182) (lf 8389566573)) (node (lf 113809185431691) (lf 132503030849709) (lf 16443449557) (lf 3260741)) (node (lf 87421443301511) (lf 136901614297269) (lf 15101264080) (lf 83572547584016)) (node (lf 846764701413179532) (lf 1745097) (lf 16980484269) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 62128917192781) (lf 3285391)) (node (lf 82209907429036952849072136) (lf 133602945179827) (lf 1777753) (lf 3342675)) (node (lf 84628054252200188107210760) (lf 12685107355) (lf 2007269) (lf 138548129792016)) (node (lf 18144022470681) (lf 127007083520135) (lf 132506722107568) (lf 16912769148))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 1342096881098178570) (lf 123709085524113) (lf 3359007)) (node (lf 10403094675) (lf 12416622771) (lf 123709622509721) (lf 3228003)) (node (lf 87421711769739) (lf 8389107741) (lf 62129454243913) (lf 138548666662936)) (node (lf 6509830169) (lf 14564335817) (lf 66528306159701) (lf 113261912113206))) (node (node (lf 86321394720907) (lf 12684992653) (lf 14295916691) (lf 3424567)) (node (lf 117110136348821) (lf 101717107957927) (lf 1720474) (lf 3506545)) (node (lf 51131384569883) (lf 1433759) (lf 15906660555) (lf 11678236702)) (node (lf 811043) (lf 1679437) (lf 2039929) (lf 126456320278586)))) (node (node (node (node (lf 89070240874630) (lf 123159664394326) (lf 89070240874630) (lf 89070240874630)) (lf 10846928731713944436742) (lf 114363102478534) (lf 8389369917)) (node (lf 113810124972175) (lf 132503030833297) (lf 48934106488855) (lf 3342663)) (node (lf 118208171532435) (lf 136901614280857) (lf 123709555343520) (lf 11678122000)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 132507057627309) (lf 1335363))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 132505178595533) (lf 3449251)) (node (lf 97317584773261) (lf 133603213631667) (lf 66526963769431) (lf 3490135)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 1612345848116068390) (lf 11678187544)) (node (lf 18144022437905) (lf 127008023044231) (lf 7852679219) (lf 13825851470))) (node (node (lf 900812294652502150) (lf 11611234443) (lf 8265082710607389065360) (lf 3522847)) (node (lf 12013723795) (lf 12685090997) (lf 136904298930389) (lf 3424615)) (node (lf 102814874558603) (lf 103916399599773) (lf 136905372803303) (lf 100066027552796)) (node (lf 88521357598865) (lf 15638012041) (lf 136905641320661) (lf 15369420854))) (node (node (lf 112711552966797) (lf 11879702695) (lf 133605092909203) (lf 3359035)) (node (lf 17044108140563) (lf 12282388647) (lf 68725987057749) (lf 3375481)) (node (lf 88521223397517) (lf 1441184869865881632) (lf 15839543498) (lf 113260301500446)) (node (lf 1859747) (lf 6241787981) (lf 1693419987324829752) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 131955757547606) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 1712209) (lf 139104597409980)) (node (lf 96217938911367) (lf 1080961228892078224) (lf 1540279456911376406) (lf 3342667)) (node (lf 7896026205551489900690) (lf 1531963) (lf 1089997568963535010) (lf 113259361976336)) (node (lf 88521357615255) (lf 47834057990151) (lf 1657386792527921232) (lf 15033172003))) (node (node (node (lf 9740205152083657170950) (lf 133056342933606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 114912858284177) (lf 3326217)) (node (lf 7674638256168252850316) (lf 8929061901273753084066) (lf 66526963769429) (lf 3375457)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 128108608413863) (lf 113259898847256)) (node (lf 53328528793617) (lf 1035945575462789254) (lf 134706483585203) (lf 1876142))) (node (node (lf 5033385995) (lf 6862972516324592599178) (lf 63227757764691) (lf 3309861)) (node (lf 14161436819) (lf 16443220149) (lf 123709622395033) (lf 3342697)) (node (lf 10671579275) (lf 139100905906333) (lf 136904835915945) (lf 123155772080156)) (node (lf 123705863938201) (lf 1486229663507824650) (lf 134706483601589) (lf 136351656640566))) (node (node (lf 17043571204107) (lf 792729753094504590) (lf 5973385299) (lf 3408193)) (node (lf 47832447000599) (lf 3825655849) (lf 68725987057693) (lf 3506553)) (node (lf 103914386186381) (lf 175925618933792) (lf 15168258218) (lf 15369224222)) (node (lf 1417379) (lf 13758980237) (lf 136905573990584) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117661569302606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 1695823) (lf 942139)) (node (lf 9961376916589078724614) (lf 7583703081) (lf 14564368595) (lf 3547567)) (node (lf 47832447049751) (lf 8120639529) (lf 1585320401323098144) (lf 3391869)) (node (lf 846764701413228692) (lf 696397) (lf 16175177933) (lf 138549069316126))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 62128917192783) (lf 3162371)) (node (lf 26940249612303) (lf 63225878470707) (lf 118761685926038) (lf 3539279)) (node (lf 31338296188951) (lf 11584825526706189451290) (lf 1876195) (lf 131951059927056)) (node (lf 10671546511) (lf 113812943986823) (lf 132506990739664) (lf 16241680498))) (node (node (node (lf 110511187370119) (lf 138554572243056) (lf 110511187370119) (lf 110511187370119)) (lf 15637749897) (lf 123709085556881) (lf 3522841)) (node (lf 5570224147) (lf 7852171315) (lf 119311441764505) (lf 3514795)) (node (lf 32437673615379) (lf 8389107765) (lf 127008761233574) (lf 131951596797976)) (node (lf 6509830173) (lf 14564270279) (lf 133605831098546) (lf 16912859260))) (node (node (lf 11476885643) (lf 15906218155) (lf 133605092925651) (lf 3277107)) (node (lf 117108257235091) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3441009)) (node (lf 1286173) (lf 1532063) (lf 8855486620552901755048) (lf 138548935098396)) (node (lf 319523) (lf 13893197963) (lf 9150688575524852891828) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 1504246261309030414) (lf 8389566557)) (node (lf 87420906365063) (lf 97318524493969) (lf 16443416725) (lf 3293509)) (node (lf 118208171548823) (lf 101717107875993) (lf 123709555343520) (lf 85771570872336)) (node (lf 1302559) (lf 1876169) (lf 15906480301) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 62128917192777) (lf 3293443)) (node (lf 114908697059469) (lf 102816485367955) (lf 53332287348821) (lf 3359063)) (node (lf 101715631349897) (lf 103916399583387) (lf 1892455) (lf 85772107743256)) (node (lf 18144022470673) (lf 127008023109831) (lf 1990771) (lf 12215238710))) (node (node (lf 110512261177481) (lf 11745468587) (lf 132505178546321) (lf 3440927)) (node (lf 12013707411) (lf 12685058227) (lf 136903762043081) (lf 3309923)) (node (lf 10671595675) (lf 95509714816837451367415836) (lf 62129454243881) (lf 86871887822876)) (node (lf 6509830161) (lf 15638077641) (lf 68727597867093) (lf 117659958689846))) (node (node (lf 112711552835723) (lf 15906349229) (lf 133604958691475) (lf 3473719)) (node (lf 954862087250813074) (lf 101717107957911) (lf 1654938) (lf 3539313)) (node (lf 85835946946058649289785356) (lf 102266796621982) (lf 15906660523) (lf 100066161770526)) (node (lf 1368227) (lf 5436448843) (lf 1693419988130267224) (lf 131953878499386)))) (node (node (node (node (lf 1105927) (lf 14362124374) (lf 1105927) (lf 1105927)) (lf 10847144904496058220550) (lf 114363102478478) (lf 14020088509751603462204)) (node (lf 113811198713999) (lf 132503030800529) (lf 47834326425623) (lf 3162443)) (node (lf 118208171532423) (lf 136901614182553) (lf 1859683) (lf 100065222246416)) (node (lf 1288047087694594062) (lf 1630279) (lf 9298240007367613317292) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 114912858316945) (lf 3482023)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 53332287348761) (lf 3539287)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 2214846489) (lf 1035945575865450695) (lf 7718199347) (lf 14362722390))) (node (node (lf 1812062219) (lf 12550791339) (lf 8855378520966094717072) (lf 3178789)) (node (lf 14161207443) (lf 12416622741) (lf 123709622493337) (lf 3457383)) (node (lf 10537361547) (lf 139100906021037) (lf 132506789404873) (lf 102265050841116)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 136905641320629) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 11745452199) (lf 16309182611) (lf 3277117)) (node (lf 30238650343447) (lf 828762948696850582) (lf 53332555767837) (lf 3424633)) (node (lf 103914654638235) (lf 175925887434800) (lf 15839543466) (lf 117658348077086)) (node (lf 434221) (lf 7315628109) (lf 136905641238745) (lf 13825065027)))) (node (node (node (node (lf 4764852231) (lf 133055269191766) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 53331750412365) (lf 16980541628)) (node (lf 113810124955783) (lf 1466419) (lf 1540278906820018198) (lf 3359055)) (node (lf 7896026202252887867526) (lf 33539064487963) (lf 827491) (lf 117657408552976)) (node (lf 88521357615247) (lf 98531217785703672605851654) (lf 1657386792527921200) (lf 15033720928))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 132506252353743) (lf 3293455)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 66526963769417) (lf 3408225)) (node (lf 1269787) (lf 4094124077) (lf 127558852821190) (lf 117657945423896)) (node (lf 6509830175) (lf 1646665) (lf 133605898215603) (lf 15436464230))) (node (node (lf 13624254603) (lf 3020251149) (lf 47834460741651) (lf 3326245)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 136904298930329) (lf 3244397)) (node (lf 12550660251) (lf 851282596235411612) (lf 136905372803273) (lf 15369207836)) (node (lf 123705863938193) (lf 13893214411) (lf 139104933028053) (lf 138550679928886))) (node (node (lf 43431850270731) (lf 1450033) (lf 6241820755) (lf 3440961)) (node (lf 30238650327059) (lf 3825655833) (lf 12839492372788570325020) (lf 3539321)) (node (lf 103914654638229) (lf 581699) (lf 1941613) (lf 126454441230366)) (node (lf 1482915) (lf 15906513101) (lf 1121530463204868280) (lf 16107044931))))) (node (node (node (node (node (lf 1138823) (lf 123159127523406) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 1504246261309063238) (lf 207816020082746)) (node (lf 87420906365067) (lf 7583703057) (lf 16443416787) (lf 3178821)) (node (lf 87421443301523) (lf 8120639513) (lf 1585320401323032608) (lf 3416479)) (node (lf 846764701413228684) (lf 11953940565911115726914) (lf 16175177901) (lf 1425443))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 53331750412305) (lf 3187075)) (node (lf 44533509398537) (lf 63225610002451) (lf 118761685827734) (lf 3162451)) (node (lf 48929945346057) (lf 12685107379) (lf 1908965) (lf 133050571571216)) (node (lf 720663361889681550) (lf 127008023060679) (lf 132506990739632) (lf 16643981347))) (node (node (node (lf 110512261111943) (lf 136355683172466) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 132505178579089) (lf 3244315)) (node (lf 3422773267) (lf 4094107701) (lf 123709622509769) (lf 3539297)) (node (lf 32437673615371) (lf 4094009373) (lf 1908841) (lf 133051108442136)) (node (lf 2214797329) (lf 15638012103) (lf 2007157) (lf 102266795671606))) (node (node (lf 13624369291) (lf 12685025453) (lf 118211795902611) (lf 3309875)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 14161633435) (lf 3457393)) (node (lf 33537051025429) (lf 1499311) (lf 9150634525732254580904) (lf 10603487262)) (node (lf 352291) (lf 13893197963) (lf 9298262528114529304756) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 136353267253326) (lf 1335435) (lf 1335435)) (lf 56628540153895) (lf 1504245711217672206) (lf 8389566525)) (node (lf 96216999387271) (lf 132503030849705) (lf 1098997070630109332) (lf 3342661)) (node (lf 100615582834823) (lf 136901614297257) (lf 15101264032) (lf 86871082516496)) (node (lf 18144022454295) (lf 1745101) (lf 139104396091597) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 62128917192721) (lf 3326211)) (node (lf 114908697059465) (lf 133603213615283) (lf 66526426882133) (lf 3424599)) (node (lf 119307817394313) (lf 12550824107) (lf 57731273252903) (lf 86871619387416)) (node (lf 2214846493) (lf 118211393151111) (lf 7852679267) (lf 12483674170))) (node (node (lf 110512261243017) (lf 102815948431499) (lf 132506252353681) (lf 3473695)) (node (lf 14161191059) (lf 12148170901) (lf 119311441666201) (lf 3342691)) (node (lf 102814874558611) (lf 103916399665309) (lf 108807751456828358694338600) (lf 10940022812)) (node (lf 88521357631633) (lf 14027399305) (lf 112434676543674628493180980) (lf 123157516910646))) (node (node (lf 95118293082253) (lf 15906218125) (lf 16309215443) (lf 3506487)) (node (lf 954862087519248530) (lf 12416639143) (lf 14094516378) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 15906463915) (lf 102265185058846)) (node (lf 1400995) (lf 6241755211) (lf 1693419988130267192) (lf 133053390143546)))) (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 100617059377319) (lf 114363102445710) (lf 139104664527037)) (node (lf 113810124955787) (lf 797232803100295312) (lf 1540279456911474758) (lf 3244363)) (node (lf 118209782145159) (lf 833265998702641304) (lf 13060808269526108487714) (lf 102264245534736)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 1974385) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 123709085573321) (lf 3514795)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 66526426882121) (lf 3244381)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 128108608643271) (lf 102264782405656)) (node (lf 53328528793625) (lf 963883583378350214) (lf 134706483716307) (lf 15033811040))) (node (node (lf 2885804043) (lf 11745452171) (lf 8855446076609772716176) (lf 3195173)) (node (lf 12013756563) (lf 16443187381) (lf 136903762026649) (lf 3506535)) (node (lf 12550643867) (lf 139100906021021) (lf 132506789404841) (lf 10469531676)) (node (lf 123705863954577) (lf 1663051) (lf 139104664576213) (lf 131953610063926))) (node (node (lf 918828892453707914) (lf 11745452175) (lf 1089988771796639890) (lf 3350935)) (node (lf 47830836387863) (lf 1515577) (lf 68725987057741) (lf 3449251)) (node (lf 86322065875085) (lf 175925887434784) (lf 15839346858) (lf 123155906297886)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 136905574121688) (lf 14362001475)))) (node (node (node (node (lf 4764917767) (lf 136353804124246) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 62127843434573) (lf 16980476092)) (node (lf 113811198697607) (lf 32439284441139) (lf 119311441748167) (lf 3440975)) (node (lf 7896026205551489900678) (lf 4094124083) (lf 860261) (lf 123154966773776)) (node (lf 10805829787) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 15435874339))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 123709085573265) (lf 3522833)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 66526963769369) (lf 3440993)) (node (lf 17044376608787) (lf 4094124061) (lf 127558852821158) (lf 123155503644696)) (node (lf 2214830105) (lf 5973286983) (lf 134156727894226) (lf 16107552880))) (node (node (lf 10403045515) (lf 7315267629) (lf 63227757748243) (lf 3309863)) (node (lf 10182981059645284720658) (lf 1499191) (lf 136903761928345) (lf 3342701)) (node (lf 12550627475) (lf 1135011022429913260) (lf 136905372803241) (lf 131951865233436)) (node (lf 123705863905425) (lf 13893214411) (lf 139104933028021) (lf 12482797626))) (node (node (lf 43432789811215) (lf 3288702993) (lf 7852433491) (lf 3473729)) (node (lf 47830836371475) (lf 8120639543) (lf 1843297) (lf 3187075)) (node (lf 103914654638221) (lf 614467) (lf 68727060930637) (lf 131951999451166)) (node (lf 1417385) (lf 14027432077) (lf 136904768684216) (lf 16241279043))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 12322785372643846045710) (lf 2072701)) (node (lf 96216999387275) (lf 97318524526737) (lf 14295916693) (lf 3227973)) (node (lf 118207768879251) (lf 101717107974297) (lf 1585320401054597152) (lf 3383707)) (node (lf 846763051944411276) (lf 1679561) (lf 16980484301) (lf 1425571))) (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 62127843434513) (lf 3227907)) (node (lf 82209907429036952849072140) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3277139)) (node (lf 84628054252200188107210772) (lf 12685107371) (lf 1941733) (lf 136349106503696)) (node (lf 1318945) (lf 118210990497927) (lf 132506990543024) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 138554706460786) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 132506252353737) (lf 3391773)) (node (lf 5570453523) (lf 7852204085) (lf 136904298930391) (lf 3162467)) (node (lf 10404224881745549475850) (lf 8389107757) (lf 66528037642343) (lf 136349643374616)) (node (lf 53328528744465) (lf 13490512009) (lf 68727597867123) (lf 12214362166))) (node (node (lf 13624500363) (lf 15906250925) (lf 16309199059) (lf 3359031)) (node (lf 117108525703317) (lf 12416639155) (lf 1720522) (lf 3482023)) (node (lf 33537051025421) (lf 1499295) (lf 9150666052578913616040) (lf 10940039198)) (node (lf 417827) (lf 1663115) (lf 9298276040562678857908) (lf 15369453626)))) (node (node (node (node (lf 1335443) (lf 138552290541646) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 114912858300615) (lf 8389501021)) (node (lf 113809185431687) (lf 132503030849681) (lf 1761367) (lf 3162439)) (node (lf 118207768879239) (lf 136901614297241) (lf 15101198496) (lf 10939924496)) (node (lf 18144022454287) (lf 1876173) (lf 139104396091565) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 123709085573325) (lf 3350935)) (node (lf 114909770817679) (lf 133602810945683) (lf 53332287348809) (lf 3473751)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 1612345848116297798) (lf 10939990040)) (node (lf 53328528793629) (lf 127007486173319) (lf 7852679251) (lf 1425475))) (node (node (lf 900812294115631238) (lf 12550774955) (lf 8855446076609906966728) (lf 3490079)) (node (lf 10403111059) (lf 16443154611) (lf 136903762043033) (lf 3359079)) (node (lf 10537361555) (lf 139100906021045) (lf 108807751488355205353373736) (lf 11678220316)) (node (lf 123705863954589) (lf 15638143177) (lf 139104933028083) (lf 12214640694))) (node (node (lf 112710479126669) (lf 11879702699) (lf 14430134419) (lf 3522871)) (node (lf 1237015) (lf 12416639127) (lf 14094516378) (lf 3252619)) (node (lf 88521223397525) (lf 3825606689) (lf 15235375275) (lf 10603749406)) (node (lf 1466531) (lf 7315497035) (lf 1693419988130136120) (lf 136351925076026)))) (node (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 113813011087502) (lf 16980541676)) (node (lf 113811198697611) (lf 1080961229026328744) (lf 1540279456911474710) (lf 3293515)) (node (lf 6715326495144419672198) (lf 1116994424628740264) (lf 16309346531) (lf 9664225296)) (node (lf 1288046537603203086) (lf 56630687948871) (lf 62129454063665) (lf 14362632278))) (node (node (node (lf 9740205152083120300038) (lf 131956831289446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 132505178595529) (lf 3547567)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 66526426882073) (lf 3318163)) (node (lf 7969822190145161576584) (lf 1548349) (lf 128108608643239) (lf 10201096216)) (node (lf 2214846481) (lf 1035941177416278150) (lf 134706483716275) (lf 1425509))) (node (node (lf 5033287691) (lf 12550758539) (lf 1728595) (lf 3260709)) (node (lf 14161240211) (lf 12685058197) (lf 136904298930377) (lf 3211625)) (node (lf 10671579283) (lf 139100905971869) (lf 136904835915977) (lf 117658213859356)) (node (lf 88521223381137) (lf 43435877294091) (lf 139104664576181) (lf 133053121708086))) (node (node (lf 1171471) (lf 11745419407) (lf 1744981) (lf 3375425)) (node (lf 47830433718279) (lf 3825655861) (lf 53332555702301) (lf 3473785)) (node (lf 103914386186389) (lf 175925887369248) (lf 129757540335786) (lf 10604027934)) (node (lf 1384611) (lf 15906480331) (lf 136905574121656) (lf 15033172035)))) (node (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 53331750412361) (lf 139104597409980)) (node (lf 113811198828687) (lf 63225610018867) (lf 118211661586583) (lf 3457359)) (node (lf 7896026205551422750854) (lf 4094124059) (lf 893029) (lf 15369109520)) (node (lf 10671579287) (lf 118211393167559) (lf 1657386792259289136) (lf 16107044899))) (node (node (node (lf 110510650499207) (lf 133057014022256) (lf 110510650499207) (lf 110510650499207)) (lf 12416524425) (lf 132505178595473) (lf 3178773)) (node (lf 1204243) (lf 8929061901273685835922) (lf 123709622509781) (lf 3473761)) (node (lf 17044376608779) (lf 8389107771) (lf 1044962122311188646) (lf 15369175064)) (node (lf 53328528777241) (lf 7047159881) (lf 134156727894194) (lf 16241770610))) (node (node (lf 11476787339) (lf 11879686315) (lf 12470512450370236071954) (lf 3326247)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3285391)) (node (lf 12550627467) (lf 1532087) (lf 132506789159081) (lf 133051376877596)) (node (lf 725166411895472272) (lf 1679563) (lf 139104664330421) (lf 113262180548666))) (node (node (lf 43432789794827) (lf 7583703085) (lf 6241853525) (lf 3506497)) (node (lf 30238650327047) (lf 66524279136281) (lf 53332555800609) (lf 3219847)) (node (lf 6936696433977169445004) (lf 680003) (lf 13429788191944442740780) (lf 133051511095326)) (node (lf 1482921) (lf 15906480269) (lf 1024115) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fa425c46d0941 0xa14388484d8a3e 0x21462118404909f 0x104a429c3c90721) (w 0x167a42ac4170782 0x1c1c3674857909e 0x1926383864890b3 0x21760c8885b8cee)) (q (w 0x217e41185471051 0x282430c7070ced 0x10cc20940a180be 0x18dc34048638126) (w 0xde431a867e8d03 0x1bd437948658c9e 0x17b4434c67b10cf 0x1bcc37a86e290d7))) (q (q (w 0x138e1e484e28dc7 0xe42436c5170a75 0x1bd435e44cd899a 0x21c6283886f8de6) (w 0x6ec28348738bde 0x21de2a385ea90eb 0x65443cc6490d71 0x21f638386f090f7)) (q (w 0x1bce31886f30bdd 0x19c243fc8590de1 0x10b438646718e0e 0x18cc36948818efa) (w 0x220e1f085708da7 0x159a442c3e109cd 0x11b42734887846e 0x222e01484149113)))) (q (q (q (w 0x1054429c3f510a5 0x223e38386e0911b 0x224621984390721 0x1b6a31bc6370ca1) (w 0xe142bf86870dde 0x1b6e2da85708aff 0x1252449c393082d 0x94c3b648958726)) (q (w 0x71c28348978ed2 0x43c2524899885a 0x223644684169137 0x1c7242bc54710ad) (w 0x4244ec1bb036e 0xb7a15ac1ef056a 0xf2425242df85fa 0x223c367489f8782))) (q (q (w 0x10c41c846cf8b32 0xada450c3c1076e 0x98c30c48a38592 0x16042d148a584c2) (w 0x22a62418852914f 0x13ac274850d0a1e 0x22b626785fc9157 0x22be1bb885b0329)) (q (w 0x1b02458c30b025d 0x22d633f88b38d86 0x1a8245bc6e70d3d 0x18c433448b98d86) (w 0x19a643c85048c63 0x22ee0a781530021 0x4245ec1550f1e 0x1e6c00848bf8f52))))) (q (q (q (q (w 0x1e3e3c780108f37 0x143a460c3ab0821 0x13642698391085e 0xf6c27548c38a1a) (w 0x133626184cc918b 0xe42463c8c31005 0x1c1c33348c9885e 0x232e43485ee8ccf)) (q (w 0x19b2466c6670ced 0x18d632782e30c6a 0x193e29385290c2d 0x233e28784e710a6) (w 0x192c468c6f50d59 0x1aaa46ac49911a7 0x236637888d78e0e 0x185a46dc6310c95))) (q (q (w 0x23761c885e307f6 0x4246fc0cf023d 0x234434e478b8f16 0x1f2c17e881c91c3) (w 0x1f2c25887d891c7 0x235c35c48e58f9a 0x1c0e382870291cf 0x20a2430c8610d55)) (q (w 0x198a474c7cd05fa 0x18a632b82a70c52 0x198e40a87970411 0x8223cbc6850709) (w 0x196a3d4c8350f52 0x13aa317c1f50c5e 0x34c274465b87c6 0x23ae2e785f8906b)))) (q (q (q (w 0x23b629185290b7d 0x16fa477c8b506ed 0x18c00848f18b9e 0x23d628b857291e7) (w 0x1ae447bc7070d35 0x23ee45b864c91f3 0x1b4c35748fd8816 0x1ec447e819491ff)) (q (w 0x23540ca48fd8ed2 0x240e10f85409203 0x18043bf82b10ed9 0x1d8a482c7830bfe) (w 0x1fb2483c33f067a 0x1f0a484c75f067a 0x652485c74f0692 0x1e1c008486590ca))) (q (q (w 0x1e4e3c98010921b 0x243e29185290b79 0x128a450c8a10b51 0x16a2488c4c308ca) (w 0x1592489c231046e 0x24562d385a50796 0x245e1e483cf0b51 0x15d248cc6330dc9)) (q (w 0x12c43e0491b80ca 0x154c1e9491d8f66 0x15d2490c437123f 0x164a491c26104d6) (w 0x1152492c52707f6 0xc5a22ac389071a 0xe42493c1fd0406 0x9041e9492988c2)))))) (q (q (q (q (q (w 0x44c08880109257 0x24be37e8622925b 0x24c60fa80030ca6 0x17ba499c5450bd9) (w 0x12f42f745c98b92 0x18943118002926b 0x18961e083b88c47 0x104a49bc1570f35)) (q (w 0x1d1a312c4170c4a 0x1eaa49cc2fb05fa 0x56c274493b85fa 0x22ec04e8258927b) (w 0xe4245dc05f02aa 0x144c2b8493f886e 0x24d617f89349283 0x14660f885230a31))) (q (q (w 0x250e03180650af1 0x11424a2c3e1082d 0x251e2d285a70796 0x15ca4a4c5470be1) (w 0x223c34d494b8b02 0x18ce319867c911f 0x1b924a6c5c50c2d 0x1b961bc86338c66)) (q (w 0xcdc30d494f8b3a 0x160430b49518b8a 0x233646682e092a7 0x15ec4a6495586ea) (w 0x187416c8616929b 0x25662bd861692af 0x11d24adc46709cd 0x86429f495d890a)))) (q (q (q (w 0x257e14580b68a7f 0x1a924b0c57b0c39 0x1bf434946a58dfa 0x258e21d85088d27) (w 0x27e04d809f1219 0x186a4b2c3e109dd 0x235c37049678bb6 0xe7c25f839092d3)) (q (w 0xeda4b5c4a70946 0x25b625384a30786 0x1b424b7c46d09dd 0xeac20b46d18dea) (w 0xbc01984a692e3 0x25d606784a292e7 0x129243ec87d0d35 0x8f42b248a99152))) (q (q (w 0xe422b2c5a30b4e 0xd6a4bbc4bf098a 0xeb4253497984ca 0xfd41e0839092f7) (w 0xe424bec509094a 0xb542f2497f89ae 0xd6a2f2c5f50bfa 0x12dc2f749818596)) (q (w 0x17e412085629307 0x10d446449858bea 0x1cbe39780109193 0x1a124c3c63105c1) (w 0x24be1c28003125e 0xa8614e82a11261 0xe420fbc1f70021 0x15142fb4931888e))))) (q (q (q (q (w 0x143c1e4850c9313 0x263624486169317 0x12e100804b0721 0x1ba24c7c42d0a0d) (w 0x1a8442b89918d86 0x264e23684a28d43 0x226a4cac3df09d5 0x119c274489b899a)) (q (w 0x26661f08410932f 0x266e2b084cb0be9 0x26762fa82410bf1 0x267e25383c30945) (w 0x16c4314c62903e9 0x234c24b42c38586 0x15a42de49a18322 0x3d40c849a38c2e))) (q (q (w 0xf2c1e08540934b 0x232e4658374934f 0x26a628681db08a5 0x26ae1c683890a12) (w 0x16f42a285c50bd5 0xf1c02849ad8a76 0x15442d44051804e 0x26be4738506878f)) (q (w 0x152c10849b18932 0xe422a5c5330a5e 0x16a24d9c4d909a6 0xde42f8827b0a8a) (w 0x13444bf49b5860a 0x24c6220893092ff 0x64c43cc8790a0d 0x26e603e8425136f)))) (q (q (q (w 0x17c24ddc1410321 0x21c62a384bd10e2 0x269407a84b311a9 0x26fe1d584a6937b) (w 0x2706032805d0825 0x15c24e1c84f06f1 0x264436049c58b0e 0x152421585989323)) (q (w 0x17fc23687be8857 0x271e1f385788a93 0x272628388f90809 0x64446dc8db05c1) (w 0x273646981949397 0x21e40c849cf892e 0x2746211859890f3 0x235608188d50321))) (q (q (w 0x14f24e9c1c30e9d 0x107c28349d58aaa 0x27660d7874e93af 0x1eb24edc1b50e61) (w 0xd543a749dd8c02 0x27860dd876893bf 0x1cc2346c68d0709 0x27640c849e38266)) (q (w 0x27524ecc13b02aa 0x27561048593043a 0x17c24f2c0330a79 0x1ef42a3852f10fe) (w 0x1b3c297487f8f76 0x279e2d085f48d9f 0x26c24f4c33f0f59 0x1ac24f5c0f90392))))))) (q (q (q (q (q (q (w 0x95c15a49ed8d86 0x1f408188fc93df 0x74c20c87110ed2 0x143428481a703ba) (w 0x1b8c2cc48fd8f62 0x1eec3de854710ee 0x19be341866e8dc7 0x128a4f8c8fd0e61)) (q (w 0x10424f9c4a10062 0xb420849f58832 0xa420b49f78826 0x27a24fcc97b075a) (w 0x27724fdc76906c6 0x27f63e1832f865e 0x1b8e3de84230dc5 0x170c4cb85d513f9))) (q (q (w 0x27f627385690b7a 0x27fe2cc89910a01 0x27c2500c33304b1 0x12824f8c4a9096e) (w 0x1c421dbc9f3076e 0x28c0d3827b0172 0x2443b440a380ee 0x27dc1dc4a038e22)) (q (w 0x18c50043b98822 0x28161fb84e69403 0x27f63dc89fd0722 0xe5c2cc89690929) (w 0x48c4f149698846 0x1674051840a8247 0x1ae4370869d0a0e 0x1aac35687070dea)))) (q (q (q (w 0x642051c423092a 0x19442a589e38206 0x1b1436186830daa 0x13e40d785050d82) (w 0x443b4874f0026 0x1eb40af815b02aa 0x1b2c32e85150c02 0x12ac1c2868b0d6e)) (q (w 0x108c1cb80a3095e 0x1e143d783b90f62 0x15ec2d587b70f0e 0x1ecc3dd847308ae) (w 0xffc1fd83e908da 0x13ac09d85830f7a 0xe442c387c307ee 0x1ed43dc89fd08ce))) (q (q (w 0xe441fd85088147 0x1da22a5c463098e 0x18044d287ad02b6 0x1bd432584eb0276) (w 0x12144c246518d5a 0x1252356c39112fe 0xee43d883970ca2 0x69c25484db0e62)) (q (w 0xfec3e1850f0a12 0x115c35683f70b0e 0x27f4051854b0f66 0x14222a5c7bb0f72) (w 0xe444bf848513ce 0x27f43dc854b0b06 0xc142f8454b8146 0x77439846518de2))))) (q (q (q (q (w 0x1b1c37e86848d5b 0x172c28a8685870a 0x166443b852f0842 0x1b0c37086f10daa) (w 0x125435586b10e0e 0x1b3a210c3970a8e 0x1adc21386cb0a2a 0x1cc40ee868b0e22)) (q (w 0x12b425b850b070a 0xe5c21084a9096a 0x15243d983b90f62 0xfdc2c383fb0f86) (w 0x1edc3c287af07d2 0x27f422b857b0b56 0x1f043de85470146 0xe42051c7bb0a96))) (q (q (w 0x1ee4051842188ce 0x160c21040a393fa 0x27f43dc80a30a97 0x1a2e2a3852e8147) (w 0x156429e82330bf9 0xe442c582088d57 0x14f2358c4850ba6 0x16fa360c5590436)) (q (w 0x13aa361c5d30552 0x15e410e847311e6 0xe442ac83f70a7a 0x1ee43c384850d62) (w 0x1ac6051851713fa 0x162c2bc8a0109d5 0x145c233839107ee 0x145c35885bf0d8f)))) (q (q (q (w 0x1e1c3dc89fd0146 0x1a1e34383848d63 0x23ce29e80330769 0xebc2a14a018a76) (w 0x14ec4438542940f 0x442b389e4910f 0x13ac2f3806303fe 0xfdc2c385bf0af2)) (q (w 0x119c23983910d8e 0x1ee43c386b1110e 0x28e051851713fa 0x28a358c5510be9) (w 0x28e4fe87b90a96 0x185a2a5c90b06e9 0x276c3b446c78b9e 0x44496810713b7))) (q (q (w 0xf542ba47878f0e 0x279619889dc925b 0xe444fec3df09cd 0xf741dc4a098f72) (w 0x174c15485c09417 0x126407a8730941b 0x12644738500941f 0x170c16785e69423)) (q (w 0x6f41ba4a138b7a 0x18cc1bb4a15860a 0x286612e857e942f 0xdd250dc86f0bd5) (w 0x6bc2814a1d9276 0x14cc115854e943f 0x72c501422b8a5e 0x19340c9454f8376)))))) (q (q (q (q (q (w 0x102c501c69f0dce 0xcbc2744a2180fa 0x288e1b18768865f 0x1f0a512c33313b9) (w 0x28c363832f865e 0x289e50485d10b82 0x28a607a81b51361 0x21da515c10305c1)) (q (w 0x48a43ec85110fa 0x17bc24c82f501de 0x1c1c37386f10d5e 0x272434d869f034e) (w 0x1ef42b28419080a 0x1ecc48e839710fa 0xf541f087b1076e 0x1f0405187b909ce))) (q (q (w 0x12242e287bb144e 0x139a091ca090916 0x142425083b7081e 0xc1448588ca8d37) (w 0x114c0ee8731096e 0x69c284838d1356 0x23f43d5469f8a1a 0xd7c1b1815503be)) (q (w 0x113430087ad09d2 0x22143d883970d3e 0x1424286869b0f66 0x289c3e081230f6a) (w 0x1f0c24485c50f76 0x2872091ca090baa 0x77e3b489fb06ce 0x17040518617065d)))) (q (q (q (w 0x1a2c3de41238246 0x175430b432f8f76 0x1a7e1cb88508d37 0x13a2373c3e10f61) (w 0x170c2ea87c3144a 0xf7c1c847078b7a 0x15c43dc870711fb 0x28c09188f50a2e)) (q (w 0x1c1e1d584a08247 0x12524fdc5510b45 0xc144654a0991b2 0x289603e8192943b) (w 0xaf2513c07d0e21 0x7ac11242bd83de 0x178e29485e2844b 0x96215dc1ef0575))) (q (q (w 0x7ac113425983da 0xafe0f782be844f 0xae22f0c5290bc1 0x7bc15b42b983de) (w 0x179e29485e6856f 0x159a2b1c5250ac5 0x149c2c945678a4a 0x228e0f788a28b27)) (q (w 0x92204ac095013d 0x14842e6409f83ca 0x9261bd839c83cb 0x15321cec37d07b1) (w 0x79c15343d98a3a 0x8460f18210854f 0x84a22fc37f08bd 0xdec1cd421383c6))))) (q (q (q (q (w 0x14560f485148737 0x24822a6c1071221 0x7b445d45cd8742 0xb0e29082c29177) (w 0x2372290c4b313d5 0x244ea48dd8c9e 0x18ae31580029223 0xa316c62d0005)) (q (w 0x194c0fa40038c4e 0x194e32a81f48c4f 0x7d232ac65703e9 0x1a241c241f58cb2) (w 0x18163808604870b 0x1902323c7050c8d 0x1a0c31e46418dea 0x190e34186428c7b))) (q (q (w 0x194a32bc6fd0d1d 0x1bbc36446538dfe 0xe37780028cb3 0x1952341c6ef0d0d) (w 0x1b7c1c246558dbe 0x18ee35b863a870b 0x18aa343c6b70d2d 0x19d431c462b8d6e)) (q (w 0x197e33a865e8c73 0x42316c6750c59 0x7ec00841eb83d6 0x7c60f8801083f7) (w 0x420f6c1ed0021 0x7e400841ef83de 0x19d63c8801083f3 0x42344c7670021)))) (q (q (q (w 0x1d34008468f8f46 0x1ade3d380108d2f 0x822008c70f0021 0x3410440098012) (w 0x3e0078208801b 0x82628d83810a29 0x246a161c1e70585 0x6e44dc451580c6)) (q (w 0x1b260da89bc8a37 0x14ba36fc5271221 0x1ee421046ef91fe 0x17c48646f58246) (w 0x282443b46fd8826 0x15d44f284ea8dff 0x16d430b87c307be 0x48c05183df0ae2))) (q (q (w 0xf7c2b847018dea 0x1ee41ef84208e0b 0x145c2b884218246 0xbae17588a28e1f) (w 0x7ba1b6c36d0bd9 0xde23a6c00d0012 0x9ec1bb4767860a 0x199631586648f23)) (q (w 0x1e8e2f788d9092d 0xb823d3ca210ed1 0x12142e149118cde 0x280c206491b8b7e) (w 0x26e60c987689243 0x106421e884f0b39 0x213c4858376937b 0x279619f8a1693ab)))))))) (q (q (q (q (q (q (q (w 0x10642268a270811 0x282648c859c93d7 0x110c50bc1db0a1d 0x225622b8894944f) (w 0x15141bc88690be1 0x28b62d385a304f6 0x3400780091219 0x28c61058540945f)) (q (w 0x109c501ca030811 0xd7c49d4a3380fa 0x52c3b44a3586f2 0x28de0de81b30e9e) (w 0x4ec51cc45709d1 0x268251ec4971477 0x1a042a54a3f81ea 0x1e8e07c87a28a97))) (q (q (w 0x1012520c85b06e9 0x186a521c599111e 0x98c2c94a45890a 0x3bc2524a478af2) (w 0x1e8e17f87a29493 0x12dc07a81b1139d 0xdd44a885ee939f 0x235c34086f11497)) (q (w 0x1844864a4d8d66 0x29461f084ea949f 0x294e3b4815b09d5 0xddc33e89191379) (w 0x186c30b83370af6 0x221424285ff0f86 0x1cc40ee884f08a6 0x1efc3dc8391096e)))) (q (q (q (w 0x26f60d387bd0e02 0x128c4f980cf1219 0x139c274806514ab 0xe4452cc46114af) (w 0x1bca52ec7b914b7 0x269451f864b0b5e 0x1acc526854a8de7 0x4ec2748457092e)) (q (w 0x1cc407a83050de6 0x26ac0ea81dd0ed2 0x1efc3dc839108a6 0x1ecc4de81a70e02) (w 0x152e286850914ba 0xe4c0c98077082d 0x235c27584950276 0xddc33b83e10c92))) (q (q (w 0x17fc3e1861b066e 0x69c0e9884f0ed2 0x1ef44428457087a 0x298609d8a5094bf) (w 0x125c3598637134a 0xe4c4a24a6381ea 0x1f0c526849514cb 0x1da404a83050bfe)) (q (w 0x11a452f873114c6 0x152c4428457090a 0x69c52e87b3137a 0x1ee41c8850d0a12) (w 0x24322a5c7010f7e 0x26f627289c113ee 0x1f0252ec5ff0f85 0x22dc4f5454b8a96))))) (q (q (q (q (w 0x27ae03e81930c9a 0x287639884b71439 0x113438881a713d5 0x1da40e98a1c94bf) (w 0x185c19b85c514be 0x17fc3e185810c3a 0x139c27483d50276 0x258c3d887010f7e)) (q (w 0x2876284850d034e 0x297e2ff89530f85 0x297a531c5ff0f7d 0x1ee41c88a1d090a) (w 0x1c4250ec7010f7e 0x1eb24f5c44d13d6 0x297e3b4815b0c06 0x13a41ea813b13d6))) (q (q (w 0x28743d9846109ce 0x143428487b1034e 0x1ee41c8854b12c6 0x152e38087bf0f82) (w 0xc1451b86f314bd 0x26924b1c4e90276 0x12a44b149eb8362 0x120c26987b30e62)) (q (w 0x1ee41c8854b097e 0x152e38087bf0f82 0x186c2c482d1145d 0x176c4ce85f90c2e) (w 0x4ec27449638f72 0x28de09d84ea943b 0x152c268896314b9 0x1c043df87b90722)))) (q (q (q (w 0x297e2ed86168a97 0x115c533c3d509cd 0xde4319859e94d3 0x213c3b387308c67) (w 0x18723b3c1a703b2 0xb642f14a6b85b2 0x1d9e0ed876694db 0x1872537c02d094d)) (q (w 0x28ba536c61714da 0x29c61328a2f8f72 0x24ba00dc01b0491 0x42c2514a738102) (w 0x29de1488a2e94eb 0xdd253cc98d14d9 0x154c29d4a7b8392 0xf141e085a294fb))) (q (q (w 0x169c1e585a494ff 0x102400d84049503 0x2a0e28b8a128037 0xe6424c80170819) (w 0x2a1628b85708733 0x7962f882c703c9 0x2a1e2ea84630b79 0x16fa0f2c1e50bd5)) (q (w 0xfb42024a898bae 0x5c3164a8b87e2 0x2a36205840500ae 0x154c541889510d9) (w 0x30c22f48958712 0x1aa2547c4950932 0x1264061845f151a 0x154c43640c3892a)))))) (q (q (q (q (q (w 0x29fc4364a918146 0xf7c51783910aaa 0x2a1413082d90baa 0x160430e861711ea) (w 0xeec1c24a938f72 0x2a3c22b86a70246 0x1efc3d787b7092a 0x1a9e1d4890c870b)) (q (w 0x13ea54ac86d08e6 0x295227dc6830d6a 0x13a41f383df099a 0x1c1235ac7b909ce) (w 0x122452c4a978b06 0x2a662c0895314da 0xe7254dc10f094d 0x2a76205840500ae))) (q (q (w 0x276a1fcc3f90169 0x1e1e3c38113021e 0x16642cf83f31431 0x295a50cc54713b7) (w 0x18bc36c4a5788da 0x2a442a9870e953f 0x22d4281470f90da 0xe240914a9186ea)) (q (w 0x25ba550c7b91506 0x16cc24b4aa382a6 0x1ae433788d705c2 0x28b420c85070d8a) (w 0x1eac3b481030376 0x16041af83631276 0x180c3d685ff0f86 0x64c03f862c945b)))) (q (q (q (w 0x3f41ca86370d1a 0x141c43c89c90d8a 0x13cc27b81af0026 0x5743a78769121a) (w 0xf9c09d815502b6 0x1edc27384e907aa 0x1eb2552c7850f5e 0xb7a553c60306be)) (q (w 0x17c42d885451462 0x28c63d5893b0bde 0x219c362866f154e 0x1eb455285010d7a) (w 0x28b43de84230c06 0xe4c5338850954f 0x140435c88f7154e 0x108c30187ad154a))) (q (q (w 0x1da2533ca2d0f7a 0x2a9e459836310ea 0xf9c2754aa98df2 0xd7c5184aab82be) (w 0x1efc30187ad0f82 0x21d41ea8a52955b 0x234445b86bd10a2 0x2ab41c984950d5e)) (q (w 0x115c5548aa70cda 0x28b43de842314ce 0x1eb43e087b3123a 0x21da529c7bf0c06) (w 0x235c43384950b5e 0xcba2d7c6b90d7a 0x1bfc35785ad0da6 0x14045528457092a))))) (q (q (q (q (w 0x28b43de84230b5e 0x1f0452987bb072e 0x180c3d6891d0f66 0x11c12245ad8f7e) (w 0x1bfe54686988b5f 0x7243984a53953a 0x28c12b86a694cf 0x2a9628b8a850af2)) (q (w 0xf7c1f386a70de9 0x180423987ad154a 0x1c3c54987c31542 0x19fc30683748d4f) (w 0x2aa455381bb0bde 0xd7c1b1893b0ed2 0x164a549c6010f5a 0x15e40518263070e))) (q (q (w 0x1f0a552c517150a 0x108c48e87c11526 0x2a4e2d686a70f7a 0x243417883a90a85) (w 0x35416783e7056e 0x170c27484e70b7a 0x16fa553c5170246 0x151417885eb0b8a)) (q (w 0x12541c9886d0a86 0x1ae435e88d710ce 0x145c1b3876910ea 0x52c04581a485e3) (w 0x1cc43a787110212 0x69c0e481c30396 0x15144364aa98ed2 0x125443383930be2)))) (q (q (q (w 0x2aa42838a4d0d7a 0xdaa556c2f11276 0x115c1788aad0316 0x18c2bc42f1954e) (w 0xf9c557c4eb155b 0x2a9c23982f1121a 0x26b2178c4230a2e 0x125c433839308ae)) (q (w 0x293408186bd0932 0x24ec3b481bb10ea 0x145c1af87ab06c6 0x1ef4549842305e2) (w 0x24743d987c10d4e 0xf1429e42f18b5a 0xca430e46a78a86 0x3bc31b81908653))) (q (q (w 0x175c2af8a76935b 0x16044a988a71502 0x1c4420c84230f7a 0x1da40dd851b1392) (w 0x171443e4a7786ce 0x48a43ec7bd1346 0xdaa4d1c3d514ee 0x175c132835b0296)) (q (w 0x16044a9861d1502 0x13a41ea812310fa 0x139c09d89a309ce 0x29c243ec7bb09d2) (w 0x187454085d70abe 0x1ef42c08953114e 0x1f0a4d1c4190846 0xe5c3d6860110fa))))))) (q (q (q (q (q (q (w 0x23543d5487d8f76 0x1d3c3b481af06be 0x13a409d815502b6 0xbc443e87bb072e) (w 0x1f043d9891d0b5a 0x125423e887690fb 0x23dc46b88670186 0x108c28086b90d7a)) (q (w 0x13e450f447d872e 0x5540ad874f0ed2 0x69c13d80ba943f 0x17bc306837506e6) (w 0x1bc435986811276 0x1094388803f11ae 0x101437a80770832 0xd7c1ea83df081a))) (q (q (w 0x1f04555890d09d6 0x1abc45b85ad08e6 0x1f0c30087ad143e 0x115c24a88d10d7a) (w 0xbc43dd839710fa 0x101201fc91d0f66 0x26541ea86f51346 0x254a1b9c39709d6)) (q (w 0x2a7236dc5810db6 0x2a2c343c6cb0d0e 0xcbc211847d0412 0xdcc27286db0f7a) (w 0x22dc2d587850f5e 0x115c24a86af0da6 0x24ba1b9c7bb072e 0xdcc01f447d80fe)))) (q (q (q (w 0x247443e85ad0f82 0x129a01fc7b305e2 0x272443c839301de 0xf543a78769035e) (w 0x139c09d815502b6 0x219c51842f189d2 0x21d436286bd0cde 0x1eb41af83630ed2)) (q (w 0x141a1b9c3b10c06 0x186c459835513a6 0x1b8c2cc85c50dd2 0x151c2118a6d0af6) (w 0xdcc3e087bd0f76 0xbc42378461121a 0x2a643de84230f82 0x1f0c30187ad1556))) (q (q (w 0xdce01f87bf0bfe 0x12922d6c3b10949 0x1ee42c38391074e 0x243425485ff0f86) (w 0x1efc30187ad1556 0x1184486810f14da 0x12f439886b508de 0x1f0c3d68aab06e6)) (q (w 0x1f043df85ff0c06 0x21e43b44373807e 0x1ef448684230226 0x229c07780cf0f0e) (w 0xf0c1e483cf094e 0x12a430087c30246 0x1ae450f46b58276 0x229c0c887c30c92))))) (q (q (q (q (w 0x108c25387bd01de 0xbc41e183c9079e 0x4ec52b84a90246 0x1da40aa874f035e) (w 0x1eb423684e902b6 0x13a427380650d6a 0xfc1b9846d14ae 0x56e53f84a0807f)) (q (w 0x1bb4426838303c9 0x8b4163862f0dba 0x167c43b85f104ba 0x1afc35e891910ce) (w 0x7962a3850113fe 0x229a116c6690321 0x56c12ec3c9079e 0x21ac1ba415b8b02))) (q (q (w 0x13ac06b8474858f 0xe341ef89fd05e3 0x19a6498850e86e7 0x1ad625484d9141d) (w 0x89236dc3970929 0x1c3c35383a91226 0x115c24a46dd8a2e 0x1d3c4858a148dc7)) (q (w 0x1d3c0e089d48ddb 0x1bb4356470f8e22 0x21b43dd46ad8e1e 0xf2c1e088570e1f) (w 0x1e1e38084190892 0x19a2356c7670d59 0x1d9e38083890f72 0x3e41bc88610931)))) (q (q (q (w 0x136448b873104f6 0x100c223850913e2 0x24ec0d387ab0e02 0x1ed43df835f0f82) (w 0x1eec1cb8767007e 0x1ecc223835f0dba 0x1efc38086010f5a 0xfc3da87c30bfe)) (q (w 0x1bec34086ec8dbb 0x12a426c85f10e62 0x1d9e4c587008ddb 0xe243dc8a951505) (w 0x13a446b86e2909b 0x1bb42f881550de2 0x12a426c8731060a 0x17fc3b387be8dc7))) (q (q (w 0x1bb601f87b50f86 0x21343c383cf0a11 0x215a3c3c7010f82 0x1b8c28484190892) (w 0x1e1c3dd83970a8e 0x17fc3df87010f66 0x1bb4356867d1232 0x2aac3e086dd0f7a)) (q (w 0x18043d6803f0f6a 0x15f42cc46ad8f86 0x12fc286441d883a 0x11042a546dd8cd2) (w 0x1f0a223c509088e 0x131452b46e394c6 0x1ed435686e30e02 0xf5427546ad807e)))))) (q (q (q (q (q (w 0xfec1c68a6c8dc7 0x1ab44c5850f0a96 0x29b2376c03f0f6a 0xe3435687878b0e) (w 0x213601f87b50a96 0x167437586811469 0x215e0d387c1109e 0x1124430c6030f5a)) (q (w 0x111c28487bd0832 0x29b42bd86ed0f7e 0xe2401f87b50d5a 0x28f4379486b909a) (w 0x109c42b46f381ea 0x1bcc3b481d50e22 0x15ec0d38305149a 0x1eb41c486ad14da))) (q (q (w 0x213426c87310c06 0x21ac254803f0f6a 0x1ef43df87c10dda 0xe243568a6d0b02) (w 0x1efa379c7b3109a 0x1bb4536857b10c2 0x111c3de84190712 0x1bcc26285090892)) (q (w 0xfc3da884d0d5a 0xfc3da87670ddb 0x3e407b82108de7 0x1264298865f0506) (w 0x235c42c86cd06f2 0x1bec37882090d02 0x6f418285f110fe 0x3de3de87bb0a8e)))) (q (q (q (w 0x3da108c553114d 0xd4c51740f7896e 0x1b364a883748cbf 0x1c04356825d088d) (w 0x1d9e01f87b50dda 0x74c3a780f70e61 0x1a8420540f7839e 0xe5c07b876900fa)) (q (w 0x16ac3e0886d0f76 0x10643b387bd0de6 0x112438883c10796 0xfc3da86ed0e02) (w 0x3de01f87b50a12 0x1bb407b8a570f65 0x17bc4a6859c81ef 0x19ec33e88671232))) (q (q (w 0x213c213830506f2 0x7560d381d50e22 0xe5c35a88d70ca1 0x12a40ea87690a8e) (w 0x1ab437987670f7a 0x1cc426287b30f82 0x1bb438080f709b2 0xf3c387803f0f6a)) (q (w 0x1bb438080f70786 0xe9c08984a4807f 0x3de1f38929121a 0xf7c1c887911501) (w 0x18742b885db066e 0x7563dc858112a6 0x2a74328c6930f2d 0x12bc1cb83ed0d43))))) (q (q (q (q (w 0x1ab623f84230d3e 0x13ac4ca846f01ed 0x96207bc7b909d2 0xf9c13081c313be) (w 0x160430e85710ae6 0x1ef42ad88a68d6b 0x892376c4190846 0x1bce29e853b0066)) (q (w 0x1eb23b3c4a90a0d 0x1efc3b4860306c6 0x17f417686f28f23 0x17da176c53d0d56) (w 0x126a426c37905ea 0x15c222ec45d01fa 0x156c1c848578b06 0x107c20d847c90c3))) (q (q (w 0x1254202840d08b2 0xe661cb839908ba 0x116626584c10721 0x162c23ec06304b1) (w 0x1282435c5710af2 0xe4448683a508de 0x21f63dc83df07ce 0x21fe27884ab0a01)) (q (w 0x245e29d83c31401 0x1374494c4d50721 0x115c50e89e2925f 0x12ac03f8a729277) (w 0xe5c22e8399081a 0x11f21ccc41b083e 0x160c2d1441b8662 0x11f611c8a2e88bb)))) (q (q (q (w 0x16942ee85fd04ca 0x16044a985510c3a 0xbc617884e692a3 0xec42ab802f0a81) (w 0xf7c43e83910b5a 0xb44517487d8f72 0x1624491861c9347 0x17741898a2e9247)) (q (w 0x276c2a285f50bfa 0x11fc25984af0e62 0x1ebc3db85050a0e 0x161c1c849d58c0e) (w 0x1064477850693b7 0x168c0dd833704f6 0x16042a8861d0b4a 0x1ad40ea48ef8952))) (q (q (w 0x248c20d857883ab 0x1ad60a784e88837 0x101219fc33f06ed 0xe5c4f688b90732) (w 0x1976315865c8733 0x18724e2c3df1389 0x186a4efc58906a6 0x24321a7c5dd069e)) (q (w 0xec455584eb02ba 0xe4c29087b310fa 0x8cc39887ab0a82 0x15642fe8313061a) (w 0x108c4ef834f145e 0xfc4b189510f7a 0x19fc1ea839890fb 0x1edc2c081d50ae2))))))))) (q (q (q (q (q (q (q (q (w 0x75601f87850f5e 0x22dc37486bf13a9 0x1ebc3db869f0732 0x1eaa1ccc4230f0a) (w 0xc4c18687310a42 0x25461ea82f08a43 0x1ecc3df89630732 0x1efc28c81d50f7a)) (q (w 0x277c3d9887d0f76 0x1ed40dd803f0f6a 0x15da1ccc7c30f5a 0x26542c3861d0656) (w 0x11bc15d432b87be 0x29522bbc4e9066a 0x2aac2b6857709ca 0x15de3df86030f5a))) (q (q (w 0x15da20dc41b09d5 0x1efc2ff87c30c2a 0x187419385728aef 0x17fc3e1841b0aee) (w 0xc343df86030f5a 0xcac1c885610bfa 0x28bc1cc8a59133a 0xfc3dc89df069e)) (q (w 0x180c3d6887d0a32 0x1ed43df85ff0f86 0xcae2908a2e864f 0x28f2193c3270f21) (w 0x40c35c887911ae 0xd7c3d581bb10ea 0x12a447787bd0846 0x24a21ccc7b3007e)))) (q (q (q (w 0x28a439884dd138a 0xe5c0ea87bd0846 0x1ecc1cc87bb0a32 0x12a401f87bf0f72) (w 0x26542c3832883ab 0x1ee40ea84590653 0x1f0c3d68327007e 0x1ed43c885ff0c06)) (q (w 0xf2c2f241d58f7e 0xe244a843278712 0xdcc1cb854b080a 0x18b434c43998f66) (w 0x3de0cc80f68a43 0x84c152807b0cb9 0xe642028409003e 0x199c47b82e305c2))) (q (q (w 0x1cc41bc80f90cee 0xc34189884f0f56 0x69c3c287af05ea 0x106422387bd0a1a) (w 0xd3c4ef8a2f0452 0x1c443d986030f5a 0xf5401f85090892 0xdcc2a5838905e2)) (q (w 0x7543df85ff0f86 0xdcc2a583cb0bfa 0x7e0ea803f0a12 0x213c03dc07d10c9) (w 0x3bc07b82f50ed2 0x112444f85fd0e22 0x7c194854b0796 0x111c28481a70f7a))))) (q (q (q (q (w 0x180c3e187ad0a1a 0x75401f87bf0bfe 0x25fc2638372803f 0xfc3dc81d5003e) (w 0x3de1ac861c803f 0xc342fe41998b12 0xe241c6854a83ab 0xca64f2859e8427)) (q (w 0xc4c39880f90f55 0xd64517434f861a 0x24c422e439986ae 0x245c24e8122888f) (w 0x117643685170786 0x152e09183c50941 0x152a2bbc6ab0de5 0x1084552454b88da))) (q (q (w 0x11cc2e144218aae 0x197605186c68bcb 0x274a3c8c8b50a0d 0x3cc0c8487d8732) (w 0x11b4502845891df 0x11b426581229253 0x14ba4a8c01f007e 0x125435786d31282)) (q (w 0xf7c54287bb072e 0x48c05186f508ae 0x12a42a283cf1283 0x274e4a887b3003e) (w 0x1cc4514893d0ed1 0x24f6254812309ba 0x183c54e842b0ca1 0x1a7c280887f07da)))) (q (q (q (w 0x234445b89190d7a 0x24f422b84950d5e 0x1edc21186010f5a 0xe5c25487b50f5e) (w 0xfc4e9845d0f76 0x25443d98403003e 0x1eac1b387688ca3 0x137439880f901ea)) (q (w 0x125424c84570246 0x1b8c202493d8952 0x174c0e4884c8dc7 0xa4c26e8a2f0e62) (w 0x1c44051858504f6 0x106421285a30b52 0x18043d68a1f0dc6 0x234434088b70d7a))) (q (q (w 0x1ef449e86b30d5e 0x11743dd83970ca2 0x12a43da803f0806 0x274c4a887b3003e) (w 0x213643f80c28ca3 0x1972328c6510f85 0x7c328803f0996 0x1624168832a90ff)) (q (w 0x1eec1cb86c70c36 0xf3c37685f708ba 0x100c43f87b30cba 0x194401f85cf0f6a) (w 0x24a4363432b803e 0x19461888a2e88bb 0x1bb6517831114cd 0x1c3e1c983970e1d)))))) (q (q (q (q (q (w 0x2a7424a845b0dfd 0x15f447b88d7070a 0x140450889ff0d72 0x1bfe21187850f5e) (w 0x640e581bb0105 0x1b2c29885050c76 0x1ba410488591166 0x15f420e86cf0dc2)) (q (w 0x1a7c20580570d42 0x12bc21187af0f6e 0x20e1cb86ff0956 0x14bc20e86850411) (w 0x1a7447b86d10dc2 0x1bfc25784ab0106 0x165421087bb072e 0x1f0c2d587af0f6e))) (q (q (w 0x20e2a587b30a8a 0x1cc412786510bf1 0xf7c25985750b6a 0x250409180a3152e) (w 0x15142ae855b0dea 0x213220ec54b0f66 0x23dc46b88b30d5a 0xe5c2cc86e10dd2)) (q (w 0x108c04187bb0c1e 0x1ecc20e87bd0842 0x1ebc3db85450a96 0x18043d685ab0f0a) (w 0x14841ce40838f86 0x15c00b838308b6 0x214420580c3092a 0x284435c88f711ae)))) (q (q (q (w 0x2ca00bc4230a02 0x1240eb841d80da 0xc4c4278a2f1216 0x174c30985fd04f6) (w 0x1c0c2ce85f50b8a 0x1f0c35f86bb1232 0x14860dd8a228843 0x148437a84210a09)) (q (w 0x1a8403b83e90afa 0x12bc21187b70816 0x5c25987310956 0x1ebc3c285ab0e1e) (w 0x18043d68a570f66 0xcac3da80830f86 0x141200bc03f003e 0x5c45b86bf0a42))) (q (q (w 0x1f0c30087ad0846 0x93c49640178f6a 0x23dc51784050b0a 0x140450886b9069e) (w 0x16a42c2847c869f 0x72c3d344218b46 0xcd438883630276 0x16942db82650522)) (q (w 0x28bc2c2824f0ae6 0xd3c25987310626 0x17f42e984210832 0x1c3c00b87bd0bea) (w 0x18043d68a570f66 0x1ed419580830f86 0x1eea00bc03f003e 0x1a841ea842b154a))))) (q (q (q (q (w 0x1edc45b891910a2 0x93e21185950f5e 0x13fc1ba82f50bf9 0x93c33e86af070a) (w 0x13c430786110b56 0x295c3d9870f09ea 0xcac04187c3002e 0x93e00f803f0f6a)) (q (w 0xe1435788b70dc5 0x1a8c3408374869f 0xd3c25784ff0d42 0x174c17a84210832) (w 0x93c3de85f50bfa 0x1d3c3d981550e1e 0x13e427884f514ae 0x1eb404180170c22))) (q (q (w 0x1ebc3db87c30c02 0x1ed401f801f0b56 0x163c30c40178656 0x93e168865e8107) (w 0x1b1c30d826b1345 0x5c2e7899d0bf2 0x5e01f801f0656 0x135c195c3cb0a11)) (q (w 0xfc00b801f0e02 0x1c0426b8a56869f 0xbb628b82ec8857 0x5c38084d70a11) (w 0x288a23ec01f007e 0x11f4224871100fa 0x1ecc38788f70816 0x1c0430087ad0856)))) (q (q (q (w 0xd3c3e1803f002e 0x69c4e1442b803e 0x19dc28484490a1a 0xd3c2fe82f50856) (w 0xfc00f870109ae 0x1064284434f802e 0x1c0426b834f0857 0xd3e01f8017003e)) (q (w 0x17d42fe85d30841 0x1ef4498855b0843 0x135c10987b9069e 0xfc00b801f0e02) (w 0x173c19585f4869f 0x5c38084d7069e 0x104a00bc03f003e 0xe441ee801f8a9e))) (q (q (w 0x26e201fc4dd09aa 0x115c277813b0342 0x1ae431b88d7092a 0xcae03b85030d8a) (w 0x104420983930a9e 0x12a41a7c0170f62 0xf0c1dc447d8f66 0x120c44244f58822)) (q (w 0x1dc04a89b889ff 0x1b1431b888d012b 0x724237849d0a06 0x231439884e70276) (w 0x116426784c107b6 0x12a400b87b10f72 0x1ec41f0847c8983 0xf6c178447d802e))))))) (q (q (q (q (q (q (w 0x137426a83910afb 0xf2427f84e08c1f 0x1ee4260860f08fa 0x11f63da80170f62) (w 0x1292260c26304b1 0xe421d6c3ad1116 0x224486460f890a 0xb441ad4613811e)) (q (w 0x21f42c486188c77 0x153c20a46518dda 0x6e443d85048cbf 0x184c0d187110ed2) (w 0x104420b841900ee 0x3bc00b87b107c2 0x1c1c1d5846f094a 0x5c3d887b30347))) (q (q (w 0x1ab64b182f08d0b 0x1f0a35dc4851109 0x123c3df85ff0d5a 0x126c03b88928d5b) (w 0x1a141f086ac8d7f 0x11f43da80170f62 0x15f61c6857c8d0b 0x964237833109dd)) (q (w 0xeb4209805f121a 0x1ee41938a5a8663 0x98c198841b07f6 0x1ecc1f085710af2) (w 0xbc2198c0170f62 0x1ab61f083b90712 0x24941c886bb13cd 0x1ab420d83fb064e)))) (q (q (q (w 0xf842b8857904c6 0xe42193c5190f72 0x123c19346ad94be 0x1ec434285190662) (w 0x252193c47d002e 0x1e1c1c843318276 0x15e402f841288fb 0x68c3d8405f87ca)) (q (w 0x120c23e41a3802e 0x106a342c3c9110a 0xf8446086cb8a32 0x1a140d186ca8d9f) (w 0x1ee453187c30d9e 0x1a1600b87b107c2 0x224a1a7c34f0f65 0x35c22a84950c26))) (q (q (w 0x2214275847d08ae 0x1da222ac3e10f72 0x124c27781950342 0xe2249c07708ae) (w 0x2a431c83050606 0xe6c142869106f2 0xcac2498497003a 0x105c38880770396)) (q (w 0x11541dd83a10872 0x1a0431b863d11ae 0x106428086c50d72 0x1ecc3de852b069e) (w 0xf8448e8a630f86 0xc9c3e080170f62 0x298c3e186cb0f6a 0xf8419387b50d0a))))) (q (q (q (q (w 0x138a00ec0170f62 0x68c21884ff099a 0xf843da87b91182 0x297201cc0170f62) (w 0xe428c85710b02 0x1ec41f087bf064e 0x28b201cc01d002e 0x7401c87b3123a)) (q (w 0x1efc19387c10f6a 0xe61ee8856803b 0x2214275846f0661 0x35c4de41a387c2) (w 0xc9e1f0888509d6 0x35c24a80951125 0x221427584570276 0x38c06d409587c2))) (q (q (w 0x38e437850281b7 0x18ba195c5811105 0x652198c27f0506 0x57c486434f8206) (w 0x15244b789f902ba 0x1ec21cdc6010f5a 0x1ecc2908017012a 0x18043d683e10736)) (q (w 0x1b1435c863711ae 0x5c3d887c30f6a 0xe7c091439b803a 0x124e235839088ab) (w 0xebc1d0890d0246 0xd9c4f044e38f72 0x180429087ac8c5f 0x1f0c3da839b0a06)))) (q (q (q (w 0x1a161af89e88737 0x1ee422e854b0be9 0x10e400f445d8b9e 0xf8404a81cb0e22) (w 0x235c22e87b30cba 0x1ec436286b90c6e 0x2674328401f802e 0x1064398803f0bf2)) (q (w 0x7c28185010392 0x173c00b87b10f72 0x743da87c10736 0x1ec41f08aa4803f) (w 0x221201fc01d002e 0x5c3d8839b88da 0xe4c1c2445d803a 0x27fc20c84290822))) (q (q (w 0x219c43b86090b96 0x151c35c86bd11ae 0x11cc309438587c2 0x10b427784130e22) (w 0xe142808a1f0832 0x1ec41f086010f5a 0x1eec3de85ab002e 0x1f0c01f845d0f66)) (q (w 0xfe00f801d0f6a 0xe8443683cb0821 0x145c1f089c50dea 0x10a600b87b1070b) (w 0x1da40d786b50e9d 0x152e309809108e6 0xfa2e5c0d509d1 0x792214c01d0852)))))) (q (q (q (q (q (w 0xcbc1f0839313ea 0x21dc2e285bd0a26 0x1ae435e885910ce 0x1ef42d587850f6e) (w 0xf6c266432f8f76 0x1c442a5841314ae 0x72420c842d0e62 0x1ee419785030a02)) (q (w 0x1ec423686070f7a 0x1edc0f24609802e 0x184c38841e58f0a 0x79420c842d082a) (w 0x115c23984950726 0x1ec435c832f11ae 0x1ef43dd85ab002e 0xcbe1f0841283cb))) (q (q (w 0x106421687110a96 0x1ec40f285030a02 0x1ecc30387bd002e 0x7c01f84290c12) (w 0x1afa00fc01d0f6a 0x1484277819508ae 0x1eac3b4810313b2 0xf843d9835f06c6)) (q (w 0x235c30087ad0736 0x1ec436286b90c6e 0x1ed400e87c3002e 0x7961f28412807f) (w 0x16f2214c613121a 0x1154250454b8ba2 0x10541d1842888ab 0x4c2214c6130872)))) (q (q (q (w 0x10cc37a4439820a 0xf8430984290826 0x11cc0ae84ee8867 0x10b40e5850489df) (w 0xf8427784330e22 0xfc3de86010f5a 0x1ec43da801d0f86 0xf2c4cc403f802e)) (q (w 0x1ee41c28985078a 0x173c2fa80170f62 0x7c254801d007e 0x295c48e403f8f82) (w 0x7c254803f0bd2 0x104200fc01d0f6a 0x10c41ee8123093a 0x1ec43dc84590996))) (q (q (w 0x120c091403f802e 0xe41d08391070b 0x10ce3dc851710da 0x7400b87b10aa2) (w 0xf7420844ef803e 0x184e218893e8c13 0x13bc1f084ff09ea 0x7c00e87b9007e)) (q (w 0x1bf201fc0170f62 0xe442ba8431075a 0x11c423187b90146 0x152422a40a388aa) (w 0x5c3d8801d0f86 0x154417644ef807e 0x15261c38a0a85db 0x1524210855b0de9))))) (q (q (q (q (w 0x10dc37a442185da 0x5c3d884210862 0x194623385bc8843 0x7401f84ef0841) (w 0xe4201fc7c1003e 0x10862c0825d131a 0x1f0401f85cf12a5 0x150a01fc01f003a)) (q (w 0x48a277c90d0056 0x19763dc839108c6 0x1a462f484831541 0x1a4426f85530865) (w 0x5c3d8801f003a 0x10ce01f85e908ba 0x10cc27a80170dcd 0x10ce22e80170f62))) (q (q (w 0x10cc21b838509bd 0x1ec400f801d08ba 0xe1601f85e9002e 0x28e05183dd0cb9) (w 0xeb420a8a4f0821 0x11c40518437073e 0x28e00b87b108aa 0x138c23584ef0829)) (q (w 0x145c01c805f0722 0xee2091c1230f72 0xeb6091839f87c2 0x1ec41d684310de9) (w 0xb2c15b43ad802e 0x1eac34283768597 0x1264450810304f6 0x1ee41c983c50746)))) (q (q (q (w 0x26641c480170f62 0x1f0c3dc889503be 0x1a0400b87b1086e 0x140c35c88d70d8a) (w 0x17a448e87b30bd2 0x10e20efc0a3075a 0xa4c517876901c2 0x29fc45085850376)) (q (w 0x10a4003865f078a 0x69c21b83890f72 0x72439880490b9a 0xeb40ef81cb0e22) (w 0x743da83850146 0xfc00b87b1003e 0x160409185648147 0x17a400b87b10f72))) (q (q (w 0xe442ea895281c3 0x1ec43dc80e10862 0x26643d840e1802e 0x1ec40708437002e) (w 0xf144534123802e 0x1ec407084370246 0x7c01f80a3002e 0x2644283401d803a)) (q (w 0x12c4283401f8b32 0x18dc46b8094807f 0x1ed428386c50d72 0x5c3d883270832) (w 0x28e23484e8812b 0x2772070c4730d69 0x29443d8412382aa 0x13e43a78123002e)))))))) (q (q (q (q (q (q (q (w 0x7600e87b50f86 0x48e24284890e0d 0x29b20efca1b0a0d 0x17f21c2c38d0b1a) (w 0x16b21d6c5590626 0x192401486b90ece 0x105c02e81a3121a 0xf8420c846f09d6)) (q (w 0xeac3da8327110a 0x24720d1c0170f62 0x25417884a912c6 0x5c3d887b507c2) (w 0x68e0d187b3003a 0x1ec400e83e10835 0x68e0d18519002e 0x6021dcc3fb0721))) (q (q (w 0xe6c0d14411819a 0x1eca1cdc0170f62 0xd6a04ac39b012a 0xe64188824f04d6) (w 0x26742fc87310c36 0x247425985cf0d8e 0xe6c04a87b30952 0x763da801d0346)) (q (w 0x13ac08283e31219 0x6ec0a581a51552 0x148431781a706d6 0x5c3d881c90e62) (w 0x742a787b5003a 0x1d3c00b87b10f6a 0x763da801d0386 0xc9a04ac5c50c35)))) (q (q (q (w 0x743dc82131192 0x17e200bc0170f62 0x175c30d401d8bba 0x185c2f985a2820b) (w 0x145c2df41a38b1a 0x93e28b88868427 0xc9e01780d303d5 0x1f621ccc4c90949)) (q (w 0x145c2bc439b860a 0x10a60e087508837 0x2a42219c6010f89 0x18b221bc4bd060a) (w 0x1e2a21cc143028a 0x243e8800f001a 0x122424185bc88ab 0x21d226fc51708bb))) (q (q (w 0x35c27344e391ce 0x3d448044ef89d6 0x148647c840889eb 0x143a22ac7d108a9) (w 0x99c30e454f887a 0x8dc113458d84ca 0x2a1428b8a468b9b 0x19761e783908c5f)) (q (w 0x197e28b84df122e 0x1a1615685d30b7d 0x1ca348c2650b4d 0x9a60c0818304d2) (w 0x1afe25083270949 0x1b2e0fe82891229 0x7ba367c3f508a1 0xb3c15b46e381a2))))) (q (q (q (q (w 0x1052373c5c30b7a 0x11b42e146ed9152 0x16f416785c28deb 0xadc2e146fd88da) (w 0x89237ec46d0dfa 0x89629d8543046e 0x1bfe19e81c106ed 0x15c2380c159126d)) (q (w 0x1502260c5790982 0x4443974703879e 0xf842bc41118e76 0x25c437689be8e1f) (w 0xb42a146ed8756 0xe94252402b8056 0x1cc60a584ea8e23 0x46a3a7c4190b39))) (q (q (w 0xe4208dc0050016 0x154429e4767932e 0x15cc2c4874c8f0b 0x228c1648525065a) (w 0x1e1e2fc899d0bea 0x173c2df83250c35 0x81c32e85f6864b 0xc9432ec2b71146)) (q (w 0x16fc2de80d90f0e 0x161c30b43258b9e 0x16241a986188f0f 0x228c16485250e9a) (w 0xb262fc899d0bea 0x1e1c164845d0649 0x173c2df85bd01b2 0x8e42d485928593)))) (q (q (q (w 0xf3c2fb831503fa 0x149c497839110a6 0xcb434285730af2 0x16f406c82c90cba) (w 0x15e2192c45d0b7e 0x210a32ec57307ee 0x1e0a3d3c7eb0c02 0x109c1428a210652)) (q (w 0x1c6c51f87088653 0x203a3d6c3290e1a 0x1eb63d687b18c02 0x1db43dac4271441) (w 0x1eb43dbc7df0e2a 0x143c09d81a70f4e 0x14427084eb016e 0xda42a183930762))) (q (q (w 0x9644fb802b0442 0x7fc254845703da 0x36419682b70406 0x89424e83b480a3) (w 0x1eb6002825500be 0xca43dcc6010e51 0x69c3d387b70f62 0xb344518051025e)) (q (w 0x2dc4fb80310726 0x4ec015826f004e 0x7b4110854309d6 0xadc101825906d2) (w 0x158c3d680d9065a 0xfec1fb83ff0b06 0xcb415b81ff070e 0x1c142a280d90cba)))))) (q (q (q (q (q (w 0x197419688a30bee 0x16f406c82c9064a 0x102a028c45d0b7e 0x109c2cf4325872e) (w 0x7e211801e8653 0x148621185210a0d 0x20aa382c103092d 0x140a3dbc7e30c02)) (q (w 0x3cc43244f989f2 0x1ef62c285728f77 0x228c3e0c361002d 0x17e42df85bd01b2) (w 0x108c204405180a2 0x19c03184ea8f87 0x34004868e9057 0x243c7484d905e))) (q (q (w 0x215e00787e7001a 0x1de4004800d0d11 0x17ba437c779001e 0x1a9c1da40e381c6) (w 0x21ee28b854290ef 0x1b2a43ec5170a79 0x16242b946cb8b1e 0x1782441c24b10ff)) (q (w 0x10b440445e18c3a 0x16042d2488b884a 0x143c1fe8188911b 0x224e238896c8313) (w 0x15e244ac3970f91 0x11241c848a184a6 0x168422748a98886 0x21ba2d0c3fb0796)))) (q (q (q (w 0xa2443748c584c6 0x92c3de48e7851a 0xf9c0a984ea91f3 0x242e1c684509203) (w 0x2436044808f0d11 0x166a48bc4230a09 0xf04489459b8a8e 0x157e2af853d0a76)) (q (w 0x2476148829310dd 0x1012492c0490261 0x184a470c49511c2 0x246c1c841238246) (w 0x1dfc3b68a97055a 0x24a63bc85ff0c02 0x24b62c08a6b12a5 0x1692494c9290f06))) (q (q (w 0x163c30e49378aa2 0x24f41328a80927b 0x180c3bf493f8b1e 0x24c430b85d51283) (w 0x163c30e83530eda 0x1b3c49149518ef2 0x77a491c93f12a2 0x171409187730962)) (q (w 0x1ab430b8781122a 0x1dd43bc84310832 0x248c2d285450876 0x9940fe870d0382) (w 0x24fc30e83590e96 0x1940b041238b1e 0x1534491c4e709d2 0x12f43b9872d12a3))))) (q (q (q (q (w 0x16942a281df0962 0x185c24285c50f02 0x1dd41c881c30d5a 0x1d2c091844d088a) (w 0x18741a9835904ca 0x163c3bc8419127e 0x24fe49885088247 0x258e2ee82d10c35)) (q (w 0x17e230cc5810c31 0x112c1c8496392c6 0x26360aa84e892db 0x1db24c8c3570c35) (w 0xf0c43649a38c02 0x2c26049b9879e 0x26f610d8219056e 0x170c2e989ef10de))) (q (q (w 0x1a224dfc5170b7a 0x1a22415c0d91056 0x21bc10d84730f5a 0x26fc41585bf0ba6) (w 0x162c1fd85170cba 0x137c1c883dd150a 0x20ac2df47ad8ef2 0x1eb429e482b8b7a)) (q (w 0xebc28b882b0be6 0x1aac43745f38742 0x20ae28b85d30f5b 0x2a1428b83fb00bd) (w 0x1b0443749c387ca 0x270c31782c90552 0x1ac406c868907ca 0x145c2f9882b0b7e)))) (q (q (q (w 0xf7424945f3875e 0x98c1288a850d12 0xe841d787790be6 0xe4423586888927) (w 0x124c2bc865d07ca 0xe841d785170ef2 0x124e2ac853c88d7 0x2a142c589bf10de)) (q (w 0x174c1c8865d07ba 0x1de423585bd0ba2 0x11ae1d083af0a2e 0x284c239805f0d11) (w 0xf7454283fb0b0e 0x17e28b8779071a 0x21bc2aa89bd0a79 0x15e4317826313de))) (q (q (w 0x22121eec517150a 0x17c1c885f388ce 0x1de41d783a108d6 0xe8606c85ca80bf) (w 0x17642ea8905056d 0xf7c1c884670b7a 0x1de41d086890752 0x1d9a1d0c0670a2e)) (q (w 0xccc1d4877907be 0xcce03383a1056a 0xe861d884710d11 0x23f41d484730d11) (w 0x19c19985c31236 0x1a22199c5170ef2 0x1da2235c47307ce 0xb3c2c4886f0432))))))) (q (q (q (q (q (w 0x11ac2de85c31426 0x1de41c483a90d4e 0x11c628b83330ae6 0x28040fe87bd0acd) (w 0x172c34483b10dbe 0x119c2de85d90baa 0x246c2b9805f07ce 0xccc32e84710722)) (q (w 0xf72199c5170ef2 0x118c54385bd0bb2 0xf7628b838d1236 0xe841ee89db1425) (w 0x2a1428b87790762 0x175436f43dd8666 0xe3423385bd0bb2 0x12b425a868288e3))) (q (q (w 0x235c54e84950d2a 0x109c2cc86e111ee 0x8f422b80b70e1a 0x161c3be85671426) (w 0xfa454b83ff07f6 0xac01384710722 0x1dcc50083b50a8a 0xe4c3bb876f0ef2)) (q (w 0x15ec3c0805f0ee2 0xccc2bc8a8504c6 0x18c1ee44718a2e 0xccc2bc847112de) (w 0x18043c143dd8a2e 0x12b612a876888e3 0x12d628b83330af2 0x11cc2e180d509d9)))) (q (q (q (w 0x172e25b87a289db 0xea425a84ed0d11 0xcce28b833307ba 0x2a142bc82630f59) (w 0x145c1e183a908d6 0x23121eec3330ba6 0x280432e8a850ab2 0xe841ee839111fa)) (q (w 0x174402f85170ef2 0x26fa02fc3330ba6 0x21bc2ac853d0066 0xccc28b8a8504c6) (w 0x1de41c8865d07be 0x145c19985d30ba2 0xea415a89a28743 0x145c02f85c30742))) (q (q (w 0x1a144d1405f8f06 0x137c47e42b58a2e 0xb9c1b285f90982 0x16f42df80d9056e) (w 0xac402843a18a2e 0x1a241d482b50742 0x17c2de85bf01b2 0xccc28b87790f06)) (q (w 0x162445288f480bf 0x16fc15486c110de 0xac628b85cf0592 0xac402f8251138d) (w 0x1b0443785170666 0xad628b83330552 0xf0c2ab83610aed 0xadc4f7865d0722))))) (w 0x145c3bc85d10ba6 0xac402f800b000a 0xad402882b50666 0x15ac3330a2e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,174),(13,827042477460455760500823244872),(14,1139547609419415733),(15,34156139369260888915304480),(21,127008760782983),(28,132506319446221),(31,12987052816778589241376),(37,954875282531164297),(40,1121530463943147702),(47,76171292793782386782453790),(61,23878351188915558050611217),(65,1139544862318100653),(74,16980082805),(79,163830185680906),(80,6420237140058287759494),(81,14295449747),(97,465561775529080436816030842123767861755938),(109,64383048328715367900954771),(112,16308740243),(113,36574286124867380446691360),(123,139104060022941),(130,139104529907893),(136,48060409819999336426815512),(141,963870386017198219),(145,9335137983717805637662),(173,1139543211306008777),(196,8301958174457740894356),(204,16979959965),(209,9335174030109963845837),(234,1121523865061089449),(239,36574286156395326617550880),(242,114363101986955),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,23757471843),(264,1139543212379734217),(265,134156727935154),(274,8523413684433464967302),(275,1035927981128999046),(277,7302553858654636807934968194465862),(278,29319845686869884500394006),(292,12027736550504451858438),(295,74962367014717751138255046),(300,837765199746654346),(302,139104395927753),(308,61661120465599488792330378),(336,16616688732438838669006218255830958086),(339,11289920815357093109778),(344,9335174031210414587934),(346,8966158060750185414686),(347,837769598330101906),(348,1089973376620331187),(349,1089971177462849682),(350,1089973376486105234),(351,1089973376620322962),(353,4316799350066922192914),(355,4464634540573118103584),(356,1139547611231699126),(357,851282596369686674),(367,1396182408629731366),(373,837771247530205330),(374,9187573055923462799534),(376,133055269994698),(402,12322888959833724805134),(403,116009685147786),(404,13577312602188029493265),(405,139104396001487),(407,13960339598),(408,15089945614031377539106),(409,9150679562276337598494),(415,1441220604195110944),(423,10551929453568162258958),(438,13872496542763148877873),(441,16242098381),(450,1139547061408899277),(460,1013428126947156118),(461,1116992766971658265),(462,181424519471114),(463,1035945575999725768),(470,1121523315305160857),(475,8486475169637500305608),(476,1067478470241165512),(483,1121528813870252208),(492,13282196222757367775272),(508,62871706699349633019265160),(520,7785246661367808811148),(525,133606166577322),(526,53199119357155448965939336),(528,1139543212178481356),(532,819740897712545809),(533,15101263953),(537,102266796220470),(539,4464548965583128100889),(540,123615100291544634567647238),(547,8892375604000980631757),(554,819754099772031030),(556,1121521666105204940),(558,133605831155925),(559,1522279351851835410),(565,8966067990955251777566),(568,138549068783646),(574,9335169527060830519496),(585,1121523315976249510),(598,94018848514078),(608,1017924578943811722),(614,1026940026482163865),(623,133606166700245),(625,1544788004408262687),(631,1654931),(634,26599578080260235488075790),(636,12987070831177165439005),(637,307039356319737415769300418588),(639,14564368591),(650,15838961803),(652,16242229475),(653,3579064710499651502097),(656,34155733468823776722681870),(671,8560329705973257461929),(676,1035945575999725773),(677,1121529913046376658),(678,118211795427475),(679,123708950970513),(687,1085494518957547689),(689,1080992019110232232),(690,74962293209726508034818248),(691,1117024664621220008),(702,133055269953741),(703,307042076661085965716877230124),(710,16979992749),(713,1135039063399170220),(717,13577348635934797389872),(720,1067481219825541326),(726,1040450275608019079),(727,70124486732194071539032209),(740,13872496542212319518776),(741,4464634531228745654297),(742,1049465169229701254),(752,9150688575525389566132),(753,1117027414004367540),(754,133605830836371),(755,1135043461982617780),(761,16309199055),(770,224308694499386),(772,114363102503110),(775,1103507267192979656),(777,1085492868750647503),(780,139104597450940),(785,14351864145614343323654),(786,8486466158039661658246),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,9298253519815964197066),(792,3449143),(793,4169432579003828797472),(794,1292563883072208918),(795,3547423),(796,3350793),(797,851282596570955932),(798,3547409),(800,3449113),(801,3547417),(803,3416349),(804,3383583),(807,2072805),(808,134156727894229),(809,14499591230488700059682),(810,14794739135668052885538),(811,3187015),(812,3252579),(813,13892796555),(814,15168282794),(815,73450766964290802591318220),(817,963869287847886934),(818,11326598117525976858630),(819,3383607),(820,1085492869623087264),(823,3547447),(824,3383611),(826,80273610948675),(832,3547457),(835,13098692538595090726982),(836,711649014735487006),(837,13208413754460270772294),(838,15052993570294320398402),(839,1089951383434608754),(840,1085497266528559277),(841,3187019),(843,702641815480746012),(845,139104530301141),(847,100949475365906288218857546),(848,6774572421017909044438524787998786),(850,3187027),(851,127008761258150),(853,1121523315976634537),(854,9335174027361922941128),(856,1121530463808970968),(858,14094147731),(859,1116972981198831736),(861,16443416783),(863,972895730300936330),(865,1121529913046130869),(867,139104933011692),(868,3579060201952221806617),(869,76473708761179824573505709),(870,1441290976831668256),(871,8265082710607321956496),(872,3449191),(873,3481959),(877,12618036865563303231567),(878,1085492869623111840),(879,623993417178057513059625566343),(881,98416425255046),(882,202863653814304),(883,8966135548799832473746),(886,8523422700980246069390),(887,1544791853705740358),(889,8560329705972183711912),(890,133605831139506),(894,8966135551548611543186),(895,1441184319573041169),(896,1008893738108371040),(897,1040450824424702118),(898,12617969311018801094687),(899,1040450275608510671),(903,15168299178),(904,1040450275608436886),(919,684627416971264024),(920,13557293213),(934,8412526043962317013138),(935,1657439569421631536),(947,1094500067468443802),(962,1121528813870399654),(963,16980541645),(965,819735405792378934),(967,837749804301860922),(968,1445708812606111776),(969,927821796849270862),(971,14315123807345938333762),(973,1008886590141939808),(979,138554572750960),(980,1135006073687965820),(984,138552290164795),(986,34155069304946488477171729),(987,138553499009120),(988,138548129259536),(989,16926990832643292876972046),(990,132506319167658),(992,187),(993,12322934001327489499150),(1050,10336002195),(1061,133605160050886),(1062,8929034874177625145458),(1063,95667176218673),(1064,12322934001327489499206),(1065,1026940026280878283),(1066,113813011112078),(1067,8412553066109837049914),(1068,3383655),(1069,2629919),(1070,1445673074652561430),(1071,9150621011627119288416),(1072,9187564044325960188108),(1073,932357836364963985),(1074,2066251526631850164238),(1075,3449209),(1076,3088705),(1077,8338851670303486361755),(1078,133606233923782),(1079,810742502202261534),(1080,299615645461932312132019552281),(1081,36574286124865180886564896),(1082,1585320401054597151),(1083,69823804974949734867583110),(1084,29319698112917294823981078),(1085,133606166544550),(1086,133606233923750),(1087,139103388934314),(1088,8855148803293056737310),(1089,139103388950701),(1090,1720527),(1091,74962256293719262832951494),(1092,16309215434),(1093,1080977166776803345),(1094,139104396050608),(1095,3023183),(1096,1026937277300465809),(1097,73450730012249808406995078),(1098,7600878270131204579382),(1099,94018847850526),(1100,12987016787981636935697),(1101,8412683683694915035271),(1102,123154966257695),(1103,118211527385238),(1104,124258371461295),(1105,837771247731761298),(1107,139104396050640),(1108,1026944424327389329),(1109,125359426371738),(1110,1121523864993988761),(1111,2213825479221526577166),(1112,55314591967526261657600136),(1113,3514721),(1114,2892097),(1115,3481935),(1116,3514703),(1117,7637726759670443630735),(1118,86322065752122),(1119,1134987379708313724),(1120,1040449725382910154),(1121,1026944423991443609),(1123,68917073716725323712348238),(1124,1026944424327389391),(1125,4464634531777025081376),(1126,1445686270402904086),(1127,9335065930524431892640),(1128,3449175),(1129,2810143),(1130,26599578080272879938953242),(1131,3383639),(1132,3088727),(1133,1292563883072307222),(1134,76473708765673527321362612),(1135,7896026205551691227270),(1136,26599578134329822517215302),(1137,1117010367546572857),(1138,9150593984536427307062),(1139,8892141388779454971934),(1140,1117015865104793657),(1141,1139547611231617208),(1142,16309330098),(1143,10551785325735635533849),(1144,1139547611231699122),(1145,70126220951341723301773511),(1146,133606502359210),(1147,3383631),(1148,132506319184045),(1149,2744607),(1150,125358554308808),(1151,2941271),(1152,1286283),(1153,1044962120432017583),(1155,138548934582331),(1156,1089973374874959933),(1157,8265100726655300206736),(1158,7637663695530959691806),(1159,16309330130),(1160,1950089428668399638),(1161,132505111175335),(1162,74962293209726508034556072),(1163,12987016787981905813536),(1164,3481969),(1165,133605831123122),(1166,8892141388778314014750),(1167,72846304000435343800713352),(1168,23879015370781403396653070),(1169,945858186933665938),(1170,65289410570967669760229521),(1171,136351858475181),(1172,8892348567007100387358),(1173,65289669010057027776749704),(1174,16980517045),(1175,1121521666105114777),(1176,1085492869623087313),(1177,1693481561117065272),(1178,13872496542762679066649),(1179,1121528814205984944),(1180,136349642858551),(1181,10551929468962868559903),(1182,139104395690157),(1183,1085492869623120084),(1184,133051510644766),(1185,15167873163),(1186,13893157006),(1187,72846488503903778604712080),(1188,13872496541113814548536),(1189,139104396001450),(1190,16979501165),(1191,4169450593402338279456),(1192,64987622063119905343111321),(1193,16980541681),(1194,2213861520664204410902),(1195,16980476085),(1196,16980541549),(1197,16309199050),(1198,1103514963975757970),(1199,62870599741574576577020040),(1200,16980082797),(1201,1139547611298726069),(1202,14094557338),(1203,139104932765884),(1204,2292179711696996176202508521848911),(1205,68917073721256414755258518),(1206,8892357580805304320145),(1207,133605092835482),(1208,1040449725315760270),(1209,118211594215559),(1210,972895731106144403),(1211,1026944424662982860),(1212,851282596235452572),(1213,968389382498336903),(1214,68917073725762763497234582),(1215,1121521666642092236),(1216,851282596168302748),(1217,13872496542762007986201),(1218,75264635363109006095352008),(1219,1896046233139953686),(1220,136905573728361),(1221,15101141152),(1222,14094393501),(1223,12987016787981636993041),(1224,139104596959389),(1225,133605160050838),(1226,1679514),(1227,16309199002),(1228,13960339654),(1229,1121530462063894697),(1230,136905573990569),(1231,118211594494102),(1232,26599578134303431016529942),(1234,10551929440923711389721),(1235,127007620407462),(1236,594279228904270660270693089437),(1237,8855450584058294812829),(1238,1950141653927059482),(1239,1544788004408262688),(1240,29319698144468883111936022),(1241,1026944424662892697),(1242,931027632500442595834974175257),(1243,29319698112917294823981070),(1244,133606166700233),(1245,10551803340134145040406),(1248,114363102093451),(1250,16980394189),(1251,15167996043),(1252,29319698112943136233275424),(1253,16926990841650492131721238),(1254,1544752266454679566),(1255,36573216146123571549315086),(1256,13577312604388730871887),(1259,12986944725439193096224),(1265,10551929453568162258970),(1269,10551929440373620023313),(1270,3514711),(1273,118761685926023),(1275,114363102478471),(1277,1121528814205984976),(1278,1720525),(1280,8560329705974331457736),(1281,24181431311140196295327758),(1283,1040455772629418119),(1284,1914091971287842864),(1286,1121529911972389045),(1289,76171477315282266889027794),(1291,123709018054801),(1292,500916249596007452038377671161135122415682),(1298,10551893412126692425745),(1299,123708816728209),(1300,29319698144468883111927833),(1301,11437373169657520209951),(1305,34155069322960886986653713),(1307,1654811),(1308,1261651),(1309,679963),(1310,1540279456911024150),(1311,26599578134303431016529945),(1312,157783945576480),(1313,34156139369251542462447686),(1314,139102516830396),(1316,118761685827607),(1317,113650834099459548619669536),(1318,12655605911796836663328),(1320,1695898),(1321,6774522901905032740218755923238930),(1328,1695771),(1330,13892698183),(1332,680011),(1334,1139547061408858324),(1335,968389378673074311),(1338,972895731106177177),(1340,1139547061408858329),(1341,1441205211099496473),(1342,1085494518957547718),(1343,132506990485703),(1344,132506990485680),(1345,76171477315283916290687186),(1346,133606502359242),(1348,1139544311555596466),(1350,8296332496021207130562548075782162),(1351,103375628089503363965288518),(1352,3579082729847909711904),(1355,16175087821),(1357,968389381894381703),(1358,12323911273100780077126),(1359,13318999609771288756258),(1361,1094492920508293259),(1366,124258371199115),(1367,15168258187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c002846b0af1 0xad42e183330562 0xac402f84ad0a2e 0x154c1c8405f8666) (w 0xe1c31742b18b06 0x174c2eb82b10ace 0x21bc15485bf1236 0x9541288a85044a)) (q (w 0x8dc3bc800500ce 0x17c43685170a86 0x1a24110825884a3 0x16f42df80d9055a) (w 0x1e0c3008896855b 0x150c10182ad0bae 0x946128805f0a2e 0x1da2091c1230b4d))) (q (q (w 0x8dc128886f0496 0x17c43685170a86 0x1da4110846a84a3 0x162443785d70b7a) (w 0x17c4368543046e 0x145c12885730af2 0x87c1b082b6855b 0x179c2df87690406)) (q (w 0x150c11b85670712 0x164c101805f10da 0x9442b982ad0cba 0x1744328421f8a2e) (w 0x17c43685570722 0x1de428b82510cba 0x24a4437421f843e 0x8dc10f85530f7a)))) (q (q (q (w 0x94402f886d0a86 0xabc48d421f8a2e 0x1de43de82b110de 0x17c4368543046e) (w 0x87c28b82510ae6 0xe242e8824e855b 0x284c2ab8390856b 0x16f44378589056a)) (q (w 0x8dc3bc80d9055e 0x15cc02f886d0a86 0x87c28b82510cba 0x16242f3421f855a) (w 0x175c2c942af90de 0xe442ab82af0406 0xab410f85bf1236 0x8dc12885730cba))) (q (q (w 0x145c02f886d0a86 0x11c43b6405f8ef2 0x1fbc25b8734843f 0x1f6425b873284a3) (w 0xabe1e58566855b 0xad625884b70e79 0xad43a384b31051 0x204425e873a856b)) (q (w 0x16e406c82bc8667 0xe3422940d9859e 0xccc40e42bd8712 0xf141db4333856a) (w 0xf3402743a18942 0x11ae1ff807287bb 0x23ba02fc05f0efd 0xf142fe41a98352))))) (q (q (q (q (w 0x72c3ba44718942 0x1672256c89d0e1a 0x161c30e44b592c2 0x1f5421187c889db) (w 0x16e02d80748aef 0x4e203ac9770a21 0x177c4c8465181ca 0x1a1621185068d07)) (q (w 0x1d32048c0911219 0x81436546c1801e 0xac629382b08d97 0x284a238c4cb08e1) (w 0x12cc514474d921e 0x464003811c8ed3 0x4760e484368233 0x16fa21bc7e710ad))) (q (q (w 0x29ba2f3c91b0bce 0x1c0b047778052 0x145c47947a3800a 0x14e42e647ad90da) (w 0x109439445398066 0x149c2d245cd901e 0xe5c41e47298a4a 0x1a9c2b347bd901e)) (q (w 0x19c12c480f8a7a 0xf62415c5730ae2 0xb642fb4857953e 0x15cc32e8592912f) (w 0x20e42a38844913b 0x21de43b8542914b 0x231600283e50c49 0x45a091c58f0245)))) (q (q (q (w 0x17840414117819e 0x3c0f840838b1e 0x17862918009001a 0x202a477c00f03d5) (w 0x19ca479c725084e 0xab43e546558caa 0x19ce2a385ec855b 0x18b2482c46d13e5)) (q (w 0x13aa486c13f027a 0xf242fe490f82aa 0x86c43b49298796 0x25861cb877090ef) (w 0x1782061c3970185 0x25ba184c309061a 0x442033c06300ce 0x7b2088c48f0226))) (q (q (w 0x1e4a4b7c00f0012 0x201c007800d0012 0x201e2a886f28f27 0x1cea4d1c5cf0bed) (w 0x1e6a4dec10301e6 0x26fe006800f0012 0x1cd43b680f50fc1 0x1ccc07a87ca9387)) (q (w 0x6d438e49d3937a 0x3400849d58362 0x208641089be93b3 0x16a2426c00f1099) (w 0x11b427449bf887e 0xf041e4884a93b7 0x277e08182e293bb 0xdd2372c6e50651)))))) (q (q (q (q (q (w 0x209a4f0c2fb0366 0x2b402749e58c06 0x14942fa404f879a 0x8e414b40ad8a52) (w 0x279e00582b6852f 0x29ea4f4c6010fc1 0xc1453d49ef8d02 0x27d650c850493e3)) (q (w 0x281a4ebc4bb13ad 0x24c19749f98442 0x108c21688030e36 0x55452849ff8832) (w 0x281e1f084c0940b 0xcbc047808903e1 0x108c21688030e36 0x13bc0f8408f8832))) (q (q (w 0x15fe1f9857e9417 0x13ba507c6031035 0xf844fb4a1187c2 0x22604481e49427) (w 0x17e20a2c1450c45 0x86424941e589b6 0x169a50ac5170927 0xf7c2ba4a1b889a)) (q (w 0x26cc2864a1d8b06 0x1d5c510ca27143f 0x6dc0d688110e36 0x1cec40a81a70376) (w 0x10bc2a44a238366 0xbec46689e09453 0x23363e5873b13a6 0x198a516c0ff0c45)))) (q (q (q (w 0x2062517c35706b2 0x238c14289a30aba 0x28c61ba837705ea 0x13ea51ac5551119) (w 0x167423f84bb07e6 0x10b440e8505131e 0x20644d189191166 0x8f411c867d0cfe)) (q (w 0xcdc5178377051a 0x58c40f88130fea 0x414331498f84f6 0x291e144828d020b) (w 0x12d633e89190969 0x238c527c5cf0c35 0x206421684b506f2 0x207c13d898f148e))) (q (q (w 0x17144994a5593d2 0x169440e88e31267 0x187252bc6c70c2e 0x28944014a598b02) (w 0x1504018811e94b7 0x205c09b813901be 0x17b446585470952 0x109c463881094bb)) (q (w 0x1672463c815085a 0x29742e288c712b2 0x19ec33e88671232 0x1c6c40e88e31462) (w 0x8c411d88191346 0xa3411e82390516 0x8ee13d8337145e 0x25664f48a47103d))))) (q (q (q (q (w 0x1c6c48c88c70b39 0x198c1bc828b0cfa 0x175c2bd826711c6 0x9ec30d861d0b9e) (w 0x8ec4ac88c79032 0x205a4acc9e9103e 0x27fc2cc85470426 0x238c1ba867d1232)) (q (w 0x161c50f4213903a 0x86428b86a6943f 0x27fc2cc4a31902e 0x151c2f686f71232) (w 0x20542c383911462 0x205a37bc8110af6 0x22cc47a89ff13ea 0x12e433e867f1232))) (q (q (w 0x232c1ba82610976 0x185440e88e306b6 0x1fd42e285cf0bae 0xcf44f4881f1026) (w 0x204e40887e10eae 0x238c37b85890cc5 0x173c2ea85d7103a 0x27d630d861d0b8a)) (q (w 0x1c6a4ffc815143d 0x207c517828b131e 0x27d440c498f9022 0xc7448849f594b2) (w 0x173c40e89350df6 0x204439d87cb0b8a 0x192419081909223 0xdd433b88cd126b)))) (q (q (q (w 0x1cec17d877313a6 0xc744c348cd8f96 0x261e0c8831d8c96 0x1f2c17d88cd063e) (w 0x233639d877313a6 0x6a4324867713c1 0x1c6a0d4c33d0282 0x7640eb881114aa)) (q (w 0x8cc097495992b2 0x9e40b98177009a 0x15ac27584670722 0x64c07780770b0e) (w 0x19242b48a370322 0xcdc40a83750cee 0x17042df8617145e 0x205c10c887c943f))) (q (q (w 0x17b440c85450a8e 0xdd433d886714ae 0x17142e78615103a 0x28bc19b8773143e) (w 0x1b1c2c3892e902f 0xbd447185cf0bf2 0x198a40bc815102e 0x16040cc88190dee)) (q (w 0x1bdc0ec89fe8def 0x17542eb881d11c6 0x186c30e85c50b9e 0x27a440f8959102e) (w 0x41651781048def 0x185a40bc93505c1 0x14224acc5bf0ad2 0x23343f04a1f9192))))))) (q (q (q (q (q (q (w 0x23c2ce46f78dee 0x246449684731032 0x255c33e85c10af6 0xd6c1bb85d71512) (w 0x27a440f881113ea 0x23e3f08757067a 0x24b414c81dd13fd 0x16341ad81ff12ae)) (q (w 0x142448c874e8533 0xa34254867d1032 0x238c33188cb06e2 0x17142e785d7103a) (w 0xa6430e861b0af6 0x207c13d858d011e 0x1bdc3ab833d13d2 0x218c40142998fc2))) (q (q (w 0x12a4497801f07ee 0x268c2fc871b0a8a 0x254c40c8213050a 0x9ac1ad808f05a2) (w 0x204440a86170af6 0x207c3ab833d13ea 0x295a047c7e113d2 0x238c40c837510d2)) (q (w 0x23c2e788130c2a 0x207c3ab833d13ea 0x89a047c7e113d2 0x15ac27582790f46) (w 0x5040c980770a2e 0x19243f087730eae 0x238c1ba867712b2 0x16fc3f08757067a)))) (q (q (q (w 0x185c135835b03fe 0x27a440f861b0dee 0x9ac1ad82d103ca 0x27a440f861b0c2e) (w 0x79637b8299011e 0x7744648a5b0e35 0x19dc28685090c92 0x238c46583750952)) (q (w 0x17142e785d5103a 0x205414c808f03ca 0x50419e89e9103e 0x1f843b986f70eae) (w 0x1d5c0d4873a811f 0x1f8437b808f0ee6 0x283c3f0408f8f96 0x1f840478a0e8353))) (q (q (w 0x207c4c789f483cb 0x8ec52c88c68427 0x207c507821303b2 0x5ac24080dc8427) (w 0x27c0f9825b02da 0x188c315863f0cc2 0x64c07d80ff00aa 0x1d5c0a083231376)) (q (w 0x192433886470426 0x1fd41bb86770cf2 0x4843b987cb0f2a 0xada02ac29b04f6) (w 0x66408281ff01c2 0x7940d489e9103e 0x82c123827881bb 0x64c16f832300ee))))) (q (q (q (q (w 0x19dc32486670ce2 0x1f2c40e88e306ea 0x9ac4c040ff8282 0x3fc2e786c70c36) (w 0x207c06e8757141e 0x79402a829b0ee6 0x11aa02ac7e113d2 0x60c0c3862103ae)) (q (w 0x3540658203059e 0x37615f82b90016 0x75c07fc26d08d5 0x3540658183030e) (w 0x16dc06c86e70016 0x1d5c06e861b0c3a 0x79402a8337067a 0x1564f4881f0fc2))) (q (q (w 0xa6c151808f1035 0x2552047c7cb0fc2 0x1cec17d877313a6 0x76c07f40dd8f96) (w 0x32c0c181871222 0x364373800b01aa 0x1bdc30d861d0b6e 0xbec3b989d3103e)) (q (w 0x1d5c19b87cb0e76 0x23c02a80dd067a 0x9e202ac7e113d2 0x154507408f8442) (w 0x1563b98a230fc2 0x22a2065c5c512a5 0x376286850f09a6 0x15207fc92d06b5)))) (q (q (q (w 0x50c0a2405586d2 0x51607d8a2c820b 0xb2202ac0550f65 0x175430d416b8a2e) (w 0x7962c085a682db 0x285a0f9c44d0a1d 0x274c3b94213889a 0x91e0a286268477)) (q (w 0x96e12f82670ae9 0x169c2d4859110c1 0x9b6222896c84d7 0xd9402a426b84d6) (w 0xa8e54b86ac8533 0x2a2214cc2990f65 0x1872154c5170552 0x82c29842b984c2))) (q (q (w 0xb7e2c486c6857f 0xc3c2ab84dd0bf9 0xace15985e486e3 0xdb62a3836d0b35) (w 0x372222c97f0a19 0xc1c32840dd83ba 0x11ae17e8374860f 0xa9a240c2fd0ea1)) (q (w 0x182c46542a78cca 0xc32281468a63 0x163642d8192828f 0x16461bd837f0935) (w 0x3160f380c5054d 0x278a153c28106f1 0xd2a2cdc10311b6 0x162c2ba434b8caa)))))) (q (q (q (q (q (w 0x1fc04081468bcb 0x16e42dd80508c17 0x12bc20f89b08b73 0x12c42814395872a) (w 0x1c642118722883f 0x15642a045039116 0xbec07c89548ab3 0x188614985a88b77)) (q (w 0xe6e49c839b0e65 0x123c4e980f90e59 0x19162ff87448c7f 0x17fc3d446478e92) (w 0x198e006896e8cab 0x1b02332c3130269 0x213233cc2910526 0xbf438946f7905e))) (q (q (w 0x282432647198e4e 0x1d5e1f385748e37 0x13ce27b84f30d19 0x2a423cac6010fb5) (w 0xb0a3e5c4b105fa 0x15442fe40c7818e 0x14c630885308587 0x1846004800f13b1)) (q (w 0x1f7a167c2cf0d81 0x180c40547b18f62 0x1ee63dc87149007 0x2482408c5ff0fd9) (w 0x1232409c37b06fa 0x72c38548158952 0x174c2fc481d8386 0x235c061481f8622)))) (q (q (q (w 0x12c42f8484d91ee 0xe5c299485b85fa 0x222e2e8839090c3 0x2032240c4810ec1) (w 0x10da463c7c905fa 0x4da466c35906ae 0x97c33148db862e 0x1fac33987ee91c7)) (q (w 0x18043d449118fd2 0x180442347a9886e 0x1fc24acc603108f 0x1cb2408c9591022) (w 0x20da4b6c1bb0392 0x12f43f7496f872e 0x26061c98540897b 0x2a12308c71f0c21))) (q (q (w 0x1cd24c7c41b04c6 0x71c39644bd897a 0x6d438441b98372 0x23c20dcc1b90e1a) (w 0x158427041c78d82 0x11764d188eb08ba 0x2122478c5811055 0xeac25249b18c02)) (q (w 0x3400488ee8757 0x2766211873891df 0x140a4f4c1ed0af1 0x276a281c419082a) (w 0x8402749f582b2 0x42e0858110809f 0x2332088c2dd0c7d 0xe3c223463f86aa))))) (q (q (q (q (w 0x111e3948914871f 0x20a28ec51d10ad 0x147c2bf40838406 0x15fe0eb8a208a3f) (w 0x9aa0f3c1e70541 0x145c2de426b840a 0x9ae148826a8543 0x242a394c4250811)) (q (w 0x98c33148578712 0x242e4b0877a919b 0x24563f483970fbd 0x258639286030e29) (w 0x27fe3a286030e69 0x19a628684d30cd1 0x143246ec8dd0a1d 0x14ec3f44a0994f2))) (q (q (w 0x28b621383249443 0x1f8a517c5910fe9 0x2312518c7e10962 0x25dc1db4a37812e) (w 0x14321dbc46d13fa 0x1ed2221c44312ee 0x200c3ef4a478282 0x25064a0876c9007)) (q (w 0x295621b86030ded 0x1f8a52bc6030fd1 0x180c3f549e593ca 0x1fba52ec83f14b7) (w 0x298e4228a5f8c06 0x298c2588a0f1461 0x28c43f74a0f93ca 0x299e1f384e69463)))) (q (q (q (w 0x2da44ec1ed1139 0x1cd20bec0bb02fa 0xd9400b4a6b8392 0x29c60eb812e94df) (w 0x271a539c4571109 0x6ec3a549c784aa 0x6ec3bd4a778386 0x2a1e0dd868894f7)) (q (w 0xa9a545c047016d 0x1dc05a42a78606 0x252c13080828607 0x252c2f34a9191e2) (w 0x7c40f681fb03de 0x252c13088f09527 0x1c945458744952b 0x1ef430089149517))) (q (q (w 0x19402e86248f7b 0x35406b85c28c4b 0x72c0e48708922b 0x22621f80889533) (w 0x186a54fc1c30d2d 0x6cc39c4aa182e6 0x2324231896a954b 0x121c098496b885e)) (q (w 0x28e0ab80a2954f 0x149629285270b45 0x27061f189c109d5 0x8ea554c3db12ed) (w 0x70438441118222 0x25dc23689fc8477 0x2aae25f864f08fa 0x2ac60de81c50e15)))))))) (q (q (q (q (q (q (q (w 0x227211dc23b0e55 0x143244ec1f103f2 0x33407541d383a6 0x4dc16980ec9567) (w 0x2ac411d4ab58262 0x1cd40de87528477 0xb401484a49563 0x6dc0d6870a894b)) (q (w 0x3cc17d807a8e17 0x76c39a8715050a 0x1dd203dc1a703b2 0x6e60dc873d13aa) (w 0x21724eac1b30e55 0x1ac255bc9e101e6 0x71438e4ab98ba6 0xbaa54cca990e7a))) (q (q (w 0x2b44c240d181a2 0xbae0d689d4815b 0x261622481dd0a21 0x1dd244dc3a71135) (w 0x275653b8759035a 0x4c231ac6350321 0x2a0255dc0df020e 0x108c3be4abd8b02)) (q (w 0xc043134abf8ee2 0xcf452089ba8603 0xadc45186509583 0x2b0e1cd83788ca3) (w 0xbac39681bd0e95 0xa44149843685d7 0x156610c85588523 0x2b161d882210a85)))) (q (q (q (w 0x219603e828510c9 0x2b1e3a581c10e19 0x2b2641481bb0f01 0x2b2e3e681bb0ed5) (w 0x29020e3c5e1038d 0x1c2c5634acd860a 0x1dc10582788e17 0xde40ca82e304f6)) (q (w 0x2b1e34086370cde 0x1daa0d1c1a312fd 0x1252088c9d30222 0xb9c45146ef8dde) (w 0x161412d85a685cf 0x274e469849a9147 0x86016802107a5 0x2302567c07d0329))) (q (q (w 0xda400b43db87b6 0x1f414288ae9183 0xc5616a831495a3 0x16360a0858d0dfd) (w 0x183a37fc3d10bf9 0x183e2fe85f90ab6 0x17e4179835f01b1 0xbce47d87c281b3)) (q (w 0x1c9225ac4b506f1 0x163c34847c3851e 0x155418585ae8d23 0x99c1e3421b8436) (w 0x8bc28e426793f6 0x49c0608190845f 0xda43df40c181e2 0xc2e0dd877f01e3))))) (q (q (q (q (w 0x15d228ec98d1021 0x20bc06e45af87f6 0x2042569c30b104e 0x604072836311ba) (w 0x1d7c0db877f07fa 0x262c56987250382 0x136c269882f1366 0xc2c41381a70a1a)) (q (w 0xc2c41381a70a1e 0x7043bf875f0296 0x23765698725036e 0x22a4241814b09d1) (w 0x1c943af850d0a1e 0x6cc0e281bd0efe 0xc2c41388dd0e8a 0x2692185c82f034e))) (q (q (w 0x211440d8337159a 0x134425f861b0e8a 0x206a46ec48909a6 0x3bc18589a5094e) (w 0x1a7c1108838959b 0x133401d881b006a 0x18dc47b8acd0e8a 0x1b1435c80ef0726)) (q (w 0x5c28388791392 0x209c290842300ee 0x202c519872511ba 0x1dfc4a983e1107e) (w 0xf5409d814b0d1e 0x20bc27384e9029e 0x12241c684a90616 0x7a46ec4830a3a)))) (q (q (q (w 0x7340394a33914a 0x1e42566c1870306 0x209c42289f10846 0x13344bb84590e8a) (w 0x1c123c8c4a9105e 0x20e448187d71276 0x1ae41cb863711ae 0x5c28389c90d8a)) (q (w 0xf0c1e7883f0846 0xf7c40583910842 0x12a4185882f07c2 0x3c43bf88dd07aa) (w 0x1efa481c8271036 0x240c49dc81106c2 0x2b4e31b81949207 0x28fc24b860b1399))) (q (q (w 0x2fc405874501ea 0x115c23a83e11366 0x20bc28e895906e6 0x58c18587a10ffa) (w 0x3c43bf88dd0952 0x21121b9c9031036 0x23cc41f89b50346 0x219c45b86770812)) (q (w 0x2b3c325864d0c92 0x12a4417880b00fa 0x260a0d1c0f50e4a 0x192443386770d9a) (w 0x27aa28ec3050c96 0xc1428e8a4d147a 0x68c2be897f108a 0x764392874501ea)))))) (q (q (q (q (q (w 0x240c1b9850f03b6 0x1dfc254830b1036 0x20bc42983d501e2 0xfdc53c41a391ba) (w 0xdce4178977098e 0x1a3c41f8ac51465 0x11bc2108569002e 0x4ec20a880b09d2)) (q (w 0xc2c0ca819100ee 0xdcc41388530952 0xfdc1c883c30af6 0x19dc5254373905e) (w 0x15f6325864910ce 0x1b363eb83650f7d 0xc142be837301e6 0x3c43bf84a90616))) (q (q (w 0x13343a288dd108a 0x68c4178a7907ee 0xdce1ef845881e3 0x24ec0d1882f01e2) (w 0x68e487881081e3 0x108c19b809510e5 0x2664182880b0f22 0x20fc3a28827108a)) (q (w 0x13344bb84590792 0x12a441783910842 0x1bdc2ac847c812b 0x271428c84ed06ae) (w 0x6643df8095070e 0x68c27382f1093a 0xc2c41788dd01e2 0x27141c840959202)))) (q (q (q (w 0x68e41784e708c2 0x10642118509104d 0xf241e1899887ef 0x223e44784088f23) (w 0x126a46ec9d3032d 0x22dc4f6840514d2 0x278a335c66b0cda 0xf5409d840511f6)) (q (w 0x198a336c4e709d2 0x143247dc3130622 0x73c286490383b6 0xf5409d8a029277) (w 0x10324c1c4e709d2 0x234445b849b14d2 0xd3c081864b0c9a 0xa8e2c082a2936b))) (q (q (w 0xe4207bc58f01ed 0x11a424640a38146 0x2ada4e6c2d703f6 0xf0429d49eb8366) (w 0x6cc4d24a339402 0x292e21f85a6947b 0x288c14c83630ee5 0x10408688b09447)) (q (w 0x5d401481309163 0x29a601d80bd0176 0x17c41bc85970a0d 0x192443386770d72) (w 0x37c0c045978c96 0x225e168889694f3 0x17f255bc3af03d9 0x13a218ac5f5062a))))) (q (q (q (q (w 0x5544554ac5890a 0x261626c898495ab 0x142430d85db1191 0x17142bd836c95af) (w 0x94e129894a86db 0x254a334c1d90cd1 0x24f256cc6130d76 0xf7c487493d86a6)) (q (w 0x1541b087b295b7 0x1ece30187d680ab 0x25263ec89490fa5 0x294a56ec6030f89) (w 0x213424a838308b6 0x141c35c88f711ae 0xa04180445b872e 0x9f61bb837504fa))) (q (q (w 0xdd2140c4c51555 0xbf43f7430190ba 0x1dfc185834e909b 0x163c223485d8fae) (w 0x21c43a2444783fa 0x294e2b6827890e3 0x126424d847908bd 0x2b1656289529557)) (q (w 0x206a56fc49d09cd 0x274c0c846ed8dda 0x105c09d84570726 0x28aa570c4eb09ce) (w 0x4140f3862705ee 0x21744f1807f0102 0xc2c3d0882d0ffa 0x4163eb88c10efe)))) (q (q (q (w 0x294a0fac33903e9 0x292c20984150a72 0xd941478093137e 0x229c4234415887e) (w 0x281c4cc85190a6a 0x22420a843f0fda 0x3bc08186ec8113 0x28943e14415905e)) (q (w 0x13a42a2813b111a 0x254c2e284850bda 0x1924460877f0616 0x10fe33d88670cee) (w 0x20bc49b85190545 0x282151cabd0b02 0x2b6419789f704ea 0x20bc1f085750112))) (q (q (w 0x22640885811182 0x1efc14489570ded 0x229c0f2823d0b02 0x13bc0fb40a19022) (w 0xcbc1f089c1005a 0x9e43df45399332 0x1214130898300ee 0x254c4968a6d0dee)) (q (w 0x169451a85370c3a 0x202c2c0830b0546 0x24b452a46ed8832 0x25643df828d0512) (w 0x24b4331477f8fda 0x1bb44a58a9111f2 0x20bc3bf82a3146a 0x23044a087ed12b2))))))) (q (q (q (q (q (q (w 0xdd2050c0a10112 0xcdc3eb82fd087e 0x2a4430e839106ca 0x20bc1518abd108a) (w 0x22440585810616 0x25640508519138a 0x9bc47840898fda 0x14644a5808904be)) (q (w 0x2263f689590142 0x2861f08aaf140d 0x91e03f82470321 0xc7c19d833905f2) (w 0x23dc1bb83790812 0x1bac37086810c6e 0x15f44dd425f8b3a 0x3cc17d875f108a))) (q (q (w 0x1d140ed84a912fe 0x209c06e850f07ee 0x1064151c42311e6 0xf842bd880b04be) (w 0x15e42b987d707aa 0x9ec3df826f06ca 0x20bc41687fd0f42 0x20fc46089410616)) (q (w 0x1fb44ac89c50112 0xc2c41782a2887f 0x2922151c80b12b2 0xe4c40d82e30996) (w 0x10141cb852d0d5a 0x199c47b8839114a 0xde42a286770a7a 0x14b6185882f0c66)))) (q (q (q (w 0x742fe856114a9 0x1d14422892f0d5a 0x14b417a82fb05fa 0x15ec2b9824b04e6) (w 0x20b43fe87a104be 0x2714044883f105e 0x1efc1b287d712b2 0x1fb418588c11282)) (q (w 0xbe4123819284bf 0xde418f833b0672 0x1bac340863706ee 0xf542b8857b0b3a) (w 0xd943eb82a304be 0x20b43fe87a10f7e 0x20fc46089410616 0x1fb44ac89c50112))) (q (q (w 0x121435a42479016 0x5f401e804b03ee 0x255c30b835b14aa 0x27142b982750c3a) (w 0x256444189c7087e 0x5c405d42f98fda 0x584347803d016e 0x10fc46084eb09de)) (q (w 0xbf4438883882e3 0x211440783911136 0x209c2ee85df12ba 0x1a3c04a89031322) (w 0x13ac27384ef02c2 0x9cc13a81710dee 0xc2c460882f0ada 0x271c4e28089107e))))) (q (q (q (q (w 0x256444183650fae 0x25520b8c2f90fda 0xbec31a8321063e 0x1a0c1c842f981e6) (w 0x2ec11a80490dee 0x82c17c874503ae 0x2564185882f04f2 0x206a11ac3650fae)) (q (w 0x19bc274810508de 0x1a3c351814f0c6e 0x8d403b808d0812 0x1534500423586ca) (w 0x7ac11383910ace 0x9402486f7003a 0x2dc545812d0256 0x280c03b82790172))) (q (q (w 0x16c0a089eb0e8a 0xc2c417875f1212 0x220c4e3880b087e 0xa8c0b8857907aa) (w 0x25644e283650fae 0x1c943f688c11282 0x20fc12387bf050a 0x15e41ea82350112)) (q (w 0x1f5c151888302e2 0x1c943df8365138e 0x91c142827f0506 0x22441f88c11282) (w 0x10fc3f68959138a 0x104427440259016 0x234501868f0276 0xc2c03b80ab015e)))) (q (q (q (w 0x18dc08240498832 0x1a7c081866b0d46 0x9e435f881b072e 0xf0429d88390092) (w 0x240c413844f0b42 0x1064405883f01e2 0xb92024c3d505ba 0x206c1cb81030cd6)) (q (w 0xf2429d86bf1072 0x113c2d0820b0782 0x20406e827903ce 0x280c3a2807700fe) (w 0x1d7c484814113d6 0x20bc41687fd0092 0x25644e289410616 0x9fc4e3843f0fda))) (q (q (w 0x97c14287250506 0x202c012841907aa 0xdac2b98089107e 0x2552024c8c105ba) (w 0x1d1433b80f3126a 0x91417a88fb06ea 0xe241e583cd14da 0xd6c0788903089e)) (q (w 0x18744ab833714aa 0x1c94024856d04e6 0x20bc1ea825f050a 0x22441f89410616) (w 0x1064405843f138a 0xdac44189c7004a 0x1fb44ac88c105ba 0xbec18e89ea8093)))))) (q (q (q (q (q (w 0x226c07787450322 0xf041e682f1006a 0x4ec185882f0712 0x26a4227405b89d6) (w 0x584347809500b6 0x25043f684eb09de 0x9cc13a80891182 0xdac4e380490af2)) (q (w 0x25644e288c105ba 0x9636680250fda 0x2b82024c3e1155d 0x21540d1881b0206) (w 0x13041b282750fae 0x941f085790092 0x25043f689590616 0x2b8440d40259182))) (q (q (w 0x16e185841512e2 0x16c04e80971415 0x23044a083650fae 0x1efc1f080250a32) (w 0xc8c330809e80b7 0x20407d81e70c56 0x19c40c9819100fe 0x92c13c40978c92)) (q (w 0xeb42fe86f70a6e 0xbf42548845003a 0x1ae41ba850705ea 0x209c21180970cee) (w 0x1e844f5874501ba 0xc2c417882d0ffa 0x9fc13d87bf0a32 0x7614287250506)))) (q (q (q (w 0x53c2b5808f0d1d 0xcdc484861d1202 0x14644ac813b003a 0x1efc1b287d7004a) (w 0x22441f805b1016 0x9ec3f688c11282 0x18742b484ea811f 0x943f68959066e)) (q (w 0x255c10c8a54812f 0x13ac2b7856904f2 0x740a0875f0332 0x14644ac808f012e) (w 0x1efc1b287d7004a 0x22441f805b1016 0x9ec3f688c11282 0x26d42ab8980803b))) (q (q (w 0x11a440d839114da 0x13ac274856908de 0x265428c830b105e 0x1dc1b287d712b2) (w 0x21c04681f104ee 0x1efc1428725003a 0x22441f805b1016 0x943f688c11282)) (q (w 0x102c1de84f2811f 0xcc421185050a0e 0xdd406e82f7104e 0x22dc33b86b90e8a) (w 0x2424326864913d6 0x4ec0a781930ebe 0x21c04681f1011e 0xa14392801d00ee))))) (q (q (q (q (w 0x20bc41687fd0f42 0x1efc1b287d7004a 0x22441f805b1016 0x7618588c11282) (w 0x206c25189fd0999 0x19dc3a2864913c6 0x35c484837713d6 0x1f5c417814f019e)) (q (w 0x23044a087bf06ca 0x23e09d801d0616 0x11fc1f983bf0d19 0x14142ce859f10ea) (w 0x18b406e88270846 0x1fc04080fb0e4a 0x22cc0c98191144a 0x19fc3a286491232))) (q (q (w 0xddc4f586770cfa 0x20bc41687fd0f42 0x26b42d6409f8616 0x139c2ce895d0dd6) (w 0x15ec2b4868f07ee 0x186c30e8153012a 0x23c04f83371212 0x9428c89590276)) (q (w 0x202c3df83650fae 0x2504044883f00b6 0x743f6830b1182 0x295410c8540811f) (w 0x10144ab85450726 0xfdc1ea85690b3e 0x1d7c0cc809509d6 0x19f40a088f71232)))) (q (q (q (w 0x25c1bb809f0cee 0xd943eb801d011e 0x146402d880b0f7e 0x2504044883f004a) (w 0x1fb4460830b12b2 0x96447859c803b 0x20d202dc3f507f1 0xf844d54089819e)) (q (w 0x23e24284eb12a6 0x249204ac0430269 0x147451e409783ae 0x26ac227409f8366) (w 0x79411e88a68157 0x12f41828872815f 0x3a440a40b793fe 0xa2c52a88750bbe))) (q (q (w 0x1f44598961002e 0x108c2ce80250dd2 0x139c44283d50fbe 0x1fac2c4857b04f6) (w 0x250452280258b02 0x2c403940b98296 0x13a424381870306 0x7430185890172)) (q (w 0x1422058c61d071a 0x1aec24485810156 0x2c44f2861b0c3a 0x13b41c840b1871a) (w 0x85c13c40b98fce 0x258400b808d811a 0x27cc4a08a0f0a36 0x22f40a5856d13ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c52a89ab0276 0x177c24484e909ce 0x162424286bb0bb6 0x2c430e861b0b02) (w 0x2c600e86030172 0xe4c1cb88870fd1 0x27943ef842311c2 0x15a44ce81a9141e)) (q (w 0x118404783d507c2 0x13a427584570906 0x23e2c087eb0fce 0x113c4b0803d0179) (w 0xe3427e80250a36 0x27fa012c7df0b02 0x26cc0d48a63013e 0x944f2897712fe))) (q (q (w 0xf84272848d0952 0x22f409d838d0fce 0x96047814b1282 0x27fc07780410261) (w 0x27940dd8a3f1342 0x14344ce81a9141e 0x139c22b848308c2 0x5cc0bc8941004a)) (q (w 0x4ec45e814b02ee 0x9631f8615011e 0x27fa047c4850c2d 0x232c17a83050272) (w 0x148204fc48d0b8a 0x10843f5844f0606 0x146c4b0803d013e 0x22143ef838d0fce)))) (q (q (q (w 0x283a01ec1bb09fa 0x13f401e84a913e6 0xf627383d514c6 0x23c01e8a0913c9) (w 0x5dc0b981791282 0xcdc09d88bd0296 0x1f9c01286ad0c7e 0x23c274403d871a)) (q (w 0x180c0588025007a 0x43c0974025803a 0x15044ff82430482 0x1f1428c89eb0762) (w 0x9641b28217138a 0x5cc17885751282 0x4ec45e814b02ee 0xe442c3899507be))) (q (q (w 0xcdc1ac863f004a 0x7430187e70162 0x9642728574804b 0x1f1408a8365094e) (w 0x226c1d389ff13d6 0xf609d83870fce 0x19b455e80b30a05 0x15cc1cb826f04ea)) (q (w 0xd9428c87e90f8a 0xe2453680170ab2 0x262c4f281bb008a 0x27fa047c7df1282) (w 0xf0c364809f8262 0xf8404783930062 0xf40d482f108ea 0x2504022813b0712))))) (q (q (q (q (w 0x27fa01ec98b13ca 0xf2022c7c513d6 0x53c0bb817302f2 0x940cc88bd0296) (w 0x74301863f066e 0x23e4f587c4807b 0x11d444d83650089 0xe241c387e7000e)) (q (w 0xf244f5809e808b 0x1dc1b2817d0f8a 0x2af43f584231406 0x334134804b0516) (w 0x5c02281f701a6 0x18fc19b8389070e 0xf843ef83d509d2 0x27940dd803d09d6))) (q (q (w 0x7430180251316 0x23e1b2808e8097 0x12a410a830d01b1 0x115c4f58a3f0f8a) (w 0x1344978664813f 0x34c0d4809f13fe 0x5c02281f708de 0x12c0d3817b14da)) (q (w 0x941c483870fce 0xf4274863f066e 0x4d2022c01d0c06 0x22b423a80d3019a) (w 0xe1c026892f0626 0x652025c5610712 0x255432482a50c16 0x278407982fb0cee)))) (q (q (q (w 0x1482026c1b30c06 0x11d43f580bf0c16 0x135c265825d13ca 0x1343e281d50952) (w 0x158402589ff0366 0x1e343ee87e714da 0x21d204fc3890c06 0x27fc25e89f1116a)) (q (w 0x226c23a40b194c6 0xe241c387e70f1e 0x58c04f80448173 0x13a431f8337004a) (w 0x13ac1f087df07aa 0xf600e8603007a 0xf4022c8c11281 0x27e0a58acc807b))) (q (q (w 0x1f7c0eb8423016d 0x61c0c183e100e6 0x25040dd8a6309d6 0x2dc53140bd813e) (w 0xf601e861c816f 0x21e44b080ef14e1 0x43c09a40cd8a36 0x27da074c4a9141e)) (q (w 0x1f7c04a83e10792 0x10c43c80cd01de 0x108c50987de819b 0x10c07480cd0832) (w 0x6ec05e813b117a 0xe1c04f894109fa 0x3a60ec898a819b 0x66407480cd13c9)))))) (q (q (q (q (q (w 0x7430185810fd6 0xb5401e86150b8a 0x941c485e305b6 0x1dc1f08854819b) (w 0x165c21181930fbe 0x2f418280b70276 0x27fc0da84bd14c6 0x1fac1c3809f1282)) (q (w 0x171400e86030b02 0xf430a85e305b6 0x33401283890332 0x3bc25483aa816f) (w 0x17bc48887df0fc2 0x219c51289a50322 0x4ec33b867b0c92 0xa140c3830506f2))) (q (q (w 0x76c0d3896100e6 0x27fc05b89e51316 0xb6c04f8941019a 0x6641c38a630bc6) (w 0x16043f580250712 0x18542e2801d0c06 0x1ec3e24073807a 0x73c0ea87df1282)) (q (w 0x1f9c4c5897f15ae 0xb8205bc561070e 0x192c1a58631053e 0x3cc301819113d6) (w 0x15b4046878e817b 0x4ec27484eb08de 0x12d413f8017017a 0x17f417a823903c2)))) (q (q (q (w 0x1e343f2860702c6 0x62c11485810fd6 0x180c0ea87c5036a 0xe5c35587e8819b) (w 0x6a417887690ad2 0x27fc2b080cd01e3 0x295405b89e50846 0x1cc1c481990bba)) (q (w 0x16043f580250c2a 0x33600e8603007a 0x1da42b483971441 0x132c1e181a905e2) (w 0x158421180cd01f7 0x177452a80b713ca 0x185403983890332 0x9401e85810fd6))) (q (q (w 0x3364ff801d0c06 0x215445e84590949 0xe1c1f084eb05e2 0x11bc07541058712) (w 0x2f409d84e90306 0x17f417a84b504fe 0x1e343f2860702c6 0x7543e281b50452)) (q (w 0x66452a80f10c06 0x180c2c087eb0846 0x158406680fb13fe 0x1f9c08287df0846) (w 0x177452a80b713ca 0x185403983890332 0xf42c087eb004a 0x2f64ff801d0c06))))) (q (q (q (q (w 0x52c04f8ab309d1 0x6641c380bd1282 0xf430a80250712 0x19b204fc0730bba) (w 0x6a44a083970376 0x11c40a587e90f8a 0xc4c27483ad03aa 0x108c04f804b125e)) (q (w 0x2dc4f281050fbe 0x1cc2ee8a550ac2 0x6641c387e70c2a 0xf42c087eb004a) (w 0x186c039c01d0c06 0x2de1c3889a813f 0x9fc17e82f7045d 0x1a7c4e8837706ea))) (q (q (w 0x1f7c48c88b70cee 0xf541f0864d0c92 0x2dc0d482f113c6 0x5dc0b988b10f8a) (w 0x1e343f3813b117a 0x18fc19b83bb0712 0x2f607489e50376 0x151c1c9853f0fd1)) (q (w 0x108c00f89c90a8a 0x283c23780b8819b 0x298c3ef8017019a 0x12c1ea83e10ad2) (w 0x6ec05e84e909d6 0x27c31f80e913ca 0x1fac2bd80250fce 0x74301803d0b02)))) (q (q (q (w 0x17241f884fa8097 0x1f9425e811d0162 0x19ec43386030fba 0x6cc531830506ea) (w 0xa143a7409f93fe 0x76c26289610a12 0x246404f89e51316 0x298c18283750cfa)) (q (w 0x6cc1dd81631336 0x1343e2409f93fe 0x5c3248365134a 0x1e343ee83770cee) (w 0x13630187df0366 0x1e343ee860b011d 0x12a40ea87c4811f 0x298c24b89e10ac2))) (q (q (w 0x192428e88d10cee 0x115c04781950c96 0x7dc45e80bf09d2 0x13413d8017011a) (w 0x15b43ef8ad112c2 0x6a417889c307c2 0xcdc31f81b3013e 0x941c4860702c6)) (q (w 0xf42c087eb0af6 0x62c039801d0c06 0x1cc30d804b13fe 0xbec3dd4025808a) (w 0x1160a6817e807b 0x12e2d885b30b95 0x13608189d3069d 0x1dd2039c1b715a1))))))) (q (q (q (q (q (q (w 0x23e4b6873d0366 0x27e51381db0889 0x2762058c3f50b5d 0x180441e40b98392) (w 0x109c20540bd8fd2 0x3c607c8498819b 0x3540f640fb8966 0x4560028624820b)) (q (w 0x25208ecaa50ee1 0x1a9a04ac30f125e 0x1bfc09a412b8442 0x4be14785a8825b) (w 0x1c120b1c46109d1 0x26d20b8ca2b0b66 0x15742d44173872e 0xa1438d8a2482ef))) (q (q (w 0x5ee29388cc82f3 0x5943c687dd028d 0x49c18f8053002a 0xdd40ca80c10252) (w 0x1acc34086370c86 0x3d40d989a1092e 0xf2c26c8508802b 0x49e1c6838e8183)) (q (w 0x2320a3c2930435 0x6cc01e408d8516 0x5962928564807b 0x29a20bec1ad0b19) (w 0xb644e6418383ae 0x2ae1c480aa830f 0x2da0bcc42702f1 0x6dc43240b78716)))) (q (q (q (w 0x6d626382808347 0x252055c38d0155 0x6dc0bc4095821a 0x125c06385ee82f3) (w 0xe5c03e804c818f 0x75e5268496809b 0x3b200ac4b70029 0xbcc0ca41e182de)) (q (w 0x79e17e876a832b 0xd0402980190189 0xd3c4f189df1456 0x1a0431b866f06ea) (w 0x14e0b781348033 0x31642a83b90825 0x143c32784410841 0x184403e886e82df))) (q (q (w 0x22fc27c8696842b 0x17403084ea8433 0x86e25989c880c3 0x208a114ca6b0fc5) (w 0xc143f7423594f6 0x279c12c423d8e6a 0x79e0f38780848f 0x210212ec84d0f89)) (q (w 0x1c3212fc7d505fa 0x2aea134c77d050a 0xa1425a4273899a 0x1d4c1a487f084eb) (w 0x175c4c84277920e 0xa4e17e89548503 0x26641f0895b1191 0x15c40bd8578853f))))) (q (q (q (q (w 0xa8e4b7880882f7 0xa963e981030ef5 0x295216cc7b30f89 0xb6e1038201040a) (w 0x18c130802506b5 0x26542ba861d12ae 0xb9640883df0b0e 0x5c0b883691281)) (q (w 0x1b1435c866f11ae 0x27fc114868505f6 0x24bc0d489e50fd6 0xb9422c897f0842) (w 0x180c25482db1022 0x5c653782d9003a 0x9640889010049 0x13fc3c882e50721))) (q (q (w 0x5c616d81711006 0x8a640885dd12c6 0x1ab44b3858906b5 0xb9416d88110722) (w 0x2952178c229004a 0xae428c881110fe 0x155c2b08a550b12 0xbc6114881105e2)) (q (w 0x8a452a85890571 0x5a448b42b99022 0x19dc06e837513ca 0x18d433386c512c2) (w 0x40c4ef8ac70346 0x150410586bf0352 0x2792179c1ad05b6 0x1a8c4b0885101ba)))) (q (q (q (w 0x6a40818ac70346 0x6b41798393074a 0x5c1b48941062a 0x5c400e86030ea6) (w 0x1ab41788a5d004a 0xf9c1ea82db05ca 0xae42ba83e11006 0x20441148a550b12)) (q (w 0x14642b941a985b2 0x29542c481a90572 0x29bc17a88110452 0x6a617881710bfa) (w 0x96213ac42d04e9 0x13ac031816106d2 0x65212cc56d09de 0x7dc40184ef07aa))) (q (q (w 0x1dc043809301e6 0xda413c808d1282 0x204413a8961002e 0x2584142894e810f) (w 0x279428484490832 0x180c5584087810e 0x21a046c0250616 0x297430e857b04b2)) (q (w 0xbc40b881d505b2 0x27fc11c823305ea 0x7f431d89670722 0xb6c1728811004a) (w 0x17f40d48313011a 0x1872043c17105e2 0x16043568a8112f2 0xb940128229010e)))))) (q (q (q (q (q (w 0x1f6a043c81105b6 0xda410f408d8866 0x65603e8171802e 0x9ac22586210f51) (w 0x1bba0d4c55b0712 0x5aa0eac0bd0f7a 0x7fc44b85630552 0x1d640e0871c8453)) (q (w 0xf3c47541c1903a 0x1d24300873484d7 0xaa61b3821e84eb 0xae641986010fc9) (w 0x144c28b852f0179 0xb6e0e4827485b3 0x1ef414c84cb1095 0xbc6043839310da))) (q (q (w 0x1e9a179c3e71545 0x1ef414c42f98846 0x2f410589730a66 0xc1618782748607) (w 0xe4c3de884b0531 0x6a42e985f48617 0x5ea18ac0870ab6 0x1ea218ec5170d56)) (q (w 0xc8e1038201040a 0x1ef21a5c1bb0f6d 0x235c24a8393128a 0x26dc28380770d72) (w 0x1c403581608717 0xd2c1c584190802 0x21c4c787b70316 0x139c22b84ef0b16)))) (q (q (q (w 0x5c41ef84eb0276 0x136c26782990952 0xe2a035c323125e 0x87c3d38a770846) (w 0x9540ac87b1143a 0x115c14c8901146e 0xf7c275813b09ce 0x1c63d48087142a)) (q (w 0x9141c5c28b0959 0xda410481d50a8a 0x2a7428386950cb2 0x1abc46b88b70d72) (w 0x1edc3d887bd0db6 0x9160208217017a 0x1ae428383690959 0x105c1c9849511ae))) (q (q (w 0x16ac122809d10c6 0x115c18983e90f6e 0x21c50a83df09ce 0x5de1468176848b) (w 0x14e43d884230f4e 0x1c40fb82450832 0x13bc3d487b70532 0x26240ea407187be)) (q (w 0x1ac0388016848b 0x24bc26d84cf0952 0x174c122406b8646 0x17da038c311010e) (w 0x115c03886130ac6 0x174c0ff832309ce 0x15c42898087150a 0x1c61ef831107f6))))) (q (q (q (q (w 0x15142b182d9152d 0x1b6c35786d30bee 0x174c0ff80bd0f7a 0xf7c2738457010e) (w 0x1b0c2dc438f8f62 0x13741c785170b7e 0xc4427380870ba6 0x12a4267829900d6)) (q (w 0xe3e191892f07be 0xe3c4fb89c103f5 0xf7c035807109de 0x137426a892f0532) (w 0x1ae2548323099e 0x2a1420d88bb04b1 0x13842178549065e 0x1e4427f84eb0722))) (q (q (w 0x1b0c028407187c2 0x62417540518ba6 0x62610f88d5034e 0xb4c046801706d2) (w 0x15142fb88970612 0x144c28b81d50f7a 0x27f409d845700a2 0xe341ef84e109d6)) (q (w 0x1c42e984a9070e 0xc8c035848f0406 0x18e436c4259810e 0xe5421280370456) (w 0xb6c34285070252 0x83410785f705ea 0x1ae416c85330a8a 0x1abc46b86430da6)))) (q (q (q (w 0x17a407c80fb0d66 0x174c13a84a90572 0x197c3de80bd0f62 0x1ac247820300e2) (w 0xc8c12c897f0f6e 0xde04380510a26 0x283418484570489 0x1442898037011a)) (q (w 0x96432f85d30952 0x21c035820300e2 0x28a201bc48f0646 0x1c42708391131e) (w 0x1c61f0879109fe 0x1794115c24b002d 0x916191897f07be 0x5c1b4835d0311))) (q (q (w 0x265406b80eb0276 0x12a44bf89fd09a2 0x62601b832300d6 0x9140c48a6f0119) (w 0x1ac24780710f7a 0x5ea0c4c323010e 0x62428b886b0926 0x21c4bf899507be)) (q (w 0xada0bdc0370646 0xdc27480d506ca 0x138424484670b82 0x21c035848f02f6) (w 0x1da410f417b802e 0x9d421183690313 0xbc426b87b70f62 0x1ac2478071079e)))))))) (q (q (q (q (q (q (w 0x5c0bd80870646 0x16a414487a880d7 0x5c03587a702ee 0xdc0bd83cf0792) (w 0xa641b98888806f 0xde1918087006e 0x1b8c06781f10b85 0x27cc1f384a309d2)) (q (w 0x5ca035c88908da 0x654046821f095a 0x17f43dc82ef033e 0xc8c2ad81a9127e) (w 0x21c01b806b0532 0x278c074834a80e3 0x23410f89230232 0xa642fe82ef033e))) (q (q (w 0x4ec043803700d6 0x1014351863709d2 0xc2c1ea83d30832 0x7c40118031006e) (w 0xc8c1ef839107ce 0x21c28b85c10ba2 0x1a7a011c3e10f62 0x142436a87b71172)) (q (w 0x4662a283cb05b2 0xa6403887a70046 0x13a43d883d500d6 0xf8428b830b017a) (w 0x17441c885d3006e 0xc8c1ef80870b82 0x1ac08c82988047 0xc2c05e87b107aa)))) (q (q (q (w 0xe4401b83e10a2e 0xc8c1ef80870ba2 0x278c14384ac80e3 0x9e4189821f0f52) (w 0x3ec00b827506d2 0x21c01b806b0532 0x62413a40fb8f6e 0x3ec046830f06ce)) (q (w 0x18dc46886d10606 0x108c34f86a30d3a 0xa6428480210f6e 0x4ec3d883d500d6) (w 0xf8418580bd09d2 0xf7c2e883910ba6 0xdc04385fd0646 0x3d4182808c8233))) (q (q (w 0x68410f81970206 0x1b44181803500ee 0x1014351869d0c6e 0x46420c83cd0782) (w 0xf5403582990bfa 0xc2c274813b0f62 0x17441c8803707c2 0x46619183df010e)) (q (w 0x10e02181e1026d 0x15bc28980710231 0x170428b83e703e2 0x5a011c023010e) (w 0x17f411c87a90512 0x8c3d3855b1502 0x17042e885d30722 0xdc2b483df0646))))) (q (q (q (q (w 0xb6c10d4023810e 0xb9c2fc407184ea 0xdc04380230b6e 0x1edc18a82f88047) (w 0x10640ca85090f72 0xf5401b8405081a 0x1c208cc3e10f62 0x1edc1f087b107aa)) (q (w 0x434187804280e3 0xc543d34043812a 0x1c421284230f72 0xdc03582990f6e) (w 0x1c61f087b1010e 0x269401a819b043d 0x24a40d380d105d2 0x142428683cd0782))) (q (q (w 0x464351863700e2 0x21c01b806b0532 0xbc2038c2750276 0x1ac14c87bd0aae) (w 0x1c404ac087006e 0xe442e981ef0086 0x152c2de85c30dce 0x21c01b83230046)) (q (w 0x13a41f083e707be 0x142445487b88047 0x1b2449087b700fa 0xa64191827505d6) (w 0x4ec3d883d500d6 0x17440ab821f01c2 0x145c18580d50b82 0xf842748023122a)))) (q (q (q (w 0x4b2021c087006e 0x33c01b8043061e 0x17042e883910192 0x21c274802301aa) (w 0x4ca038c32307be 0x1dc105850d01f6 0x278c0cb8533034e 0x1a7431b88d10da2)) (q (w 0x33c09d81190d46 0x174c2b785130192 0x245428b830b017a 0x17042e8839107c2) (w 0x40c19183df01aa 0x55c10f8071011a 0x1ac14c84e90046 0x8e0218087006e))) (q (q (w 0x3e407a82a90119 0x46434e88d10936 0x115c01b806b0532 0x8c2338391012a) (w 0xf8419183df010e 0x151415f404384ea 0xdc42fe80d9017a 0x5c2038c037061e)) (q (w 0x3bc038808d0206 0x1a7446886d10936 0xe4404a80430232 0xc8c011845708ce) (w 0x21c01b806b0532 0x21ac011c3e107be 0xc8c04384670722 0x1ec416d86848087)))))) (q (q (q (q (w 0x22643dc804310c6 0x1ae416c8a970f4e 0xe4435788d70da6 0x139c22b8467092a) (w 0x12cc011832309d6 0xdc03582990f6e 0x10e2a28275010e 0x8241f788b70d0d)) (q (w 0x7544b488e10d5e 0x108c2738457092a 0x2f43d389990f62 0x155c2ad83c50796) (w 0x8c2d585450086 0x1ac14c87b70966 0x10e13a8087006e 0x1c63a986010ec5))) (q (q (w 0x1a142e683151085 0x25628380370f62 0x106404a8021065d 0x6fc27c85070432) (w 0x52c0ac86b900e2 0x1b2424a821f11ae 0x139c277813b08ae 0xa64259802309d6)) (q (w 0x86043803700d6 0x168c2fa85831115 0x21c20c84230f4e 0x26ba04ac0370646) (w 0x115c0388495037e 0x87c27584e70296 0x106a038c4b30ed2 0x270427789f703da)))) (q (q (w 0x106404a87b1073e 0x1edc021802100e2 0x21c01b806b0532 0x126a010c2750046) (w 0x213c0548495024a 0x1a741b4863d11a2 0x1ed4066821f0d46 0x1e9c3dc87b1032a)) (q (w 0x119c49f88a91192 0x10640d3813b08ae 0x142428684eb09ce 0x1ac14c83230042) (w 0x9d40118087006e 0x43 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,56219515116004345651650585),(11,174),(12,71946777681974904163101240706308759581),(13,827042477460455760500823244872),(14,16241868914),(15,34156139369260888915304480),(16,1135044007778517062),(17,138555176870074),(18,16241868957),(21,127008760782983),(27,138555176984762),(28,132506319446221),(30,247724369865023502),(31,12987052816778589241376),(34,56826413324833400558870668),(36,15168299147),(37,4464630027627306311705),(38,255041945254986797511415685137),(39,114910240563337),(40,136905506963637),(41,534845713499545293796850974856),(42,14362787926),(45,7564079388915934544008),(47,127004197142558),(48,1171595),(51,133605092581515),(53,16309223639),(57,4169319978016350322705),(58,8412728725739174199456),(61,4564002723181297032928555589623839),(65,9335169527061702738093),(67,16712089786),(68,1237139),(70,138550948839478),(71,123155906756641),(72,932325396946477086),(75,65289410557456870878118033),(79,1121521666641600657),(80,124258706997422),(81,1026932878649581715),(85,8855410050012112601245),(86,9187577558973267247304),(87,139104395853993),(88,14027432106),(91,118210990121095),(92,7600743167640612773921),(96,128108205777049),(97,465561775529117575319551556915063255744546),(98,8744783628215493673102),(99,511841506800300719987525046715560516452374),(101,16980516981),(109,64383048328715367900954771),(110,125359426314385),(112,16308740243),(113,36574286124867380446691360),(116,123708548292761),(120,12617969311017995788313),(123,139104395567261),(127,9335137972723561889948),(130,806238351946498182),(133,968361341193633816),(136,963870386419859479),(138,1035945575932190859),(139,6715326496793754263686),(141,963870386017198219),(142,927828394858102817),(145,9335137965575863779358),(147,132506722246861),(149,1040455772226838663),(151,1085495067505189009),(162,117570471175457090184601610),(163,8892371075658583056529),(173,1139543211306008777),(177,14430150810),(178,9150670557827942711496),(181,1139547611231740086),(182,139104530112700),(183,1139543211977154720),(185,31133049944360135990435854),(188,4169450592850904563729),(190,2176931990524217401358),(193,534852967607865303783185719431),(195,7969952810479152873606),(204,16979959965),(209,4169319975817327067153),(218,139103322185943),(220,1008893188151312417),(224,123155772473377),(227,76473745663674068514472104),(233,123709554942105),(235,626434233131464576855689134102),(239,36574286156395326617550880),(242,139104395854000),(243,1116992773749678110),(245,91819019944070),(246,94018043199622),(248,124804368777350),(249,132506251952273),(250,122105197404644304371384354),(251,92918531571846),(252,95117554827398),(253,99515601338502),(264,1139543212379734217),(265,132506251927697),(266,54408008319311277428695055),(271,138550948642846),(274,8523413684433464967302),(275,1035927981128999046),(276,76473745663680666926555317),(277,1417387),(278,29319845686869884500394006),(279,297137347494716231541116469282),(282,1035951070201561121),(285,85772108693537),(286,1116994972370288697),(291,56221766037669437796352171),(292,12027736550504451858438),(295,74962367014717751138255046),(296,9150422813659485626426),(297,1139543212044017839),(301,13557440685),(302,1116994974383554617),(303,1117024661197946937),(307,1121528813870252205),(308,1080950781651591198),(309,9335174031210549158072),(310,1085492868750647441),(313,564565645203929936007949082760),(314,138550948593688),(315,138550948626493),(318,960738189015586722443776229393),(320,139104529850525),(328,8892168412026620747834),(329,4464382312055279190038),(331,1080965627274182828),(332,14362820694),(335,1094500068877787334),(336,134156727935186),(337,8855473096552094556231),(338,8486322015906839584791),(339,1441218403963764753),(342,9150548930945954291766),(343,1117024664621293736),(344,1085497817962438868),(345,133605830877331),(346,1117015863091470423),(347,837769598330101906),(348,16912957541),(349,1089971177462849682),(350,1080981022584717456),(353,1121528813870317752),(355,4464634540573118103584),(356,1139547611231699126),(357,851282596369686674),(359,1103507265045233832),(364,108208159109021977254101062),(367,139104933011629),(370,16242024634),(373,86871888822305),(374,9187573055923462799534),(377,133605092466827),(384,2213861508018545573910),(387,65288746582760457151651976),(389,76171292789288136225538119),(398,9187573050424897913012),(401,16913309882),(402,12322888959833724805134),(403,116009685147786),(404,13577312602188029493265),(405,139104396001487),(407,13960339598),(408,15089945614031377539106),(409,1117015867252736089),(415,1441220604195110944),(423,10551929453568162258958),(438,931042139757982528365619109949),(450,1139547061408899277),(453,8264938578374533824545),(458,3579060206902842753046),(460,1013428126947156118),(461,136351656902713),(462,181424519471114),(464,8597218685024632193230),(469,1040450275608486038),(475,73450730070807053285834952),(483,1121528813870252208),(492,13282196222757367775272),(493,1040449725382910157),(494,941344690761965702),(525,133606166577322),(526,53199119357155448965939336),(527,12987052816778924843040),(528,1139543212178481356),(532,819740897712545809),(533,15101263953),(537,102266796220470),(539,837768498281513018),(540,123615100291544634567647238),(545,8412728725739240947857),(547,9335169526511208628397),(554,819754099772031030),(556,1121521666105204940),(557,155185875094005305429377127046687840534551),(558,5132066197314019215469570044534936),(559,1522279351851835410),(565,1441218405239021600),(574,9335169527060830519496),(576,1116992773615460380),(585,1121523315976298665),(594,118761685377159),(598,123155906691105),(608,1017924578943811722),(614,1026940026482163865),(623,133606166700245),(625,1544788004408262687),(631,1654931),(633,123314123386407213708361757),(634,26599578080260235488075790),(636,12987070831177165439005),(639,14564368591),(650,15838961803),(652,16242229475),(654,10589570575541299576857),(655,37480722217142522764345388),(664,4612231005115496464416),(668,13960339625),(678,118211795427475),(679,123708950970513),(687,1085494518957547689),(689,1080992019110232232),(691,1117024664621220008),(699,8855364996965891448886),(703,1026944420635943057),(712,188022327369750),(713,1135039063399170220),(715,86744892178375571109511200),(717,26296202859679909463449626),(733,3210003715043029680153),(752,124806650757288),(755,9298276039463032750258),(761,16309199055),(770,224308694499386),(772,114363102503110),(775,75264524628593670587252920),(777,1085492868750647503),(780,139104597450940),(785,14351864145614343323654),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,14942159955973048975366),(790,15089733908562725388294),(791,9298253519815964197066),(792,3449143),(794,16926990787607296603275286),(795,3547423),(798,3547409),(800,3449113),(802,133051108532248),(803,138554706690072),(804,3383583),(807,2072805),(808,4381461043096104420541146531512456),(809,14499591230488700059682),(810,1135006073687965811),(811,3187015),(813,13892796555),(814,15168282794),(815,73450766964290802591318220),(819,3383607),(820,1085492869622636697),(823,3547447),(825,13872496542763753201720),(826,80273610948675),(828,8892357563211104788625),(832,3547457),(834,12987016787981637378080),(836,711649014735487006),(837,13208413754460270772294),(838,15052993570294320398402),(840,1139543210836074669),(841,3187019),(843,702641815480746012),(845,139104530301141),(847,100949475365906288218857546),(848,6774572421017909044438524787998786),(850,3187027),(851,127008761258150),(856,1121530463808970968),(858,14094147731),(859,1116972981198831736),(861,16443416783),(864,1026919683100868776),(867,139104933011692),(869,9335169526511208620205),(871,8265082710607321956496),(872,3449191),(873,3481959),(877,12618036865563303231567),(878,1085492869623111840),(879,623993417178057513059625566343),(881,98416425255046),(882,34155991682695765881520145),(883,8966135548799832473746),(889,8560329705972183711912),(890,133605831139506),(894,8966135551548611543186),(896,1008893738108371040),(897,1040450824424702118),(898,12617969311018801094687),(899,1040450275608510671),(901,86871888756769),(903,15168299178),(904,1040450275608436886),(908,1116992772810154000),(916,12322861933837510909966),(919,684627416971264024),(920,13557293213),(934,9298276039463033012434),(939,15839084683),(947,1094500067468443802),(955,118211594018951),(962,1121528813870399654),(963,16980541645),(965,819735405792378934),(967,837749804301860922),(968,14564319433),(969,927840490828922958),(970,138550679396406),(971,14315123807345938333762),(973,1008886590141939808),(977,837756402579759239),(979,138554572750960),(980,1135009372759752872),(982,8966162581944348033224),(984,138552291049550),(987,138553499009120),(988,138550948528144),(990,9298194954326089850951),(992,187),(997,36573585126071830688751648),(1027,75264524642109965081100456),(1031,9150666051479267508390),(1032,16913416378),(1033,2914887322415409610766),(1035,1022632166377712273343293677590),(1039,1121529912375025817),(1040,1008905284121591904),(1045,1062973769357050028),(1064,12322934001327489499206),(1065,1026940026280878283),(1067,1008923428546789520),(1068,3383655),(1069,13872496536165609562167),(1071,9150621011627119288416),(1072,13208332681419566997542),(1075,3449209),(1076,3088705),(1077,8338851670303486361755),(1078,133606233923782),(1083,69823804974949733793865862),(1084,29319698112917294823981078),(1085,133606166544550),(1086,133606233923750),(1088,8855148803293056737310),(1090,1720527),(1092,16309215434),(1094,139104396050608),(1096,1026937277300465809),(1097,73450730012249808406995078),(1098,7600878270131204579382),(1099,136904768463029),(1102,1135039057291722886),(1103,118211527385238),(1104,124258371461295),(1105,132505111445677),(1107,139104396050640),(1108,1026944424327389329),(1109,125359426371738),(1111,2213825479221526577166),(1113,3514721),(1115,3481935),(1116,3514703),(1120,159),(1121,1026944423991443609),(1122,1035945575932084363),(1123,1117005969499996217),(1124,1026944424327389391),(1125,4464634531777025081376),(1127,9335065930524431892640),(1128,3449175),(1129,2810143),(1130,26599578080272879938953242),(1131,3383639),(1132,3088727),(1133,5030572426815351926442546225660040),(1134,26297162157915291007500302),(1135,7896026205551691227270),(1136,26599578134329822517215302),(1137,1026919682966642856),(1138,9150593984536427307062),(1139,8892141388779454971934),(1140,1117015865104793657),(1142,16309330098),(1143,1026919682631073959),(1146,133606502359210),(1147,3383631),(1148,132506319184045),(1149,9187505471138766872729),(1150,125358554308808),(1151,2941271),(1152,1286283),(1153,123709554925713),(1154,133605160050823),(1157,8486430102296889712670),(1158,123615100178952994481725446),(1159,13557522589),(1160,931005871798895159290219675704),(1161,132505111175335),(1162,133605830647955),(1163,12987016787981905813536),(1164,3481969),(1165,133605831123122),(1166,8892141388778314014750),(1167,72846304000435343800713352),(1169,945858186933665938),(1171,136351858475181),(1173,65289669010057027776749704),(1174,16980517045),(1175,1121521666105114777),(1176,1085492869623087313),(1177,1693488165703065656),(1179,1121528814205984944),(1180,136349642858551),(1181,123709554942109),(1182,139104395681965),(1183,1085492869623120084),(1184,133053390503966),(1185,15167873163),(1186,13893157006),(1187,72846488503903778604712080),(1188,931005871429744064899861381174),(1190,16979501165),(1192,64987622063119905343111321),(1193,16980541681),(1194,2213861520664204410902),(1199,62870599741574576577020040),(1202,14094557338),(1205,73450656270314461604733078),(1206,86871619936289),(1208,1040449725315760270),(1210,972895731106144403),(1211,1026944424662982860),(1212,851282596235452572),(1213,968389382498336903),(1214,68917073725762763497234582),(1215,1121521666642092236),(1217,7747992842361058353166),(1218,123708548259985),(1219,151046518514938761147261861910),(1221,15101141152),(1222,14094393501),(1223,133606166577325),(1225,133605160050838),(1226,1679514),(1227,16309199002),(1228,13960339654),(1230,136905573990569),(1231,118211594494102),(1232,26599578134303431016529942),(1233,1139547611231748280),(1235,127007620407462),(1240,138555109081147),(1241,1026944424662892697),(1243,29319698112917294823981070),(1244,133606166700233),(1245,10551803340134145040406),(1246,963853886832238615),(1250,16980394189),(1251,15168037003),(1252,29319698112943136233275424),(1253,16926990841650492131721238),(1255,36573216146123571549315086),(1256,13577312604388730871887),(1257,1292580927314640918),(1258,123155906789409),(1259,12987052816778052313120),(1261,16309215386),(1262,133605092892873),(1263,11437373169657520111647),(1264,1441184869798633497),(1265,10551929453568162258970),(1266,133055940870240),(1268,1017924576259162246),(1269,270246216292581401),(1270,3514711),(1271,1950111968992362521),(1273,118761685926023),(1274,133605092483211),(1275,114363102478471),(1276,1040455772629491847),(1277,1121528814205984976),(1278,1720525),(1279,133053390454808),(1281,24181431311140196295327758),(1282,13893066909),(1288,1695891),(1289,13960339591),(1291,123709018054801),(1292,500916249596007452038377671161135122415682),(1293,1085497267669303441),(1294,16174915754),(1295,1026944424595849423),(1297,14362001441),(1299,123708816728209),(1300,1035951623716331725),(1301,11437373169657520209951),(1302,100949475365900790123339790),(1303,188030850195478),(1304,9150593984536695742522),(1305,8560329705974331482318),(1306,1139543212379472041),(1308,1261651),(1309,679963),(1310,1288077324264357913),(1312,157783945576480),(1313,34156139369251542462447686),(1315,279798327746243231345021263889),(1319,139104933011644),(1320,1695898),(1323,126456320385126),(1324,16980517052),(1325,131953878524016),(1327,136351925076083),(1328,1695771),(1330,13892698183),(1331,1720459),(1334,1139547061408858324),(1335,183),(1337,1695827),(1338,972895731106177177),(1339,86871888371745),(1340,5903665253401217884300),(1342,1085494518957547718),(1343,132506990485703),(1344,132506990485680),(1345,76171477315283916290687186),(1347,5829828728713110102049),(1348,1139544311555596466),(1350,8296332496021207130562548075782162),(1351,103375628089503363965288518),(1352,76473708765689471380701358),(1353,9150679567770338803846),(1354,9335137993064728445102),(1355,16175087821),(1356,123155504037921),(1357,968389381894381703),(1359,5756041752418271895585),(1360,1139544856949137563),(1363,65289853522512868277403784),(1364,8412728726839155613899),(1365,103375628089502813068115986),(1366,124258371199115),(1368,837755302798901281),(1370,534854175943384603354314457224),(1371,8523328116589562314890),(1372,9187573055923462799541),(1373,65289927079803932852248712),(1374,139104395796656),(1375,8855364983771751915550),(1376,2176968019871126495254),(1377,11807033199947459985440),(1378,139104395894938),(1379,1072108970797892674968132771862),(1380,1117015863494377505),(1381,1008906382692761633),(1383,10551893412126692392977),(1385,1950076232918024206),(1386,1026944422649266333),(1388,1139543212178415823),(1389,13758849181),(1390,102266796138550),(1391,119311441674439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef428b80510639 0x1ac14c8323053e 0xe4c0118087006e 0x150c11081ec8087) (w 0x106c317894310d6 0x14628b886d0aa2 0x26c0dc89b7043d 0x227420c889100ee)) (q (w 0x4544cc84170c26 0x4ec23380510616 0xc8c27584e709de 0x1edc25983930046) (w 0x1ac14c80210086 0x8613a8087006e 0x184c44e809d002d 0x454021c999082e))) (q (q (w 0x13bc23380510616 0xc8c1c984eb09ce 0x8c043803700d6 0x10e191804280e3) (w 0x3142b885b50159 0xc8c44e83a3005a 0xdc03581150086 0x13bc27584e708ce)) (q (w 0x1ea2021c0870046 0x27dc29c809583f6 0x45402186131146 0x13ac01b806b0646) (w 0x8c273846709de 0x12455b4043810e 0x10c28b841b00a2 0x8c27784eb010e)))) (q (q (q (w 0x174c16685be8087 0x9c01881350f52 0x13040f688fb0926 0x263c20d80511286) (w 0xdc19180870a2e 0x8c27784eb0042 0x23ec3078592804f 0xe1c2b8805184c6)) (q (w 0xdc03583230766 0x21c01184e70042 0x17ea054c0270086 0x21c3d485630ba6) (w 0x26401a40ad806e 0x257c3dc40358212 0x4da04cc07700fa 0x26446e80ef00a6))) (q (q (w 0x10401a821f02c2 0x2a5c1ff80ad042e 0x14447d838707f6 0x2a42b884c104c6) (w 0xdc03582990646 0x13bc0388021010e 0x139c22b84eb0276 0x9c02187b10046)) (q (w 0x16d401b85f8806b 0x106043802309ce 0xd4020822b11f5 0x4c201ac0210646) (w 0x1a82028c03b03a2 0x14e20283ed06fa 0x12bc25584250a0a 0x1ee40e987b70382))))) (q (q (q (q (w 0x87c0a580ed00a2 0x125424d80ef0206 0xae445c89ed1166 0x1c401b806b0532) (w 0x119c22b84ef09d6 0x1ec4043802309ce 0xc3c04683110086 0x15142fa40438042)) (q (w 0x10402186d505b2 0x139c2da8071006e 0xd42bc80870046 0x7e404a40358046) (w 0x8c277803503ee 0xdc40f8086806b 0x2ab401a40438042 0x9e2038c02309d6))) (q (q (w 0xc3c113801704b6 0x10c00680710082 0x1401380210646 0x13ac01a805d00c6) (w 0x16d44ce40058046 0xd403180050af2 0x21c01b84eb09ce 0x27bc3ba40058046)) (q (w 0x125c4d086b30e5a 0x23c088813b08ae 0x15a439884eb09ce 0xbd4186835b0592) (w 0x7fc527833705be 0xa644bf892f0952 0x1b1c2c3899d08b2 0x1432780870b9e)))) (q (q (q (w 0xe4424184e6801b 0x268c22e83cf0ad2 0x24bc22c897f001a 0x161c2e7864f133a) (w 0x3604380050d8e 0xb4444b826b0451 0x193c2c0800d038e 0x1416f86c7149e)) (q (w 0x22541524005810e 0x242c24b84950e0a 0x37c022400d892a 0x22a422680aa8043) (w 0x289c03a8977087a 0x1de40d6875a8047 0x4dc1698130804f 0xde10a8792806b))) (q (q (w 0x28d2020c1b70e25 0x6b43ae4043851a 0x49c4bb40458efa 0x1d6003889280e3) (w 0x1cf2043c5171229 0x1d6204ac72b0386 0xe142104099837a 0x13fc3c883908153)) (q (w 0x79405782948157 0x2f62da8952815b 0x201a062c46d0eed 0x3263c289370462) (w 0x33639181b70ef9 0x19a2020c0410ed5 0x6cc0db87090e3e 0x137c4dc839081a3)))))) (q (q (q (q (q (w 0x11b436784e681b3 0xb5c0c240ed93ba 0x3ae005806901d6 0x1e0207ac4830261) (w 0x3d207cc7470366 0x7c438740f5890e 0x42646b849481f7 0x143207dc1ed01f5)) (q (w 0x1a5a086c4c9034e 0x90c2b34115835a 0x2140d2411987a2 0x17843c240858292) (w 0x734042412591de 0x8e0ed8022810b 0x13e200ec3610039 0x294094412d8962))) (q (q (w 0x4a60188944814b 0x5261cb84b10931 0x2b605686910105 0x3c200ec01d0f7d) (w 0x154451940f1896e 0x41ce417184ce 0x195c34982490036 0x13dc50c87970d42)) (q (w 0x141c28289d70972 0x19fc47b89191166 0x621186770cfa 0x2b3a00dc6a91555) (w 0x12744fe41778362 0x1ce439f89770c12 0x12fc39f87391192 0x1cfc23e864682f7)))) (q (q (q (w 0x12fc39f84c5076e 0x5ee263817b0806 0x2b0a0c2c517152d 0x6260d3827b06be) (w 0x1a040c4833f0e69 0x1d242e385eb0df6 0x69c0c2801d08fa 0x1d1c26284a90dba)) (q (w 0x9ec0938545098e 0x24c44bb85830b4e 0x49e0bd873f097e 0x1914127849d1505) (w 0x1314263873f0c0e 0x49e093817b097e 0x49e09381b50e91 0x167a0bdc06b0039))) (q (q (w 0x1aa0c2c5ed06de 0x49e3e089ff024e 0x62628b8a970cbd 0x2120cac87b0039) (w 0xb2400e40858236 0x2540a58a508237 0x20aa0cdc73d12da 0x6642c084e9017a)) (q (w 0x52c1b4802504ea 0xc9c43d40bd92da 0xe4c1cb81a50e82 0x115c39788e10116) (w 0x13a415a80e107aa 0x2e401280050e62 0x52c1b180bd0e86 0x2541b3873b010a))))) (q (q (q (q (w 0x69c54c873d12da 0x1cba042c19b0e72 0x13a40d2846f0116 0x52c04289010216) (w 0x69c54c896d012a 0x1bd400e40858e7a 0x1ae06c806a812b 0x2e6389807d0f91)) (q (w 0x2f6393807d1019 0x49a085c16f0a19 0x14a4167416f81e6 0x5be0b789bc8337) (w 0x720d4c07d1459 0x9c06e407580ea 0x2754013c2eb0e16 0x159c12081388373))) (q (q (w 0x6cc38441198232 0x6dc39641398e1a 0xa8209cc139038a 0x720dfca830bb2) (w 0x11b400e41c791ea 0x7462eb801c839b 0x720eac5bf0039 0x145c00e41e18b82)) (q (w 0x7de2da801c83df 0x720fcc5ab0575 0x118c00e41fb8baa 0x856233801c8413) (w 0x146210bc4730039 0x265c00e42198b56 0x8863a6801c8437 0x72113c6c70039)))) (q (q (q (w 0x16ac53642298d36 0x8c6436801c8457 0x72120c91b0039 0x16ac23e424385da) (w 0x9262d58384848b 0x72125c24f0039 0x38400e424f89be 0x96637e801c81c3)) (q (w 0x7212dc62f0039 0x179c00e42638ece 0x9ae3d6801c84cf 0x20a143c9050039) (w 0x2a2400e40838b56 0xa7e373801c852b 0x72033c0670039 0x277400e42a593b6))) (q (q (w 0x5ae0b5801c8553 0x7215ac41b0039 0x16ac40842a18542 0xaee1db801c8573) (w 0x279215fc9f50039 0xacc00e42c98b56 0xb362d58a908567 0x72167ca930039)) (q (w 0x16ac4a042d192d6 0xb5e48a801c85a7 0x7216cc8890039 0x21f400e42db9572) (w 0xba6476801c85cf 0x72172c5ab05c9 0xa0400e42df85be 0x962d580248503))))))) (q (q (q (q (q (q (w 0x72176c2f30039 0x21c00e416d82da 0x36606c801c810f 0x72056c5ab0159) (w 0x3b400e42ef9326 0xbc62f9801c81db 0x72054c5ab0151 0x62400e40c5818a)) (q (w 0x1ae035801c8313 0x2b7200ec1bf0039 0x52c45541bf8f82 0x108422741cf839e) (w 0xfd41c8817b097e 0x1d42154c2d90552 0x37456541bd837a 0xda43d542f38fa2))) (q (q (w 0x6f439942f385e6 0x73c3e641bd85e6 0xbcc39987d10392 0x6cc3b541bd837a) (w 0x6f61798733037a 0x214c39840418082 0x1ccc287893b09a6 0x1040e581c50f9a)) (q (w 0x6f438981a70fa2 0x1060de87130852 0x2cc05a826d052d 0x22a4241898c837b) (w 0x25220e2c7d11206 0x93c1cd837510d2 0x714046816d066e 0x10422688a90faa)))) (q (q (q (w 0x8c04f857f055a 0x143c3e88903037e 0x543b5409f83b6 0xf84442873108ae) (w 0x15439987d90736 0x2aa450f416d940a 0x7164c6890f08c2 0x23456e81b502f5)) (q (w 0x5b60b687d1038a 0x15402084f50ed5 0x1f4c4fe80d8838b 0x7144e7839708ae) (w 0x6fc25487d100aa 0xf7c16c41c58ed6 0x1f440e289770397 0x1f243ec8733037e))) (q (q (w 0x27c38987d1039e 0x73c3b541c582da 0x1c4c3e881c500fa 0x7160b687c9013e) (w 0x1eaa0e7c7d1039d 0x764461424f86c2 0x5b600287d102da 0x260c14bc1f71389)) (q (w 0x26cc20c83fb0c2e 0x1f44286850f038a 0x2e40df87c90082 0x5b421987db013e) (w 0xab600281cf0ed6 0x1ccc088851d159d 0x10424782ad03b2 0x27c38987c90fb2))))) (q (q (q (q (w 0x1f6c0e7876b02da 0x142204fc0050866 0x6fc0b681c50552 0x1f4400284330fb6) (w 0x14320b6c09f00aa 0x5b40ec81bf8992 0x27e127809f00aa 0x163c30e8265088d)) (q (w 0x163c30e8261038e 0x24f4002416d85be 0x86436582cc838b 0x5b40e2808306a6) (w 0x42c1b489d4839f 0xe6c52042ad834e 0x237c02a834f026a 0x48c03b804f0f46))) (q (q (w 0xda413c84e90942 0xb741018317055a 0xd641a9833703fa 0x14dc29a80a90d22) (w 0x122c2d282610ae6 0x2a041248391090a 0x8140e7858f12a6 0x5b40e2808304ca)) (q (w 0x20c1a9836a809f 0x5b416e804f038a 0xccc4658a5e809f 0x6740cf810b0266) (w 0x80c18b804f09d2 0xd4c19b81fd05ba 0x121424585c50152 0x254c54082490722)))) (q (q (q (w 0x20c13282050b1e 0x972027c16d038a 0x2ac2091c2dd0c06 0x7c40cf860300a2) (w 0x7044ea80a309d2 0x48c02781a70216 0xe4424584850942 0x2a41f3853512a6)) (q (w 0x2a042d285750ae6 0xd641328261039e 0x714124808306a6 0x13e2c7820502da) (w 0x20e3a981c30fc5 0xb1a051ca7f14f9 0xf0c381412385fa 0x2140e48098826b))) (q (q (w 0x96416b82a4810b 0x1f54210808c8133 0x1f344e4842302db 0xec43e482bb07be) (w 0x129c4bd8393074e 0xf540e687d10082 0x93c14384a905b2 0x1f24342816c833b)) (q (w 0xb643e883e107be 0x27c3e682870952 0x192435c80071246 0x93c089876b0322) (w 0x4ec0ce80ef0082 0x23f20b6c1cd09d2 0xbbc0f083c30912 0x1e2c06780d5094e)))))) (q (q (q (q (q (w 0xb64274806502da 0x1c4a032c1cd0fa2 0x27c06e8751148e 0x23920b6c7d10082) (w 0x1e2422d819d800a 0x19402a80410f8e 0x4220e1c42309fa 0x245c08d86b911ca)) (q (w 0xe0c1f6825b08be 0x1a64354839d07d2 0x102c54683d500ae 0x1043e3878910a2) (w 0x165427e806500aa 0x1a1202bc1ef0846 0x15c47b86b9033a 0x19402081c30fa6))) (q (q (w 0x8cc22a405789fa 0xb6c3c281710586 0x2a3c46981928213 0x10e431686a500fe) (w 0x3f4080868d0f2e 0xe4410887da8237 0x106408d847709e2 0x107c4eb850707e2)) (q (w 0x1043e387890f9e 0x2a5c03280550fa2 0x28c1c8411b83de 0x7bc54b85810452) (w 0x15141c4826a82e3 0x17140b885eb0442 0x219c24a84570542 0x46c35c86bd11ae)))) (q (q (q (w 0x62408487d911ca 0x19402a87d103de 0x1b6a084c4fd0806 0x1604113411b88f6) (w 0x1c4c14787aa833b 0x116c20c842503ca 0x1f4c046819d11ca 0x13f402b87d50212)) (q (w 0x1f1402087c70f12 0x15e032805501fa 0x5c40ce844701fd 0x9ec3ca85810c3a) (w 0x37438980b902fa 0x62c08884030fa2 0x1f1404f875100ca 0x2e40b687d48173))) (q (q (w 0x4443e280570f9a 0x187a02bc0650316 0xa840ea82170596 0x7c0ef857b0b8a) (w 0x92c06087cd0846 0x1f54046816b0fb2 0x62c08887d10082 0x8c42a281ef0922)) (q (w 0x19402a83970fa6 0x89200fc0570726 0xa7c0cd800711f2 0xe4410a82410542) (w 0x8dc00f8a970aa6 0x1f4c0f781950462 0x1f4402b8393072e 0x49200fc06500aa))))) (q (q (q (q (w 0xa2416186b105aa 0x5643c74041851a 0x18343e5405782ae 0x30620c85988173) (w 0x149c291832d0ae5 0x193c32a832305d2 0x3fe10282070402 0x2a1c3cd40dd81ba)) (q (w 0x125c46c85f08213 0x49607f88c28223 0x34c08f80290251 0x138c24b411f94de) (w 0x18603089448253 0x1840f681f10af1 0x34c4a283e10052 0x2322014c11f093e))) (q (q (w 0x13aa030c0ff042a 0x3ea08fc029033e 0x139452840d381a6 0x34c04d8031082e) (w 0xf8c08f40298052 0x3fc1c840298052 0x26e07f88528063 0x22aa069c0ff0999)) (q (w 0x3fc4bb40fb81fe 0x5ae07f897c823f 0x3a0b6c0ff1261 0x3fc004400f81fe) (w 0x5f607f84208013 0x9120cdc0ff0db9 0x3fc125419d81fe 0x70e07f86c0833f)))) (q (q (q (w 0x22a20e2c0ff04c5 0x3fc49f41c981fe 0x77e07f8612839f 0x110a0f0c0ff0afd) (w 0x3fc168420181fe 0x81e07f8678840b 0x19a2108c0ff04d9 0x3fc471422181fe)) (q (w 0x8c607f8890844f 0x2b52119c0ff15b1 0x3fc038423781fe 0x8e07f802280e3) (w 0x287a06cc0ff01b1 0x3fc055424181fe 0x2a607f80a88157 0x72035c0ff00d5))) (q (q (w 0x3fc0c4401d81fe 0x91607f82a88313 0x9ca0dec0ff0379 0x3fc0b8424b81fe) (w 0x10607f804082e3 0x3fe0d681031581 0x220449688e703c9 0x4b428387830832)) (q (w 0x40c517412d8962 0xa41d5424f8fea 0xc6c51540298e0e 0x96617d89e1147a) (w 0x6ec4f1831b06e9 0x28ac3aa82210fee 0x3fe12c873701fe 0xa4069843107b5)))))))) (q (q (q (q (q (q (q (w 0x96e1b087dc84b3 0x164435986371376 0x12a405242618206 0x1064284803d05f6) (w 0x193432088b7080e 0x1f40d881770c96 0x1cdc0b782130e2e 0xf61be837b0442)) (q (w 0xd843ee81411025 0x58a052c07d0356 0x9844f587f50276 0xac440087370692) (w 0x16a40f281a703ba 0x1134147850f1436 0xf43aa80a50e2e 0x17142e382a0807b))) (q (q (w 0xac4400812308c2 0x169c0f287ff0a8a 0x25420bbc3c70b52 0x1cdc0bb821108c2) (w 0x6bc0c5833d13d6 0xd843ee8141051e 0x1c5c01e87f70eaa 0x9843fa8755014a)) (q (w 0xf43fb8755035e 0xd8430087dc814b 0x2c409a845082ef 0xa3c13782710082) (w 0x1062c0893713f6 0x4d6235833714b1 0x151419b80cb0245 0x32e2c085a514b2)))) (q (q (q (w 0x32c1378025038d 0x20042c080410ffe 0xf4201836102ee 0xf43fb81bb014a) (w 0xbf416187fe807b 0x18dc33780ff05ea 0x40c2c886b30d02 0x362014c0290fea)) (q (w 0x9401cc1ef0072 0xf43f983190052 0x9643fa404184b6 0x27ac254873711aa) (w 0x1f740a08029067a 0x1043aa81ad06c2 0xa601e87f306f6 0xf60f78a9700d5))) (q (q (w 0x1dba014c0290f5d 0x262020c02906c6 0x1ae02082dd03de 0xc415b80d50435) (w 0x80c0278a9704ce 0xb7405180c91056 0x1dbc1b4804103de 0x103c48940a38052)) (q (w 0x15542af83b505ce 0x91c0e18225056a 0x16040f782670dbe 0xac2052c5850b06) (w 0x7fc00e86f3042a 0x160c06c8243014a 0xb741b480a30b02 0x1040f780290ede))))) (q (q (q (q (w 0x1f7200ec60300d6 0x200200ec01d0082 0x73444240298bfe 0x40c53081908083) (w 0xcbc17881de80d7 0x24c0db87168147 0x1acc31b806b0146 0xda43b78103145e)) (q (w 0x4bc38b406b8fea 0x14bc03e84190a8a 0x22dc369840d080a 0xdec0818a2f0d5e) (w 0x1fe43fa838106fa 0x5dc4004093803a 0xda43b740a3911a 0x1ae03587f30126))) (q (q (w 0xa3c0b681df01d9 0x28c2c08229114e 0xd843ee86011002 0x28e2a2809380d6) (w 0x1bc42f880050ffd 0x14bc1d088590952 0x28c0e680410126 0xe041bd806b06c2)) (q (w 0x180c035c01d0ff2 0x1f7412980288127 0x7403582190126 0xa630187dc803b) (w 0x1eba00ec01d0f5d 0xbf43ff406b86c2 0x24c03580048127 0x74c3fb401d803a)))) (q (q (q (w 0x12a4258876f0e6e 0xdec24a824f01e2 0x1eba035c7f506fe 0x23fc035409386d2) (w 0xdec00287ff0d16 0x28e00e87fb0702 0x1a2c3ff83610009 0x1dbc12786af0da6)) (q (w 0xe041bd80410126 0x743fd87f90f5e 0x1ebc1f088a08127 0xa604982190052) (w 0x24e4fe811f02f5 0x73445c88510fee 0x1ffc34580a30daa 0xdec3ee8603000a))) (q (q (w 0x1fec3fc838106fa 0xd8401487f3003a 0x180c12d40298f5e 0x10ac3fb40a38f5e) (w 0xdf41bd8851080a 0x21c10b8964814b 0x1fcc4fc86750193 0x36435788b7014a)) (q (w 0x2644e389c500d6 0x1430087ff1002 0xb740f783610fba 0x28c3d7801d0ff6) (w 0xd8404c401d8052 0xd943e3402983de 0x62200ec7af003a 0xf9413540398072)))))) (q (q (q (q (q (w 0x203c2b3803303d6 0xce0f7859303fa 0x169a00dc62d0035 0x122430f406b8422) (w 0x2963e082b88147 0x13a206ac1c90a15 0x13bc0b040f188de 0x11840e440ff89d6)) (q (w 0x2c0da85091246 0x36e23280da8247 0x24a097c1ef04cd 0x24cc0ea4093839a) (w 0xa6c10581ef05ce 0x18c443382e105c6 0xc406c871082ef 0xec40e684a68313))) (q (q (w 0x62410484a28357 0x41404a418981b2 0x62432e8067054a 0x1e72033c1ef0356) (w 0x4160f181e910c2 0x6520c4c36515b9 0xbe0d5802f0762 0x76455d823f0265)) (q (w 0x296a099c0df0992 0x180c04341ab82ba 0x1d20aec15d0fd6 0x35c0678075910a) (w 0x1fc040801a835f 0x234444288090546 0x206408189e30c96 0x4ec3cf80bf035e)))) (q (q (q (w 0x1f540ab877d01ae 0x6e00e81ab14de 0x6be44281731011 0x6c0d780751031) (w 0x55c3be80d7019e 0x6ac53787d5106e 0x5740a781570372 0x296a00dc21709d2)) (q (w 0x49200dc01b0f82 0x74001407583b2 0x33e00e862a8007 0x188a06bc01d0d19) (w 0x7421c4125803a 0x57600e890c829f 0x512061c01d0185 0x7428f4145803a))) (q (q (w 0x6be00e84f28357 0x200cc01d0031 0x27f40694001803a 0x12b4068870a803b) (w 0xdd4142871881a3 0x40c4e989e28363 0x231410c82d88387 0x196c02e83e30092)) (q (w 0x5640a981b88093 0x56416941538cb6 0x18c15a865b02be 0x71e1f1865b0092) (w 0xf8c02480630569 0x29cc0e140638cb6 0x54c20b83930276 0x29bc4b88055038e))))) (q (q (q (q (w 0x12432d805d07c6 0x196c0af806315ba 0x28444f4404994de 0x13bc02481f10092) (w 0x18e01d805a80bb 0x6cc41281e10e85 0x1df402280cd0376 0x235c51c8496808b)) (q (w 0xf8402e40cd8cee 0x7bc14f41539426 0x71e12a875682bf 0x1a1416283bf045d) (w 0x19dc35c837706f2 0xbfc07989ca83ab 0xf640d589d083b3 0xd20d5c28304fe))) (q (q (w 0xc201ac10f0076 0x2a9c25141dd81ce 0x9415241df956a 0xd8c1cc81c103c7) (w 0x44c045802d0342 0x6940a581c0805b 0x6860d38113005a 0x249a0e0c4c903a5)) (q (w 0x3d40ba81bd000a 0x29d4028813703be 0x68401d81a5000e 0xd9c1b183690382) (w 0x1e0d38113005a 0x14605d83fd0165 0x34c02d82e505b1 0x68401d8363000e)))) (q (q (q (w 0x1e0d3802d0382 0x69c05281b50a19 0xb6003808b1532 0x8ea02dc2010a1d) (w 0xb40d280070296 0x212059c1a70226 0x2cc02dc05b0296 0x44c0d3802d034a)) (q (w 0x16c0d2402d800e 0x1c08981a70116 0x114c1fa82d880b7 0x44c102819b113e) (w 0x69c0038a99005a 0x16c54c850f00b6 0x143a003c1a7000e 0x18c069402d834e))) (q (q (w 0xb64016808f095a 0x3141438007034e 0x1c56d89d480b7 0x275402d80d3004a) (w 0x16e003802d011e 0xc400483a71255 0x2d2004c06f00da 0x4dc0738009094a)) (q (w 0xec02d80350262 0x23c4ea84ad021e 0x2600381a7005a 0x69c09c81bf0959) (w 0x8c175402d800e 0x1c016803b011e 0xbac0118138805b 0x69c0df80070047))))))) (q (q (q (q (q (q (w 0x8e411380b080b7 0xc40288035026e 0x4c407384a5016e 0x2754047802d021e) (w 0x16c0d384ad0012 0x26c56f402d800e 0x16c047802d0986 0x23a01ac0070012)) (q (w 0x146003805b1536 0xb406982e50399 0x144003805b011e 0x26c4ea890f006a) (w 0x16c047802d0986 0x1ad2003c0070012 0x3c2004c9d508de 0x180c04c402d82ae))) (q (q (w 0x5641b3805703e2 0xd6016800709d2 0x734003860300ad 0xd60d380fb006a) (w 0x1460a58a9f0e01 0x1db202bc99f0061 0xf7202dc753035a 0x69c0838abb0266)) (q (w 0x42031c4c9000e 0x602008c689036e 0x8c047408b81d6 0x78a058c0350137) (w 0x26c05880850296 0xa9415f8050810b 0x20a016c007005a 0xd401680250c06)))) (q (q (q (w 0xd60868084805b 0x146012860300b5 0xd400482ed0211 0x1c01680510372) (w 0x27540aa82a48013 0xd340bf402d8012 0x7e419a403581ca 0x544126805b86be)) (q (w 0x1b41a880210212 0x2400381a70406 0xb425689d5011e 0x2401a805a8043) (w 0xd540524035834e 0x544005802d006a 0x95c004808f13aa 0x53453c400b8012))) (q (q (w 0x1c0d3800b0212 0x2e4ea808f0012 0xc400782ab01b5 0x41c06f8097008e) (w 0x424069824b029a 0x84005806900de 0x69c04789d5095a 0x352005c009000e)) (q (w 0x3e26481a70a9a 0x3c34489030229 0x3e00584c9000e 0x1c2c00880630a21) (w 0x1c0d384c9001e 0x1e00580230016 0x3e03484bf0115 0x142c0c084870391))))) (q (q (q (q (w 0x1a40078011931a 0x484175813902a2 0x1c0058009034e 0x5440348010801f) (w 0x13240038009034e 0x3c09381b90016 0x8dc38540078016 0x69c004800b000e)) (q (w 0xe72003c00906c6 0xdda001c0030d2a 0x5dc35e40098676 0x1ae433788168017) (w 0x1af420f400f8d8a 0x7441ab86188023 0x8e147806a8043 0xb6081801f0f91))) (q (q (w 0x203201ac1b106ed 0x35a023c917083e 0x1924567405b8972 0xa62031c6770e2a) (w 0x1a6077810300ce 0x1b640681350f91 0x9f4153833b03e9 0x167a037c125019e)) (q (w 0x11aa041c42303aa 0x5dc0c8867b063e 0x77408c40858b2e 0x3640f782e70d4e) (w 0x2af456280308117 0x215c11540978492 0x26e15c8581015a 0x10c027892d086d)))) (q (q (q (w 0x29bc3e282b90136 0x28d421b40438c06 0x26e027892d0522 0x10c53787c50572) (w 0x22cc01f40438c06 0x6211867f0002 0x494362808115a5 0x4fc09e8917028a)) (q (w 0x12ec0d7408182d2 0x16a052c22d10f2 0x280c4db83d70976 0x204052814500fe) (w 0xd0414183310c4e 0x42358379068a 0x1f1412e80250ea6 0x1f94303800194de))) (q (q (w 0x1f8c21187ef0f1a 0xae402187eb0fbe 0x16e37080828087 0x42021c6030085) (w 0x974016853102ee 0x28c43f88a6f0f8a 0x10c01e81710532 0xfa008c7e30fde)) (q (w 0x97414c80690016 0x5c1b280290f8a 0x1f8c00887eb0846 0x278a005c0430fde) (w 0x19ec325846b063e 0xa617e81770023 0x29bc01689b1011a 0x10c0b8803d0532)))))) (q (q (q (q (q (w 0x38435b403d8016 0x5040e287610256 0x2402d407f8276 0xbdc4aa40098cee) (w 0x1b5c3298339053a 0x240d5827f0506 0x193432484ab1232 0x1fc4f18879045a)) (q (w 0x181c4e28017138e 0x1f6442089b10846 0x7bc29588310f4a 0x115c0eb4009872a) (w 0x12c400d825f02be 0x6e0f780990532 0x108c0948a3b10f1 0xa6400484b10036))) (q (q (w 0x1a1200dc1ef0132 0x2343d382fd001e 0xb400484b10036 0xf453780990532) (w 0x26005804303de 0x1a40bb80110531 0x29bc3e688e90132 0x7bc00580091052)) (q (w 0x5c43d840098086 0x1b8c4a182a48017 0x7bc033802f012a 0xa642588084801f) (w 0x1f24463809900d2 0x2014005880914de 0x7bc00487df101a 0x8cc0a940098086)))) (q (q (q (w 0x4601280fe8017 0x2402483e10316 0x27e406481ec8037 0x6c0f782b50142) (w 0x2600483e10092 0xac450e826f0b4d 0x73c0b68071023e 0x45c11081608037)) (q (w 0x27cc2518a670112 0x6c25f846109d2 0x26c031401b86d6 0x1f1408182b9026a) (w 0x6c52f82990fbe 0x180c004818b14de 0xf9c19389a68037 0x13ac274816b033a))) (q (q (w 0xbe0da850902c6 0x48c2bd81790e29 0xf609d818b0a2a 0x3fc0b084e512e9) (w 0x143403d802f007a 0x1f1415c818b036a 0x6c00487df0fd6 0x762017c60314de)) (q (w 0x1cd40eb804b1476 0xae408180dd04a2 0x97408181a30e2a 0x180c3ef87eb0f8a) (w 0x6c52f802f0532 0x1e8a00dc00914de 0x71422988771206 0x142451983cb055e))))) (q (q (q (q (w 0x3c0f789c501b2 0xcc0fe882a805f 0x88c0ca86a7101e 0x3c260889d07be) (w 0x3e1b281ef0566 0x86c10a808702bd 0x26401c81ce8067 0x28ca01ec03303de)) (q (w 0x36401885090796 0x19ea021c1ef138a 0x9da025c46b02ee 0x1c540e4804b142e) (w 0x1fac3e2825d0346 0x12a02dc7df0fde 0x26c413b808d05fa 0x12c014809e8097))) (q (q (w 0xf4021805b1362 0x26414c802d0066 0x2400d8a6f03de 0x3fc35d8aa08037) (w 0xf84286824109d6 0x940cf40298092 0x3fc21a83af0876 0xf84024815300ba)) (q (w 0x260c580090036 0x6e004818b00a1 0x4bc41082070839 0xac01d8147060e) (w 0xea448f402b83de 0xac01980310422 0x7bc0b88039152e 0x2714045402b8076)))) (q (q (q (w 0xe60f7800f0446 0xc9c10e829511b5 0x271406c808b0ca2 0x1edc01c815f03de) (w 0x3843cd803b0056 0x275404781a71202 0x1c0dd818b095a 0x342015c01b0012)) (q (w 0xe60d3818b03e6 0x1ee2007c02f001d 0x1c0198043036e 0x9c4808039001e) (w 0x6c0c580090056 0xf60e4850e805f 0x69c0078033005e 0xac01380391202))) (q (q (w 0x2600d818b0012 0x24442806102a5 0x2102004c02b0036 0xa62007c41f008e) (w 0x153c09c401b854a 0xb32013c1a700ea 0xae00482190312 0x8443d1818706b5)) (q (w 0x79404b8a59128e 0x1ca2017c0a90b02 0xbc147871500fa 0x4d433b88f7004a) (w 0x62c3ef87ef0fc6 0x71c015804f138a 0x16042b883d5059a 0xae30180090432))))))))) (q (q (q (q (q (q (q (w 0xac00482190655 0x1f7c21180008057 0x1e343f28a5f0c0e 0x42000c02b0fd6) (w 0x62c000804907c2 0x615c82c90c06 0xa2008c57b0181 0x111c1ad40298156)) (q (w 0xae4968a5912f2 0x3fc0b7856d158d 0x5c1b289c715ba 0x86411e89110df6) (w 0x18740c580250c06 0xbe15c861b0b8a 0x1bac0b3863d014d 0xa14194817900fa))) (q (q (w 0xbc06e8715084e 0x1d4c19b861d0af6 0xb9401487df004a 0x151c301818b0572) (w 0x1422017ca5714b6 0x171425486170022 0x219c48c86730be2 0x151c1ba867b0cfa)) (q (w 0x44537825c8023 0xae40158a5b005e 0x297c301802514ae 0x186a000c0010012) (w 0xf2012c61d06da 0x4d4032402f83b6 0xf609d82a48067 0x40c25880cd0269)))) (q (q (q (w 0x26540be81ce8087 0x10c3f184e9042a 0x10e3e282990fde 0x40c2588a390221) (w 0x26140268714808f 0x540e287df0e6a 0x115c275899507c2 0x151c02387e309d2)) (q (w 0x1f1412e80430fd6 0x1fa401e829914de 0x400487ef0fe2 0x2af40e2403d8276) (w 0x7dc54a4043932a 0x11e2c089530c3a 0x6e4aa81030035 0x22ba024c4810ea2))) (q (q (w 0x9ec146828f006e 0xf840218047005a 0x13ac15280f70532 0xde0c584e90502) (w 0x212404682fd0035 0x20a445b869e8037 0x1c9c24d80dd0d5e 0x20343a38073072e)) (q (w 0x1f641f085bb0206 0x10e1ea883b1082 0x1ae42358577007d 0x3435988d70d02) (w 0x1f32006c3e10962 0xf840168293013e 0x115c14c8043001a 0x13a401b84eb054a))))) (q (q (q (q (w 0xc7c53780490036 0x4ec01e81410642 0x3600080090316 0x1c8200dc3370049) (w 0x96411874101ba 0x1ba01bc3c502c9 0xdc453403d80f2 0xa3c06540378b02)) (q (w 0x11e4c383008087 0x1262c0815b02c9 0x12e02484191305 0xf7c2b480a300ad) (w 0xbbc23584e7066e 0x1360e680650132 0xa62025c1cd0095 0x20ec000804b02e6))) (q (q (w 0x12e53787d90012 0x12c05e8023002d 0x100c00085810452 0x1f3404f802a8047) (w 0x4d401687d30292 0xa6432588d10806 0x432486770066 0x3b402440338012)) (q (w 0x10c0e680930097 0x24016801f0532 0x64400b84030002 0x29bc00680230066) (w 0x8cc01b8998803f 0x912011c00900da 0xce0e680490016 0xa640168233065d)))) (q (q (q (w 0x6440c980770066 0x7c01186770c92 0x29bc00680010012 0x1a14254817a803f) (w 0xbbc00e87468047 0x18dc0c880ef01e6 0x210441480230d8a 0x1faa019c093039a)) (q (w 0x3bc02387e30046 0x24c33b86b9009a 0xc2011c06505fa 0x139c1ef85690452) (w 0x19240c880ef133e 0x19404c80330046 0x108c0294023839a 0x374414800f072a))) (q (q (w 0x235449c871908f2 0xe5c02381a90386 0x20ec3f788410fb2 0x7c53780091062) (w 0x1ae432688b70806 0x3e00681910c92 0x12c40a48685106d 0x1f3447480468067)) (q (w 0x37401a40378fc6 0x1f4c3ea87330036 0x181416083308037 0x166c1bc87e50fd6) (w 0x6c17e846b008e 0x3c01980370a3a 0x246433b86b9020a 0x192443388d10da2)))))) (q (q (q (q (q (w 0xb40c8864b0c9a 0x2420180230532 0x7c0008a6f001a 0x27453288dc801f) (w 0x115c1f0805d002e 0x1dc532401b910a 0x221422b801b0936 0x278c00dc64b11a2)) (q (w 0x203402082990206 0x7439c401f8fb2 0x11c07780f305de 0x19402082fd0fbe) (w 0xb4023401d839a 0x43e487df118e 0x6e00d81908047 0xce01f841902a5))) (q (q (w 0x8c2014ca290051 0xf4197871305e2 0x1a0431b819300ee 0xa43e680330d8a) (w 0x3f43e287cf0f12 0x8c00d81010206 0x3c00f801d0532 0x4537800d0012)) (q (w 0x72c069400f8316 0xa643a482ef0037 0x11c077810301e6 0x1fc442487db05fa) (w 0x40068a6f001e 0xfac02c8002801b 0xa92001c325081a 0x38a007c13b0002)))) (q (q (q (w 0x1f8c51885310172 0x9d200ec2990fde 0x85400a803101d2 0x564ca84e908ae) (w 0x83c555815d0d51 0x199c52889df0f7a 0x4f400c86770d66 0x5413b875308d6)) (q (w 0x3c14c8103003a 0x400686070276 0x243f487ef0f1a 0x3e537825d0f8a) (w 0x2fc2548287059d 0xbb431485ef1222 0xd1c306820d10ce 0x272c32582770686))) (q (q (w 0x181c0c883010c6a 0x1fbc3c687e5001a 0x3c12e87c50fd2 0x560048a6f0002) (w 0x3cc177801b0e69 0x1f14000801501de 0x884128400194de 0x219c46880c71222)) (q (w 0x9dc1a3860d041a 0x166c18086350c96 0xa6400e810313c6 0x1f1412e800f0002) (w 0x3430387ef0fd2 0x34300800914de 0x360e6804a8003 0x160405782290421))))) (q (q (q (q (w 0x1a744688aaa801f 0x50c0a780030d52 0x288c1cb818d031e 0xa2c00b4003800e) (w 0x12a422b84e90306 0x12b404784990936 0x288c0c58235072e 0xe2c05d4015800e)) (q (w 0x18dc0cb8077002e 0xec0d380150d66 0x560c584ad011e 0x1c5118a6f0059) (w 0x185c2e281848033 0x23dc2bd88670dc2 0x6e2028a430d3a 0x1bc42cc894d0309))) (q (q (w 0x126c35788d71232 0x6c1ea84e708ae 0xc00c80150832 0x1c5118805072e) (w 0x1f8c3cc8ac9046a 0x38448081090026 0x2084007882510be 0x12b40dc82810332)) (q (w 0x6ec0c580510f6e 0x8c2001c0090002 0xc4428153042a 0x40c58051095a) (w 0x3e14b87868007 0x143415e8031119e 0x69c3dc850f1316 0xf5400d401380a2)))) (q (q (q (w 0x8542a3839709ce 0x11420c80f9023a 0x69c28780dd005e 0x560dc80071446) (w 0x4c00a81e104e9 0x9402881b90072 0x6cc0dd818b0006 0x9c0048001036e)) (q (w 0x40c581b90006 0xbc4118832e8003 0x3e00789fc8007 0x5a009c8e7002d) (w 0x10c00b4019825a 0x6e0038a22802f 0x12b407080910005 0x1be4459803314ee))) (q (q (w 0xb74020805510b6 0xb4c3bd85470eea 0xe00087810efa 0x140400d811b0185) (w 0x23dc46b88b30d0a 0x151c2f886f10df2 0x12c40bd87728037 0x1dc455f801b0952)) (q (w 0x1d943be82d30006 0x79c3bd87810eea 0xb4a001c2dd0002 0x4c065401b8002) (w 0x247403540138042 0x1dd453b84ad0042 0x6402a401d8b02 0x22cc3ba8017001a))))))) (q (q (q (w 0x4c3a581350cfe 0x2c2c08229003a 0x1e0416e80030036 0x2304000821f0002) (w 0x1c3413486e48007 0x186c3a581fb005e 0x151c0088337067a 0x4c015400b8efa)) (q (w 0x24c01487710016 0x1db4001821f05a6 0xb7400081e70ef6 0x5400784528017) (w 0x42c28780291316 0x69c0038051043e 0x43bd80030016 0x23043c040039182))) (q (w 0xe00280030002 0x180c00488c10ed9 0x230402f40078006 0x1400380030012) (w 0xc537876a8007 0x1f0400288c10002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h59 h61 h95 h96 h97 h109 h110 h117
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4101,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z909 82),(R Z1955 u110 110),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z318,(R u32 Z1199 32),(R u34 Z2135 34),Z3619⟩,⟨Z530,(R u32 Z1407 32),(R (R Z2456 u47 47) u64 64),Z3872⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1669 1) 34),(R u117 Z2781 117),Z3979⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,Z2017,(R (R Z3229 u110 110) u128 128)⟩,⟨Z347,Z1247,(R (R Z2217 u111 111) u123 123),Z3686⟩,⟨Z565,(R u61 Z1466 61),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨(R u95 Z764 95),Z1778,Z2897,Z4011⟩⟩,⟨⟨⟨Z175,Z4163,Z175,Z175⟩,(R u82 Z1011 82),Z2051,Z3434⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),Z2252,Z3762⟩,⟨Z621,(R u32 Z1512 32),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R u32 Z791 32),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1107 82),(R u109 Z2091 109),Z3524⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),Z2271,Z3826⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),Z2693,Z3959⟩,⟨(R Z828 u96 96),(R u117 (R u109 Z1892 109) 117),Z3013,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1982 u47 47) u55 55),(R u61 Z3182 61)⟩,⟨Z330,Z1212,(R u98 Z2157 98),Z3637⟩,⟨Z543,Z1424,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3895⟩,⟨(R Z723 u110 110),(R u98 Z1736 98),(R u117 Z2788 117),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z2025,Z3324⟩,⟨Z378,Z1265,Z2223,Z3706⟩,⟨Z590,(R u95 Z1476 95),(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨Z778,Z1782,(R (R Z2910 u119 119) u128 128),Z4016⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,(R (R Z1046 u23 23) u53 53),Z2055,Z3460⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),Z2256,Z3769⟩,⟨Z646,(R u32 Z1516 32),Z2653,Z3939⟩,⟨(R u32 Z796 32),(R u98 Z1836 98),Z2968,Z4038⟩⟩,⟨⟨Z275,(R u82 Z1119 82),(R u109 Z2097 109),Z3575⟩,⟨Z504,Z1369,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3831⟩,⟨Z681,(R u127 (R u95 Z1599 95) 127),(R u117 Z2732 117),(R Z3963 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3071,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4115,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z938 u23 23),(R (R Z2005 u111 111) u119 119),(R u61 Z3187 61)⟩,⟨Z335,Z1224,Z2179,Z3651⟩,⟨Z551,Z1436,(R (R Z2486 u111 111) u128 128),(R Z3900 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z2040,Z3333⟩,⟨Z393,Z1274,Z2229,Z3722⟩,⟨Z613,(R u95 Z1487 95),(R (R Z2619 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨Z782,Z1792,(R u61 Z2919 61),(R Z4022 u23 23)⟩⟩,⟨⟨(R Z191 u66 66),(R u117 Z1059 117),Z2059,Z3467⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),Z2261,Z3787⟩,⟨Z652,Z1534,Z2678,Z3944⟩,⟨Z808,(R u98 Z1841 98),Z2994,Z4043⟩⟩,⟨⟨Z293,(R u95 Z1160 95),Z2106,Z3589⟩,⟨Z513,(R u95 Z1378 95),Z2341,Z3858⟩,⟨Z699,(R u32 (R Z1627 u31 31) 32),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3969⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,Z950,Z2011,(R (R Z3225 u125 125) u128 128)⟩,⟨Z343,(R Z1234 u96 96),(R (R Z2195 u47 47) u59 59),Z3670⟩,⟨Z561,Z1447,(R Z2538 u97 97),Z3906⟩,⟨Z751,Z1764,(R (R Z2880 u55 55) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4155,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),Z2044,Z3359⟩,⟨Z403,Z1283,Z2235,Z3758⟩,⟨Z617,(R u32 Z1501 32),Z2630,Z3928⟩,⟨Z786,(R Z1796 u97 97),Z2948,(R Z4027 u23 23)⟩⟩,⟨⟨(R u1 Z212 1),Z1070,Z2067,Z3495⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2267,Z3800⟩,⟨(R u109 Z659 109),Z1546,Z2682,Z3952⟩,⟨Z816,(R (R Z1877 u45 45) u53 53),Z3001,Z4048⟩⟩,⟨⟨Z302,(R Z1178 u119 119),(R u34 Z2119 34),Z3615⟩,⟨Z522,(R u32 Z1399 32),Z2345,Z3863⟩,⟨Z705,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3974⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4103,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z1958,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R Z321 u23 23),(R u32 Z1200 32),(R u98 Z2145 98),Z3620⟩,⟨Z531,(R u32 Z1412 32),(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨(R Z720 u110 110),(R u34 Z1723 34),(R u117 Z2782 117),Z3980⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z2019,Z3317⟩,⟨Z361,Z1248,(R (R Z2219 u111 111) u123 123),Z3688⟩,⟨Z571,(R Z1468 u31 31),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨(R u95 Z767 95),Z1779,(R (R Z2906 u119 119) u128 128),Z4012⟩⟩,⟨⟨⟨Z176,Z4164,Z176,Z176⟩,(R u82 Z1012 82),Z2052,Z3439⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2253,Z3763⟩,⟨Z630,(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u32 Z793 32),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z4033 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),Z2093,Z3559⟩,⟨Z489,(R (R Z1366 u31 31) u59 59),Z2275,Z3828⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),Z2696,Z3960⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1893 109),Z3015,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R (R Z1983 u47 47) u55 55),(R u61 Z3183 61)⟩,⟨Z331,Z1214,(R u98 Z2163 98),Z3639⟩,⟨Z545,Z1428,(R (R Z2483 u110 110) u111 111),Z3896⟩,⟨Z724,(R u98 Z1737 98),(R u117 Z2789 117),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),Z2028,Z3325⟩,⟨Z383,Z1267,Z2224,Z3716⟩,⟨Z608,Z1481,Z2594,Z3918⟩,⟨Z779,Z1789,Z2912,(R Z4017 u23 23)⟩⟩,⟨⟨Z186,(R u117 Z1053 117),Z2056,Z3463⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2257,Z3773⟩,⟨(R u109 Z648 109),Z1525,Z2654,Z3940⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2977,Z4039⟩⟩,⟨⟨Z283,(R u82 Z1120 82),Z2100,Z3577⟩,⟨(R Z509 u66 66),Z1370,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3832⟩,⟨Z692,(R (R u95 Z1600 95) u96 96),(R u117 Z2733 117),Z3964⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,(R Z940 u23 23),(R (R Z2008 u111 111) u119 119),(R Z3203 u64 64)⟩,⟨Z336,Z1227,Z2185,Z3661⟩,⟨Z556,Z1440,Z2488,Z3901⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z2805,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z2041,Z3335⟩,⟨Z400,Z1277,Z2230,Z3724⟩,⟨Z614,Z1490,(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u32 Z783 32),(R Z1793 u97 97),(R u61 Z2931 61),(R Z4023 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),(R u117 Z1064 117),Z2060,Z3488⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),Z2262,Z3789⟩,⟨(R u109 Z653 109),Z1535,Z2679,Z3945⟩,⟨Z810,Z1850,Z2995,Z4044⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1166 95),(R u109 Z2109 109),Z3602⟩,⟨Z518,(R Z1391 u123 123),Z2342,Z3860⟩,⟨Z700,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3970⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),Z3111,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4121,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,Z2013,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z344,Z1235,(R (R Z2196 u47 47) u59 59),Z3680⟩,⟨Z562,Z1453,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z752,Z1769,(R (R Z2881 u55 55) u64 64),Z4000⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R u82 Z1008 82),Z2045,Z3388⟩,⟨Z404,Z1285,Z2240,Z3759⟩,⟨Z618,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨(R u32 Z787 32),Z1799,Z2958,(R Z4028 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1082 18),Z2068,Z3496⟩,⟨Z455,(R u82 Z1334 82),Z2268,Z3813⟩,⟨(R u109 Z660 109),(R Z1547 u96 96),Z2690,Z3954⟩,⟨Z818,(R u109 Z1880 109),Z3003,Z4049⟩⟩,⟨⟨Z304,Z1182,(R u34 Z2122 34),Z3616⟩,⟨Z524,(R u32 Z1400 32),(R Z2354 u45 45),Z3864⟩,⟨Z709,(R u34 (R u1 Z1663 1) 34),Z2753,Z3975⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R Z3121 u123 123),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4105,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R (R Z1979 u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨Z328,(R u32 Z1202 32),(R u98 Z2151 98),Z3632⟩,⟨Z539,(R u32 Z1413 32),(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨(R Z721 u110 110),(R u34 (R Z1729 u2 2) 34),(R u117 Z2783 117),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,Z964,Z2020,Z3318⟩,⟨Z372,Z1251,(R (R Z2221 u111 111) u123 123),Z3697⟩,⟨Z574,(R u95 Z1474 95),(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨(R Z772 u111 111),Z1780,(R (R Z2907 u119 119) u128 128),Z4013⟩⟩,⟨⟨⟨Z177,Z4165,Z177,Z177⟩,Z1021,Z2053,Z3445⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2254,Z3764⟩,⟨Z632,(R u32 Z1514 32),Z2647,Z3937⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),Z2965,Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),Z2094,Z3560⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R u109 Z2320 109),Z3829⟩,⟨Z677,(R u127 (R u95 Z1597 95) 127),Z2697,Z3961⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1894 117),Z3016,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,Z926,(R (R Z1984 u47 47) u55 55),(R u61 Z3184 61)⟩,⟨Z332,Z1215,(R Z2166 u110 110),Z3641⟩,⟨Z546,Z1429,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3897⟩,⟨Z725,(R u98 Z1739 98),Z2793,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),Z2031,Z3327⟩,⟨Z386,Z1268,Z2226,Z3719⟩,⟨Z609,(R u95 Z1484 95),Z2604,Z3919⟩,⟨(R u32 Z780 32),Z1790,(R u61 Z2917 61),(R Z4018 u23 23)⟩⟩,⟨⟨Z187,Z1057,Z2057,Z3464⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),Z2258,Z3774⟩,⟨Z650,Z1532,Z2671,Z3942⟩,⟨Z805,(R u98 Z1838 98),Z2990,Z4041⟩⟩,⟨⟨Z287,(R u82 Z1121 82),(R u109 Z2102 109),Z3578⟩,⟨(R Z510 u66 66),(R u95 Z1372 95),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3849⟩,⟨Z695,(R u32 Z1617 32),(R u117 Z2736 117),Z3965⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,Z948,(R (R Z2009 u111 111) u119 119),Z3221⟩,⟨Z341,(R Z1229 u96 96),(R (R Z2191 u47 47) u59 59),Z3665⟩,⟨Z558,(R Z1441 u96 96),(R Z2513 u53 53),Z3902⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z2859,Z3995⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R u82 Z999 82),Z2042,Z3337⟩,⟨Z401,Z1280,Z2231,Z3745⟩,⟨Z615,(R Z1498 u125 125),Z2623,Z3924⟩,⟨Z784,(R Z1794 u97 97),Z2946,(R Z4025 u23 23)⟩⟩,⟨⟨(R u1 Z206 1),(R u117 Z1065 117),Z2063,Z3489⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2265,Z3791⟩,⟨(R u109 Z654 109),Z1536,Z2680,Z3947⟩,⟨Z812,Z1852,Z2997,Z4046⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1169 95),(R Z2114 u97 97),Z3613⟩,⟨Z519,Z1394,Z2343,Z3861⟩,⟨Z702,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3972⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,Z2014,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z345,Z1236,Z2198,Z3683⟩,⟨Z563,(R u61 Z1454 61),(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨(R u95 Z753 95),Z1770,(R (R Z2883 u55 55) u64 64),Z4005⟩⟩,⟨⟨⟨Z173,Z4157,Z173,Z173⟩,(R u82 Z1009 82),Z2046,Z3399⟩,⟨Z405,Z1286,Z2242,Z3760⟩,⟨Z619,(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z4030 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1089 18),Z2080,Z3505⟩,⟨(R Z483 u2 2),Z1341,Z2269,Z3817⟩,⟨(R u109 Z663 109),(R Z1548 u96 96),Z2691,Z3957⟩,⟨Z821,(R u117 Z1881 117),Z3004,Z4051⟩⟩,⟨⟨Z309,(R u32 Z1196 32),(R u34 Z2125 34),Z3617⟩,⟨Z525,(R u32 Z1401 32),Z2435,Z3866⟩,⟨Z711,(R u34 (R u1 Z1666 1) 34),Z2767,Z3977⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R Z1980 u47 47),Z3177⟩,⟨Z329,Z1211,(R u98 Z2152 98),Z3635⟩,⟨Z542,Z1423,(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨(R Z722 u110 110),(R u98 Z1735 98),(R u117 Z2787 117),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,Z2021,Z3321⟩,⟨Z377,Z1260,(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨Z588,(R u95 Z1475 95),(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z777,Z1781,(R (R Z2909 u119 119) u128 128),Z4014⟩⟩,⟨⟨⟨Z184,Z4166,Z184,Z184⟩,Z1023,Z2054,Z3452⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2255,Z3765⟩,⟨(R Z643 u45 45),(R u32 Z1515 32),Z2652,Z3938⟩,⟨Z795,(R u98 Z1829 98),Z2966,Z4036⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1115 82),(R u109 Z2096 109),Z3572⟩,⟨Z498,(R u95 Z1368 95),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3830⟩,⟨Z679,(R u127 (R u95 Z1598 95) 127),Z2699,Z3962⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 (R u109 Z1898 109) 117),Z3017,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,Z1985,(R u61 Z3185 61)⟩,⟨Z333,Z1218,Z2170,Z3642⟩,⟨Z547,Z1430,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3899⟩,⟨Z726,(R u98 Z1740 98),Z2794,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),Z2039,Z3328⟩,⟨Z388,Z1271,Z2228,Z3721⟩,⟨Z612,(R u95 Z1485 95),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨Z781,Z1791,(R u61 Z2918 61),(R Z4020 u23 23)⟩⟩,⟨⟨(R Z190 u66 66),(R u117 Z1058 117),Z2058,Z3465⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2259,Z3784⟩,⟨(R u109 Z651 109),Z1533,Z2673,(R Z3943 u23 23)⟩,⟨Z807,(R u98 Z1839 98),Z2992,Z4042⟩⟩,⟨⟨Z288,(R u95 Z1157 95),(R u109 Z2103 109),Z3579⟩,⟨Z512,(R u95 Z1373 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3854⟩,⟨Z698,(R u32 Z1623 32),(R u117 Z2745 117),Z3967⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,(R (R Z2010 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z342,(R Z1230 u96 96),(R (R Z2193 u47 47) u59 59),Z3668⟩,⟨Z559,(R Z1442 u96 96),(R u117 Z2525 117),Z3904⟩,⟨(R (R Z750 u31 31) u47 47),Z1763,Z2878,Z3996⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4154,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),Z2043,Z3339⟩,⟨Z402,Z1282,Z2233,Z3756⟩,⟨Z616,Z1500,Z2624,Z3926⟩,⟨(R u32 Z785 32),(R Z1795 u97 97),Z2947,(R Z4026 u23 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u117 Z1069 117),Z2064,Z3493⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2266,Z3794⟩,⟨(R u109 Z657 109),Z1545,Z2681,Z3950⟩,⟨Z814,Z1856,Z2998,Z4047⟩⟩,⟨⟨Z300,(R u95 Z1172 95),Z2117,Z3614⟩,⟨Z521,(R u32 Z1395 32),Z2344,Z3862⟩,⟨Z703,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u117 Z2751 117) u125 125),Z3973⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,Z2016,(R (R Z3228 u110 110) u125 125)⟩,⟨Z346,Z1239,Z2211,Z3684⟩,⟨Z564,(R u61 Z1457 61),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨(R u95 Z762 95),Z1777,(R (R Z2884 u55 55) u64 64),Z4009⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,(R u82 Z1010 82),Z2047,Z3412⟩,⟨Z406,Z1287,Z2250,Z3761⟩,⟨Z620,(R u32 Z1504 32),(R Z2643 u119 119),Z3933⟩,⟨Z790,(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1103 82),(R Z2089 u45 45),Z3506⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),Z2270,Z3823⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1592 95) 127),Z2692,Z3958⟩,⟨(R Z824 u96 96),(R u117 (R u109 Z1886 109) 117),Z3010,Z4053⟩⟩,⟨⟨Z315,(R u32 Z1197 32),(R u34 Z2128 34),Z3618⟩,⟨Z529,Z1404,Z2448,Z3868⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R Z2778 u53 53),Z3978⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R u63 (R u61 Z3125 61) 63),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
