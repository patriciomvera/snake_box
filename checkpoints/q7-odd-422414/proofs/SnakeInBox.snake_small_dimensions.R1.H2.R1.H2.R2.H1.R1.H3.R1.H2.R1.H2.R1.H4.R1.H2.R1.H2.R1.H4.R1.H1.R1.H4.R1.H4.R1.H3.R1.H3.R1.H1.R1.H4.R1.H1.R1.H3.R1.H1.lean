import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568013 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4501284810151336230954) (lf 6376054863) (lf 10201096216)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 4501501009324950700074) (lf 16241279030)) (node (lf 1482925) (lf 62128917192777) (lf 68727597867061) (lf 15436914790)) (node (lf 96768768655502) (lf 118211594469526) (lf 3162371) (lf 96768768655502))) (node (node (lf 1663131) (lf 8389107765) (lf 1859683) (lf 10469531676)) (node (lf 3394471143134332141580) (lf 120410416455883) (lf 68727060930605) (lf 14362001475)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 7986667575) (lf 133056611369066)) (node (lf 132503030849681) (lf 136904298930391) (lf 3227973) (lf 132503030849681))) (node (node (lf 113811198713999) (lf 34088887451680) (lf 2007269) (lf 14630469667)) (node (lf 10738679950) (lf 14027432139) (lf 7449731119) (lf 131955220676686)) (node (lf 129204361732267) (lf 119861130461395) (lf 1121530463204868280) (lf 129204361732267)) (node (lf 12416622771) (lf 4501428942383386017818) (lf 3342691) (lf 12416622771))) (node (node (lf 116560313385109) (lf 1876181) (lf 66528037642343) (lf 126455514972206)) (node (lf 10805780625) (lf 4058707078016750108686) (lf 63228563054643) (lf 15369715802)) (node (lf 12684992653) (lf 14832803989) (lf 563017030879117372) (lf 12684992653)) (node (lf 1515577) (lf 123709890977997) (lf 9664225296) (lf 1515577)))) (node (node (node (lf 4764852231) (lf 103916399648939) (lf 436900847076180048) (lf 123155503644696)) (node (lf 1286299) (lf 15638012103) (lf 130307900334251) (lf 113262180548666)) (node (lf 1368103) (lf 132505178595533) (lf 134706483601589) (lf 16241279077)) (node (lf 3288719401) (lf 53332287348809) (lf 3350935) (lf 3288719401))) (node (node (lf 13758505101) (lf 103916399599773) (lf 106994141370980030466244642) (lf 123155772080156)) (node (lf 121506840682637) (lf 14698520779) (lf 1080994218402152652) (lf 15704342595)) (node (lf 12416589993) (lf 1728595) (lf 66528440393785) (lf 136355548954736)) (node (lf 1466419) (lf 136903762043033) (lf 3342663) (lf 1466419))) (node (node (lf 13892968591) (lf 581699) (lf 4353927054535982596134) (lf 16241279011)) (node (lf 2214830105) (lf 15906513101) (lf 62129856716849) (lf 119861129461846)) (node (lf 129205167055019) (lf 1744981) (lf 8389615675) (lf 129205167055019)) (node (lf 12685090997) (lf 120960977617050) (lf 3211631) (lf 12685090997))) (node (node (lf 47832446984199) (lf 56630151028807) (lf 136905372803303) (lf 136351119769646)) (node (lf 123705863938201) (lf 114363102478534) (lf 4501537041969656250418) (lf 133055537627226)) (node (lf 26941189349415) (lf 65426915254343) (lf 1007679) (lf 26941189349415)) (node (lf 8120639543) (lf 123709890928797) (lf 123154966773776) (lf 8120639543)))) (node (node (node (lf 1171597) (lf 103366643761306) (lf 15101305049) (lf 131951596797976)) (node (lf 14698127515) (lf 15638143177) (lf 129758144512170) (lf 15369453626)) (node (lf 127005338443943) (lf 114912858284177) (lf 8121147495) (lf 1015909)) (node (lf 3288702993) (lf 66526426882073) (lf 3326245) (lf 3288702993))) (node (node (lf 1171471) (lf 516143) (lf 133056612303075) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 15772278987) (lf 7584211047) (lf 1015875)) (node (lf 1400875) (lf 50033618214931) (lf 66527500640313) (lf 16644014200)) (node (lf 63225878470707) (lf 8265118743802991411352) (lf 3293515) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 630857) (lf 128108608643239) (lf 102266258800686)) (node (lf 6509830173) (lf 15906480269) (lf 132507057660081) (lf 126458199326806)) (node (lf 4094009387) (lf 5973385237) (lf 8255266907) (lf 4094009387)) (node (lf 31339772796951) (lf 1810525) (lf 3342711) (lf 31339772796951))) (node (node (lf 101715094462613) (lf 118211393167559) (lf 136904835915945) (lf 13825065014)) (node (lf 319523) (lf 1712209) (lf 134156727894226) (lf 15369764960)) (node (lf 4058562945784431853606) (lf 4353854987594686316566) (lf 909407) (lf 4058562945784431853606)) (node (lf 8120639513) (lf 1008927827197264028) (lf 131951059927056) (lf 8120639513)))) (node (node (node (lf 1269903) (lf 4094124061) (lf 123709622460577) (lf 10469269532)) (node (lf 14698373275) (lf 58829174317131) (lf 68727060930667) (lf 133053390143546)) (node (lf 3288670247) (lf 132506252353741) (lf 7986896983) (lf 133056342933606)) (node (lf 97318524526737) (lf 123709622509781) (lf 3162419) (lf 97318524526737))) (node (node (lf 11745239183) (lf 4094107681) (lf 958565) (lf 10469998620)) (node (lf 10805764239) (lf 5436448843) (lf 7449960527) (lf 13825253454)) (node (lf 10994736874783114616866) (lf 120410953392339) (lf 545000433077911608) (lf 10994736874783114616866)) (node (lf 16241819827) (lf 52233044189259) (lf 3318163) (lf 16241819827))) (node (node (lf 5570256915) (lf 1745097) (lf 127558852821158) (lf 119858445107246)) (node (lf 6509830161) (lf 61028331806791) (lf 1085497268139327664) (lf 136353804124246)) (node (lf 12684992683) (lf 14295916693) (lf 68727732019261) (lf 12684992683)) (node (lf 4353710855362368127014) (lf 68725987057749) (lf 85771570872336) (lf 4353710855362368127014))) (node (node (lf 119307280507017) (lf 117661570236615) (lf 1925227) (lf 1876022)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 2007157) (lf 133055940280416)) (node (lf 97318524510375) (lf 118211661586583) (lf 2040049) (lf 97318524510375)) (node (lf 136351858458792) (lf 6510338135) (lf 85772107743256) (lf 136351858458792))))) (node (node (node (node (lf 1006706695) (lf 4501284810151336230938) (lf 1843297) (lf 113259898847256)) (node (lf 1269787) (lf 3837319128084159971336) (lf 4501501009324950503466) (lf 16643981366)) (node (lf 1876141) (lf 53331750363153) (lf 112434528969722038816768052) (lf 15705350250)) (node (lf 96218677297294) (lf 1777753) (lf 3187075) (lf 96218677297294))) (node (node (lf 1663147) (lf 8389107757) (lf 63229100089443) (lf 113260167282716)) (node (lf 121506840682651) (lf 129206509478091) (lf 110016382146554406048989228) (lf 14630469699)) (node (lf 12416524455) (lf 8855446076609906966672) (lf 113038991888536552793096246) (lf 136355146301546)) (node (lf 132503030833297) (lf 123709622509721) (lf 3260741) (lf 132503030833297))) (node (node (lf 1433743) (lf 34088887386144) (lf 1892455) (lf 15435874339)) (node (lf 10738647182) (lf 14832738507) (lf 110620845065368920025317422) (lf 133054732320846)) (node (lf 12550774955) (lf 133055269994707) (lf 8389615731) (lf 12550774955)) (node (lf 12685058227) (lf 121510733439179) (lf 3211625) (lf 12685058227))) (node (node (lf 116560313417877) (lf 125358554317000) (lf 66527500755017) (lf 128654538260526)) (node (lf 15100813465) (lf 114912858300615) (lf 4501537042520553046098) (lf 126458467762266)) (node (lf 15906349229) (lf 16443416725) (lf 1007735) (lf 15906349229)) (node (lf 3825655861) (lf 123709890977949) (lf 113259361976336) (lf 3825655861)))) (node (node (node (lf 2617434119) (lf 102816351084699) (lf 436900847076180000) (lf 15369175064)) (node (lf 12550643867) (lf 13490512009) (lf 130307900137643) (lf 117660227125306)) (node (lf 30239724199943) (lf 114912858316945) (lf 1103514964915290292) (lf 16242221170)) (node (lf 3288719377) (lf 66526963769431) (lf 3293455) (lf 3288719377))) (node (node (lf 13758603405) (lf 103915929829532) (lf 133606435250403) (lf 10469810204)) (node (lf 121508719763613) (lf 15772262603) (lf 1080994218402152620) (lf 16107044931)) (node (lf 15637815465) (lf 50033618231379) (lf 66528440164409) (lf 16107143280)) (node (lf 32439284441139) (lf 123709622493337) (lf 3162443) (lf 32439284441139))) (node (node (lf 1187857) (lf 614467) (lf 4353927054535982366758) (lf 16643981347)) (node (lf 53328528777241) (lf 14027432077) (lf 62129722695729) (lf 123159664394326)) (node (lf 15772016811) (lf 6241820755) (lf 8255332459) (lf 15772016811)) (node (lf 12416622741) (lf 120960977551514) (lf 3285391) (lf 12416622741))) (node (node (lf 14429659287) (lf 56630687948871) (lf 132506789404873) (lf 11677958190)) (node (lf 123705863938193) (lf 114363102478478) (lf 134706483716307) (lf 136354072559706)) (node (lf 26941189349391) (lf 4353854988144777773126) (lf 974959) (lf 26941189349391)) (node (lf 66524279136281) (lf 123709890863261) (lf 15369109520) (lf 66524279136281)))) (node (node (node (lf 1269901) (lf 102816283967642) (lf 15101305041) (lf 133051108442136)) (node (lf 120409073885339) (lf 14564270217) (lf 129758144315562) (lf 126456320278586)) (node (lf 11678318759) (lf 132506252353743) (lf 8121147479) (lf 1876092)) (node (lf 7583703085) (lf 66526963769429) (lf 3260711) (lf 7583703085))) (node (node (lf 43433863553039) (lf 4228341815) (lf 827491) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 15772377291) (lf 7584211023) (lf 117661569302606)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 545000433883349080) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 9150593986187843141784) (lf 3162451) (lf 92487031301390908245950482))) (node (node (lf 7674566190327676371080) (lf 696393) (lf 128108608413863) (lf 11677491246)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 16175145169) (lf 128657222615126)) (node (lf 3288702989) (lf 14564368595) (lf 8255266875) (lf 3288702989)) (node (lf 31339772698647) (lf 68725987057755) (lf 3187075) (lf 31339772698647))) (node (node (lf 101715631349911) (lf 127007486189767) (lf 8855486620552901755048) (lf 14362001462)) (node (lf 352291) (lf 53331750412365) (lf 134156727894194) (lf 126458870415456)) (node (lf 4058562945784431853582) (lf 119311441748167) (lf 909375) (lf 4058562945784431853582)) (node (lf 136901614280857) (lf 995415378645057692) (lf 133050571571216) (lf 136901614280857)))) (node (node (node (lf 1400975) (lf 8389107771) (lf 15101272225) (lf 95667980976156)) (node (lf 14698373275) (lf 58829979639883) (lf 68726792478797) (lf 136351925076026)) (node (lf 2751782921) (lf 123709085556881) (lf 7986896951) (lf 136354877866086)) (node (lf 132503030849709) (lf 136903762043093) (lf 3350935) (lf 132503030849709))) (node (node (lf 13892722831) (lf 3825606689) (lf 1876195) (lf 11677319203)) (node (lf 87971266216078) (lf 6241755211) (lf 7449960495) (lf 15369617486)) (node (lf 10994736881380184383522) (lf 133605092925651) (lf 16712114409) (lf 10994736881380184383522)) (node (lf 3825639475) (lf 4501428942933745877066) (lf 3162467) (lf 3825639475))) (node (node (lf 5570453523) (lf 1876169) (lf 127558852591782) (lf 123156980039726)) (node (lf 10805813401) (lf 4058707078566841499718) (lf 1990771) (lf 14362312790)) (node (lf 15906218155) (lf 14832836821) (lf 563017031416119388) (lf 15906218155)) (node (lf 4353710855362368126998) (lf 68725987057741) (lf 95667175669776) (lf 4353710855362368126998))) (node (node (lf 7969714099905612644488) (lf 126457663258823) (lf 61030211084387) (lf 15435874358)) (node (lf 1417385) (lf 53331750412305) (lf 68727597867123) (lf 136354475212896)) (node (lf 97318524477583) (lf 118761685926086) (lf 2040033) (lf 97318524477583)) (node (lf 1531963) (lf 6510338127) (lf 95667712540696) (lf 1531963))))) (node (node (node (node (lf 1543626759) (lf 4501284810151336165402) (lf 53332555800657) (lf 117657945423896)) (node (lf 50031738724379) (lf 14027399367) (lf 4501501008774590709802) (lf 1015862)) (node (lf 1876149) (lf 62128917192721) (lf 136905641320661) (lf 16107044965)) (node (lf 1450033) (lf 53332287348821) (lf 3293443) (lf 1450033))) (node (node (lf 909820593553129612) (lf 8389107741) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 121508719730843) (lf 13893214411) (lf 132507057873101) (lf 15033172035)) (node (lf 11342766217) (lf 8855446076609906933904) (lf 2039929) (lf 15704490090)) (node (lf 132503030800529) (lf 136903762043081) (lf 3293509) (lf 132503030800529))) (node (node (lf 1695887) (lf 34088618950688) (lf 61029942616163) (lf 15704342563)) (node (lf 10335993998) (lf 15906480331) (lf 1974385) (lf 136353267253326)) (node (lf 129205167038635) (lf 133055538430163) (lf 8389615723) (lf 129205167038635)) (node (lf 12148170901) (lf 121510733439131) (lf 3244397) (lf 12148170901))) (node (node (lf 1237015) (lf 1630279) (lf 66527500754985) (lf 131953073193006)) (node (lf 15100813457) (lf 114912858300559) (lf 4501537042520553046066) (lf 128657491050586)) (node (lf 15906218125) (lf 9003002018649834406036) (lf 1007727) (lf 15906218125)) (node (lf 3825655849) (lf 121510733455517) (lf 117657408552976) (lf 3825655849)))) (node (node (node (lf 110511187435657) (lf 103366643826858) (lf 436900847076114464) (lf 126454038577176)) (node (lf 14698127515) (lf 14564335817) (lf 129207851638955) (lf 119859250413626)) (node (lf 56628540203047) (lf 123709085573321) (lf 1117027413064843444) (lf 16643981413)) (node (lf 7583703087) (lf 53332287348761) (lf 3178789) (lf 7583703087))) (node (node (lf 95118293082253) (lf 516155) (lf 128658297356515) (lf 15369207836)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 1080994217999302828) (lf 16241279043)) (node (lf 12416524425) (lf 63227757764691) (lf 66528306077785) (lf 136355683172466)) (node (lf 63225878454323) (lf 123709622395033) (lf 3195211) (lf 63225878454323))) (node (node (lf 44532435656719) (lf 680003) (lf 4353927053985891008550) (lf 1015843)) (node (lf 2214830097) (lf 15906611405) (lf 16175177937) (lf 14362124374)) (node (lf 15772115115) (lf 6241853525) (lf 8255332443) (lf 15772115115)) (node (lf 12685058197) (lf 990912328639266970) (lf 3342709) (lf 12685058197))) (node (node (lf 14362542231) (lf 47834057990151) (lf 132506789404841) (lf 12482723894)) (node (lf 123705863905425) (lf 114363102445710) (lf 134706483716275) (lf 14630748250)) (node (lf 61026184060967) (lf 4353854988144777773078) (lf 974943) (lf 61026184060967)) (node (lf 8120639541) (lf 1008927827197329612) (lf 126453501706256) (lf 8120639541)))) (node (node (node (lf 1400973) (lf 1548349) (lf 123709890896033) (lf 136349643374616)) (node (lf 1532059) (lf 15638012041) (lf 129207784521898) (lf 128655343566906)) (node (lf 15436415143) (lf 123709085573265) (lf 8121147447) (lf 128658296356966)) (node (lf 7583703081) (lf 66526963769417) (lf 3162411) (lf 7583703081))) (node (node (lf 1215997189231337478) (lf 4228341807) (lf 860261) (lf 133051376877596)) (node (lf 10805797015) (lf 1053962173398221003) (lf 7584210991) (lf 119860592590926)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 545000433883349048) (lf 58827831894059)) (node (lf 133603213615283) (lf 9150593986187708924056) (lf 3277139) (lf 133603213615283))) (node (node (lf 5570224147) (lf 11953940565911115726914) (lf 127008828350631) (lf 113261375242286)) (node (lf 53328528744465) (lf 1695823) (lf 132506789224625) (lf 131955757547606)) (node (lf 7315267629) (lf 14832804051) (lf 8255135803) (lf 7315267629)) (node (lf 65424767508519) (lf 53332555816989) (lf 3219847) (lf 65424767508519))) (node (node (lf 119307817394327) (lf 127008023060679) (lf 9150634525732254580904) (lf 14630469686)) (node (lf 417827) (lf 53331750412361) (lf 134156727763122) (lf 128657893703776)) (node (lf 4058562945784431820814) (lf 119311441748119) (lf 778303) (lf 4058562945784431820814)) (node (lf 136901614182553) (lf 1008927826794610844) (lf 136349106503696) (lf 136901614182553)))) (node (node (node (lf 1663119) (lf 68723570860085) (lf 15101206689) (lf 10469425180)) (node (lf 1286173) (lf 12175328513094859710530) (lf 68726792478765) (lf 12483264570)) (node (lf 3825606697) (lf 132506252353737) (lf 7986798679) (lf 15436054630)) (node (lf 97318524493969) (lf 119311441764505) (lf 3178821) (lf 97318524493969))) (node (node (lf 11745239183) (lf 279256166004293664) (lf 1908965) (lf 13825064995)) (node (lf 87971266216078) (lf 6241787981) (lf 7449927759) (lf 126457662455886)) (node (lf 102816082665643) (lf 133605361361107) (lf 16712114393) (lf 102816082665643)) (node (lf 3825639445) (lf 4501428942933745877018) (lf 3228003) (lf 3825639445))) (node (node (lf 99516339658901) (lf 1745101) (lf 127008761233574) (lf 11677769774)) (node (lf 10805813393) (lf 4058707078566841499662) (lf 65428794531939) (lf 123159932829786)) (node (lf 12685025453) (lf 16443449557) (lf 563017031416119356) (lf 12685025453)) (node (lf 4353710855362368028694) (lf 68725987057693) (lf 9664118800) (lf 4353710855362368028694))) (node (node (lf 7969822190145161576596) (lf 126458200129735) (lf 61030211084363) (lf 15704342582)) (node (lf 1482921) (lf 62127843434513) (lf 68727329415253) (lf 15033401440)) (node (lf 96768768688294) (lf 118761685926038) (lf 1974497) (lf 96768768688294)) (node (lf 67624059232307) (lf 6376087639) (lf 10200989720) (lf 67624059232307))))) (node (node (node (node (lf 2617368583) (lf 4501284809600976371738) (lf 53332555800609) (lf 119856968712216)) (node (lf 50031738707987) (lf 14564270279) (lf 130307900334283) (lf 12482797626)) (node (lf 125356406571176) (lf 123709085573325) (lf 136905641320629) (lf 16108003440)) (node (lf 3288719405) (lf 66526426882133) (lf 3326211) (lf 3288719405))) (node (node (lf 10537279629) (lf 103916399665309) (lf 106994141352965631956762658) (lf 119857237147676)) (node (lf 103914654638221) (lf 129207314784459) (lf 132507057873069) (lf 15435874371)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 66528440393817) (lf 133057014022256)) (node (lf 1080961228892078224) (lf 119311441666201) (lf 3342661) (lf 1080961228892078224))) (node (node (lf 13892968591) (lf 32989107322912) (lf 4353927054535982596166) (lf 16107044899)) (node (lf 1318945) (lf 14832771277) (lf 62129856946225) (lf 13825441870)) (node (lf 12550791339) (lf 133055538446547) (lf 8389615707) (lf 12550791339)) (node (lf 16443154611) (lf 120960977617098) (lf 3309933) (lf 16443154611))) (node (node (lf 47832447000599) (lf 47834058006599) (lf 108807456308923179341512744) (lf 133052584837166)) (node (lf 88521223381137) (lf 114912858267791) (lf 4501537042520552914994) (lf 131956025983066)) (node (lf 1433647) (lf 1761367) (lf 1007711) (lf 1433647)) (node (lf 3825655833) (lf 121510733389981) (lf 119856431841296) (lf 3825655833)))) (node (node (node (lf 109962438246537) (lf 103366643826842) (lf 436900846807679008) (lf 128653061865496)) (node (lf 12550643867) (lf 15638077641) (lf 129758144512202) (lf 123157785346106)) (node (lf 88858040197222780681601030) (lf 132505178595529) (lf 8121147507) (lf 16644874360)) (node (lf 62125695688721) (lf 66526426882121) (lf 3309861) (lf 62125695688721))) (node (node (lf 918828892453732493) (lf 516151) (lf 133056343867619) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 14698537163) (lf 7584211051) (lf 16643981379)) (node (lf 15637749897) (lf 63228026216531) (lf 66528305946681) (lf 16241361010)) (node (lf 32439284424723) (lf 9150593986187843240136) (lf 3244363) (lf 32439284424723))) (node (node (lf 114910844690577) (lf 811075) (lf 128108608643271) (lf 11677384750)) (node (lf 53328528777233) (lf 14832738445) (lf 16175177905) (lf 15369683030)) (node (lf 1417261) (lf 7852466261) (lf 8255332411) (lf 1417261)) (node (lf 16443220149) (lf 120410617757850) (lf 3252619) (lf 16443220149))) (node (node (lf 1253401) (lf 98531217821732469624815622) (lf 136904835915977) (lf 548918)) (node (lf 1008894837687255184) (lf 113813011087502) (lf 133605898215603) (lf 15033213024)) (node (lf 25841409253391) (lf 4353854988144777674774) (lf 974911) (lf 25841409253391)) (node (lf 8120639529) (lf 1008927827197329564) (lf 128652524994576) (lf 8120639529)))) (node (node (node (lf 1663117) (lf 4094124085) (lf 15101304993) (lf 10201563160)) (node (lf 1794203) (lf 1663051) (lf 1941613) (lf 131953878499386)) (node (lf 1384489) (lf 132505178595473) (lf 7986896999) (lf 131956831289446)) (node (lf 7583703057) (lf 66526963769369) (lf 3326251) (lf 7583703057))) (node (node (lf 1187983) (lf 4228309039) (lf 893029) (lf 136349911810076)) (node (lf 10805797007) (lf 1679437) (lf 7449960551) (lf 123159127523406)) (node (lf 10994520702001000833058) (lf 102158438020455122562727954) (lf 545000433883217976) (lf 10994520702001000833058)) (node (lf 12483723443) (lf 1794139) (lf 3342675) (lf 12483723443))) (node (node (lf 3422773267) (lf 1679561) (lf 127558852821190) (lf 117659421818926)) (node (lf 6509830169) (lf 44535523139655) (lf 16174948529) (lf 133055269191766)) (node (lf 7315365933) (lf 16443416787) (lf 68727732084797) (lf 7315365933)) (node (lf 65424633258023) (lf 68725718605853) (lf 83572547584016) (lf 65424633258023))) (node (node (lf 101715094462601) (lf 127008023109831) (lf 9150666052578913616040) (lf 15033172022)) (node (lf 811043) (lf 62127843434569) (lf 133605831098546) (lf 131956428636256)) (node (lf 4058562945234340462606) (lf 119311441649815) (lf 549504033107984446) (lf 4058562945234340462606)) (node (lf 101716906541208) (lf 6510338139) (lf 9664692240) (lf 101716906541208)))) (node (node (node (lf 1400987) (lf 68723570860061) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 3394471143134332141588) (lf 12175328519691929477186) (lf 68727060930637) (lf 13825065027)) (node (lf 7046897705) (lf 123709085524113) (lf 7986798647) (lf 131957099724906)) (node (lf 132503030849705) (lf 123709622509769) (lf 3195205) (lf 132503030849705))) (node (node (lf 13892722831) (lf 34088887451696) (lf 1941733) (lf 14362001443)) (node (lf 10738679958) (lf 5436448781) (lf 7449927727) (lf 128656685744206)) (node (lf 11745468587) (lf 133605361377491) (lf 16712016089) (lf 11745468587)) (node (lf 7852204085) (lf 4501428942933745811482) (lf 3309923) (lf 7852204085))) (node (node (lf 117108525703317) (lf 1876173) (lf 1908841) (lf 15369355310)) (node (lf 15100813469) (lf 4058707078566841466894) (lf 65428660183091) (lf 14630559834)) (node (lf 15906250925) (lf 16443482325) (lf 563017031415988284) (lf 15906250925)) (node (lf 4353710854812276670486) (lf 123709890978005) (lf 102264245534736) (lf 4353710854812276670486))) (node (node (lf 7969822190145161576584) (lf 1646665) (lf 4501501009324950700106) (lf 16107044918)) (node (lf 1876137) (lf 53331750395921) (lf 68727597867093) (lf 15435874405)) (node (lf 96768768688270) (lf 118761685827734) (lf 16644964576) (lf 96768768688270)) (node (lf 32439015923739) (lf 6376087631) (lf 102264782405656) (lf 32439015923739))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176a399c33f06f5 0xb6a39ac197031a 0xfec16d47378966 0x1af239cc2f90966) (w 0x98a39dc4b10966 0xa14175473d851a 0x1444223473f85de 0x1c5c25a86608e83)) (q (w 0x12c425f86648e87 0x62c12247438e86 0x1d1e086844c8e8b 0x18423a4c3970c19) (w 0x1d2e39486f7072e 0xbaa3a6c01b05d5 0x1bca3a7c0410616 0x83a3a4c71b0e92))) (q (q (w 0x65c12247518106 0x115a3aac1e70ea7 0xe9c13147578856 0x11842888532874f) (w 0x8c4117864e8eb3 0x1d760f882448eb7 0x1d7e11781e903b1 0x11da3b0c2ad078d)) (q (w 0xcfc1e34763824e 0x1d9e160873c8ecb 0xa94131476985da 0x1db600e82ec8ed7) (w 0x1dbe185831104c5 0x9f23b8c26506d5 0x60a3b9c2ef0e7e 0x4c40b847758292)))) (q (q (q (w 0x1de60c682448eef 0x1dee37383d50c65 0x14da3bec2190c65 0x154c346477f8716) (w 0x8bc33647818aa2 0x144c3684783845a 0x12dc38b47858a22 0xfe43644787895e)) (q (w 0x147436c478987ee 0x1b723c2c7850e36 0x1e263c486cb07fa 0x1e2e33485130cad) (w 0x1e3628985210d05 0x1e3436c85150ce5 0x1da63b482ee8f1f 0x1e4628885150cf5))) (q (q (w 0x1e44341851f0e35 0x1e4e09a81728f23 0x1e56118822d0ca1 0x1e5e36482770dc5) (w 0x16623ccc0e50185 0x3e40d9858d0ba6 0xa2422984748367 0x11d610d823e88a7)) (q (w 0x15722ccc18d02e1 0xdfa10ec501043a 0x124a3cdc285051a 0x1d423cec17f003a) (w 0x7040db4751842a 0x188c15686308383 0x1ac061479f8c4e 0x1e8e03580be8f43))))) (q (q (q (q (w 0x1ac33947a58cae 0x12406047a7817e 0x1eae021864e8f53 0x90a3d6c0430cd5) (w 0x151c34e47af845a 0x16242d347b18d1a 0x98a3d9c59104aa 0x9dc17447b5861a)) (q (w 0x1ed61f087b48f6f 0x1ad21d3c39d074d 0x1b223dcc6590092 0x1ad23ddc3ff0802) (w 0x11435b47bd808a 0xfec20086ca8f7f 0x1adc15780248f83 0x195c1fc865a8f87))) (q (q (w 0x1f1e18382628f8b 0x1f2633983fd0ce9 0x1f2e37883f70dc1 0x1f3637e83f70dd9) (w 0x1b623e7c13f02fd 0x1a123e8c67303d2 0xe2c34147d38a42 0x1bea3eac6770ce6)) (q (w 0x3023ebc67703d2 0x1f6e04a87d9808a 0x157a3eec04902fd 0x1b3c08347df8a86) (w 0x1f8e2ce82548fc3 0x16423f2c713020d 0x169c2c4c0f90b12 0x60a0dec255037a)))) (q (q (q (w 0xabc1e54591808e 0x1fa602180c08fcf 0x1fae21d844109e5 0xf3c3f6c37905dd) (w 0x83c00f820c8fdf 0x1fce04c80c48fe3 0x1fd634783f90d15 0x19523fbc1470cb5)) (q (w 0x3123fcc0450086 0x52424947fb8086 0x1ffe11786768ffb 0x1bea400c0490189) (w 0x1242401c6770a2a 0x9dc17648058856 0x202619783bc900f 0x202e33084690cc9))) (q (q (w 0x2036176801d05d1 0x1e0434a85550dc9 0x203e15783c68f03 0x204610d82190c71) (w 0x1a62409c5430aed 0x19aa40ac6350432 0x1b4240bc61b044a 0x13c240cc6b3097a)) (q (w 0x5fa40dc43b0882 0x207e023881d828e 0x208625b84b10e3d 0x208e28e85170dad) (w 0xbbc14682c1064d 0x12ec332482585da 0x12bc33148278e3e 0x10c2413c827096a)))))) (q (q (q (q (q (w 0x19a2414c0210926 0x1bd2415c6570716 0x20be32d882d8976 0x18a437e83d70db9) (w 0x10fc16484ac9063 0x96412e83269067 0x20de27d8536906b 0x81241cc2250481)) (q (w 0x1d1241dc21f026a 0x20fe063883d8aea 0x2fa420c1b10405 0x2116035884381b6) (w 0x211e07d810103f1 0x1ee401f883d0bcd 0x20f61fd83f70d6a 0x212633a810d0dc5))) (q (q (w 0x1392425c4990ab5 0x6c40ef484d8362 0x1adc1ff86dc909f 0x214e2e9858090a3) (w 0x215607c80010b1a 0x1f7a42bc1e90e45 0x16040004859843e 0x12642b045818b06)) (q (w 0x216e0f581dc8b07 0x90242ec1e703b9 0xd541fa485f8fa2 0x218e0c2824290c3) (w 0x912432c1a903b5 0x7a430a4867830a 0x7a4327486983ce 0x1be41fd86c290d7)))) (q (q (q (w 0x19dc1fd867090db 0x1bec1fd86c490df 0x1b1c1fd86fc90e3 0x21d604c83c890e7) (w 0x21441fb83fb0d69 0x21de011821290a3 0x98a43cc1eb0a6d 0x4340bb487b861e)) (q (w 0x21f603280c482ef 0x1a3a217c43b085d 0x21fe0d481b10426 0x220600f80210929) (w 0x220e00d801d0929 0x221635b83f90d65 0x912443c10d02e9 0x4c40c1488983d2))) (q (q (w 0x864120488b8212 0x762447c575111b 0x6c427441d98362 0x224e00d80c09123) (w 0x221244ac097079d 0x1940ee48858f82 0x5640ae817e912f 0x2266090817e82b3)) (q (w 0x90a44dc01f0305 0x114437489d842a 0x1a241fd868e913f 0x1efc1fb87bc9143) (w 0x1a3a3dec85105aa 0x1b8a451c68d07ee 0x1b92452c6f307ee 0x1af2453c6f507ee))))) (q (q (q (q (w 0x21c2454c6f307f6 0x174c2d948ab83d2 0x16aa456c59d0b67 0x19c30445ab8ba6) (w 0x22c627d86c6915f 0xf3a3dac3df0f69 0x15d43a948b3855a 0x19940c585f0916b)) (q (w 0x22e60b3818d116f 0xf2a45bc735116d 0xe6413148bb812e 0x22f61c0837d04e2) (w 0xbba45fc33f079d 0xf841e548c184ee 0x231600c82ea9187 0x302463c3e104c5))) (q (q (w 0x98a464c17f003e 0x12417548cb86b6 0x233e13882e8919b 0x312468c02302fd) (w 0x4040d348d3812e 0xe641cf826291ab 0x236627d84e291af 0x98a46dc2c30791)) (q (w 0xf7c46348dd86aa 0x238627d853491bf 0x11223f6c0450fd9 0x105c06048e3821a) (w 0xf1c01083c891cb 0xf1a474c33f11cf 0x107406048eb8042 0x239401082ea91db)))) (q (q (q (w 0x23c60a5818291df 0xbba3e3c30d0f8d 0xffc37048f38092 0x214c2ce48f58d76) (w 0x2152429c2550002 0x238a0d5c1ab035e 0xffc37541af88c2 0x15b40d748558d8a)) (q (w 0xc7413148e38ae2 0x23de01b80c0863b 0x23e633a83ff0ce1 0x23ee30183ff0c0d) (w 0x1aca47ec42109e5 0x23fe3dd86b507fa 0x240636784010d75 0x178a3d9c7b301f1))) (q (q (w 0x195a481c5e50802 0x1b02482c6550802 0x1a32483c6d50802 0x912484c68b07fa) (w 0x15d40ef490b8aea 0x1962486c10d0ada 0x181a487c65707fa 0x1582488c60507fa)) (q (w 0xff4373491387ae 0x39406049158daa 0x10ec2164917806e 0x1afc1fd86f4885b) (w 0x19541fd865a9233 0xfbc12e83f09237 0x247601082ee87df 0xdf248fc0450185))))))) (q (q (q (q (q (q (w 0xd7c2784921867e 0x249619e83c91247 0x902493c2190f5d 0xab417449298ad2) (w 0x9ac32a87c71257 0x99432f842b0cc2 0x24be1f183c8925b 0x24c60c2817f116d)) (q (w 0x10ba46dc8db079d 0x143c2bb493388aa 0x24de1fb8576926b 0x116a49cc5551011) (w 0x83a49dc28f050a 0x1d6c2bb493d8132 0xf3c2468212927f 0xbe416e49418132))) (q (q (w 0x126423f49438966 0x214a23fc545095e 0x98a429c3310656 0xc724a2c3ad0756) (w 0x8e429b431d8632 0x9dc1c042398816 0x151c1e983be928f 0x226644c81829293)) (q (w 0x3a462c0211189 0x15da096c07d025a 0x2536330894b8a22 0x1dca4a7c0e10185) (w 0xfc07080c10042 0x254e04680c092a3 0x151c333833f0cb1 0x38405d49558a86)))) (q (q (q (w 0x1941b740bb806e 0x16fc214844692af 0xf5420549598b72 0x2576044861a92b7) (w 0x102a4afc5470cd5 0xf4c2054961872e 0x25961e8840a92c7 0x186a4b3c2fb0bb5)) (q (w 0x15741eb82150166 0xf4c2ad49698ab6 0x25b61ee840a92d7 0x9524b7c3d30cd5) (w 0x15242bb45a78b4e 0x25ce3ac866492e3 0x1d0c4bac4610e81 0x15e423949778cca))) (q (q (w 0x6dc0e080fd0a82 0x1cc03b805092f3 0x640fb857b064e 0x11cc1088541118a) (w 0x3ec0af816302ca 0x25e40da8579095a 0x13c427a837d0912 0x1ce12e85050736)) (q (w 0x151c27c849712d5 0x10843a040778cd6 0x12b4230815b092a 0x196c2be86650e86) (w 0xd741bd826500ee 0x1de330825d0cbe 0x312244c9770cc1 0x25ee04a8977808a))))) (q (q (q (q (w 0x86c4bec0d70481 0x19ac4bd86510466 0x114177497b83d6 0x17ec4bd837712ff) (w 0x12224bdc64f073a 0x99402282eb099a 0xbc4206498186f6 0x10844bd89809307)) (q (w 0x1cc334807709e2 0x12224bdc6590cbe 0xdec13289818afa 0x10844bd865b11ae) (w 0x1cc334807709e2 0x1ce32c825d0cbe 0x14e203bc2d50ff1 0x1dc177497b83d6))) (q (q (w 0x1ce039827d130b 0x19ac2a383ff127d 0x19a42888987897a 0x2626330837b0736) (w 0x261a4c5c5470aed 0x15ec32d49878a3a 0x261e4c38656931b 0x263e27884211301)) (q (w 0x261a4c8c421088d 0x1cc32a827b1312 0x1222039c6610cb2 0x38c03649878842) (w 0x1ce44a80729313 0x264e1bd82b104f5 0x5c010854712d1 0x13e424b8659002f)))) (q (q (q (w 0x13c4335835f06c6 0x1ce03982b3090e 0x3024b4c9730cc1 0x740604973818e) (w 0x87c0428202932b 0x266606b840a932f 0x19a24cdc2f10811 0x9943a0499d92ea)) (q (w 0x26863a1893e933f 0x34420549a38afa 0x269e4b88650934b 0x12524d4c14d036d) (w 0x13e424b89a9002e 0x13dc1af83630a12 0x1cc21584f10cd6 0x115c1588278802f))) (q (q (w 0x5c32c4363892a 0x5c4758924802f 0x1cc21584f106be 0x1ce13d837a802f) (w 0x1984327851f1341 0x23ae01f85da8a13 0xbaa492c27d05d1 0xe0c20449ab808a)) (q (w 0x14262a38508935b 0x98c33584a507ee 0x26724d7c65f002e 0x6c24a84210af6) (w 0x9943a186610cca 0x24fa4cec2e905d6 0x19842bd86690a22 0xffc33585470e86)))))) (q (q (q (q (q (w 0x26bc32d899d0caa 0x98c16284a50592 0x19624cec0170cbe 0xb34162899d078e) (w 0x267632f801704c6 0x20ac4d7c2f90811 0x12540e389a89363 0x267421584f109ee)) (q (w 0x197c00b8263058a 0x267610d8200802f 0x14261fb85090cd5 0x196a4d4c27b06fd) (w 0x9ac1b549b38a12 0xf4c1fb899a936b 0x24944da8654936f 0x14742bc882b136e))) (q (q (w 0x19ac131833b0cae 0xca432f89b3094a 0x196c1fb8661002e 0x26e61fb83ba9367) (w 0x19ac2a383d30775 0xca41fb89b3052e 0x24fa4d9c65b002e 0x198428e874307f2)) (q (w 0x196c19f89bb8cae 0x196419e8263094a 0x26f632f80171366 0x15244dfc0990ca1) (w 0xb141e589bd1383 0xcf4131866b059a 0x197c00b89b30cb2 0x193a4dec57b1367)))) (q (q (q (w 0x3b42fd497b92f6 0x19541ff89a09387 0xcfc4aa86591356 0x16724aac6610a22) (w 0x167612a85bb0ba6 0x2686135851106d5 0xe1c12a89590b49 0x241413589a1071e)) (q (w 0x255432b89250caa 0xadc16282c90cd6 0x136c32e863b0ca6 0x144400b832908f2) (w 0x19a433284610e86 0xeea1c3c661137a 0x151c49f438f852e 0x243c288866b12ab))) (q (q (w 0x98c19e833b0cb2 0x5c32f8743070e 0x15f433089bd0cd2 0xa5c24a43879366) (w 0x97425683bb02b6 0x125400f83ca92b3 0x98c16282cd1343 0x26f621589b3867a)) (q (w 0x30a4e2c56d0819 0x17ec03589c78036 0xbe44e280c701ae 0xb2424a87b70caa) (w 0x195c19d8263058a 0xe1c21580170cbe 0x148432749c587a6 0x26f24e2c9c51393))))) (q (q (q (q (w 0x26f61c380170cbe 0x196433289c50cd5 0x9524dec98d137a 0x12cc49f45a18b42) (w 0xb1416487b70caa 0xedc1c382630682 0x197c33583f70a8e 0xfdc1e98959002e)) (q (w 0x19941c3842b0652 0x5c3358547137a 0x19624acc98d0cbe 0x197c4ac89b39366) (w 0x25661c3842b002e 0xd8a293c5270ab5 0xd8e07d815b08ee 0x11724dec27908ad))) (q (q (w 0x5a3b1c4570ec6 0x3124e2c3b70682 0xb1424a801b003e 0x197c19d837904c6) (w 0x27144e5c42b002e 0xe1c32f842b0ec6 0xd8c25649c592b2 0x1d8c4e589c504ba)) (q (w 0x25641c3865f0856 0x10ac00b865f1366 0x1d3424a4363870e 0x26ce21589598562) (w 0x11b413c811308b9 0x26da4e2c42b137a 0x15f44d9865b1056 0x19642bc89c50cd6)))) (q (q (q (w 0x1294131833d0676 0xe1c00b865f06c6 0xd8e1e989b8802f 0x20c1de43878a8e) (w 0xbe44d680729367 0x26de1fb898a935b 0x26b24dcc233137d 0xb1c46286551236)) (q (w 0x236c15383c707a2 0x98c20185090cb2 0x14264c686650cbe 0x15da4d6c5471375) (w 0x196446d89b91382 0x197c13183f9135a 0x198432b851d0e86 0xa8c49249ad8c9e))) (q (q (w 0x15da4dcc2630f8e 0x26b44c649bb8e86 0x1e52284c66b0a12 0x534328498d8132) (w 0x19a428885770466 0x197c13182a30926 0xfdc2a3864f002e 0x7c46d49ad8cb6)) (q (w 0x124c4d68659137f 0x197c13180170546 0x16962d28254935b 0xf4c32c82a7078d) (w 0x1cc1c189af07a2 0x196c4d686551236 0x199432f82630cc2 0x267a4d6c5090e86)))))))) (q (q (q (q (q (q (q (w 0xc1c24782e90842 0x199423087430546 0x71c286499f8cc2 0x19a24e0c4f109ee) (w 0x14444bd49c58912 0x1984332866908c2 0x1cc1c183a30bf6 0x98c00b89ad133e)) (q (w 0x25ee28486690cbe 0x1954151899b1249 0xff441583d3135e 0x9ac3a0499f8cae) (w 0x267c32d89b90caa 0x19a4230874304c6 0x270421086610cca 0x25ec32b865f0a12))) (q (q (w 0x195448289b0933f 0xb1c1f089250cb6 0x196415383c707a2 0x197c131897b133e) (w 0x124a284c5090cca 0x324120497b829a 0x19aa4d6c1f1133f 0x26c62bc85098a12)) (q (w 0x124a475c0d911d5 0x272e184874d8e9a 0x197c13180170546 0x25743d249cd8a12) (w 0x1e961b380c701a2 0x24de3ad84bd126d 0x151c32d89cd0caa 0x26c433086690a22)))) (q (q (q (w 0x142633585090afa 0x124a4aec3d30819 0x98c1538017137e 0x142628486590cbe) (w 0x25e2456c8ad04a9 0xe6c4c98493029a 0x36420649798cbe 0x19ac3a189549363)) (q (w 0x14741db890f0af2 0x5c4bc86610cae 0x2556284850509ea 0xf3a4bcc09b079d) (w 0xe6c4c98493003e 0xf3c10589a6937f 0x9ac39c49a78926 0xa5c1568655139b))) (q (q (w 0x1d6c33589a7139f 0xfe428e850509ea 0x19943a189bf0cae 0x19642bd85790cb6) (w 0x1424330801712aa 0x155404283be92ab 0x27464c9848e937f 0x24144e9c39900e5)) (q (w 0x32444749d59236 0x260449b865a93af 0x1984334851104d6 0x268a49bc5470cae) (w 0x151c33089818a22 0x22c3fc80c09347 0x124c09882008ff3 0x194410d82b113b3))))) (q (q (q (q (w 0x2ac0a6821093b7 0xfc44ed808b0ff2 0x1d6c32a81a9002e 0x186c068896287e3) (w 0x17ec06b89628ff3 0xd943fc805f13b7 0x268c32d882b07e2 0x142412e8547126e)) (q (w 0x13d41db89550cd2 0x17e33584f10842 0x12441b2c023091d 0x1fe604a80be87e3) (w 0x19844aa89810cd1 0x14da4c0c66b0a8e 0x260432d882b10d6 0x19a4288805f09f2))) (q (q (w 0x258a02fc66112aa 0xecc4a885db01b2 0x24dc32a89a30cb6 0x108433583830cd2) (w 0x142402f835d09e2 0x13b44e8405f92aa 0xecc4c384f68767 0xe641bd8265131e)) (q (w 0x19a428480170afa 0xe5c20443b392aa 0xbac178806b0bf6 0xdf44c984930036) (w 0x2554334801700e6 0x276a49bc3b30cb6 0x197c49b8383074e 0x196c1e9850904ba)))) (q (q (q (w 0x17e335805f0766 0x144425e82b3134d 0x276432843b38cb2 0xf3c40b85650416) (w 0xab41f28493134e 0x1d6c1d986550ec2 0x5c27a81a90cd6 0x255433485110a12)) (q (w 0x82e02f86590cc2 0x13dc2a489410ca1 0x144400b83b30aee 0x12f433589550cd2) (w 0x17c32c898d0cc2 0xd7c1e487610caa 0x17c32c85090416 0x82e15983c680bf))) (q (q (w 0xfe43b083df0cb5 0xbaa1d9c657121e 0x124c00f801b11da 0x27541d983991326) (w 0x196415688948767 0x27541d9865b07ee 0x17e284801700be 0xf3a1d9c3df0ec1)) (q (w 0x9dc1bd4509939e 0x2014215836491db 0x17e00b805f06cb 0x24de05f80190185) (w 0x9124a0c1f10481 0x15f44dd495183ce 0x243c33086570a3a 0x1d6c33586590a8e)))))) (q (q (q (q (q (w 0x142e220850a92ab 0x1432229c43d08a5 0x10f4239450d8882 0x11de21e847688e7) (w 0x12a2256c43f0959 0x10fc25544a9887e 0x4e607981388957 0x872233c43508cd)) (q (w 0x924137421d8a92 0xa7e125829e84df 0x4ea14ec24b0539 0x10e4281413b81e6) (w 0x3c6078810e8873 0xcda087c4370945 0x9341994337849a 0xcd612683348667))) (q (q (w 0x109a079c0f3026d 0x3dc212413781ee 0x3de07b8428884b 0x2522213c04311e1) (w 0x8b423a442987ee 0x6ce07a81b288eb 0x23ba251c5491075 0x8cc0ef4503808a)) (q (w 0x20ee1fc836e8467 0x103a477c5470775 0xfdc4b148f187f6 0x214e12688529293) (w 0x15da223c4b1088d 0x161400049638a42 0x62c380008b0b 0x3e22c3c58d01f1)))) (q (q (q (w 0x167c12a40f98b1e 0x9562d182548b1b 0x148a261c5c90985 0x174c2dd45238ba2) (w 0x16562e985948b1f 0x16322cfc5d50b59 0x173c2de458d8baa 0x16862e785a08b47)) (q (w 0x9522c9c5cb0b25 0x16e42c542558b96 0x16b62dc85b08b17 0x16922c2c5b90b09) (w 0x166c2cb45a58b72 0x62cd80008b2f 0x109209bc24f026d 0x93c07b4425849e))) (q (q (w 0x4de219813681ef 0x3da212c4330849 0x10ec21840f78866 0x10ce09384528863) (w 0x128a229c5150ebd 0xfec4a14235846a 0x166e00f88288947 0x25522d8c3fd1271)) (q (w 0x17c131833b067a 0xa8c3a645b98cbe 0x1d0c25e83190caa 0xa8c4d543198cc2) (w 0x16ee1ff8655060e 0x25322dec26505d1 0x16ec3ad83190a8e 0x5c2bd866b0cd2))))) (q (q (q (q (w 0x271218cc6590b72 0x123c210857d0af6 0x195c247892d054e 0x5c18c833f054e) (w 0xc662dc825d00be 0xc6618c801706c9 0x14d22dcc4b70aed 0x13e4230851110d6)) (q (w 0x15ec27886650cd2 0xc64330842d0afa 0x243c28e893e8b77 0x15442dd833b0cae) (w 0x198c33084b70cb2 0x16ee32f82630632 0x16ec19e83df11cd 0x15da2ddc65f04c6))) (q (q (w 0xa6c1dd45c98aa2 0x118c23287b28b97 0x17463a883bc8b9f 0xbaa2e9c21b0f5d) (w 0x19541838045054a 0x19a43ad894b07fe 0x12dc32c85510af6 0x16ec18c86630cc2)) (q (w 0x1d4615483ca8bab 0xf2c482898d0aed 0x14441f082c1060e 0x20a64c687508ebf) (w 0x15da49cc2a11249 0x1d7c4148939120a 0x19a42a2833f0a22 0xf842bd866b1382)))) (q (q (q (w 0x197c2dd825d0baa 0x198c33084b7085a 0x15142bb45bb8632 0x1d7e1aa89228bab) (w 0x20a6279835709ed 0x1722491c29b08fd 0x209c2bb45c98972 0x250e25c85769273)) (q (w 0x15da4a6c8ed0ca9 0x11fc33249558f16 0x239c32c49818cc6 0x195448283ff0676) (w 0xcf419d890e931f 0xfa440b85609327 0x19ac24c854507a2 0x269e28a864e9347))) (q (q (w 0x19a4413875b0aee 0x15f433585450af6 0x11fa4e2c3190cc6 0x88c2c449cf8842) (w 0x275604a80c093a3 0x276639a88170485 0x263e33189a3131d 0xd6c1ef88ed121d)) (q (w 0x276e407890e9347 0x268c4ed839911d9 0x19944e28993131e 0x98c2dd83190afa) (w 0x87c48943198cbe 0x205c0f882469227 0x39406f85fb0e6a 0x201a4c7c0c701c6))))))) (q (q (q (q (q (q (w 0x1cd43ae4807808a 0x31c07480eb0bf6 0x2c40e6806081d3 0x3ae01580af815e) (w 0x7360d4832909e9 0x15da4c9c1f10a6d 0x6a447e49a38a2a 0x276e14b82dc91fb)) (q (w 0x186c10d80930ca1 0x186a4eec8390482 0x7c44ee80c9011a 0x1954183880693bb) (w 0x277e32c890f07fe 0xc1c1e3833f1209 0x26aa4f0c3e10582 0xf1a4f1c9050542))) (q (q (w 0x27844f1833f0552 0xc644e289df07c2 0x205c2af43198b76 0x15341f4866b07a2) (w 0x199c27d83df0cb2 0xc6432f82630cd6 0x108427143c78cd2 0x243c1ff894c8b77)) (q (w 0xa6c477494d8cb2 0xf1e2bd83c6938b 0xef24efc8590ca1 0x9f417649e1810a) (w 0x8942af427d803a 0x13ec2a683d713c7 0x245a4f3c66913cb 0x186c2bb87950116)))) (q (q (q (w 0x195419084b313ce 0x19ac332854d0a1e 0x27a633483190cce 0x11d24f5c08b0fb1) (w 0x19ac4f5865110d6 0xc5439a89e70c36 0x19941e3841f13d2 0x19a418c86670cd6)) (q (w 0x279e3328669131e 0x12544f4c15b0959 0x15da4f6c48f13d7 0x143c32a89ef8966) (w 0x19ac0f8883693e3 0x17ec1c186690a1e 0x197c13189e70756 0x19824f3c3190cce))) (q (q (w 0x15f44f349b5936a 0x43c2d285c693cf 0x26541e545c782ae 0xf2a4c6c98d132b) (w 0x263c4c649f3855a 0x1d624c6c665078e 0x2634334498f89f6 0xdaa4c6c9e70cb2)) (q (w 0x15f44c649f58652 0x150c4f88664931b 0x19824f8c6690cd6 0x10c44c087630846) (w 0x24d2171c2e30cc6 0xab417149818a86 0xb8e333865f052e 0x22ea4fbc4af0aed))))) (q (q (q (q (w 0x263433589f105c6 0xf1c20f83190cce 0x239a171c9e70cb2 0x143c4f749f18672) (w 0x150c33289f98cd2 0x24e24fdc3190cce 0x195446283cb055a 0x150c171841d13f6)) (q (w 0x19a428783c70cd6 0x279c32c83190cce 0x19aa171c57d131a 0xeac2fd83c913ba) (w 0x19644c682e306a6 0xf1c32f826313ce 0x21ac47042e38cd2 0x253433084610cd6))) (q (q (w 0xeae2be86650a1e 0x2472435c0e30f41 0x11406080c306f2 0x37c4f2861a91c3) (w 0x19541d5866b11c2 0xeae32c890f07fe 0x302470c1f11169 0x2536022891d812e)) (q (w 0x10744c6c2af05d5 0x27c44828045129a 0x24121d5c6670756 0xe641a9890f101e) (w 0x98c18c82e30756 0xb8e33483c70cbe 0x30a1d5c3d710b1 0x127c3d943c780ca)))) (q (q (q (w 0x24d4334449f8942 0x203e4f786648f67 0x27b242cc5170aed 0x250c331490f855a) (w 0xb8e2bd82e2929b 0x123a129c2530669 0xb5c20449dd871e 0x9ba4f2c36b0776)) (q (w 0x15343d9426f8012 0x47e08f846693cf 0xeea233c06b06f9 0xca44ee49ed8652) (w 0x203a4eec05f0856 0x1e942fd49fb8a8e 0x994194837a93fb 0xdea4ffc7390776))) (q (q (w 0x55c0874a01868a 0x171a087c55b0fbe 0x10342ad87df05e6 0x197433587a509f6) (w 0xe4c1ca882b0ca6 0x55e33483970bf6 0x171e13a846b08ad 0x27e4287894302ad)) (q (w 0x8e43ef41578cd2 0x55c287866b09f6 0x31c20641578cd2 0x16842e2810e8473) (w 0x171606b89fc821f 0x25bc0ab47a58816 0x27e613a845682af 0x125c24c83650cc5)))))) (q (q (q (q (q (w 0x27ec28885270cc2 0x55c33386650cd6 0x10ac2e345278cd2 0xcd602c833493f7) (w 0x5a4fec06b06fd 0xcd41dd4a0393f6 0x9bc16d43358852 0xb5c3a0426f85ba)) (q (w 0x16d42df833501ee 0x14b417982550b4a 0x198425e855b081a 0x194c32e84971406) (w 0xe4c4a186630cce 0x1362501c3950716 0x1d0422f853110ce 0xaac24742d785ae))) (q (q (w 0x26dc25e86610856 0x197c02f833b04c6 0x280c4a186630cce 0x16d416b83348557) (w 0x103417882f304aa 0xfc43308421097a 0x198c50182ab13f6 0x199c329865d1286)) (q (w 0x269c1c9838b072a 0x20ac293866b0b8a 0x1e94155c1570cd2 0xcd621589c085af) (w 0xdbc226800b0b01 0x16943f185bf01ee 0xcac198840905e6 0x2e25e826b13ca)))) (q (q (q (w 0x96413f83350cc2 0x197432f8479002e 0x55c333863b0ca6 0xb5c32b89e50652) (w 0x1417045278556 0x214c136c26d06de 0xa6c20482f505e6 0x197429386630972)) (q (w 0xb5c32b89e50c76 0x10ac33045278556 0x17c13f83f10016 0x18ec329865d08f2) (w 0x2e4f283290cce 0xbcc3f1826d0b01 0x12e414d840905ea 0xcac293800b0cc6))) (q (q (w 0xb5c32b89e50662 0x55c31d86530cba 0x1e943c5400b8556 0x123a005c2ab0016) (w 0x25bc00541578856 0xc0e980f08017 0xb7c22585390236 0x95417a84630506)) (q (w 0x12f4329865d0b26 0x16d449a83368007 0xaec16d40038006 0x1400040f1857a) (w 0x3c4001400585be 0xdac1b7834b00aa 0x2c33484bd04d6 0xe415878b0cae))))) (q (q (q (q (w 0xdac1b78055066d 0xcdc00285b681e3 0x161b5836f00aa 0x15600b846b0ead) (w 0x96413289f51381 0x195c32f801700aa 0x198c215882b0f16 0x22b407840558972)) (q (w 0x95208dc2d905ea 0xca42da805f04fe 0x194c32e836b01e2 0xcf402f40f18cce) (w 0xd9212ac65f04c6 0x15625c866300aa 0x170c299811f0a6d 0xca4105411f8b1a))) (q (q (w 0x99c08f420b86d6 0x82e329865d0416 0x82a133c01d0795 0x20ac3c5865707a2) (w 0x199c27d83db098a 0x196402a866b0cd2 0x19844aa84b90cc6 0x19aa001c00b0006)) (q (w 0x1e2c407800307b2 0x139c0e8864e8007 0x138c02d833280ab 0x13ec08f405b89ca) (w 0x1294153848e83a3 0x9b604883ca8417 0x9b2141c29f05b5 0x15dc25c86630566)))) (q (q (q (w 0xf4432c83dd0c36 0x199c287800b0cd6 0x19a41e8800311d2 0xdaa001c00b0cb2) (w 0xbd417981d1065a 0x19ac20484bd05b2 0x24d433486530cba 0x1e2c4f786570cd2)) (q (w 0x12f408f41d18006 0xcd208fc2f305ea 0xb6408f834913ea 0x47c27f811a823f) (w 0x194c32e865f05e6 0x198c33586570cd2 0x199c3c589ef0972 0x2c25e866103a2))) (q (q (w 0x47e15382548237 0x15dc001811b0811 0x2441fa411b8f16 0x9d41bd41d1917e) (w 0xa7e10d855e84db 0x46e08d80030f49 0x24404d89df0c35 0xaae27d82b3079e)) (q (w 0xadc13185bb0b8d 0xaac1948339021e 0x194c32e865f08f2 0x131432c8393072a) (w 0x43e333894d09f6 0x156c24b82b3091d 0x22b402d42ab89f6 0xaac33184230936))))))))) (q (q (q (q (q (q (q (q (w 0x43c330842f0ab6 0x194c32e866709f6 0xe4c1c583950cb2 0x95c12c81d0821f) (w 0x74619f805f0566 0x100c08788e9129a 0x2c32c882b0006 0xe33586690236)) (q (w 0x203a005c4fb1095 0x24445f40038006 0x19a44d38002821f 0x46e15983ca8007) (w 0x150c33542ab8136 0xaf60018667056f 0x3141e5803113b5 0x53424a42d78132))) (q (q (w 0x1944159842b05b3 0x12b2179c66b0a92 0x125400b815b04ae 0xacc195c42b02ae) (w 0xc17982bc865b 0x1174144845885e7 0xcce17c840e8663 0xbcc33185450cd5)) (q (w 0x152433542f38006 0xcde00188750ca2 0xd2e2b18957017d 0x31c06e896711e1) (w 0xbcc330826b0696 0xfd404986571056 0x198c02f825704b2 0x100c19b82bd0a8a)))) (q (q (q (w 0xc33585490ca2 0xbcc330826b13ea 0x20ac32b80030ac6 0xcde4af865885e7) (w 0xb5a179c00305e6 0x70c0dc42d78aca 0x84c24dc2110697 0x1944155866289cf)) (q (w 0xc333854f0a96 0x1ce2293c2f311d2 0x7443314531852e 0x1606201866b0a8a) (w 0xaf22c9c0230421 0xbcc00185270b02 0x842001c003066e 0xbce0a682bd811e))) (q (q (w 0xcde0ca81ef08e9 0x27b2293c4cb0a69 0x15f432d4581852e 0x205c4d645b58006) (w 0x3344ec45bb8c36 0x270a2e1c5db0c36 0x19822e3c5c30b76 0x65411f47418eae)) (q (w 0x140427f849f03de 0x171a3d2c5610abe 0x16d440745c781d2 0xcd2429c78b1097) (w 0x219e32f832b0786 0x198c2a482ab0ca1 0x19ac2a386590a8a 0x26448b48ad90a6))))) (q (q (q (q (w 0x22b42e1c3e30b86 0x152432885470cb2 0xc32d866b10a6 0x212a2dac5b50cca) (w 0x19ac33385430a1e 0x9d4500484b8cd2 0x171c20f485384b2 0x99413a89868b8f)) (q (w 0x197c19f87331382 0xe7c2be82590cd2 0x262c32c48ad8632 0x15f433284b3115a) (w 0xc32d85b51096 0xe33489a70cd6 0xb722dac39f12a9 0x16242e642dd8536))) (q (q (w 0x212e1ee840c8b9b 0x203c456c5790005 0x98a478c519101f 0x23da49ac3e707ca) (w 0x36430d85db011a 0x27a24a6c0c701a2 0x25562478495059a 0x103208dc0970235)) (q (w 0x22b4332895785f2 0x253432d811b07a2 0x16ac3f148ad8cb6 0x9ac15d85ab8506) (w 0xbe425e89cd0712 0x22b432c434d869a 0x22b628d864e8fc7 0x199c33184b90aee)))) (q (q (q (w 0x44c22c47e38fc6 0x257e2bc8664929b 0x259e13a83a506fd 0xade33382b70fc5) (w 0x123a3f1c3530ecd 0xe6c131496f894a 0x11bc22b4987874a 0x26b623789f8934f)) (q (w 0x270e1ec83850811 0x273622b82871379 0x1cf61ad82c70e79 0x16562c3859501e5) (w 0xade15b857b0005 0xadc333854d11e1 0x2766194846691e3 0xbe44edc5c50819))) (q (q (w 0x27962bc866513bf 0xf4c00188f10cae 0xade32d82b70cd6 0xb8a0e7c1cf0a15) (w 0x26ca478c25904ba 0x12cc40549e987a2 0x15ec15b480b897a 0xdcc02f42b78006)) (q (w 0x1d5c2158287139a 0x11bc00b89dc939b 0x277633583d30ac6 0x27b602f828906f5) (w 0x19ac1e989e50005 0x279428e865693cb 0xadc00189dd0cc2 0xcac132853093bb)))))) (q (q (q (q (q (w 0x195c28e86610eae 0x15e433282f913b6 0xadc00183d313ba 0xcfc4f645318cd6) (w 0x11bc08f832a93bb 0x7460e888e8823f 0x147433085790659 0x14c432c81d10cae)) (q (w 0xcb615b865b0006 0xbe44d783690e6d 0x279432b85790cca 0xa6c001866b07a6) (w 0xcb6196865b0cc6 0xda647483d113bd 0x257a298c2c704c5 0x272432b436986d2))) (q (q (w 0xc15b83690e6f 0xcb632d832d0cb2 0xda61968547101d 0x198c407c5451285) (w 0xcfc1d2805f1287 0xda432c832d0006 0x55c4da49c9856e 0x5c12a8329054e)) (q (w 0x198a4dac65900be 0x202c4da89df8baa 0xe0c19680030522 0x272432b82b706d2) (w 0x27d404c85089017 0x196c4f785490ca2 0xda432c8383065a 0x202c4e6866104d6)))) (q (q (q (w 0x272432b82d5056e 0x141c0da84f48a13 0xc284895e9017 0x164e180048a13) (w 0xcb433585091285 0x250e19685768a13 0x19aa4dac4b312bd 0x9ac3a0436986d2)) (q (w 0x26d44a1474184ca 0xe242d049438006 0x1d0414180f10b5e 0x136c329865d08f2) (w 0x270c20280f09387 0xd2078c4db0e82 0x10342c5800701b2 0x111c07b85bf0896))) (q (q (w 0xd613582f905be 0x1982202c59d01ed 0x136c262811f006a 0x277432b845f136a) (w 0x1201ac6630cb2 0xd4330826b069a 0x15e4332811f05f2 0x194c32e89dd0cae)) (q (w 0x19644da84db0c76 0x1633585450cc6 0x30201ac02d00a1 0x31c068861b0126) (w 0xbe416f8031081a 0x74432b89b50e82 0x151433185490ca2 0x250c00286590cd6))))) (q (q (q (q (w 0x142432d832d06d2 0xc4af8003056e 0xf644da80f080a3 0xf44474865707b6) (w 0x1514331865900a2 0xda44a180050cd6 0xc32d832d0a12 0xd042784005856e)) (q (w 0x3c621589ac80a3 0x161a08fc0c70489 0x120e8c0f70b1e 0x16f2001c0030af6) (w 0x3740604005852e 0xeea196c03f056f 0x115a002c36b000a 0xfc060434d84ee))) (q (q (w 0x1426197836a86d3 0x162e17482871249 0x22522dec3530ec1 0xba4132836b0652) (w 0x168427e84e28b7f 0x168c26184250602 0xae414e85af0b3e 0x1534329865d0776)) (q (w 0xae63b687b6853b 0xc0632d8983100d 0xc04330874310b1 0x196c00186550b8a) (w 0x199c33585430af2 0x13f628c88128603 0xbac475829d0819 0xcbc28c80030caa)))) (q (q (q (w 0xe3c335847909fa 0x110c197866b0a86 0x19ac2a185791272 0x224060429d8a32) (w 0x23ac068861b09fb 0x1954206859f818e 0xa76001829d05e2 0x146414e87431025)) (q (w 0x196c32c83010cae 0xa76333866b0af2 0xc32a82ad1355 0x22b449c859f1306) (w 0x15e43358543053a 0x199c32d80030caa 0xc0649a83ca853b 0x2802002c32f0009))) (q (q (w 0x16f22cfc25904e2 0x201c32a45a186b6 0x168e2e289830006 0x25622d7c2a312dd) (w 0x17142d1842f1306 0x168e32d80030caa 0x1954287854d0009 0x23141e540058006)) (q (w 0x23ac20545bd855a 0x1432c82ad05d6 0x195c00186550cce 0x196c2d1882b1336) (w 0x1eda002c29d0cd2 0x13ec3ef45a3855e 0x134c14787628b8b 0x197c13b834d100e))))))) (q (q (q (q (q (q (w 0xdb402a853689a7 0x143c197866b09f6 0x16fa02ac6630a96 0x143c0018655055e) (w 0x20ac4cd80550cb2 0xc32a84d30cae 0x10c414e86690cb6 0x198202ac667000a)) (q (w 0x198c2a580550b72 0xa74334850f000a 0x6542c440058cce 0x6ec0d940558326) (w 0x198428f864e8367 0x134e138805e853b 0xcaa2dfc2c31195 0xec4c6463b855a))) (q (q (w 0x198c31d86588cbb 0x18ee33585450a8e 0x1d0640382f113b5 0x1cda195c2b10655) (w 0x24e400186550e82 0xc32a863b0656 0x10e62e684388657 0xbaa2e6c28905d1)) (q (w 0x1cde01d863b8562 0xcec3a0c50509e1 0x134e269837a8fbf 0x952188c3110e6d) (w 0xec18882eb0616 0xa744dd4255855a 0x176c18289b08617 0xc2c2a3865904aa)))) (q (q (q (w 0x14335832b0cca 0x277c00186550cb6 0x19ac1958743053a 0x196a12ac0050cb6) (w 0xa8c174429d8816 0xc26184887a8617 0x197c00b89cb04c5 0x233a00bc4d30676)) (q (w 0x15142dc4311861e 0xa5c477432b8cc6 0x9542bc866889a7 0x98c19d805e8b73) (w 0x9741d7405f8cbe 0x8406043af84ae 0xa7243dc2ef10b3 0x2314060429d8706))) (q (q (w 0x233e06388eb115b 0xc32a829d0cb6 0xa7632d83831336 0x23b4403833b0611) (w 0x20324a1c65f11d7 0xa8c02f495f84e2 0xc3c4af4017802e 0x1984288832b002e)) (q (w 0x19ac00186551286 0xc3e0e181b6802f 0xc32a88cf0815 0x20ac4cd85251056) (w 0x196c14e80170a4a 0x162dc8255000a 0x13a200bc2c311b9 0x6a427942558352))))) (q (q (q (q (w 0xf4404887e6853b 0xf4c32c83dd0c36 0x195432d80050cd6 0xa443b140058006) (w 0x9cc4d3432b88ae 0x20ae09081128b73 0xdb2467c2c904c5 0xcbc3b848dd865e)) (q (w 0x250e1d389fc8ee3 0xe3c174496f84ee 0x1edc1518826871f 0x23c43e388d71302) (w 0x15f432f80030caa 0x260e002857b0cd2 0x1d8c17482a30861 0x143c26d877104ae))) (q (q (w 0x25144c985fa8ee3 0x25a44c186570ee2 0x195447887c70706 0x143c2be865f0006) (w 0x142bd866909f6 0x23c43e3838e8ee3 0x197c0018655000a 0x279a1c7c6590a8e)) (q (w 0xe3a4b4c0050af6 0xcbc4b4874304e6 0xfac171859f0cae 0x136c3b8841f07a2) (w 0xc32a88f10f8e 0x1964002857d0cbe 0x23c43e3880c871f 0x1400186550cbe)))) (q (q (q (w 0x1dc413989ba8ee3 0x199c18c895f0f16 0x195447887c7071e 0x15ec2be865f0006) (w 0x19ac32c8547000a 0x19a42be866501d2 0x1eca1c7c0050af6 0x198c2a288270af6)) (q (w 0x123b8c0050afa 0x3a420f45b58b6a 0x1dc433383190b6a 0x16f433188270a8a) (w 0x1994334838f07c6 0x23c43e3857d0af6 0x197c0018655000a 0xf5c2af40e98cd6))) (q (q (w 0x205c2a1861b0cb2 0x15ec33484fb01d2 0x10ba1c7c66b000a 0xba44aa82e304e6) (w 0x24e42de82ad07c2 0x15ec334850f071e 0x1f1c26d85430afa 0xc32a800511e2)) (q (w 0x1222171c66b0cbe 0x219c4878421125a 0xeb42dd85fa871f 0xb8c333831901d2) (w 0x1226002857b0cd2 0x23c43e383f30b8d 0x95c32f80030caa 0x199417186670632)))))) (q (q (q (q (q (w 0x142bd86690afa 0x1cca074c48901d2 0xe3c2de45b584e2 0x95c32f88f10f8e) (w 0x195c2bd86690afa 0xc6424480e90b6a 0x19541718667000a 0x16d43c589390006)) (q (w 0xc32a848901d2 0x15f417186670632 0x16f2074c0050af6 0x198c32886590b86) (w 0x3a42a285490a8e 0x23c43e3857d0cca 0x197c0018655000a 0xf742af40038cd6))) (q (q (w 0x3a62108448800b 0x127a171c1310901 0x13f21c7c50109fe 0x177430e8489806e) (w 0x127e06380d901a2 0x25c30e895b0ce9 0x48408344ff8112 0x60c0bf81590386)) (q (w 0x1e0c0a382110426 0xf7434245bb8eb6 0xbec2ee80dd0c3a 0xabc0608671081e) (w 0x13fc1e883cb003a 0x854108866c89ff 0x13fe27f840a8b7b 0x5fa2e1c3d30d09)))) (q (q (q (w 0x6140c6864f0f56 0x8c43d585ba8b8f 0x154433e46518cf2 0x19d42e1840a8cc7) (w 0x1fbc06244ff89fe 0x19cc04b8665855e 0x21bc1fb83f90cea 0xf2a3b8c403113e)) (q (w 0x1304338478b92ca 0x124a3d9c7ab008a 0x1dc427f47ef8296 0x219e0a3821089ff) (w 0x19d41ea87710815 0x227e044861d012e 0xe5c2fe89d90779 0x19fc2bc86830faa))) (q (q (w 0xbc4462867105f2 0xf5444f8383081a 0x187433686750aaa 0x20c0448095012e) (w 0x6f21dec7710806 0x4740a982bf06a2 0x19f204fc0a1013e 0x28624b84990926)) (q (w 0x54e12185d30b79 0x127c328818b0d0a 0x19f41f182aa837b 0x151c2a2866d0cea) (w 0x1e3432885770a92 0x6f433b857b0d0a 0x11400d86710802 0x643d387ab0f66))))) (q (q (q (q (w 0x26433a42bf81b6 0xd462a485470cda 0xdfa2dec13102e5 0x105c16b489f8746) (w 0xd443368675017e 0xbf44f785490a8e 0x1a143c6867f0eb6 0x10042ee857b0afa)) (q (w 0xd462de815285af 0xafc30e80cd02a5 0x19dc16b868500da 0xd9c00d8019037a) (w 0x62c025823102ce 0x6f40228670837b 0x6f401b85dc837b 0x7c434141bd8f56))) (q (q (w 0x34c3d385fc857f 0x245c2ee8351018e 0x19fc118818d0032 0x6f4018857d0d0a) (w 0x8c41a841bd8f66 0x1ac2fe42d7893e 0xc416b868486a3 0x19dc0c580190f66)) (q (w 0x6f601b85dd037a 0x1eaa2dec1490425 0x2842b041bd837a 0x1f541cb83508143) (w 0xef21a8c4030d06 0x10ac24a43bd893e 0x19fc1eb80a0893f 0x19dc2be86851022)))) (q (q (q (w 0x187433a8555077a 0x7c01080970cda 0x90a050c0950112 0x65c12343bd832e) (w 0x84a123c22503e2 0x91c2fe478d829a 0x1a0c33f85dd0c3a 0x39406f80e30d0a)) (q (w 0x304063857b0afa 0x54a123c1bd0142 0x15e433f86850b8e 0x16ec01184ff06a2) (w 0x30406380c50cf2 0x91c33b81bd0142 0x17720a9c1bd05d6 0x8e433b45bb877a))) (q (q (w 0x6f405080c1048e 0xf4c3f386748b8f 0x91c33b80a107a2 0x28406080c7081a) (w 0xbc41238677037a 0x1dc433b415382a6 0x54c3424771848e 0x15142c141538ee2)) (q (w 0x3141a884fe8b07 0x19dc0de80c1018e 0x16ea27fc0a1048e 0x171c1ee861d01ba) (w 0x30406386510ee2 0x19fc17c81bd0142 0x54c33884ff0af2 0x13fe34282470cee)))))))) (q (q (q (q (q (q (q (w 0x193c0c5803305ad 0x177433e81470972 0x19b406e82f30422 0x1a14112821b0c3a) (w 0x54c33884ff042a 0x28406082470cee 0x89c08340a1837a 0x63412141538452)) (q (w 0x7b41108240837b 0x9040df855e848f 0x6242c342d78442 0xfa413144ff830e) (w 0xf544d245bb87d6 0x61c0c480f88b8f 0x1946151874e8c9f 0x8443a7c1c30425))) (q (q (w 0x1eae33c81068ee3 0x13c20bdc17b1055 0x921aec35d06a6 0x6840bf47b38296) (w 0x20ae0a482108fab 0xd72478c18b0ba5 0xd4c1a0435d8856 0x226408a8182925b)) (q (w 0x256e1ad88c69273 0x22c4b2c0df0181 0x260e02482ec92d3 0x26360ab842b13d5) (w 0x264e0da850709e5 0x266e17c83fb0811 0x237214cc2990905 0x21411a48dd8a32)))) (q (q (q (w 0x269e14d83be934b 0x12024d5c5750481 0x108424249b5826a 0x270e16388c49377) (w 0x249a4e4c1350909 0x21424e5c0c7030a 0x79c12049cd812e 0x8aa4edc57513b3)) (q (w 0x277e0ae89dd8386 0x76a4f2c21913b5 0x279e2b6857503ce 0x182443789eb80ca) (w 0x10c4e680c500d6 0xa7c43949ed910a 0x13d41e484f907a2 0x6a40d886f9067e))) (q (q (w 0x2144437856713da 0x276a4f6c885139a 0x1fdc4fac211042a 0x21bc30489ed0d1e) (w 0x314060806b018e 0x10c0b38885139a 0xb2c26b832693db 0x207c3e188cd0e7e)) (q (w 0x59c07087f7055e 0x276a165c09905aa 0x1a3c1658609018e 0xb2e050804313da) (w 0x1ac33b89db0c11 0x25406247c3818e 0xb2c3c487c313f3 0x1a3a165c68f0086))))) (q (q (q (q (w 0x1fdc10847c393f2 0x10c0b387c3016a 0xb2e16582150d1e 0xb2c3e1c9d50d1d) (w 0xd5429842cb8086 0xa14298c3cf0796 0x25c47988cd0fef 0x27b64f686f1055e)) (q (w 0x6da41ac4d71069 0x27e627b84f1038e 0x5fa4fec01f1271 0x30c165801f1396) (w 0xb2e3148043018a 0xb2a500c4230899 0xb2e02180c50112 0x1f8e17687e306fd))) (q (q (w 0x7c06080c712a1 0x15d40c08183030a 0x1e2433b806b0c12 0x280e02182cb13da) (w 0x1942b6857510b9 0x1e2433b806b0c12 0x280c08482cb13da 0x23cc13b89388597)) (q (w 0x27b60608021003e 0x10c501c91d10a1 0x13c40e384f6940b 0x6dc27b41c7867e) (w 0x139a0e3c33f038e 0x279c3014a07828e 0x7c062806500d6 0xfe41fd86b30306)))) (q (q (q (w 0x65c2e94a098596 0x6c40218a089417 0x2645034a0990da 0xb2c1fd8a090d12) (w 0x8c0c14a0990a2 0x214450488bf003a 0xb2c1fc83fb0d66 0x2836427886c9413)) (q (w 0x236c4c388ab03b9 0x1aec2b6857506ea 0xb2c1fc83fb0d66 0x194504810910a2) (w 0x22ae4e68043018a 0x71c39984550859 0x15b42ba88ab141a 0x194504810910a2))) (q (q (w 0x1acc4e68043018a 0xb2c1fd868907f2 0x3744f286229157 0x2a40174a09818e) (w 0xf2c01282cd02be 0xacc0a5849302fe 0x21443448a091156 0x3140358603140a)) (q (w 0xfe435989cd0086 0x27d2017c2cb07f6 0x1ac301802f028e 0x1acc4e68043018a) (w 0x31c16583f907f6 0x14c2017c86f140a 0x21a412045318d9e 0xde41e748ab8aea)))))) (q (q (q (q (q (w 0xabc4798049018a 0x23cc46682850a62 0xbc16583f9055e 0x272c3464531812e) (w 0x14c40448627012a 0x7c0bf82cb07ee 0xbc02480c3018a 0x45413b88f29397)) (q (w 0x6040bf81230046 0x8c49c4a058092 0x282617682eb04ee 0x1ac303857512a1) (w 0x14c436489cb0cea 0x31c16583f907ee 0x213c3744a0d830a 0x10b407e81b709ee))) (q (q (w 0x23cc13b8379022a 0x1a34084814b0046 0x283440f818102fe 0x194024856d0aea) (w 0xfe436489cb0cea 0xbc16583f70a62 0x12429886c913da 0xb2c1fc83f7005e)) (q (w 0x456022887a805f 0x115c22e81270225 0x14c63de80c28597 0x1e240f3860700d6) (w 0x1a344f2862690f7 0x1ac04a86070112 0x20f641e80c30182 0x20f44e5c0d70c0d)))) (q (q (q (w 0x1e2443d853100d6 0x2792298c6750dba 0x19dc04486290192 0x3043e1806b0c12) (w 0xfdc3c487bd0186 0x33449345318a62 0x1f0e1ac807c8f7b 0x242a41ec0d31169)) (q (w 0x30243dc18b01a6 0x14c404b82d50f7e 0x21b443f89e69217 0x182400e801b117e) (w 0x2fc032806b10de 0x242c4428a03139a 0xb34256487f8a62 0x6c410986889217))) (q (q (w 0x273405f49278352 0x21b449389e693cb 0x180c00e801b117e 0x2794032806b0142) (w 0xfe429886b3139a 0x117243fc87f07f6 0x11443f445d84ee 0x26444687f490ff)) (q (w 0x1fdc175488d8aea 0x247429847f785de 0x9d4131453190fe 0x249e13b82ca90ff) (w 0x4342b685711401 0x279424a86e493cb 0x19d401783f70cb2 0x9943cb8277085e))))) (q (q (q (q (w 0x8400f836705de 0x279626d809707ee 0x20c37282350f99 0x8d601783f70cb2) (w 0x11841be839b0dd5 0x1b9c13184470676 0x124c21084cd0592 0x9943cb8235092a)) (q (w 0x15b446282ef0f36 0x8400f87cb06ce 0xfdc34680890c4e 0x25429880b5012e) (w 0x25c1fb89e50dd2 0xbc0c6865a846b 0x14c406387ae888f 0x1f3410f84470f2f))) (q (q (w 0x25434780890c52 0x1e6e11a86f7012e 0x8400f84cd0925 0x26943e644cd918a) (w 0x1a3c3cd84cd0dea 0x8d432d86dd0c52 0xbc04b8089012a 0x1336210844c846b)) (q (w 0x3123cdc1e9111d 0x15d43aa47cb846a 0x25424d2c531018e 0x27b62ba89e5831a) (w 0x205c4ed4a01818e 0x269450085db01ba 0x176e29880c7005e 0x17fc10781a91219)))) (q (q (q (w 0x15d40de82150436 0x31c01785db0bf6 0x31403580650a62 0x279430b45db846a) (w 0x31c01785750cd6 0x8d4062806b0a62 0x179a2edc0a10bb6 0x181a335c5e907ee)) (q (w 0x196240bc60907ee 0x1c024d2c65b07ee 0x276e21d843d069a 0x19ea501c2af1181) (w 0x1ac30686611402 0x176c062802f1406 0x27d2330c2350a62 0x272445149f5818e))) (q (q (w 0xa5c2b3857113ea 0xbb4160896f102e 0x1084011853113b6 0x8d416582b1114e) (w 0x2294460802f04ee 0x19d22edc5db0cc2 0x2692452c67707ee 0x22942ed88a7805e)) (q (w 0x1f8c4a345db8cc2 0x1b9a330c2771182 0x112a3f1c6f707ee 0x9dc22d4947821a) (w 0x19ac0c5895092df 0x14c40638575062e 0x844451466b914e 0x8c45582150436))))))) (q (q (q (q (q (q (w 0x15e43e6866b05d6 0x1f8c3e5806b102e 0x8d429880c7114a 0x2a401245db8bb6) (w 0x8d433285da8cd7 0x176e0c28950846b 0x1822332c1850ba5 0x62c0f885e901c2)) (q (w 0x8d44e680c48f97 0x15c44dd81c68f9b 0x4d40fd82970ace 0xacc48c802f1236) (w 0x1f3429880b5079e 0x18223f1c23510a2 0x27ac40bc60307f6 0x21bc43681b100d6))) (q (q (w 0x1f8e3f182350f9a 0x8c3f189f51141 0x14c405a8851079e 0x1f34035881710de) (w 0xb2c45447e3846a 0x8440a68431121a 0x246c0d481b90386 0x14c405a8065005e)) (q (w 0xcfc3e6837910de 0x228e11a88510fc6 0x85443885c510e5 0x11cc2a0487187a2) (w 0xb2c11580fd0392 0xfd412b88710af2 0x10c41e580ab039e 0x83c0a680230286)))) (q (q (q (w 0x2d401788a30426 0x1f341bc83750a62 0x1f8c19f886d0672 0x8020e7c23510a2) (w 0x5940124871826a 0x6c44f348a382b6 0xcfc43681cf1142 0x21bc03288510fc6)) (q (w 0x8d43e6806b102e 0x8d60b184ac839f 0x1f362f483fb0bc5 0x8542e982111141) (w 0x2dc06385750486 0x1f340c5801b0a62 0x21cc017891b006e 0x2de0e78045039e))) (q (q (w 0xbe05b802f0f89 0xbc29880c711e1 0xfe405b87f50db6 0x5cc0988024839f) (w 0x36c1aa83f5059e 0xabc4bc806d0796 0x221429885710aea 0x1e2404c80c5005e)) (q (w 0xbc0c781cf016e 0x63e05b8885008a 0x38430289ed0ce5 0x14c4063818f0bca) (w 0x63e1fc802f016e 0x1b3c0e7c2af0fed 0xc41fc88850132 0x63e05b8789031e))))) (q (q (q (q (w 0x1fd43cb821b0db5 0x2dc1fc818d031e 0x86c37e818f805e 0x1f1614b84828f2f) (w 0x1eba3e6c9551341 0x14c4063818f088e 0xd541a144478f2e 0x1e5e3e087be8687)) (q (w 0x1bf23dfc18f016e 0x2640e747c18b06 0x63c37888850fc7 0x1e2422387f50f7e) (w 0xfe437b418f816e 0x63e0c780b70daa 0x1e22223c10d0de5 0x1bc405b8885039e))) (q (q (w 0x2dc1fc879707f2 0x22343e585d2839f 0x1fd40178531018e 0x1e2404686290132) (w 0x1bf437d81cf016e 0x73e0c7857907f2 0x31c07089410c09 0x18921fcc5790db2)) (q (w 0x1b6c06e83f9044a 0x36c3ae860487f3 0x1b6c06382250c4a 0x17940c585790db2) (w 0x73c2ba853107f2 0x90c01780b7031e 0x73c1fc85e50316 0xbc29880c70aea)))) (q (q (q (w 0x216a017c0b7031e 0x62c12140b780ce 0x1ba427d86ec831f 0x39441f85e6839f) (w 0x1baa1fcc02f07fa 0x24441fc81f10af6 0xfe601783fd01c6 0xba298c1f10dd5)) (q (w 0xc54175475d8afa 0x11442c88ff005e 0x334505478991fe 0x1f243cd89088f2f) (w 0x3043758095019a 0x23fc01780450af6 0xfe41fe87890bce 0x1e2427e86268f13))) (q (q (w 0xff447f804507f2 0x189c3cb890887f3 0x179c3768089012a 0xbc1898315122a) (w 0xff43dc80c111fe 0x30446283f90f76 0xfe43dd83fd0f72 0x20e437643f991fe)) (q (w 0x20e23c4c3fd0aea 0x14c43c447978aea 0x31c1fe802f0af6 0x24441fe80df0c4e) (w 0xfe601783f901c6 0xb1624882c50929 0x1cac37389490ded 0x111e22386768a63)))))) (q (q (q (w 0x12423c4c2a71185 0x148436444a7894e 0x8d4108479b8cea 0x150211ac2c50922) (w 0x26723dcc28d051e 0x1c2c08347bb8a92 0x1f2634881068f7f 0xeaa3e5c0990425)) (q (w 0x640bf47f589f6 0x20fe04a8210902f 0xd12428c8170421 0x160a42dc3c506aa) (w 0x21be112886d87ae 0x1032439c3d30b05 0x10c3ad488585f6 0x22862158458911b))) (q (q (w 0x2296094812302f9 0xd02453c89b0ff5 0x56410848a986aa 0xc14360413d827a) (w 0xf5431c415985f6 0x38c06148c387a6 0x1016231840491e3 0x118e37583970c0d)) (q (w 0x24262c485c1026d 0x19da486c0990421 0x1bb2488c65b046e 0x2456461862707ba) (w 0x458c8b10d85 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(1,95663820357678),(2,4612235521360111566877),(5,37783433413509931254767708),(11,1026942225236975816),(23,1835103),(26,53199119357155448965939336),(40,9003105606939157643476),(42,15089945614031377539106),(45,6855756539071442077305746848661588),(47,73450914479689449346547758),(57,8486475169637500305608),(59,13892706350),(79,9135411188751258165245873797788206449078548275226),(80,54),(87,66498742218954119836795020),(91,36574359866791184122036249),(93,84672664223889),(116,8375353294700285845542),(117,66498742421617752537251992),(120,9187573052624927908041),(121,1342104577880981547),(123,194621209395299),(124,14905419600110310195234),(135,1094495120404332701),(138,13893157024),(141,15772385499),(143,88514847244336),(150,534850549165912247018506551433),(155,194621209362531),(156,1342130966160048171),(157,1342130966965354539),(158,842269349196808334),(169,1026924631440031901),(171,1094504467595583690),(172,1080977166776803345),(187,33249260347934903093248014),(189,11879637135),(199,279256165400182801),(213,2028404386284037923462673126932486),(215,299617156988200271335037263919),(217,282280554205729115229634494482),(222,508940846780244000),(224,12483764403),(227,1094498968963571898),(230,134156726722611),(231,1089990964712218714),(232,282282369181081190045405478946),(236,35667554709024130099240998),(261,1085496717980950733),(270,563016481123033141),(281,4353697344013394558998),(282,8855495625550381531290),(284,725132872629583952),(291,563016478035976224),(297,12470512451469747757074),(298,6604483882421463040082),(307,120960977158287),(310,1040450275608510665),(311,6612337908430164117279736798462024),(318,8486466158589753516232),(321,6693467548053696636604553487810630),(332,36876296268389994860224554),(334,134156727894067),(335,563017031415988283),(341,129207382007995),(347,86321998733454),(348,1040449725382910150),(350,103366643761309),(351,136343267491865),(354,129207784546474),(357,127008761233582),(363,4612235508163623165984),(364,129207784521915),(366,33249408066022474269712398),(369,6309335972843594014818),(377,129205234262173),(384,8412701696994047139994),(388,1085492868750647503),(389,1058460275534569670),(391,12685099187),(392,1085485721589465289),(396,1094498417932353582),(398,1085492869623087313),(405,74962256293719262833090758),(406,113809990828177),(408,127008761258150),(409,4169401061505166336032),(410,74962366992199753001500882),(411,563016481458577449),(417,133055739773139),(421,16241893555),(422,1044962122311327951),(424,1116975727226069046),(430,1094503917571219669),(433,4612235510914348630090),(434,133606502392039),(436,113810192154769),(451,563003285842837578),(455,20771641895413477735266988153133924386),(467,1026940026482163865),(469,4612208499212188868637),(471,1117015867454570701),(473,8670983144970466771151),(478,508940846780121105),(483,10738581527),(503,123160135155868),(504,15839617250),(508,119861129502807),(514,20106885893416695299843607646205214786),(530,194620672491619),(531,15772016806),(532,563003285842771994),(534,15705358563),(535,16242229475),(536,16242262243),(537,136355079839911),(540,2434178864865468816020628893401122),(547,1035951066040360999),(553,66524144877606),(558,1040455773166624934),(561,9150566928848098377817),(563,118761685926041),(569,1080992019110232232),(570,68723436617776),(571,1117024664621220008),(575,563012083009732682),(580,10738704529),(589,1089973926174736538),(591,1094503917571096746),(593,508960089509019662),(595,1085496717980573866),(596,131957302051020),(597,131957302050988),(598,131957301805228),(609,118478862892864009660907566),(614,8375353294700218466342),(617,7489941095562720534610),(627,133053457711258),(638,10738704526),(639,14315123789751940145186),(641,123709890887887),(644,35667554853156912508887110),(645,134706416484532),(646,136355885252788),(657,123314861355260900778098742),(659,36574359997423614486315057),(664,8855446081551400108064),(704,7785440296906305273947),(705,563012083009683516),(706,1823994135250616326),(707,14315123789751604543522),(708,15089887040847405711394),(709,8486479672687237652682),(710,14499591248083033849922),(711,3187043),(712,113811198918822),(713,111613048217754),(714,247605539200129040543652315170),(715,3350827),(716,4169459590705384341542),(717,1090000867498418331),(718,13097638698481107927106),(719,8929206035155875651785),(720,1058466323519676623),(721,1040451924875935951),(722,14942313105852063088706),(723,15052993570294320398402),(725,1226685282260015467361762109561884892551757890),(726,3318091),(727,1085496717980852429),(728,4243165518152532975642),(729,3187027),(730,8966104026902922125513),(732,1121523315976560841),(733,1026944424931295389),(734,1058448728716075162),(735,1026942225639629000),(737,53332555817014),(738,563016481593065532),(739,436900847009071133),(740,4353913538238736883774),(741,36876185524866912287866959),(742,1049453076279804105),(743,20106703344301110340738612848971055138),(744,463043376393134016744292761661),(745,68723436552224),(746,4612217503663738568766),(749,797171222596288537),(797,129206576603278),(807,14905419600110645796898),(808,1058459725644292241),(814,120410483581073),(816,8523422700980246069390),(817,128651115585590),(818,97315168149536),(821,66800604784014498437742734),(921,1094495120471548102),(922,95667176218673),(923,129206576603281),(924,508960089509019718),(925,126457662546031),(926,125359158403281),(927,113813011112078),(928,1121529913046376658),(929,131956831797359),(930,279253966376927249),(931,35667370426252419142180911),(932,9150621011629736509529),(933,9150666047626010296409),(934,1062978718636040394),(935,851283146058317978),(936,120960977576090),(937,508940846511685649),(938,4169243414073973088273),(939,1094503917638443206),(940,544999334170386520),(941,1425471),(942,1974367),(943,133605831188693),(944,1058466873409683663),(945,74962256293719262832951494),(946,1094495670428688586),(947,1026940026280878283),(948,8412692695292820635790),(949,1026937277166215368),(950,114363102486726),(951,1026937277300465809),(952,102816485294234),(953,1035945575932575886),(954,1058448728514674830),(955,6309281903255759478822),(956,508940846511808544),(957,8855419025868775497821),(958,1080949679992578107),(959,4464643554371925893176),(960,128657491705979),(961,1523775),(962,136354878636151),(963,131956831281259),(964,1058469622188712090),(965,66196141802114401211973664),(966,129205167079578),(967,16644751479),(968,16644882551),(969,33249407921889691860066318),(970,12483674175),(971,563002183981989917),(972,123705125642382),(973,119861129699418),(974,1062978716488294570),(975,7490080713748104462364),(976,118208238657678),(977,118208238665881),(978,170161456641856318416019719584051129450530),(979,720660613042978870),(980,113811198836890),(981,98967590600758),(982,9597583406),(983,32989308649504),(984,119859250683962),(985,8670879537985821458572),(986,8412728729038447321295),(987,1040449725382910154),(988,1121530461661241528),(989,562984042241605674),(990,32438814482449),(991,1089970077414260850),(992,8264650310610087280700),(993,65289853522526062886723734),(994,7489927593561005318186),(995,1026944424327389391),(996,837768498281513018),(997,120409074057386),(998,1080993118353580234),(999,96768768712846),(1000,136353803845689),(1001,8322474071),(1002,1085463728873414798),(1003,136354475016249),(1004,13892845722),(1005,13893066912),(1006,113811266068650),(1007,1121529913046393045),(1008,963869287847886934),(1009,1026941125456781454),(1010,98967590600828),(1011,120960977592474),(1012,11745362074),(1013,16309330098),(1014,968389932254576791),(1015,129758144315567),(1016,12617998514),(1017,120409073827982),(1018,4612231017210325721117),(1019,8412701699742960402574),(1020,12550668438),(1021,11745312918),(1022,1062978718233223343),(1023,15033172031),(1024,113811198787734),(1025,136354475204704),(1026,1094504467595583658),(1027,127008023118031),(1028,36876480672772091640733722),(1029,1121529911972421813),(1030,13960339654),(1031,4612217502013598588990),(1032,10469482555),(1033,4612217506412718964798),(1034,1089973374874959933),(1035,96768768688283),(1036,1035945575864721494),(1037,16309330130),(1038,102816149790862),(1039,113812004274351),(1040,131957099716711),(1041,133055269232743),(1042,72543814295617704243101838),(1043,131957100232815),(1044,133605831123122),(1045,1058449279075868826),(1046,1053965465556877359),(1047,1053965469784858720),(1048,1008926173768187997),(1049,131957301846188),(1050,1008923428546551952),(1051,4612231018861204013112),(1052,562984042040131613),(1053,4353868498943659786262),(1054,508958988453486609),(1055,12617998506),(1056,36876480528639309231087642),(1057,86321998798998),(1058,118208037339289),(1059,16644513965),(1060,1035947767102824487),(1061,4612122919273658318877),(1062,36876591452328370553446455),(1063,35667554709024130031992854),(1064,846779546095444138),(1065,8929264583050610270409),(1066,1117012568180719711),(1067,1117021357562339383),(1068,13624410254),(1069,133055739748507),(1070,4353710854811471257622),(1071,9150548878163356123168),(1072,1008927826727501980),(1073,97310940299296),(1074,6604465837232668205078),(1075,103366643802266),(1076,136349642858551),(1077,123709487784078),(1078,4612194984015260254237),(1079,563012083009675293),(1080,36876185380734129878220847),(1081,4612194984015663161404),(1082,120960977617083),(1083,111612981035162),(1084,4464643554371321651225),(1085,427872754080096273),(1086,10335928343),(1087,8523422700980582056135),(1088,15772434587),(1089,15772434575),(1090,3579091739247462580241),(1091,33249260347934903160397838),(1092,544969643463671840),(1093,96216797241383),(1094,1171519),(1095,427874403951575069),(1096,36876591447815424003498039),(1097,11476926618),(1098,14698561738),(1099,5571448169104933314598),(1100,96218677321870),(1101,96218408771726),(1102,103908009967648),(1103,1013428126947156118),(1104,1094503917638443174),(1105,1067464173972308110),(1106,101716571013289),(1107,96218408730766),(1108,121510666354899),(1109,9150269659934127218720),(1110,114363102134414),(1111,8264825944947636494359),(1112,1089984367642452046),(1113,1058466323049865370),(1114,508958988453543953),(1115,131953073455153),(1116,131951059410991),(1117,14765744330),(1118,68917073721256414755258518),(1119,1094495120404332698),(1120,1040449725315760270),(1121,85768417288283),(1122,13960339611),(1123,8412728729038447345864),(1124,96768768606350),(1125,1026942225639637192),(1126,114363102478511),(1127,1067478470241165512),(1128,111612242813070),(1129,14698070158),(1130,1080963428250878096),(1131,1026944424662982860),(1132,37783433413511580656353362),(1133,120410617782426),(1134,4243174525351855054870),(1135,1026944424931451080),(1136,4464621024824554364945),(1137,36574175471427834958241839),(1138,123709890445454),(1139,14765744338),(1140,133605428519127),(1141,73451135912689123112706255),(1142,1040450275608510671),(1143,4612109407376003186762),(1144,123705327009934),(1145,113813011087535),(1146,125908712800351),(1147,10738679953),(1148,119860592631862),(1149,981897978665754648),(1150,134156726853683),(1151,119861130412127),(1152,125908444364895),(1153,963883579619401744),(1154,963883581632667694),(1155,1080981572138434655),(1156,282281160255261575416230772770),(1157,131957301944492),(1158,120409141239978),(1159,8855495625552529318092),(1160,123156980039743),(1161,4612235516961662394397),(1162,119857237205085),(1163,15100756113),(1166,14698152078),(1167,13892845718),(1168,1094495120471548054),(1169,4612194984015730270287),(1170,8486466158589753508040),(1171,1040455773166624942),(1172,67623992098848),(1173,1058466322915647686),(1174,119861331804371),(1175,1013430326775750810),(1176,1080957378722119729),(1177,133056142303399),(1178,1026942225773822109),(1179,1310870),(1180,126455582638222),(1181,127007620407462),(1182,120409141239986),(1183,783693413291507806),(1184,544969643799085081),(1185,1026938926232289433),(1186,1026944424662892697),(1187,35667370430758767548620847),(1188,563003285842886688),(1189,4501550550020094935102),(1190,1044962122310992040),(1191,84122707042446),(1192,279253416688222233),(1193,120407261945998),(1194,1080993118353596618),(1195,4169401061505434771488),(1196,129207784571087),(1197,8412728729038447386824),(1198,4612122919274396909600),(1199,118211460325577),(1200,4464548966684787212313),(1201,4501501001627026833463),(1202,123705595478158),(1203,1121523315238314134),(1204,123707608768654),(1205,4612235521360850067547),(1206,4612122919274195189789),(1207,1044962121573064870),(1208,4612217503662865891387),(1209,10335928353),(1210,4464621033075656900678),(1211,13892796566),(1212,120410617757883),(1213,129758144315579),(1214,436883252742389785),(1215,13893189830),(1216,4612231017211601076286),(1217,114363102445743),(1218,113813011087406),(1219,1121521666105204940),(1220,123709420740759),(1221,4612217503662866128958),(1222,8966198612941531087050),(1223,4612231017211802476632),(1224,8375353294700285845574),(1225,1121529913046163637),(1226,120960977207450),(1227,37783433278372801751171101),(1228,436900847076179993),(1229,508960090381549647),(1231,279256166004138009),(1233,4501550550019490693175),(1235,36876185524866912287842330),(1236,8486475169637231820950),(1237,52230829309984),(1238,1121523315976626377),(1239,4169401061505434845263),(1240,436900847076114449),(1241,5719040153687721467986),(1242,36876296268389996135145519),(1243,4612217503663067455550),(1244,581901340111485295569820836040),(1246,8560329705974331457736),(1247,3468402267055859392541),(1248,9150679560628882538706),(1249,121509928083611),(1250,37782879889577884168896591),(1251,11476926614),(1252,36876296263881447094837295),(1253,981868288160776225),(1255,1022385842474016842),(1256,123617277192007761833295906),(1257,69521536631065378811396296),(1258,12550668430),(1259,427874403951550489),(1260,279256165937053721),(1261,125908511481958),(1262,103915862720668),(1263,103915862761628),(1264,36875705900513246224801821),(1265,563017031415988253),(1266,4169243414074979778585),(1268,8154159005598382514258),(1271,4501537040869876162622),(1272,120960977658069),(1273,1058466873409659034),(1275,4501537040870748700734),(1276,133605831098554),(1277,8966203116541158547657),(1278,126455582515342),(1279,35893516906349038996672578884435828810),(1282,968387731754713263),(1283,133053457752218),(1284,968388282986913934),(1285,563012079787966481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568013,get4 s2568013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24662fb84fb0be5 0x84248dc3830a6d 0x267604a80c10036 0x268633982370cad) (w 0x1fa2446c88d13a9 0xc144ae49a58116 0x26ee03680be92bb 0x12524e6c22f0c39)) (q (w 0x8bc33a49e78292 0x95c12c83f293d7 0x20c648a883093db 0x1f0637a87c10ded) (w 0x11224fac5830dcd 0xe40bf4a0188c2 0x98a506c1471407 0xc9218fc31b063e))) (q (q (w 0x602191c32304ae 0x4a409188a50036 0xb761ff82dc864b 0x2782452c03102fd) (w 0xbc4cc49e18aaa 0xcbc2744a0f8806 0x284604983c889d3 0x284e14882870ead)) (q (w 0x253250ac4b50aed 0x15e411a4a1788ee 0x286e0b382ca9433 0xbaa50ec2ad05d5) (w 0x11da50fc3150082 0xe443044a21851e 0xe3437d4a238716 0x1812511ca230c2a)))) (q (q (q (w 0xc82512c6cb072e 0x1b62513c25904ba 0x2782511ca23144a 0xa6c3924a2587aa) (w 0x180c1c686b29453 0xdec14480729457 0x28be00d817c945b 0x2822518c0430185)) (q (w 0x52c3ce4a09808e 0x28be51781808f3b 0x4ae09581270301 0x231400f84d702fd) (w 0x2076021881c89af 0x19ca41dc26b1075 0xbe43384a33845e 0xb242494a358cfe))) (q (q (w 0x17602e80808593 0x256a040c4bb0f25 0x9741d84793873e 0xd9c1fc43b184ae) (w 0x256e1ba892c87f3 0x2372281c4130a05 0x10ec2cd48dd87fa 0x265e2a389968b37)) (q (w 0xcca284c5190a11 0x154c4da433387f6 0x270640d89c0936b 0x2a489c5491225) (w 0x8bc4f2400b8a96 0x28de068896c93cb 0xe3a51cc3f70819 0x8c40b9438f886e))))) (q (q (q (q (w 0x25461178950886f 0x173a3ddc22d0f75 0x12e416e4435886a 0x28ee11887788b9f) (w 0x167a1fec3fd0a11 0xfec4ab4509874a 0x255e25d89b48b3f 0x27ba2e3c3f70b8d)) (q (w 0xffc2e443fb87f6 0x250606b89408b93 0x13ca4dac54513ed 0x287a286c8290a1a) (w 0x12c44ba49ef855a 0x28f61e883c892eb 0x1fda51fc2790ead 0xbec2fb4a41855a))) (q (q (w 0x52c0bf4a438d8e 0x1b1c135871c948b 0x292600f8816948f 0x292e22c833108ed) (w 0x293638e84610e61 0x2322527c04309f9 0x13bc21748c98086 0x234133895294a3)) (q (w 0x295600c80be94a7 0x1ada009c01300a5 0x12b252bc5e905fa 0x1cb252cc491058a) (w 0x41a52dc71908c2 0xac43b94a5d8e1e 0x10c427783ce8ee7 0x1b5c27d86da94bf)))) (q (q (q (w 0x60421982ec94c3 0x298e1f588d68867 0x1c3c38584fb0e25 0x41a533c10714cb) (w 0x13ec3934a698876 0xf5c3754a6b8e56 0x5442ca4a6d8c6e 0x165609887c482a3)) (q (w 0x1736239828f0b99 0x13c23e2c14910a1 0xf742cf4a6f867e 0x29ce112858294e3) (w 0x232a53ac2b312f1 0x232e1be8381050e 0x124253bc2150419 0x28f253cca5902be))) (q (q (w 0x8c45f4a3d8652 0x15ec30a4a7b803e 0x29fe281802e94fb 0xba540c4fb13c5) (w 0x2a0430a4a838826 0xcfc309857b0ace 0x23ec30b83e30bf2 0x180c2008605005e)) (q (w 0xf3a542c3d114fe 0x2a1404b88e5003a 0x2a160178a7f11f6 0x1c52543c22d0409) (w 0xa544c4bf0976 0x8b443847958f2a 0x1adc14d86dc90e3 0x2a362a982049517)))))) (q (q (q (q (q (w 0x2372420c54f1081 0x1a5246ec067071a 0x1c62547c54f0a96 0x147c2254a918a3e) (w 0x146c0ed444b821a 0x25842ff4a938362 0x184a54ac02f0d1e 0x2a5e01786f912c2)) (q (w 0x2a66116851b03b1 0x41a0ecc22d03b1 0x1c040834a9b8de2 0x25864b0860e953b) (w 0xcfc46d88cb0791 0xa2414887329197 0xa1414687328523 0x113c1578a2c953f))) (q (q (w 0x98c2df875f0e66 0xf2446d88bf0522 0x8b44b845bf867e 0x28b6116820292e3) (w 0x84a550c01f0925 0x26c0a6849514a2 0x151437e4a5192f2 0x151c37e4aa38dea)) (q (w 0xacc37a4aa58dba 0x151c2a286dd154f 0x112427c88fc9553 0x2da47ec53508a6) (w 0xc5c26c4aab821a 0x12442678a78955b 0x8b409c8200899f 0xb4616884ac8273)))) (q (q (q (w 0x1b5a53cc22d0aed 0x15da557c51b0a42 0x12ec35f4ab1805e 0x12644ab4ab38982) (w 0x1f5601e87d492af 0x2ad613584bd05bd 0x1b5255bc555077d 0x268425f85790b32)) (q (w 0x1666339810d02ce 0x17042c485010a69 0x14d255cc4db01ee 0x18fc3668ab914c2) (w 0x2aee36d86d91573 0x1a2c55ec09511ed 0xfc424b855b0a92 0x2afe36984210db6))) (q (q (w 0xf6c20382470869 0x20e43124ac18726 0x2b0455f80c701ce 0x18fc350852d1446) (w 0x1b6c2be86cb0db2 0x1624280853681cf 0x39c4c080f70b82 0x18fc36687d11576)) (q (w 0x1d7436c84430f0a 0x39e11884bf0db6 0x3da296c0370185 0x10d42c7853309f6) (w 0x39c2f244358b0e 0x39e0c481870316 0xbac219848b1559 0x10ce18b804102fe))))) (q (q (q (q (w 0x6a427c84f314c1 0x7bc33984530a6a 0x110c3c284650232 0x14040e841198db2) (w 0x1f1434541d189f6 0x161e36d82150436 0x157c2b0815503a1 0x14bc0aa855c955b)) (q (w 0x1694123824101f2 0xe4c55683db080e 0xacc24a4407872a 0x1b2434581490a5f) (w 0x2aee36d85470a92 0x1b343508119080d 0x1b6c36586d90c7e 0x39c32b8abb0b0e))) (q (q (w 0x15f421086d3030a 0x207434541198daa 0x61408c8407845a 0x46636a80e70cae) (w 0x1e1423281ef0a71 0x14ca55fc6d90886 0x10cc2f2819103a2 0x18fc3668819088a)) (q (w 0x1b6c36c84430f0a 0x39c32b8abf030a 0x260420244458da6 0xbd42ce44058a72) (w 0x10cc27d86b301ee 0x6440aa85e50aba 0x7b411d8435081e 0x2ab41ed83d9080a)))) (q (q (q (w 0x1b343508abf088a 0x1b6422187850c7e 0x1b6c2be86cb0eba 0x39c32b8abb0b0e) (w 0x101c21086d3030a 0x61407386570232 0x3642e940e78daa 0x6840a485e50d16)) (q (w 0x31c4644119899e 0x108408c85870486 0x1b6c2be86cb0da6 0x15da08cc0e70daa) (w 0x155c29a41558eba 0x11940f78155047e 0x1b6c36c84430f0a 0x195c25f80e70daa))) (q (q (w 0x8844e8423b8232 0x1f442e0823f05eb 0x18fc366854301ee 0x39e11d80e70db6) (w 0x15da11dc7d1047d 0x46432b84bf01ce 0x1b543ae84430f0a 0x524267881c81cf)) (q (w 0x8b4118868b0cae 0x39e369842101ce 0x1a2c0a484cf10a1 0x1e9a08cc2150436) (w 0x34431283db8112 0xf427e4405818e 0x36406885e50c4a 0x644784407818e))))))) (q (q (q (q (q (q (w 0x10d617986248867 0x1b6c10d82250d16 0x1116369823b042a 0x1b6c36c87851571) (w 0x3b607688c888cb 0x11940f886050afe 0x63432b81970bca 0x11840c28193032a)) (q (w 0x39c36c8443098a 0x58c4284445888a 0x5242488a59099e 0x1a2c26289a108cb) (w 0x1b4c0738445045a 0x31c4ce40e78842 0x91410a868b088b 0x1b6c299c23f08ea))) (q (q (w 0x80c04187a68b3b 0x31c27c84f30352 0x80e10d85d30aba 0x107a2cec7d10b39) (w 0x28ba3d3c3d10706 0x6a433984530212 0x118429a84f909e6 0x7c407686049033)) (q (w 0x6140cb85e51032 0x1b6422187850b3a 0x1672076c4c50afe 0x10840768657031a) (w 0x3b607384230dae 0x8fc12282150889 0x1b6c10d823a888b 0x189404588f69033)))) (q (q (q (w 0x1e142ea86da9343 0x3b436a84b70eba 0x39e519844301ce 0x3b636b88231025) (w 0x4c401888590929 0x19cc086817102ea 0x174c06384070cae 0x1e1636a84b10db6)) (q (w 0x1b6c2bd802f01d9 0x39c2bc86d50962 0x16240a78a5881db 0x16640f181e50262) (w 0x136c07b85c10ce6 0x14cc31f86cd01da 0x1a2c23286570db6 0x15e42bd86cb0f0a))) (q (q (w 0x3b621086d301ce 0x25c22ccc51f0ce5 0x6ec09c4785805e 0x17042cb80550273) (w 0x12c455841bb81ee 0x15ec232868b0a92 0x1b54076818d0cae 0x1b4c07386db0af2)) (q (w 0x145c0dd48138842 0x1a2c2a482411026 0x195c08c8465080e 0x1b4c076818d0326) (w 0x1b2c210863f0d9a 0x15e436a86db0af6 0x15ec55840ed81ce 0x1b5436d85450962))))) (q (q (q (q (w 0x166407680e70af2 0x3b60a3885081cf 0xa72073ca3301cd 0x4c452c41bb89f2) (w 0x204e3e88474853b 0x2962411c57b0d16 0x7b42c4814f029a 0x108431f86cd03de)) (q (w 0x39c21285c10da6 0x53e2bd86d90afa 0x292c084813b02e1 0x8841118589022e) (w 0x195c25a814f047e 0x1b3441181fb08ca 0x1b4c36884210c7e 0x39c21285c10b2e))) (q (q (w 0x4ee2bd857d0daa 0x53e2ae849707e1 0xbc2bc8a150da9 0x7a41ed41ef8a92) (w 0x195c31281ef0db2 0x35c20380d10c0a 0x1b2c29985d3018e 0x40452c41ef8276)) (q (w 0x6a410081b70262 0x4cc0b8482389e6 0x78c0f281d50b12 0x181432b862507b6) (w 0x31c06b840701a2 0x7bc2b585330ba6 0x170431f86cd0d16 0x4ec36580e7084a)))) (q (q (q (w 0x3444d085e483df 0x10d21edc0c701b2 0x90c10a8435844a 0x4ec36581ef07b6) (w 0x63432b413b8da6 0x9020f7c6d508ca 0x15432b84070272 0x1b2c36a818d0326)) (q (w 0x18fc366857b0af2 0x4e610d85490b2e 0x7b410e85270da9 0xcdc0c9805503a2) (w 0x1b6431f86cd0daa 0x10942e0813b0272 0x101c42f41ed81ce 0x7b42be86cb043b))) (q (q (w 0x4ec09c821b0cae 0x7b607384250b82 0x6240c381d1029d 0x86c09c86d903da) (w 0x108431f86cd0a92 0x39c21285c10da6 0x161c42f41398276 0xf6c12384ff0cae)) (q (w 0x15f42bc86cb0db2 0x1b3409c868b03de 0x163c36984210c7e 0x4ec0c280e7084a) (w 0x53e2bc878e8273 0x78c33941d183de 0x15432b84070482 0x15e436586d5031a)))))) (q (q (q (q (q (w 0x1e3c31f86cd0af6 0x4e40e8868b0436 0x1b4c21285c10276 0x1b5209cc0e70842) (w 0x15ec2bc802f13ee 0x13ec28089088277 0x12640c981950aba 0x151409d41d18a8a)) (q (w 0x15741018a6083db 0x126410d85450842 0x1b640f8860503d2 0x7be23a813903da) (w 0x7bc0f681d10db1 0x39c31f86cd0daa 0x7be345821b0272 0x11d42e981e90809))) (q (q (w 0x13fc10e86568407 0x13ec28081370b1e 0x1b64073863f0d9a 0x157423d8576843b) (w 0x8743ae81390a8a 0x1b644a086050406 0x7bc2bc857d0d96 0x8ea0f7c68b0436)) (q (w 0x1b540e8813903da 0x1b64073863f0d9a 0x15da0e8c13903da 0x217a101c6570976) (w 0x7442be86cb07b6 0x7460f7813903da 0x87609c81ed0b39 0x195c2f2803d12d1)))) (q (q (q (w 0x1b542bf818d032e 0x7bc112862503da 0x8ee0e8821d0272 0x8ec3ae80ed0405) (w 0x74410a821d030a 0x74609c854503de 0x24220f7c4070485 0x15740dfc4dd037e)) (q (w 0x7bc0c981950482 0x1e3c2bd86cb080e 0x1514073863f0d9a 0x4e436a849903a2) (w 0x876345821b0407 0x75c02b80010a45 0x804546800709be 0x1a84292808102e2))) (q (q (w 0x15ac2a280e70c7e 0x4d40c6821b03a2 0x14a42ae40078272 0x63400386d9047e) (w 0x1a2c10d821d0cae 0x1b5424c81d10a8a 0x79433940078272 0x39c31f86cd037e)) (q (w 0xf2c2ca82108103 0xf441e986c90126 0x189429980810ab6 0x20610a82250446) (w 0x15142bd86cb03de 0x1b5424c81d10ad6 0x19ca0dfc0070272 0x1542e081370a36))))) (q (q (q (q (w 0x1e3c0df82030442 0x744073863f0d9a 0x20412140558daa 0x15142bd86cb07b6) (w 0x4e424c81d10ad6 0x15432b818d000e 0x53c0e8878f0daa 0x1e51986db03a2)) (q (w 0x101c36d81190485 0x1b6a02ac57b0d96 0x79422240818ba6 0x1204121822102a2) (w 0x59c003863f0d9a 0x12642578545080e 0x15436980810d16 0x15ec36586db080e))) (q (q (w 0x208c53040558ce6 0x8fa040c68b09f2 0x4c415e40e78232 0x85411286250902) (w 0x46623a868b047e 0x1b4c2a284af0932 0x1f4436d800701ce 0x10a4364405580aa)) (q (w 0x286414b80830126 0x39e2bd86cb092a 0x189409cc0df1339 0x546112868b029f) (w 0x152434583db0485 0xbc50a8656837f 0x29620e8c6cb037e 0x116407d81090eee)))) (q (q (q (w 0x208c34541ef929a 0x7bc29d824307b6 0x6fc32b84b5098a 0x147c3688aaf0d96) (w 0x6fe339857b03a2 0x1f84368847103dd 0x1b5c0b88993021a 0x39c2a18131028a)) (q (w 0xbc33986570aee 0x195c25a84c50af6 0x894312821b0d16 0x1f820e8c6d3037e) (w 0x7bc0738471028a 0x2abc36889930cae 0x1a2c31281d10a3e 0x13140df821b044a))) (q (q (w 0x19cc3698657096a 0x6fe04989f281cf 0x8fc23a821502a1 0x131407387d10afe) (w 0x23c31240e780aa 0x90c10a82250422 0x7b43e8811882a3 0x15432b84b5000e)) (q (w 0x74607384990a8a 0x4c40a8c3db02a1 0x1c4ab84810d16 0x1b2c24c8545096a) (w 0x39c0e8878f0af6 0x15636d80550cae 0x1642073c1af0da1 0x101c2e941af8296)))))))) (q (q (q (q (q (q (q (w 0x298436c857b0d96 0x159400381b109ca 0x1aca0e8c6db0dae 0x18920f6c4b3035e) (w 0xf4c1ee86c9037e 0x1042f241bf87a2 0x1034178830505da 0x101c0f68933037e)) (q (w 0x10ac25986b30ae2 0x6fe02a84b10da2 0x6a41068215047d 0x1b643e88a6109ca) (w 0x5240df86cb0af6 0x1c36d81d10d16 0x10ac36b85650ce6 0x1b4c02a84b10da2))) (q (q (w 0x298442641bf8cae 0x74636d85490dae 0x15dc017857b1025 0x18920f6c6db0a92) (w 0x85411282110126 0x101c2a386c90486 0x52401786cb0aee 0x854112814e83df)) (q (w 0x1b6c0f7823f029f 0x1a2c0f7857b0fa2 0x195c0df86db03da 0x53c01741bf8da6) (w 0x1c0e8868b047e 0xbc2bd86d90db6 0x53c21580e6829f 0xbc2bd86d90fa2)))) (q (q (q (w 0x19cc25a80070aee 0x227448640e780aa 0x1b642bd86cb07b6 0x11240b884610262) (w 0x1a2c21586d1021a 0x151c2a486d70d92 0x1b6c33980e70a86 0x6fc25a8055000e)) (q (w 0x10ac36840e78da6 0x1b4c339851f155e 0x46202ac05501ce 0x151424c84af000e) (w 0x1542a2813b0fa2 0x15ec36c40e78db6 0x157420385290d96 0x86c32b824308ea))) (q (q (w 0x158c003849912ae 0x1b2a08cc68b0db6 0x4c43c7857b02a2 0x12bc00384990902) (w 0x39c08c86db0ac6 0x1f44122405580aa 0x1acc0208a4481cf 0x65c2f281850966)) (q (w 0x46602a818d0cae 0x4642bd87850db5 0x524501413b8da6 0x61409d814f8d16) (w 0x65c2f2818d0cae 0x1b4a09dc6d300aa 0x74433941198232 0x14d20a8c6d9000e))))) (q (q (q (q (w 0x1b6c34585490102 0x74601e80c0837f 0x1b6c345821b037d 0x1524040855c837f) (w 0x6fc26586db0d16 0x131436c80550fa2 0x1b4c34586db0436 0xf40c040818276)) (q (w 0x118400384490212 0x17940c68657030a 0x54421586d1032e 0x46434580810da6) (w 0x20602a813b0db2 0x29842a185270ab9 0x1b6421587d10dae 0x280436841518db6))) (q (q (w 0x5f410a810902a2 0x204232814910a2 0x195c0c284c5000e 0x1b643698055031a) (w 0x2912040c1190276 0x9c3d941199106 0x189404882b30072 0x4ee1e983dd0d92)) (q (w 0x4ec2b084970f39 0x65c2f281850436 0x1b6c04085630da6 0x63432b857b0d96) (w 0x195c0c2814f00aa 0x1540cb85e5031a 0x206040878f0da6 0x25c2076c21501d9)))) (q (q (q (w 0xb8c0bf413b895e 0x6140038499007a 0x65c2f2818d0cae 0x2042a984af00aa) (w 0x283434540818db6 0x63432b81850102 0x15602a81970bca 0x1f72040c0390f9d)) (q (w 0x12b41f8414f8296 0x5f61598a5082a3 0x15436a85791031 0x1a2c1ed80e6837f) (w 0x15f43658579037e 0x84a073c0550daa 0x217a0dfc04709ae 0x1b6c10d81ed8af2))) (q (q (w 0x1b542be86cb080e 0x25620f7c68b00aa 0x1b44359842b062e 0x12ec25f84c10da6) (w 0x80e32b818b0bca 0x1d742bb80550daa 0x7bc36d868b0a92 0x83602a86d501ce)) (q (w 0x16c0d685b309fd 0x17141e983d909ca 0x195c10686d714c2 0x1a2c2a4821b03de) (w 0x1b2c003863f0d9a 0x15e436c86db0afa 0x1e07380550daa 0x1b2c00383db03d9)))))) (q (q (q (q (q (w 0x16e02a86d50afa 0x15436a820301da 0x3b600380e7030a 0x6b602a81550da9) (w 0xacc10984ef0929 0x151c364809b14ea 0x1b6c369814d035a 0x1d742ea80ed000e)) (q (w 0x3b402a86d50db6 0x85421a86da81db 0x16e369805b000e 0x12ec359881f0cad) (w 0x150c02d85770972 0x61400380ed0dae 0x1b5436d875d01ce 0x14a4120400780aa))) (q (q (w 0x16c2b1855e80b7 0x15e43c7800680b7 0x1e51980550daa 0x90202ac08b10cd) (w 0x3b610d80e7845a 0xd020d6c0831001 0x28b20f6c4f71052 0x7a407641ef8106)) (q (w 0x42403282328407 0x87610f886c841b 0x2102119c10908a5 0x65c3d7423b845a) (w 0xb8e0d88a2c848f 0x8021ecc18d0ba5 0x1524116817103ae 0x15ac0ec41d78436)))) (q (q (q (w 0x8b4100416d82da 0xf6e086845283b3 0x114a119c2330661 0x7c3fb41fd83fa) (w 0x6ca202c4951106 0x8b4102820100ae 0x6ce2a98a7880af 0x18e2100c3d10b3d)) (q (w 0x15da102c63509f6 0x208438a4407845e 0x7a412044358f0e 0x1c8425c86c2888b) (w 0x15142a386e48893 0x132e0f4861c88f7 0x1baa26bc5430dd1 0x1baa26ec73107a6))) (q (q (w 0x62c44444df9292 0x149e53385368a47 0xdc2294c8390c6d 0x135a299c249049a) (w 0x150c39044d78a8e 0x894311455b8a8a 0x161e13587468ae3 0x1b9a2c8c4c10d6d)) (q (w 0x12bc3604595895e 0xbe42f8459d8972 0x1cba0acc1590bc6 0x135e26b86ed0a9a) (w 0x16ce26084bf0d79 0x1aec4de84bd0e01 0x175621d825b087a 0x1a12238c47108b5))))) (q (q (q (q (w 0x147433d45e58a8a 0xbec35a463f8a42 0x195e205840f07a6 0xafe43482bf0bf9) (w 0x41a339c4bf110d 0x1de20d1c1a3034a 0x206c38541a583d2 0x1b262a886f48d67)) (q (w 0x1b2e26084b50d81 0x1b362fa81e90bb9 0x1b5e12182410316 0x28e23bbc2b30925) (w 0xf4c2f3478587a6 0x89439547878bee 0x7a441c47af8c66 0x1a8c2e486a88f67))) (q (q (w 0x1f4613589468f9f 0x1ad2409c5490dd9 0x18da2e3c6230b8e 0x29da40cc61d0a2a) (w 0x1de43d7481f8262 0x10ac41347798482 0x152434b48218e86 0x155440948238e56)) (q (w 0x34406c85d89027 0x1cac2a2871e9083 0x1bb42a88724909b 0xe2c29c447b88f6) (w 0x1544373485f83d2 0x14842c3486d8e3e 0x1cac2a386e68b0f 0x1afc24c86c0910f)))) (q (q (q (w 0x132e2658636913b 0x1eae3d581e914b9 0x1b423e9c7d30db5 0x167a2ccc63f0b32) (w 0x3442cf463f87aa 0x251e11882429213 0x188a05dc0890175 0x6c4274495781a2)) (q (w 0x1c941e986e489d3 0x21e043858492b3 0x161628d85170cf5 0x16162c28a910d01) (w 0x19d22a5c54b0e49 0x1c8a33dc6eb0a2a 0x1a524b4c69b0aa6 0x151434e49a18a92))) (q (q (w 0x145439849bd8aa6 0xa5c1e649d18d0a 0x1ec640987b0879b 0x1f263e485490fc9) (w 0x204e2a785490e5d 0x204c34e85430d31 0x19b428a869a9027 0x27de2a385e693e7)) (q (w 0x17da500c5470dc5 0x35c30849f793ee 0x181c2aa85fe9407 0x19fc28a8728941b) (w 0x17f428f860c942b 0x28ce38381069433 0x1b1251cc26b0e2d 0x269a525c603072e))))))) (q (q (q (q (q (q (w 0xe5c34d49a78aa2 0x17d41cb85d694a3 0x102c2068a4b05f6 0x185c1cb873094b3) (w 0x294652885fe94c3 0x1b1a53bc3dd0c6d 0x290a546c62307ba 0x2a46207840b07a6)) (q (w 0x2ab639583dd0c65 0x2ac652c83d314c1 0x2ae630b838d0db5 0x2a4253bca770e61) (w 0xbe43a54a919562 0x100c205840d1496 0x2aee1c6860c9563 0x2afe31b85130c49))) (q (q (w 0x2b0635a80330bcd 0x2b0e363889d0ac1 0x2b4058836100c1 0x2c64de89a080c3) (w 0x268638f85530d2d 0x152e2ad854b0e5d 0x2c64de80b10e49 0x17222adc3d30b3d)) (q (w 0x118c32b49bd8a22 0x296454887870dda 0x143c28887188caf 0x145e28b872c8e33) (w 0x1c923c3c04f05a5 0xbb2562c69d026a 0x168c429403b8076 0xd3419587631442)))) (q (q (q (w 0x168e221827713b6 0x145e38c85170e35 0xdfa38cc43d08ad 0x4d4543476384ee) (w 0x2b1e13b876890a7 0x152c155834314e9 0x150c3f24ac989ae 0x18441c686d49597)) (q (w 0x176418286328dab 0xbc41768158860b 0x1f6604487d8959b 0x18ea567c089017d) (w 0xdc48e463b808a 0x216601b885895a3 0x232a569ca950d35 0x2b5619f80971036))) (q (q (w 0x278256bc5110e45 0x5941684ad98652 0xb4621e85be82cb 0x81a040c1990101) (w 0x8b44cb4207845a 0x265e2008ab48b7f 0x1222512c3f71449 0xfdc4ae448981ba)) (q (w 0x1d16118874487ef 0x161a42fc51510bd 0x145405b4587897a 0x21c62a98870816f) (w 0x148a0ebc56b03ad 0x8dc33945238462 0x1f4625e87d08ce7 0x13a20d2c2370349))))) (q (q (q (q (w 0x13040b944e98a9a 0x2576118823e82e7 0x6aa444c22f1111 0x15640aa40f581ea) (w 0x6ae21584f082ab 0x269a2acc22d1525 0x2b2440949a787fe 0x1f4628e87d09527)) (q (w 0x16a274c52109d1 0x56c083405b8ade 0x2ad60ac840882b7 0x265a564c4990de9) (w 0x9ac3444adb8066 0x15142f74add8d26 0x153c2ef4adf8bee 0x184c2a785fe95c3))) (q (q (w 0x2b96042863895c7 0x2b9e34683d70c3d 0x245c01b831f0025 0xcc17e89968027) (w 0x2bae29986a095d3 0x296e52684fb14b5 0x1a2e345838b0d1d 0x1cec38b84bd0d81)) (q (w 0x1c72576c5770e77 0x1b1a577c725096e 0x12dc3494af1897a 0x118454e4af38d2a) (w 0x145c5198a670a6a 0x28ce1fb85de8a2f 0x73651681cd13c1 0xd3422e81270b45)))) (q (q (q (w 0x9b61368262824f 0x1c722d1c75f1381 0xe2c54d49e195e2 0x1a6a52ec7e114ba) (w 0xf543754af18d16 0x17a4019817295eb 0x1ca4258871a95ef 0xe601c8a4495f3)) (q (w 0x20ca522c0d70bfd 0x5fc24982eb02be 0x57e0a582b1008e 0x28ea419c03d129d) (w 0x14ba295c5770a56 0x1324122452f8296 0x1cc2264c577081e 0x714059494f87b2))) (q (q (w 0x2bee2a38730838b 0x2bf634d85490e61 0x124a0cdc19b020d 0xac40a788cd09a2) (w 0x133c08c414f8296 0x252434e41198296 0xa2e145827a899f 0x134634984bd0d11)) (q (w 0x2b72174c30905d1 0x1b1a523ca470a92 0x35c2eb4add8a92 0x1d7c1f64aff81b2) (w 0x197618b865c9603 0x1d62581c21b150d 0x1d66380870714ca 0x1af2582c8d70e1e)))))) (q (q (q (q (q (w 0x1b02583c6e307fe 0x179a584c6e707fe 0xffc0e74b0b87fe 0x25c4bb41cf9162) (w 0xe644ad89c0961b 0xcec45e4b0f8742 0xba45ec3070f8e 0x108c23f4b11883a)) (q (w 0x1c4c005870e9627 0x2c56383870b0e06 0x15724c7c98f0e15 0x25c3f3455d8ace) (w 0x1b6420086c48fcf 0x25c13380c48db3 0x1d4604b875084cf 0xaa458bc09b0795))) (q (q (w 0x1a241ff868c9633 0x1bb41ff86c69637 0xcae38c832a963b 0x39430188e11205) (w 0x241c01780c701c6 0x25c4ca47198802 0x19541ff8658963f 0x2c2e58585e28cab)) (q (w 0x2c8631183ff0c4d 0x73c2af4b239072 0x235c19d88ec839f 0x2c9622189db0f8e) (w 0x26aa48dc56d1235 0x86c48d841f018e 0x246e0f484fb005e 0xe841cf870f04c5)))) (q (q (q (w 0x11842b68534964f 0x2cae0d483da9653 0x1d7c4e0801712a9 0x2cbe208802e965b) (w 0x31c2ba87af0481 0x1a72598c02f01be 0x8544088225133a 0x2cd606685d69667)) (q (w 0x239c1b9832b0eb1 0xe0c017875111ae 0x3244d547598862 0xe643a88b269357) (w 0x23a43ac4b37805e 0x12245904759966e 0x3ae04480ea91d3 0xe8c47d883d1615))) (q (q (w 0x2cde017857d1612 0x267e2ba8225133d 0xbc58e83a311f6 0x21a43ac8b3711d2) (w 0xbc1d1857d0142 0x40c53785268eb3 0x41421d80ff0882 0xe0c2b6875111ae)) (q (w 0x149e01783a3057e 0x23434d89d70c6d 0x2c9c30a87890132 0xe641d182bf0a4e) (w 0x267a293c759005e 0xe8c47d875983d6 0x2c7442a88f9005e 0x275c0758b2093af))))) (q (q (q (q (w 0x149c47a88d70836 0x3ae01783990746 0x2c821ffc3ff0dc9 0x2cbc075441b933e) (w 0xffe1ff86be81d7 0x1e5a293c1e90141 0x20f42fb499f818e 0x394598899f13af)) (q (w 0x13ec2ae499f805e 0x18443098499044a 0x38c4cf860f0c2e 0x20f42fc455d805e) (w 0xf224cfc6330bb2 0xcfc4908b27816a 0x38c072899f0aba 0xbc20f857d01be))) (q (q (w 0x2fa2aec0eb0a4e 0x29942af43c5878a 0x18b45378a65844a 0x98c21d84410e26) (w 0xf441f083df07c6 0x157601785670aba 0x1f420f8361118d 0x78415f806b01c6)) (q (w 0x14a203ec70f005e 0x15d420f80c701be 0x1cc403e88df005e 0xbc2ae807d8e1e) (w 0x2c9c1be436181d6 0x31c29387968a53 0x1576075802f083e 0x246c3c480990c3d)))) (q (q (q (w 0x1574316863504c6 0x14a419c80df0142 0x3ac1b0802f083e 0x264447869c8abb) (w 0x1c4c31c82630f12 0x37c06385270aba 0xbc20f85290672 0x14a419f80eb06c2)) (q (w 0xce6075802f083e 0x159c3898a650c59 0xcd4039452984c6 0xf8c294833f1036) (w 0xce41e883e107be 0x1f40758361005e 0x2c8a03ec0eb005e 0x107c19cc0c701be))) (q (q (w 0x23e40f4802f0aea 0x1f40758b1d10aa 0x14a6035883286c3 0xffc2be85831611) (w 0x16ec590822507a2 0x23d458e802f06c2 0xb343f743ff80fa 0x5c47182630632)) (q (w 0x10ac0398b070676 0x15f45968b090842 0xd84075885511f2 0xffc017807d11ea) (w 0x119c42d80be802f 0x5c0e740eb80d6 0xf442dd8b21044a 0x23d442a8b1d06c2))))))))) (q (q (q (q (q (q (q (q (w 0x5e017856700fa 0x240446f875104c5 0x1f600b802f11fe 0x73e00384010d8d) (w 0x1f420f835311cd 0x237c2be80070e32 0x1b64017890111fe 0x34c2ec4017802e)) (q (w 0x2c3c48f407d8192 0xd8601787b7085a 0x31c07288b50bed 0xffe34281e9005e) (w 0x38c2aec2bf1071 0x1c660178575018e 0x29ac390886f0dd1 0x18ba102c20509f6))) (q (q (w 0x157c11287af1652 0x17aa3a8c567040a 0x38c072860b11c2 0x1caa3c4c02f018e) (w 0x37c2be86330e32 0x21bc31747af805e 0xc623dbc6e30e3a 0x1eba18cc02f1412)) (q (w 0x38c43480c71476 0x5c18c802f0142 0x1d461eb87508633 0x1ebe319872b0dce) (w 0x8162b682050a69 0x118410289d70c2d 0xbc2be87af0f6e 0x1c943a886e4840b)))) (q (q (q (w 0xbc2be82050c62 0x18dc4378728840b 0x14d637587310e46 0x21a44038319040a) (w 0x5c06f80e301ca 0xc6601780a10afa 0x1d460178503083d 0x1d4446b82a506c1)) (q (w 0xd8618c802f002e 0x14d405081e90409 0x16ec07588ad007e 0x5c0938319083e) (w 0xd84218802f0afa 0x81659a85f881d7 0x14dc29c8a5b14d5 0x14d6017857d0ada))) (q (q (w 0xe6406183770ed1 0x49c29a4539805e 0x28443484310afa 0x21ec3344535805e) (w 0xfc29a86150bea 0xe8c50488690a72 0x5c1b080eb0706 0x3ae18c802f0142)) (q (w 0xd863a883731035 0xd8458a87a7131d 0x1c4c4ed8707101a 0x15f418c80eb0e1e) (w 0x1762075c017005e 0x159c48c85f713c6 0x5c31d80ea8633 0xd8646f87e681d7))))) (q (q (q (q (w 0x14d600b802f01d6 0x1eac537834d0a2d 0x1104081843d0e1e 0x14d4082843b01fe) (w 0x5c01780eb0afa 0x145e03680c481d7 0xfe400b8361005d 0x233229ac0eb000e)) (q (w 0xfe400b894d055e 0x3fc21d80eb000e 0x249229ac535087a 0x1c1fc8535055e) (w 0x23ea00bc01701d6 0x19540358a3b01a6 0x2245858043017e 0x105c4f6848909fa))) (q (q (w 0xbc2be8b0911fe 0xbc2ba833881d7 0xce4075841e8673 0xe7c42a8527163a) (w 0x3ae017801711fe 0xfe400b895f000d 0x31c45a40eb81d6 0xc6618c85f48673)) (q (w 0xf2c01189310489 0x31c2ba80b50172 0x15f407182bf01ca 0x105c133802f082e) (w 0x91205cc0eb005e 0x10c4cf88b70192 0x2a1404b88e515a2 0x15f42ba806b057e)))) (q (q (q (w 0xdf2133c02f07c6 0x2e420f8267078a 0x3ac00b802f073e 0x39419c89028173) (w 0x99e01780e3057e 0xce631284010c45 0x2e40e780df0e32 0x20f4301439f805e)) (q (w 0x2b4448143c58802 0x241c1d681e9078a 0xf160f48796875b 0x334481800d0025) (w 0x7a44d58a85078a 0xf8c19c8b330142 0x5c12d8259005e 0x2e40e7839f0db2))) (q (q (w 0xeb4050401381d6 0x4c2be841f000e 0x1b640758017005e 0x267a009c39f0172) (w 0xafc12240178e32 0xe7e53f80128173 0xe7c07587e70025 0x3ae43f87328027)) (q (w 0xe7e30184010c09 0x1a5434b8a730d39 0x15ec00943ad8c3e 0x159c4f14013805e) (w 0x149e5418012878b 0x23ec58588691079 0x23e401780e301ca 0x23a43ac88f88a6b)))))) (q (q (q (q (q (w 0x23e40f5883d1616 0x14e63ae8b0910aa 0x159e0358a5510d5 0x23fc017853911f6) (w 0x1d745848b1d0a6a 0x14e60f5883c8a6b 0x15ec29a456d91f2 0x1ebc3944535805e)) (q (w 0x4c01785350626 0x18143a983188c0b 0xc542ba82bf00fa 0x1bc009802f0a6a) (w 0x4c1838b248cab 0xafc45a4669805e 0x2c44009475180de 0x30404a89f88eb3))) (q (q (w 0xdec17387590f2f 0xc1c3e388d70676 0x19a4216802f0026 0x14e42f547598a6a) (w 0x1d6438786790e0e 0xbc29a83150626 0x47c3cb45398026 0x184415f8045032e)) (q (w 0x22f419d806b0bae 0xc5418985750f8e 0x1fa2bac013005e 0xe8c03580e3001e) (w 0x41407f860b03f2 0xbc18683150aea 0x19a421685390026 0xf5c2ec45398a6a)))) (q (q (q (w 0x19543a885e70bee 0xc5406380df0c0a 0xafc009802f0a6a 0x1f64302457580de) (w 0x34c3a846058a6a 0x2c1dc8b128cab 0x17dc2f985ed0017 0x19542fa85ef0bce)) (q (w 0x14e42188127062a 0x4c01785350626 0x49c15f85750c0a 0x14d418985390862) (w 0xee60378013005e 0x49c18383831609 0x4c01783130862 0x183c43786108aeb))) (q (q (w 0x38c2fc86170c0e 0xbc29a831301be 0x7a430246558026 0xbc29a83130e52) (w 0x2c30946058026 0x185c30686070c1e 0xc4c21881270c2a 0x14e41dc8013005e)) (q (w 0xb9c435400b8a6a 0xc1c302800b1286 0x4c1898431024e 0x14e41dc86550142) (w 0x1fa005c02f0a6a 0x182c0fc800f00d6 0x1954005810501fe 0xc5429c85750772))))) (q (q (q (q (w 0x14d4009802f061a 0x3e06988e08017 0x2e1fc800b000d 0x2a093c1471271) (w 0xc72005c02f0af6 0x2c009841513e2 0x1c6431941f9805e 0x7e601780df03f2)) (q (w 0x37c0fc87190c59 0x237c47341f9805e 0x4c0178a9f067e 0xf1431942e78016) (w 0x2c7c01783d107c6 0xb9c3ae872914d6 0x1c1a0fcc1f90016 0xbc0fc83b98afa))) (q (q (w 0x7e43ae872a83f3 0x37c15f801683f3 0x131401780e501c6 0x20f418c401783f2) (w 0xa144a18a85057e 0xf7c1f188df063e 0x4c01783d1058e 0xb9e17381f90016)) (q (w 0xb9c18ccb1f0015 0x250c4554017802e 0xa142fb80cd1666 0xf8c46f831f0c72) (w 0xbc20a82c707be 0xc64342800b0026 0x7e400b873107fe 0xbc0728ad0802f)))) (q (q (q (w 0x5c12d825f0642 0x2c00981f9098a 0x1244fe80c083f3 0x108c3c488e30cbe) (w 0x29bc3df834d0e02 0x1c3c33c87030e0e 0x3fc2208103087a 0xc4c00b81050876)) (q (w 0x2c009802f03f2 0xc6200bc02f0af6 0x1d74483852704ce 0x19c2ac4017802e) (w 0x5a133c1eb03f3 0x2e293800b0fce 0x2a00bc21b0b05 0x2152005c02f0af6))) (q (q (w 0x106c58e42858ada 0x91a173c8f903d6 0x2c2447d8b0b01a6 0xb9c244802f0afa) (w 0x23ec42a8b1d0436 0x91e017857b1636 0x2c173c2b30ec9 0xbc20e8b1e8633)) (q (w 0x149c12383218026 0xf1604a8916848f 0x15f458482851616 0xa16123802f11f6) (w 0xc7c483800f1205 0xe7c36c833d063a 0x149c18c83c91202 0x4c01782850132))))))) (q (q (q (q (q (q (w 0xd2c3c6400f848e 0xbc20a899d0016 0xa1419080990026 0x2572007c247001e) (w 0x15ec0074247842a 0x1f44a8400f805e 0x18344718610850b 0x220421082850c2a)) (q (w 0x30427e805f116e 0x28420e804502be 0xc3418a8313060e 0x19a40058013005e) (w 0x17e017857b001e 0x10ec4dc833d0765 0xfe4156890f131a 0xc1c005805f000e))) (q (q (w 0xbc007830d0626 0x10bc440405f8026 0x11415880c11182 0x4c017841d0016) (w 0x17c00783f9000e 0x243c21d836080bf 0xc4c183800b00be 0x4c017800f061a)) (q (w 0x38c21980be801f 0x17e007802f00d6 0xf8c19c80cd128d 0xf2c39a8903120a) (w 0x25c56882b30fd2 0x2c017800f01c6 0x1d7429a805f120e 0x100434481cf0436)))) (q (q (q (w 0x18a007c05f000e 0x18e03d807f0396 0x14d400784130555 0x3e017800b0026) (w 0x1f9a02fc05f000d 0xfe4487843b0f6a 0x3c183831300be 0x2e0058013005e)) (q (w 0x8fa007c07d0409 0x32430f40139022 0x145433e402f8bfe 0x73e005857680bf) (w 0x1c9436389a70dd9 0xa1657286ec840b 0x1c7a186c2c30569 0x8f218cc59d0966))) (q (q (w 0x27d4372423d9022 0x5ce09a8172863b 0x902102c2850409 0x118c5074285857e) (w 0x172a18fc6dd0c0e 0x35420543218016 0x1adc2f186031496 0x147c2e440d58016)) (q (w 0x8e600582388673 0xd8600589b10df9 0xe7e33b89a30df5 0x17a21d9c21b1585) (w 0x3642f143f99416 0x5c37a43ff8d6e 0x3642f340178dee 0x105606c85ee8803))))) (q (q (q (q (w 0x26fa20dc083134d 0x2c4b844338016 0x14d60358ace8a4f 0x35c50c4539818e) (w 0x15d606b860e8adb 0xc72302c00b0815 0x14544da46558436 0x1c8a32fc6c50ce2)) (q (w 0x2ec2ef405f80be 0x2ee52280d900d6 0x262a334cad900e5 0xfca36cc00b045a) (w 0xd9421582cd0ebe 0x1cd615f80ec8e33 0x1d4612b825907d9 0x1bd23acc0db0a69))) (q (q (w 0x1d762448415882a 0x1cd23c4c00b1109 0x14d41f7479781b6 0xfbc3cb87350f4f) (w 0xfbc06d87a68f2f 0x15e42be87968f4f 0x182406985e88f2f 0x1ed624487af95fe)) (q (w 0x122406385350f5d 0x15f41f787970a6b 0x290c1b085f68f2f 0xfbc1e884890dfa) (w 0x2c021b0c7970afa 0x1e5e1b2842b059a 0x19d22d1c4210b45 0x145433847b78a3e)))) (q (q (q (w 0x206c13647bf8d8a 0x20ce00589c484db 0xdec1f483eb10fd 0x244c19488191036) (w 0x285402f84991066 0xd8436c87bf07a2 0x28b40dd855e8f7f 0x1efc3c886d88377)) (q (w 0x1efe1b083d10caa 0xc662ce83190d7d 0x1efc2bf459d8db2 0x134a3dfc3610632) (w 0x27044aa84d38652 0xf4439d842b0ebe 0x16044c6481b8016 0x29e22c0c00b066a))) (q (q (w 0x20f600581fb0f62 0x1c640398ad90c5d 0x20f428883d113da 0x2c1b087bf1036) (w 0x134e269898c90ab 0xf443838717066a 0x134c136485b8016 0x1e92269c00b07a2)) (q (w 0x190c35386ff045a 0x134c38085bb04fe 0x216c0fd87b107a2 0x144442a83e907d6) (w 0xd843df881b107a 0x19a431b46438436 0x1efc1e889ed0e32 0x1e42321c00b0c86)))))) (q (q (q (q (q (w 0x190c1f483eb09a6 0x1efc1b0881b107a 0x190e03589a889a7 0x1e44334c00b14f1) (w 0x1ec426987970e76 0x134e3df836103f6 0xa0a37fc73b0db1 0x3e437185ad04d2)) (q (w 0x125c250850106ca 0x15842af825105ee 0x8b41e883370f4a 0x190436f86a308f2) (w 0x2c10d86b50966 0x1bac37381fb0f62 0x9461b087bf09a6 0x16ea134c3610b39))) (q (q (w 0x3c438c8797087e 0x1bfc128826906ca 0x1ec41d9426986c2 0x15ec128428383f6) (w 0x1bd43ae859e85ef 0x10e219bc9a70e3e 0x3b42e982d7023a 0x12741168605069e)) (q (w 0x280a08ec5610abe 0x1c1408e80c70f46 0x136c2c186f70c8e 0xade02182b6823b) (w 0x6340cb87950bde 0x14e430742d78016 0x1bd416b85d301ae 0xcdc041811d0e3e)))) (q (q (q (w 0x47614181fb0f62 0xfbc3cb85250436 0x9441b083d105ee 0x1af428f86708507) (w 0x1c5428f867c85af 0x174c0cb85ec866f 0x224a1a7c0c701ba 0x147c38b834f1366)) (q (w 0xf4408e80a10926 0x14941b081fb0f62 0xb0c166832904a2 0x1d44039835507da) (w 0x9a414182f707de 0x19fa08ec21b0016 0x1772128c7170a3e 0x1e5c32a42698a3e))) (q (q (w 0x4741b083d105ee 0xd3e005840c8507 0xf441a786431395 0x1b7417c87510506) (w 0x47437386b505ee 0x1c64102411d86c2 0x1c92102c11d07a2 0x274438985c90b02)) (q (w 0xfa41f5857b0507 0x1ec411683d1040a 0x47437686c703f6 0x2c4ff420586c2) (w 0x1e5c392829b05ef 0x1ec41e882050dfa 0x1cac37686c703f6 0x1cc2102c361023a))))) (q (q (q (q (w 0x7ec3d8822d1296 0x1c7439586c70966 0x8141b0857b0016 0x190c30b4365823a) (w 0x2c1e8840d01ae 0xd943a886fd05f2 0xd8408e872b0d8e 0x20cc381411d840a)) (q (w 0xd86208811c840b 0x1d441ad87a70769 0x1bda1b2c11d06c2 0xfec308440d9592) (w 0x2c2b0840d1332 0x12762c186f48873 0x128630285831405 0x5c25089af0e3d))) (q (q (w 0xea42bc83b30436 0x1ec41e8879706ca 0xd8408e838303f6 0x26cc05f43b38016) (w 0x1c5a250c0db0016 0x1ec425044d38a22 0xdc05e44a183f6 0x10040dd80830a03)) (q (w 0x1b7410d840b018e 0x2704194895b0942 0xe0c0fd87b1085a 0x124a0ddc00b076a) (w 0x6ec03580db138e 0x1d441f783d1076a 0xd6c1f682c3059a 0x6ee1d98361023a)))) (q (q (q (w 0x2c35b89990c05 0x10e42b6840a876b 0xe0c11683d10436 0x15e400b800b0752) (w 0x6ec1d483b3076a 0x1ec408e838306c2 0x15a00bc3d103f6 0x6540c980ed03ce)) (q (w 0x124c098821b0ba6 0xea430486ef09b6 0xea42bc86f70f6a 0x280c2b683fa80af) (w 0x8b41e886050af2 0xfbc02b83a90706 0x1ec41c183a9076a 0xecc0dd801707a2))) (q (q (w 0xd841f682cd0586 0x5e0fd811d06b6 0x1c7202bc7b70dc5 0x64e3928731137a) (w 0xd941d489990c2d 0x5c37e838307a2 0x5e005811d06c2 0x1c5208ec51f0d09)) (q (w 0x2584391419595ae 0x6ee00585c90dea 0x10ec07f843d1299 0x6ec2e5819486c3) (w 0x1bd20cac00b07a2 0x1e442e441bb8aea 0xf4418f81950376 0xc7e0058ab0832b)))))))) (q (q (q (q (q (q (q (w 0xd9635b84b90de9 0x39a1d9c4d30e51 0x34431340e78432 0x10e628f8676876b) (w 0xb2a250c67b07f5 0x149621584d384ea 0x1c0a29cca0f0c05 0x7322bac6bb0b92)) (q (w 0x7360058555010a 0x175a2c0c57d07dd 0xf1606480cd078a 0x17e404a891700f9) (w 0x8544ce43c5878a 0x1b1a2cec88d050a 0x16741d645718ae2 0x105c1e880170b02))) (q (q (w 0xeb41f783c507de 0xf161e880170b02 0xf14071806b0ff1 0xfbc00b83d1075a) (w 0x248c34b43ad8b02 0xf1634486950d3a 0x187c3c187b30cd9 0x1ac13d889e8b03)) (q (w 0xfbc4f68581005e 0x274a2c0c0170d3a 0x160434d459d86aa 0x16061d68719002e) (w 0x25ea2d6c791127d 0x16022e5c2cd0586 0xfcc16682c312f6 0x27b41f787190b3a)))) (q (q (q (w 0x8c40de43ad875a 0x2c3c88aec837b 0x17b408685dc8b03 0xfbc2bd83ac8b3b) (w 0x19060218024875b 0x15e4320814715a5 0x177c3c4868e8c87 0x1e242fa46558d12)) (q (w 0x15dc40185150dbf 0x1d6c0018ab301aa 0x2c32185790142 0x5c1e880db01ba) (w 0x28c063830d08f6 0x28e1d6857d0152 0x2a635b8a4b0a71 0xf443c484890bbd))) (q (q (w 0x177a29cc57d0d1e 0x14e452280d90a52 0xeb42be86890d1e 0x2c32b4539802e) (w 0xe7e005839e8c87 0xeb405189a50a71 0xf442be86548a73 0x200c02d86de8cab)) (q (w 0x2acc06a857713a2 0x1ac10a875b0006 0x2c04580bf133a 0xf4432a857d0af2) (w 0x28c23d83ad002e 0x16e1d684890a72 0x1eba06ac0bb0d1d 0x22c24480bf00d6))))) (q (q (q (q (w 0xeb4051805b0afa 0x16c00b857d01aa 0x2ac02a405b875a 0x65405440a3934a) (w 0x2a619483d1108a 0x1bd437983390ced 0xce600583ba832b 0x1bca1ddc08b1089)) (q (w 0x298c13644398872 0x248a29cc3e907d6 0x1a5c41983290b46 0xf4434486950d3a) (w 0x2c2e88ac28b47 0xc8402f85768ba3 0xf4427785d100bf 0x15de00583290632))) (q (q (w 0x17442dd81a90465 0xf4435d86c50ce2 0x4440a980548467 0x8140a9c5bb0662) (w 0xca42bb82330506 0x105c208888d04da 0x8ce1f583e907a2 0x1b1c35f865f0d81)) (q (w 0x1d6c02f826d8016 0x2c194831907a2 0x17e119843b0a72 0x17c11984d30b75) (w 0x1d6c1368283040a 0xca411983eb07a2 0x15fc1f4805f1382 0xeb423d805b0b46)))) (q (q (q (w 0xbe438f405f802e 0x17042cb80f2840b 0x88c23f8483026e 0x1a5c14d85830932) (w 0xc6434486950d3a 0x2b0a079c1670886 0x248c37b4223842a 0x3ca119c6fd0dea)) (q (w 0x28e1e884db0146 0x1202079c08b0c81 0xc6436386bf113a 0x446088847084db) (w 0x16c23d80170145 0x4c413640a3875a 0x22e4122426d8422 0x7d40308489018e))) (q (q (w 0x54276854103c2 0x202c534808f0fe2 0x50c005875b0006 0xf141bd844f057a) (w 0x16c1d680a30842 0x2792141c05f002e 0x1b04338860301ae 0x102c11942bd8d6e)) (q (w 0x10840478061018e 0x812030c00b0706 0x2c17082df0536 0xc03082bc840b) (w 0x202c2bd83d10eb6 0x10ec4c382cf0752 0x10841e282830016 0x16c1d6805f0146)))))) (q (q (q (q (q (w 0x2c4f44061802e 0x103437e4283841e 0xca427782828663 0x10841e2847b00c2) (w 0x812030c01700b6 0x84c277837b04ca 0xc6406080310036 0xf1456184210466)) (q (w 0xf44210847b002e 0x2c2448ab4840b 0xe0c1d482bd0466 0x2ac0528215040a) (w 0x1084030875b0006 0xf4402d83ad0af6 0x18600580a300be 0x167c52283a905ed))) (q (q (w 0x1a5434b868f0536 0x45c17a42058d12 0x4dc0a185c1020e 0x136c047821104da) (w 0x1b1c31e86b90886 0x1afc36389930b06 0x4de1e882230d82 0x4c457b81590471)) (q (w 0x267406e82111172 0x4dc00580030116 0x97c1e8857b040a 0x1ebc1a741378eb6) (w 0xeec24487c102b2 0x15ec1028137042a 0x1843af83ed07a2 0x5c02f857b0146)))) (q (q (q (w 0x17e02d847b075a 0x13bc240881f0639 0x11ec1e881530842 0x1b9c37686e50932) (w 0x26d2030c6e10a72 0x1843ad800b0cf6 0x18637386e50dda 0x18436e89eb0941)) (q (w 0x186373868d08f6 0x272a051c2150639 0x1b7409bc59f0776 0x1a3437380610af6) (w 0x5c1e8805f0d6a 0x17e02d8319075a 0x1a2434a88330d39 0x101c338406187a2))) (q (q (w 0x1c8c1c7871e8287 0x45c2b0855f0c8a 0x16ec08385c904fe 0x15d456181930f9e) (w 0x8a40558791111a 0x11ec1e88215044e 0x270419480610272 0x16c02f842d0ebe)) (q (w 0x2a208bc3ad002e 0x15405280ab111a 0x11ec4e0832900c2 0x1d7c08b8017075a) (w 0xc642d6805f085a 0x2c23d805b00be 0x4e41e880a280ab 0xeec23140618dda))))) (q (q (q (q (w 0x1b9c03086dd1336 0xf4402a86b50d1a 0x15602d83ad002e 0x1862bd83d10409) (w 0x50a051c57b00a9 0x296005831905ae 0xfea054c14701e5 0xc3405440f38a3e)) (q (w 0x10b43af83ed059e 0x15400b80610146 0xeb423d805b00be 0x1c7c0dd859e8153) (w 0x15b42cf41178b92 0x6541dd811704a2 0xf4405280a90eb6 0xeb423d805500c2))) (q (q (w 0x16c02f80a3002e 0x27ac079867480c3 0x1b8c35a857b0dba 0x17c02a80610dce) (w 0x2a5202ac47b00b6 0xeb41e880bb0f4e 0x15f400b868f0d36 0x19b43c189a280b7)) (q (w 0x2c34b84b30d36 0x5c344805b0f62 0x61410a885080b7 0x105c4d2405f8482) (w 0xb0c3fe4061875a 0xd6c03940a3859a 0x28c1f680a586aa 0x15403087510f2e)))) (q (q (q (w 0x149459640a380b6 0x1604054c42b06c2 0x28c3ad80550afa 0x3ce0f488fc8177) (w 0x1a143988a4d021a 0x2ec2a388870e3a 0x1e4439d875b0006 0x154051857d0152)) (q (w 0x172c1f640a38016 0x1d4402d80a9814a 0x16e02a80a30f2e 0x28e3cb87510151) (w 0x19fa054c57b00b5 0x167a05dc717021a 0x167c34b411781ae 0xf44344868f01aa))) (q (q (w 0x16c2bc83ad002e 0xb0c249814d0152 0x1d4405283ed059a 0x16e02a80a90f2e) (w 0x1b8c086846101e5 0x149432c873b0dce 0xeb42dd80610afa 0x5c34686e100aa)) (q (w 0x16c37586750cf6 0x5c34680550146 0x1862bd805580b6 0xf4409b85790dcd) (w 0xeb403086dd0d1a 0x15402d80170d6a 0x15602f8244802f 0x1bda02dc9570d6d))))))) (q (q (q (q (q (w 0x181a02fc63301a2 0x19d2030c60f0aa2 0x22c436240a38cc6 0x145428d872c814b) (w 0x1a0428786828153 0x12e439140d58152 0x12e439240f38d8a 0x2c1b541378d8e)) (q (w 0x50e005840e8273 0x10220a9c00b077d 0x2c1b741938016 0x6ee0058370832b) (w 0xf02102c00b06d9 0x2c16f42238016 0x8ce00582da844f 0x23ba11cc00b05c1))) (q (q (w 0x2c4c0426d8016 0xa0e005896284ff 0x212a137c00b04dd 0x2c2d542d78016) (w 0xe005800285b7 0x26d216fc00b146d 0x2c0d942e18016 0xbd600587948367)) (q (w 0x262a17bc00b156d 0x2c407430d8016 0x4ee005813a863b 0x29621adc00b0a65) (w 0x2c54843618016 0xdb6005894a86d7 0x25b21b7c00b1011 0x2c57543718016)))) (q (q (q (w 0xeb600584c8871f 0x1e2a1dfc00b0a55 0xf5c219400b8016 0xf1603381948783) (w 0x1a4a1e0c29b0781 0x265a10fc62f043e 0x260c16543d78062 0x261c3b382a30862)) (q (w 0x9dc054870b0736 0x176a1f6c585155e 0x1fa40bf8613018e 0x8c1bf856f00d6) (w 0x9dc1658021003a 0x16141f682b10862 0x11446043ed955e 0x161455783ed07f7))) (q (q (w 0x36c16b863487db 0x1be4393872f05f2 0x2a4063857b0af2 0x1c9a203c3ed0d86) (w 0x15ec37c44098af2 0x103603589368817 0x1a62203c407155e 0x15bc3aa440f81da)) (q (w 0x51c06e88148823 0x61401e817f123a 0x104412280030be6 0x79c2b789e50482) (w 0x2a201ec4070c26 0x156c39744118af6 0xf437484110df2 0x102a01ec3ed0d86))))) (q (q (q (w 0x184c054803d01ae 0xf60548409080e 0x199a054c5d30e5d 0x34c3a243ed9476) (w 0xf601e8680880f 0x1cba208c57d0e4d 0xbc41a7447187a6 0x120e06c82448903)) (q (w 0x50a250c5790e59 0x158c2b5856f077e 0x132625a81ce877f 0x17ca269c03d039d) (w 0x34406c86350912 0x13be264866689db 0x1496116888d0d31 0x2543c6452b839e))) (w 0xa67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(1,11677450286),(2,4612235521360111566877),(3,1753174),(5,8080583716078418067488),(7,85772108693537),(9,702595630690140208),(11,1094496220117393614),(23,837755302798901281),(26,53199119357155448965939336),(28,129204428857489),(29,114363102445713),(30,16241320050),(40,9003105606939157643476),(42,6899870506964811710496),(43,126458467901530),(45,1008919576698273825),(46,65288783476248604570755208),(47,1080987066341130273),(48,1053962169773678616),(49,65289816399338940839149704),(57,8486475169637500305608),(59,13892706350),(62,85771570913305),(64,11745468561),(67,122407096840672632358789126),(79,9135411188751258165245873797788206449078548275226),(80,54),(81,128657491189814),(82,1117025762320228430),(84,1089933785946259488),(87,66498742218954119836795020),(88,15704998011),(91,4464503913093844484121),(92,1116976274632736800),(93,1080990361922691111),(106,16644980855),(115,32439351377949),(116,8375353294700285845542),(117,601708682971479263127449272524),(118,68723436617760),(120,9187573052624927908041),(121,1117021364273741935),(122,247607957310063223078939590662),(123,194621209395299),(124,14905419600110310195234),(135,1094495120404332701),(136,1121523314097250473),(138,13893157024),(139,508960090381475865),(140,15772434607),(141,15772385499),(142,8322474087),(143,88514847244336),(147,126456387985550),(149,128104850071694),(150,534850549165912247018506551433),(155,128656685891695),(156,531473140380483654),(157,563014832191529019),(158,842269349196808334),(161,53332220182560),(167,132506923425967),(168,1080993118353457324),(169,549489738181591066),(170,72842392849285071648571453),(171,1094504467595583690),(172,1080977169931051089),(173,1067478468093370536),(175,131957167612079),(178,16108069005),(182,34760712756848120325087279),(185,32341680539510592244146190),(187,33249260347934903093248014),(189,11879637135),(190,129208053096635),(199,279256165400182801),(201,53332488683600),(202,531473140380385302),(205,8892357563210970554536),(209,1085492866602901649),(210,544997681010171936),(213,1099011915513651410),(214,113811198754843),(215,129206509232294),(217,64878568890427),(221,531472590289027094),(222,62126433886240),(223,8892262991467153580202),(224,12483764403),(226,66497856869826268782346380),(227,1094498968963571898),(230,73753440528493400023326749),(231,67078129041470),(232,96218006110353),(235,37783322453789322389086250),(236,549472143847866410),(246,1094498968896454834),(247,698125016478736434),(252,4243142982560129671193),(254,4538444011226526048294),(256,995357646566055968),(257,563016477834666016),(258,531473140380483606),(259,549471593488007194),(261,1085496717980950733),(262,6161892629037869097010),(270,4612194984015260246045),(271,8486340029207381065789),(273,549489187821797402),(275,495439944778039310),(281,495439944778072134),(282,8855495625550381531290),(284,495439394686681102),(285,517946946456313882),(286,5755663406613628583968),(291,103907607314479),(296,131956831346800),(297,12470512451469747757074),(298,6604483882421463040082),(307,4464630027627574779929),(308,79172823998480),(310,563000537063768138),(311,807170154837630486127003123784),(318,8486466158589753516232),(319,563016481593212990),(321,549499633517707319),(322,1116976274632835104),(325,126457663250569),(328,1094502817254269129),(332,36876296268389994860224554),(334,1080993118353195051),(335,563017031415988283),(341,129207382007995),(347,96217804783761),(348,1040449725382910150),(350,8855446074957014614063),(351,16644243513),(354,129207784546474),(356,1058460825156141226),(357,127008761233582),(360,1094502817254269082),(363,563003285104230429),(364,129207784521915),(365,149741855744620889021833260342896732192834),(366,4058765631409378418702),(367,68725987016733),(368,563014832191529022),(369,4501523500931586908186),(371,1094503916833038551),(372,8892357580805170086086),(377,129205234262173),(378,12483674158),(379,414381198463688730),(384,8412701696994047139994),(386,8855139796093801996316),(388,1085492868750647503),(389,1058460275534569670),(390,563014831990071358),(391,12685099187),(392,1085485721589465289),(396,131957100494959),(398,563014831788646462),(399,74962256181087482048905248),(400,4501487489728901693519),(401,1080987069898670224),(402,12416573609),(405,9150666051479267909830),(406,113809990828177),(408,1080992568462647392),(409,508960090113040416),(410,74962366992199753001500882),(411,128658296463466),(412,549489738181656650),(417,133055739773139),(421,16241893555),(422,1044962122311327951),(423,53332488618016),(424,1116975727226069046),(429,64877025058838),(430,1094503917571219669),(432,74961001559291691874877472),(433,4612235510914348630090),(434,1053965471932342368),(436,113810192154769),(437,74961001559291691874869280),(438,549505682375499838),(439,4501523518525920698394),(440,563003285641101341),(451,563003285842837578),(455,117655663566870),(463,9150593933954060648510),(467,1026940026482163865),(469,4612208499212188868637),(470,302093037066712476840926576672),(471,1117015867454570701),(472,1008925627905581208),(473,1117024664419229808),(474,981870487184031777),(476,15369773168),(477,118210050629785),(478,508940846780121105),(479,36574396877392164984053792),(480,4612167953620597694493),(482,4353827965996116664345),(483,10738581527),(486,990912328638873675),(491,644071377401937999),(492,563012079788089376),(493,544992183452057647),(502,8929007820690331992096),(503,123160135155868),(504,15839617250),(507,4612194978517701885969),(508,67705159123724544405626912),(509,127008023109834),(510,517963990832963654),(511,1008919575892967457),(512,981863890114265121),(514,8670996659618042208458),(515,30789479899153),(516,136905438937200),(517,136905438937184),(518,14429716633),(519,8929061869933241499680),(520,133056007389296),(522,1053965467771551777),(525,698116772289273935),(530,194620672491619),(531,15772016806),(532,563003285842771994),(534,15705358563),(535,16242229475),(536,16242262243),(537,414381198463688733),(538,131957100691567),(539,495422350444281870),(540,126458870554720),(546,544969643799273504),(547,1035951066040360999),(548,1089999766509469807),(549,4058752127206894788655),(553,66524144877606),(558,1040455773166624934),(561,9150566928848098377817),(562,1080993118353318063),(563,118761685926041),(568,1089933788496765019),(569,1080992019110232232),(570,68723436617776),(571,1117024664621220008),(573,15705260155),(575,563012083009732682),(576,114905475416096),(577,436883252473888785),(580,1286289),(589,1089973926174736538),(590,70730425151812910870921276),(591,1094503917571096746),(592,133057081180274),(593,508960089509019662),(595,1085496717980573866),(596,131957302051020),(597,131957302050988),(598,131957301805228),(609,118478862892864009660907566),(612,549504033309048879),(613,136349911293980),(614,8375353294700218466342),(615,6862625694617493258272),(616,1035941176476033082),(617,1089938187684266046),(619,16242131067),(622,1117012562409168989),(623,74961444159539076825546784),(627,133053457711258),(628,4243192539750297198647),(630,133048558166049),(631,73146432103126749370261566),(638,10738704526),(639,14315123789751940145186),(640,87971266216081),(641,15101305039),(644,9187568539678377894089),(645,134706416484532),(646,1117026313418735794),(651,117658080182414),(657,544965794635972625),(658,133051645313087),(659,68727396483131),(660,118209245290641),(661,8928944774693931335790),(662,10738647185),(663,129207784661167),(664,8855446081551400108064),(665,15772115122),(666,123159732002849),(677,16242262139),(684,517946396499173398),(685,4612194978517702271008),(686,9150269676426935664669),(691,123709487841433),(694,1035911485165674529),(696,113260167282749),(705,563012083009683516),(706,16242229367),(707,3800470679781707800623),(708,15089887040847405711394),(709,8486479672687237652682),(710,14499591248083033849922),(711,3187043),(712,1008919573678522415),(713,111613048217754),(714,1080983764786307162),(716,15436791927),(717,133056746512539),(718,1035907082286850064),(719,508960090381475872),(720,1058466323519676623),(722,14942313105852063088706),(723,15052993570294320398402),(727,1085496717980852429),(728,4243165518152532975642),(729,126457662529583),(730,8966104026902922125513),(732,1121523315976560841),(734,1058448728716075162),(735,562999985160208413),(737,53332555817014),(738,563016481593065532),(739,8043708243429020074062),(740,531483586009358398),(742,8855486620551492485288),(743,481935193277063182),(745,68723436552224),(746,125908444364911),(754,8255266870),(770,53332488683552),(797,15772287183),(799,4169401059855294529565),(801,74961444524348241982791712),(807,14905419600110645796898),(808,1058459725644292241),(814,132505849684113),(816,8523422700980246069390),(818,97315168149536),(820,67078129041467),(821,66800604784014498437742734),(825,463901001410535438),(829,136354072551514),(837,8265105217604838694970),(857,15369650290),(868,1053965466362183771),(869,131955220668463),(870,136349105987600),(874,8855401009271242760281),(875,9150233612995166330912),(876,563014831990071355),(921,1094495120471548102),(922,1116976278860685344),(923,129206576603281),(924,508960089509019718),(925,131956832059503),(926,125359158403281),(927,113813011112078),(928,1121529913046376658),(929,131956831797359),(930,30789479956497),(931,35667370426252419142180911),(932,9150621011629736509529),(933,9150666047626010296409),(934,1062978718636040394),(935,851283146058317978),(937,508940846511685649),(939,1094503917638443206),(940,14429692057),(941,1425471),(943,133605831188693),(944,1058466873409683663),(945,1040450275608486038),(946,1094495670428688586),(948,8412692695292820635790),(949,1026937277166215368),(950,114363102486726),(951,1026937277300465809),(952,102816485294234),(953,1058472370632253582),(954,1058448728514674830),(955,129758144454826),(956,8855139751011073515552),(957,8855419025868775497821),(958,1080949679992578107),(959,4464643554371925893176),(960,128657491705979),(961,1523775),(962,563003285842821152),(963,584374197026853189020225249420),(964,436899746691678225),(967,16644751479),(968,16644882551),(969,8412728729038447386839),(972,123705125642382),(973,119861129699418),(974,129758144102575),(975,7490080713748104462364),(976,118208238657678),(977,118208238665881),(980,113811198836890),(981,1116991675178483769),(982,9597583406),(983,123155504037921),(984,14631256187),(986,123155839647777),(988,1121530461661241528),(989,68723436568618),(990,32438814482449),(993,65289853522526062886723734),(994,1058449279075877039),(995,1026944424327389391),(996,837768498281513083),(997,120409074057386),(998,1080993118353580234),(1000,3837386685927263756335),(1001,14362312823),(1002,132502896590993),(1003,136354475016249),(1004,13892845725),(1005,13893066912),(1006,113811266068650),(1007,1121529913046393045),(1008,963869287847886934),(1009,1026941125456781454),(1010,98967590600828),(1011,14765744335),(1012,11745362074),(1013,16309330098),(1014,968389932254576791),(1015,129758144315567),(1017,120409073827982),(1018,4612231017210325721117),(1019,8412701699742960402574),(1021,11745312918),(1023,15033172031),(1024,113811198787734),(1025,136354475204704),(1026,1094504467595583658),(1027,127008023118031),(1030,13960339654),(1032,10469482555),(1033,16241868923),(1035,96768768688283),(1036,136349911801884),(1038,12550799535),(1040,1094506666081501295),(1041,131953878589552),(1042,72543814295617704243101838),(1043,131957100232815),(1044,133605831123122),(1045,1058449279075868826),(1046,1053965465556877359),(1047,1053965469784858720),(1048,123159933321309),(1049,4612167954171159003215),(1050,1008923428546551952),(1051,4612231018861204013112),(1052,562984042040131613),(1053,35667112144808293027143702),(1055,12617998506),(1056,85771571437601),(1057,86321998798998),(1058,118208037339289),(1059,16644513965),(1060,1035947767102824487),(1062,131957099815024),(1063,35667554709024130031992854),(1065,4501487472134567878682),(1067,1117021357562339383),(1068,13624410257),(1070,4353710854811471257622),(1071,544992736026746935),(1072,1008927826727501980),(1073,97310940299296),(1074,6604465837232668205078),(1075,103366643802266),(1076,136349642858551),(1077,123709487784078),(1078,1080992568060108912),(1079,563012083009675293),(1080,481918149437308975),(1081,4612194984015663161404),(1082,120960977617083),(1083,111612981035162),(1084,4464643554371321651225),(1086,10335928343),(1088,15772434587),(1089,15772434575),(1091,131956026073200),(1092,66524144861216),(1093,96216797241383),(1096,36876591447815424003498039),(1098,14698561738),(1099,5571448169104933314598),(1100,96218677321870),(1101,96218408771726),(1104,1094503917638443174),(1105,1067464173972308110),(1106,96768768688143),(1107,96218408730766),(1108,121510666354899),(1111,8264825944947636494359),(1113,1058466323049865370),(1115,131953073455153),(1116,131951059410991),(1117,14765744330),(1119,1094495120404332698),(1120,1040449725315760270),(1121,85768417288283),(1122,13960339611),(1124,11812593824),(1125,8966144560948835467414),(1126,114363102478511),(1127,1067478470241165512),(1128,111612242813070),(1129,14698070158),(1130,1080963428250878096),(1131,1026944424662982860),(1132,37783433413511580656353362),(1133,120410617782426),(1134,4243188036150669795353),(1135,1026944424931451080),(1139,14765744338),(1141,73451135912689123112706255),(1142,1040450275608510671),(1144,123705327009934),(1145,113813011087535),(1147,10738679953),(1156,508960090381475869),(1157,131957301944492),(1158,120409141239978),(1159,8855495625552529318092),(1160,123156980039743),(1161,563009333156601885),(1162,119857237205085),(1163,15100756113),(1167,13892845718),(1168,1094495120471548054),(1170,8486466158589753508040),(1171,1040455773166624942),(1172,67623992098848),(1173,1058466322915647686),(1174,119861331804371),(1175,1013430326775750810),(1177,133056142303399),(1178,1026942225773822109),(1180,126455582638222),(1181,127007620407462),(1182,120409141239986),(1184,544988885387018265),(1185,1026938926232289433),(1186,1026944424662892697),(1188,563003285842886688),(1190,1044962122310992040),(1191,9150125554641588838432),(1192,30239791251481),(1193,120407261945998),(1194,1080993118353596618),(1196,1053962166686457949),(1202,123705595478158),(1203,1121523315238314134),(1204,1117021362931589240),(1205,4612235521360850067547),(1207,1044962121573064870),(1209,10335928353),(1210,544997684231815238),(1211,13892796566),(1212,120410617757883),(1214,436883252742389785),(1215,13893189830),(1217,114363102445743),(1218,113813011087406),(1219,1121521666105204940),(1220,123709420740759),(1222,8966198612941531087050),(1224,8375353294700285845574),(1226,120960977207450),(1227,463918595744325646),(1230,12617998496),(1232,1080992565912625264),(1238,1121523315976626377),(1243,4612217503663067455550),(1245,117658482851992),(1248,1117026313418997970),(1249,121509928083611),(1252,36876296263881447094837295),(1254,10469498908),(1255,1022385842474016842),(1256,16644014199),(1258,12550668430),(1260,279256165937053721),(1261,125908511481958),(1262,103915862720668),(1263,103915862761628),(1264,126457662636143),(1266,508936997617008665),(1267,1058470170803527855),(1271,8670983144970063831185),(1273,136351925067834),(1275,119856432111632),(1276,133605831098554),(1277,8966203116541158547657),(1280,1035947769452257382),(1281,1080947480969617441),(1282,968387731754713263),(1283,133053457752218),(1284,118211460325551),(1285,563012079787966481),(1286,981886983549706264),(1288,990912328639144093),(1289,1094503917571219657),(1290,136355548946544),(1291,74962256293718161576280232),(1292,126454038716440),(1293,127008761233455),(1294,1058466322915647630),(1295,1013423729169260689),(1296,1117024664621293736),(1297,1117015867252736089),(1298,436899197137412125),(1299,1080981022584717456),(1300,1053910488633172043),(1301,7896134288640320413774),(1302,549472143847866394),(1303,11812593830),(1304,11745362070),(1305,460557220555862567430465732640),(1306,1080977166776803382),(1308,8855473044873370263623),(1309,62126165450784),(1310,120406858768467),(1311,73450914556265487358607560),(1312,8670996655768945770638),(1313,927820696397815889),(1314,837753100084658209),(1315,8486430117692468551751),(1316,11812593819),(1317,9150512885652569923662),(1319,11745362077),(1320,9150422813660022513722),(1321,120960977207453),(1323,8265069165717538734161),(1326,74961665921321318558793817),(1327,8634098664021563957402),(1328,1116976278793887833),(1329,8412728729038313152669),(1331,9150675030637351862389),(1332,124806650757288),(1333,1090003059340124272),(1334,9150566931049000927325),(1335,1099011914909573335),(1336,4612194978516896579613),(1337,563012083009683485),(1338,129207314825403),(1339,1116978477548707933),(1341,133605361377451),(1342,123705259655192),(1344,4612235524110098858013),(1347,549472143847800858),(1348,128658296397871),(1349,8265123242997524987979),(1350,927827291655610446),(1351,128655343706227),(1353,16242098299),(1355,73148276912643758413807648),(1356,517946396499173414),(1357,1008905284121591904),(1358,1035926881885814886),(1359,1094495120404390089),(1360,129758144315547),(1361,128657893843040),(1362,123159933050976),(1363,1008926726678200416),(1364,1008917925350826080),(1365,299617156619161784526542594073),(1366,1080949679992873053),(1369,128656685785135),(1372,963853891463290969),(1373,8486186877131357364311),(1374,12550668433),(1375,1117010365802012700),(1376,8043708236831480209423),(1377,72544183180912846174797884),(1378,1053944575707963435),(1379,69823878775441777262977166),(1381,810742502201974899),(1382,8855328947281171587153),(1384,14698152081),(1386,133605361377430),(1389,3800421136337515962385),(1390,113257952690235),(1391,128652525133840),(1392,837748703783444496),(1393,1089973374606598168),(1395,8043618171438351753274),(1396,4169428079254035619857),(1399,128658296504431),(1400,9150593984536695742522),(1401,1053968769125048378),(1402,9150566911255912357917),(1404,1117024664419237999),(1405,136347697217627),(1406,136351925100664),(1409,563017027590373402),(1414,14698537110),(1419,120960977551547),(1420,120960977576123),(1429,806210860665462831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6401e85270e5d 0x135c01e852a8a73 0x31c066863507c6 0x1b0c25984ed0df2) (w 0x17cc2be87270a06 0x14aa2a8c4ed0df2 0x154401e8ad109ae 0x1b0a295c4b3018e)) (q (w 0x13b437c852b0a06 0x14ae25981ce8a07 0x13b437c85030821 0xb4c06388588a07) (w 0x140c063841f128a 0xa427686f90e16 0x31c281841f128a 0xa627686f90e16))) (q (q (w 0xdc02980790185 0x31c20f802902ca 0x13b437c85030afa 0x73c15584d68053) (w 0x199c29382310d32 0xf425484ad0102 0x25434c40798e5e 0x125439082e1045a)) (q (w 0x245c010859b003e 0xc6c397803d00f2 0xa418a86c30966 0x1be4281857d0e4e) (w 0x10c277402989da 0x3043938a930a4a 0x31c01e857d108a 0x33431a84ed0df2)))) (q (q (q (w 0x18d404480290be6 0xa601485f3019a 0x17cc06484890c69 0xa6014861301a6) (w 0x103203cc231039d 0x28ec393408181c2 0xc5611281bc82cb 0x1a0218dc3c312a9)) (q (w 0x12d403c44a993ca 0xa34143892a89db 0xa3603281ba850f 0x51c44c813d020d) (w 0x140e1c6833289df 0x5fa193c04f064d 0x15340e7452593be 0x153614b85cc8a4f))) (q (q (w 0x8ea2a8c1830005 0x12dc37a423b8432 0x15d63ad80028abf 0x15de116854f039d) (w 0x1522c0ca010e39 0x1e3c0e740558292 0x168e51380ae8b2f 0x16ae36985210cf9)) (q (w 0x15bc12281d502e1 0x6c28b41718ad6 0x16b607089d483ab 0xbb22ddc4af039d) (w 0x12ec0e7417b82f6 0x11f40a945cb8a8a 0xe242d341538ac2 0xcfc0dc447d870a))))) (q (q (q (q (w 0x169e0cb87bc8373 0x73a2e8c3d50865 0x7a434d45db886a 0xc7419f85848c7b) (w 0x36c49a806d135a 0x1bdc2c182250c52 0xe7c1e886f10af2 0x297c37a86b70a8a)) (q (w 0x20bc48883cf0fee 0x8444338023029a 0x31406086f1041e 0x31c3eb8240841f) (w 0xc7606087ff042a 0x2a9a1cfc5330939 0x27740b080250b06 0x15e437b839f0412))) (q (q (w 0x83c10a80ab063a 0x58606086fd07a2 0x196c003852100f1 0x8440e184ef0372) (w 0x2aa401183650426 0x21d458b82ab0fce 0x19dc37e86f102c2 0x230426a88d082c3)) (q (w 0x6e60218a09069a 0x826299814d0935 0xf12107c51b0cd1 0xe2c302431d8722) (w 0xe46264800286cb 0xe7e158814b0929 0x217a1e2c2ad0809 0x4843ba440588be)))) (q (q (q (w 0x20fa090c14902fe 0x1184225449b829a 0xf2c43083ce8897 0x160e3a181ce893b) (w 0x16163028a3d0409 0x2092164c2c10591 0x1bda20cc2ed0832 0x295c37b46418daa)) (q (w 0x23c418415982b2 0x12d437b408f8136 0x230415884308c8b 0x8942ec465588ba) (w 0x12460a484908caf 0x196634985490e39 0x1a5c34e8a330d19 0x198e2aa81ce8cbf))) (q (q (w 0xd3a35cc831069d 0x8bc05046d3951a 0x1b7e41886048dab 0xb0617782c105d9) (w 0x2a37fc6d5039d 0x8c3fb400b8046 0x56e21f815a8e33 0x1c8630f85530c61)) (q (w 0x17ba364c6c90db9 0x2b442fb475195a2 0x254a3aac0c7019a 0x1d7604982130036) (w 0x2c406387550c72 0x31c3ae475588f6 0x1d423aec47b0162 0x15143ae8631019a)))))) (q (q (q (q (q (w 0x1d4623d80c70eaa 0x24920a2c145094d 0x12fc0bb427d84fa 0x5ce116817282ef) (w 0x13ba253c5190a4d 0x8c436b44ef812a 0x149e11887788a33 0x5da009c22d0025)) (q (w 0x12d41b64177846e 0x13be02184ee8daf 0x22fa2f2c5e50cf9 0x2c423d854b10ee) (w 0x1d5623d80b10136 0x2134566859f0da5 0x95c13c857902c2 0x36c3f183d1093a))) (q (q (w 0x3041e580e301c2 0x1d543a8801b0046 0x264109854b0fd6 0x1d540ea80b108f6) (w 0x2c423d80990426 0x75407180c082c3 0x11ec04c82130036 0x1cc20eac7550162)) (q (w 0x2a13cc7230a8a 0x11ec04c82130ea2 0x58413c838b0162 0x7545518755000e) (w 0x58604688428017 0x28ec0c287dd0005 0x154c34341d5848a 0x233c17546d38d52)))) (q (q (q (w 0x21431447518e7e 0x1a3c36c86dc8eab 0x152434746d98dfa 0x70427a475d8dfa) (w 0x2ae41e986068ecf 0xd9c0a1834f071a 0x1de6522868e8eeb 0x188a3c5c5470d09)) (q (w 0x9a42f6478d8b3e 0x1e5651486ec84d3 0x19b208ec11d0e39 0x7a4394463d8c7a) (w 0x147c34947978cfe 0xfdc21c466d8cda 0x47402b825104d2 0x89e17c82268f4b))) (q (q (w 0x180a3d3c3d30d8d 0x20623d9c67113ca 0x89434e47b79072 0x21223dec8110c3e) (w 0x1e2e2c0810d0f16 0x66a3d3c7a70d69 0xd0c1e7419b833e 0xc40bb419f8796)) (q (w 0x123c0ad849482ef 0x816511820482b7 0x1d640080750f51 0x18321a1ca390d81) (w 0x3342f447bf80ce 0x13c23e0c8410c52 0x15242ff431b8636 0x264418d44f18c2e))))) (q (q (q (q (w 0x117c2bc85630aca 0xa3c4958a470cb2 0xa4400382890162 0x14ec23787b11026) (w 0xa4606b84f08513 0x291c00383a50e65 0x1ec440982650eae 0xacc087431b8162)) (q (w 0x1d5e56e8688821f 0x1d742b282270e55 0x152411386968f9f 0x89e3ae85650f9e) (w 0x167c3d880c712a5 0xc41e886970f9f 0x15243e7872a8fc7 0x89c01883d10fc6))) (q (q (w 0x15e42bd875d07ea 0xa2418d825904ae 0x24445942278eae 0xa1c487854109d6) (w 0xa242bd83f5044e 0x15e4409825704b2 0x2a82113c0b10f62 0x150423980fb095a)) (q (w 0x10ac131849d06be 0xab44aa843b126a 0xb34163874c850f 0x22fa143c2ad050e) (w 0xa1c39e858b118a 0xab44aa843b0856 0x2c43d885791026 0x242431c4289844e)))) (q (q (q (w 0xf442a48713126a 0x15e441182270f62 0xb1e14487570eba 0x1d5c3ae859f1045) (w 0x1a4449a861f01a2 0xf443ae8289058e 0xa2611387b10af2 0x15a406887bd0481)) (q (w 0x7843ae89350c72 0x1c4c3d888df0512 0x1c40b042c78a92 0x1c412380ac80e3) (w 0xb40e88003031a 0x7cc2fb87e5011a 0x31c14880d903ea 0x78441187b10ad2))) (q (q (w 0x208c2cf82478eba 0xf441fa875d0a92 0x89c12c82570af2 0xc6e2bd8757058e) (w 0xc0cb80410bed 0x15242b48a3b048a 0x15ec1fa824703c2 0x89c18d82ad0e7e)) (q (w 0x1524163825704b2 0x15e441180b10f62 0x89e2cf87568083 0x2872123c823008a) (w 0x2c43d883d10902 0xf4412382270eba 0x89e3ae85791046 0x2b40ae80370069))))))) (q (q (q (q (q (q (w 0x1f240068071005a 0x3640fa81f30bbe 0x187c49a808d0522 0x1ec411380c701a2) (w 0xa243ae80410d22 0xbe434b400d8af6 0x3fc08187c8805b 0x15242fb4035820a)) (q (w 0xacc05840418bbe 0x152431c40718f62 0x22ec3d840ad8c3e 0x1c5a006c071001a) (w 0x50a038c6c1132e 0x36c4a9415d82b2 0x27e140809e83e7 0x9c4184876d0621))) (q (q (w 0xd543e382b883eb 0x178a113c27711da 0x1f42123c5ed132e 0x12bc34a428188c2) (w 0x72c03d42898d2e 0xa6c17b429180fe 0xb1e45f80168573 0xc6e37d80d90be9)) (q (w 0x11ce31b80dd0be9 0x15a619d839d06f9 0x15bc10a886912f9 0x1e3c1d386150d06) (w 0x1de22c5c25d04c2 0x73a39fc24508ea 0x18223e4c13503ae 0x18a23e7c5f901a2)))) (q (q (q (w 0x7c3ea47d18192 0x136c27347d583a2 0x33e067834e8fc7 0x11323f8c42b1105) (w 0x23ca3fcc10d097e 0x1ffe13b87fd8562 0xcae22b853f0655 0xd761ae8a1304c5)) (q (w 0x1ea29fc2f10f09 0xe2c09c407b86a6 0x20260b385828273 0x1bf21feca5d07f9) (w 0x202e34786f707b2 0x185a03dc35900f5 0x1fba407c6070a8e 0xac43a647ef8562))) (q (q (w 0x1dce02287728e9b 0x73a023c047024d 0xb843184127957e 0x205613b862e9023) (w 0x1e7e2a385450f3d 0x18e42bc82e10c65 0x147c40a80069037 0xec318881b0a42)) (q (w 0x15e417883050e6e 0x18744e6857b0c52 0xac440d8630860b 0x273440d4737939a) (w 0x31c1b487c0902b 0x11540d7481b8af6 0xc317811911e6 0x15e431984b50962))))) (q (q (q (q (w 0x20543188737139a 0x53424f817c903f 0x151c05686350c4e 0x73c0bec6390a86) (w 0x1cdc40a8631103e 0xfec3174737939a 0x1cdc29080070a3e 0x206c35c43fb8c3a)) (q (w 0xc141fd8021055e 0x9ba182c57b0c52 0x42d485b704a6 0x6214833900b2) (w 0x16615489870e65 0x16431388310001 0x8cc25182650012 0x18e431086190c5a))) (q (q (w 0x18d431482f90966 0x21643e04001852e 0x15ec0004009818e 0xc1431185790c66) (w 0x1484003851f0ac6 0x1e82000c61d0a36 0x35c3e087cf006e 0x127c3184059818e)) (q (w 0x18cc182878c84a7 0x1c02c826f8af2 0x15ec314861d0a42 0xf443b289148553) (w 0x1c31a80010552 0x15ec31485210a36 0x22ec48a40018c3a 0xaa62bd862907a2)))) (q (q (q (w 0x18e42a2817d0c61 0x2b44186862682fb 0xaa41a780c70f82 0xbe425989cd0c72) (w 0x15e431983050c46 0xaa6000857b0c52 0x18a2004c57b0011 0x26004857b04de)) (q (w 0x2448a82b31021 0x15e431989cd0c72 0xaa4000857b0c52 0xa004c8190003) (w 0x8fc0c2818d1192 0x42658241018e 0xaa60be81ce84df 0x245c182c0fd11a9))) (q (q (w 0x186c04a84ef103a 0x9bc11682310c3e 0x1314000862d0afe 0x2543b884ee845b) (w 0x84154426f828e 0xb84318814d0422 0x440c86390f7a 0x8c411682150966)) (q (w 0xaa61df80788463 0x8c430d826f0f79 0x5f2116c62d045a 0x8c611686390f3e) (w 0x18bc0d78455073d 0x12bc258861b0c62 0xc361168623096a 0x115421089750c5d)))))) (q (q (q (q (q (w 0x431b81af073e 0x6be132822d0c46 0xfee11680450c45 0x10a600086d70c6d) (w 0x10a431788c1024d 0x6bc40841278002 0x49c30d8001157e 0x18e41fd82ef061a)) (q (w 0x8b436a86230462 0x57c2888810835f 0x186c0d782770c5e 0xfec177830d024e) (w 0x131400086370c72 0x8c411686230daa 0x12bc11886fe824f 0x188c09382b10c62))) (q (q (w 0x49e0008819045a 0x426589cd0481 0x23c2c9849c835f 0x6bc10a87bd1632) (w 0x15f431483d1122a 0x188a047c1270c66 0xbac0aa85a50532 0xd3c44482f10c9e)) (q (w 0x181425d8393072a 0x534001817d0c62 0x4c40a3801b0046 0x18dc31086190c56) (w 0x2734004857d0c52 0x88404780010c3a 0x49c31987bd0c72 0x90410a87bd107e)))) (q (q (q (w 0x23e4e680010996 0x12fc25d82530c5d 0x187c2d88635039e 0xc041801f012a) (w 0x1f5406086271062 0xdc568862502fa 0x31c3e0805910b2 0x18a400489cd011e)) (q (w 0x2609386330afa 0x16614a812f08ed 0xa12047c4c70ac1 0x31c10a806b0ade) (w 0x8441e7801d0182 0xcfc56a809714f6 0x146c01e8521000e 0x1ac39a89d0824f))) (q (q (w 0x30406381270d36 0xcfc04b83cf003a 0x1c28d803d15aa 0x1402093c5150a42) (w 0xae4391412f8112 0xde44fc41558d36 0x1fc401e417d8596 0x3120d7c7910a36)) (q (w 0x8b621582219102 0x6bc116811902f9 0x146c01e87910856 0x11ca116c521000e) (w 0x200c04e84dd0f12 0x31c362857d0456 0x70c158823502c6 0x5341f8849b0182))))) (q (q (q (q (w 0x145404a853305b2 0x146c01e842b024e 0x6be11681af0f22 0x6bc391829b0ba1) (w 0x70e093867b0a2a 0x200c43582bf01cd 0x1a6c04488190386 0x31406180c7012a)) (q (w 0x148400386610d8a 0x8ae28a870f0f22 0x37c06e836b1005 0x1ac093867b0c6e) (w 0x1c16a8515018e 0x15744e8422d8a42 0x1c035856f045a 0x8ae11580c70a42))) (q (q (w 0x282409581b91441 0x1d3a095c34d124e 0x6e643384ef028e 0x1e44095822b0d89) (w 0x8ae28a8521000e 0x1c8c394821d13a1 0x145434d88190cf6 0x15f42e88802843b)) (q (w 0x206404a869b043a 0xa6c11584fd0182 0x1484003812b0d8a 0x1c8c093867b0f22) (w 0x1b12095c515035e 0x8453688c102aa 0x30404180950112 0x14540d781270cf6)))) (q (q (q (w 0x1484003879113a2 0x36c06e836082ab 0x145436281c30c6e 0x120417641c3818e) (w 0x55406381c304ee 0x1484003879109ba 0x8420e1c515024e 0x8c18488eb0b16)) (q (w 0x198446082ed016a 0x1c3c8870f04ee 0x70c34d81550a42 0x2d628d803d0a2a) (w 0xafc3c4883908e5 0x1484003856f00d6 0x70e28a86c5018e 0x1b140e1841b0189))) (q (q (w 0x49c33d84dd016a 0x274428a81af0e46 0xafc3db40b582aa 0x2d4401886b01be) (w 0x15bc4e88155018e 0x274205ac521000e 0x19ec06f881910de 0x1ca40d78723024e)) (q (w 0xea0aac515016a 0x3bc18f82770902 0x1484003809d07aa 0x2d4093867b0f22) (w 0x2760aa8803018e 0xafc04e875308e5 0x31c05a87290ade 0x18fc362409d8a2a)))))))) (q (q (q (q (q (q (q (w 0x1ac06d86611032 0x1c3c3c88521000e 0x2d439481270cf6 0x55440180c70a2a) (w 0x11fc4e8409d813a 0x8446086c50536 0x2d4394809d0182 0x1484003812b0842)) (q (w 0x1c8c093867b0f22 0xb7204ec515035e 0x1e2205ac5f505fa 0x15f440140ef89ba) (w 0x27402286c501de 0x200a077c1270a2a 0x3be077857d01b2 0x27407780370be9))) (q (q (w 0xdc04e40ef8a2a 0x1b140778729016a 0x1c8c04e8031008a 0x15ac093867b035e) (w 0x14f40d540b58a2a 0x4ae2bc80ee824f 0xd3422e84d502f5 0xb04131415584ee)) (q (w 0x28641d4846682f7 0x1e4429080070196 0x6ae1e983208197 0x9641cd833b00e5) (w 0x1d941e88192835f 0x1c041c18987054e 0x94428f86bd05f2 0xcfc4fc842d0256)))) (q (q (q (w 0x146c01e81fb0f22 0xfd20e1c521000e 0xb9c0398257021e 0x7ec4fc842d0386) (w 0xf42908007067e 0x1ce28f86f30a36 0x98c3b089c31165 0x1c044fc85b5085a)) (q (w 0x32c1b841c3867e 0x1c743b289350c5e 0xe0c1d289870542 0x1e440fd80730386) (w 0x1484003833f0e02 0x147c379851b007a 0x704143876080e7 0x6bc3ef84f5085a))) (q (q (w 0x1cc12c839b0a0a 0xcfc3c8812b03f6 0x146c01e8521000e 0x1e42039c7910af6) (w 0x158c14f40cb8af6 0x13e4039805707a6 0x147c06586f30e3a 0x18bc10f81cc8387)) (q (w 0x7ec28d803d0a3e 0x876039805707a6 0x364035812f0bd9 0x70c10e80c70ada) (w 0x1c38e80cb0de6 0xf4c2cf851f0a42 0x94438e80cb0de6 0x147c35e80570256))))) (q (q (q (q (w 0x15b437941c380e6 0x1e441d4851f0742 0x25da10ec521000e 0x15342a0421f8112) (w 0x6dc0e0826d01fa 0x10b44fc84f30652 0x70c2bd86f307a6 0x1cc02b81fb0256)) (q (w 0x1c743c8851b007a 0x17342a0422b8a3e 0x8b60db81c101fa 0x73431787ed043d) (w 0x15c1e9822d09ea 0x1cc0e1857b0de6 0x146c01e81fb0256 0x1e4410d8521000e))) (q (q (w 0x8ac158851f0e3a 0x87430241cd8386 0x1bcc1e981cd0706 0x1cc02b87910af6) (w 0x1bca0e6c51f0e3a 0x1cc02b80cb12d6 0x147c38e81cd09f2 0x1d3419b40cb8ac6)) (q (w 0x94406584970932 0x147c38e81c30256 0x1f1c29f86f28197 0x1e440e685050196) (w 0x70c380851b007a 0x147c38e807300ae 0x1dbc379826901b2 0x147c38080cb0f8e)))) (q (q (q (w 0x1e440e685050386 0x171a039c51b007a 0x4ac302877b0666 0x11456340cb8706) (w 0x25c46d41c38876 0xc3c0e241cd867e 0x12240ae41c5836e 0xe841c1821d8256)) (q (w 0x10ec4c381cd0196 0x1cc05a839b0386 0x146c01e8521000e 0x37606e812e8197) (w 0x4be4ed8049158d 0x49e09383730655 0x71c097821d0dbd 0x7ec28d803d0a3e))) (q (q (w 0xe6c1d0838300e6 0x32c2908007016a 0xe0c24486de825f 0x148400380b50742) (w 0xf40fd80cb038e 0x57429080070a36 0x4ac065812f124e 0x2d41d0838300e6)) (q (w 0xfe2065c521000e 0x244c314812f8912 0x71c36e86fd0662 0x1bdc0fd851b007a) (w 0x1c05a83a10256 0x1bda0aec0cb0a42 0x70c545812b139e 0x5740e686f50736)))))) (q (q (q (q (q (w 0x1cc37e86f1130e 0x2d41d0851b007a 0x32e0658521000e 0x1c065842b024d) (w 0x4ac28d803d0a42 0x462065c0b500e6 0x4bc41841278856 0x1b7437b86b71066)) (q (w 0x4bc13b82c0825f 0x1bc437e86f504c6 0x9dc4ed817a825f 0x189c24485e682bb) (w 0xbe44398a0b05ae 0x1e9c561417b8436 0x1cc093856302f6 0x86c28d803d0256))) (q (q (w 0x1b9c0d586c082f7 0x5ee095856302f6 0x13cc1bc853b08ad 0xac04481c5018a) (w 0x1bb4131863f0012 0x5ec363872b0e26 0x15ec4fc8329025e 0x57400b812b024e)) (q (w 0x2d44d687df0086 0x7ec03981c70a3e 0x146c01e8521000e 0x1c7c4ac859e82f7) (w 0x4bc0ae817b0d7e 0x4ac093851f0086 0x15ec03981c7135a 0x27e419480b50fbe)))) (q (q (q (w 0x1484003851b007a 0xcec0ae412f83f6 0x1d9c2a0417b91da 0xb4c0ce83228357) (w 0x14142838263020e 0x5400b84ab0356 0x60c53d813f0046 0x9d422a844f145e)) (q (w 0x67621d837b11da 0x10c22a8379114d 0x2cc0738000838b 0x8c00a8a05058e) (w 0x116c0f08179003e 0x1ac0fb81cb0392 0x150419281c506fe 0x10c2bd819d09d6))) (q (q (w 0x4bc0fd812b024e 0x14840038073016a 0x6065851b007a 0x6140d384890479) (w 0x7dc080800102fe 0x15bc2a081e1064a 0x7141bf806b09d6 0x49c021857b033a)) (q (w 0x2d409781fb0256 0x146c01e80cb00e6 0x302000c521000e 0x5425581a70f0e) (w 0x5c09f801f0046 0x5ec1318a2f0306 0x4088846f08a2 0x67419f833b038a))))) (q (q (q (q (w 0x4bc21d80430af6 0x4ac0fd851f024e 0xf40658073016a 0x629080070a36) (w 0x74200acabb0de5 0x52c49c40b381ca 0x1a6c09d87228223 0x4be36a84d2824f)) (q (w 0x4ee0f880d707d9 0x4ee09d865d0e4d 0x14dc4a085570e5d 0x4ec36184c1025e) (w 0x1b5401e81f1072e 0x199a09dc6130cce 0x184c20480d70952 0x128209dc13b0e5a))) (q (q (w 0x13243938403152e 0x35c36a803d0cce 0x135c30986e908e2 0x79c340413b8276) (w 0x199c30980d70e8a 0x1be209dc13b0be6 0x199c0b2813b0afa 0x4ec20541658052)) (q (w 0x184c0b281f10e5a 0x199c25a84108277 0xf8c18a863482cb 0x135c155854a82f3) (w 0x5e40b2812f1026 0xa42be872f0e4e 0x199c0b2812f09ae 0x5e60708ad082cb)))) (q (q (q (w 0x36c4ce419d8276 0x86c11286990c6a 0x90c0e2c13b042a 0x17ca0e4c0290daa) (w 0x1b54244818f831e 0x72e0e280290cce 0x199c36a819d031d 0x9020c7c1c50052)) (q (w 0xf741b882d7013e 0x38455e8699010a 0x1ba40e4818b0be6 0x7140e58635031e) (w 0x1b5438486ad0c92 0x59401486f90cce 0x20aa04fc72f0276 0x36c527413b8136))) (q (q (w 0x6e20c5c09f02cb 0x63e04f80950e16 0x67639785491605 0x27c36a8055081d) (w 0xd2c2de40558052 0x14e43e28149102e 0x52604f812f0a96 0x61401486d50485)) (q (w 0x27c09d82150292 0x204c09784d70a96 0x24cc24a412f825e 0xa4054413b91e6) (w 0xa60c78699030a 0x2172054c81d013d 0x1a640ce808310fa 0x60408486810152))))))) (q (q (q (q (q (q (w 0xf43ee80490262 0x184c014809f0daa 0x79c02a872e807b 0x4bc01e84490c26) (w 0x4c40ce403d8d02 0x4bc04f84490fba 0x1560c786990052 0x2a60148a49013d)) (q (w 0x52c04f804302fd 0x1ba20a4c029013e 0x1f7402480850e32 0x2a40a4844900aa) (w 0x62c31a818f0d32 0x27c3858029007a 0xc1c1854029825e 0x180c2598610807b))) (q (q (w 0x27e12c81f480ab 0x9ba054c22f0bf9 0x146c0e7412f8c16 0x17f4339860c8293) (w 0x62e2bd80b482ff 0x139c45f849f08f5 0x5fc0c584c9031f 0xc400e801b0bfa)) (q (w 0x17ec0c680a90182 0x2542be8611025e 0x17f44448a7c82ff 0x31c2be8611031a) (w 0x4be09785fb02fe 0x15f430883d90c2d 0x17e20bfc12f0bfe 0x2cc4b285d70b4e)))) (q (q (q (w 0x4bc2ff857d0c22 0x6740bf85fa833b 0x5c1ef80ea82ff 0x25cc0bf419d844e) (w 0xc3ff860282ff 0x12d4259860f0c1a 0x19a20e2c4af0962 0x5fc04b8a0d0316)) (q (w 0x71409785ff0bfa 0x5fe2be86110152 0x72657188bf1419 0x183c24f81490051) (w 0x724339860d02e6 0x180c2fd88b70bfa 0x11402180190036 0x5fc018801d006e))) (q (q (w 0x2a42be8611038a 0x77200cc12f0bfe 0xf4c17b40a990d2 0x5ce03680dc825f) (w 0x5fe3d784890f9d 0x1dbc13182710075 0x2a640b481d88077 0x2b6c35b41698362)) (q (w 0x56432d86f30bd2 0x1844033867e838b 0x72e45786768393 0xb542f8803300e1) (w 0x7d646e86ec80e3 0x138410ec4f70051 0x1b0210fc3290842 0x25c3f4407180e2))))) (q (q (q (q (w 0x183c2a28616844f 0x1b1c2a286be8457 0x8c62a28714845b 0x1a7434a82e10d2d) (w 0x90e4028028847b 0xa2129c6cb0aed 0x6d40144285867e 0xa1e2798028836b)) (q (w 0x142a14ac42b0051 0x136c218429989b6 0xa862758028853f 0xa2155c4db0689) (w 0xcf401442b98676 0xb7626d8346858f 0x166a177c5050051 0x22fc01442f789b6))) (q (q (w 0xc1e26d842e85fb 0xa2184c9c10051 0x27ec014430b866a 0xc3e3af8028861b) (w 0xa218fc8290051 0x3c401443218fbe 0x55e0ab802881e3 0xa2192c7330051)) (q (w 0x136c284405180a2 0x71e0e380288657 0x281a198c98d0051 0x1434014433389b6) (w 0xcde51f8028866b 0x29aa19dca6f0051 0x136c533433d89b6 0xd164fc8028867f)))) (q (q (q (w 0xa21a3ca7b0051 0xb44014434b9242 0xd8654f802885a3 0xa21b5c8cb0051) (w 0x127c01441ed83da 0xdce410802886e3 0xa21c9c4db1025 0x136c06a439595aa)) (q (w 0x5e00b802881ab 0x292075c0eb0051 0x228401440a589b6 0x82626d8208874b) (w 0x152a1ecc4db09ad 0x136c32a43ed89b6 0xfee3f5802887f3 0x67a204c7410051))) (q (q (w 0xb9c014419f89b6 0x43e087802885cf 0xa21aec35d0051 0x6ac014417d82fa) (w 0x5ee0bd80288357 0xa2205c5690051 0x73401441af835e 0x4ee26d813a839b)) (q (w 0x1a5a014c19d0051 0x124330419d8efa 0x1bdc25986d8881f 0x106e57a86fa8823) (w 0x1bf2214ca610df9 0x1acc0dc442b869e 0x10be04a8333050a 0x48409e8a690231)))))) (q (q (q (q (q (w 0x4860a387710086 0x97c0d381550569 0x207449c88990876 0x1224090842f04de) (w 0x84405380250452 0x51c02180950fd2 0x84410980430a4a 0x73a053c095028e)) (q (w 0x19ac1e541218f06 0x10c088413d8566 0x55604487fa8223 0x4a114c0190f9d) (w 0x79c0e88a49030a 0x29c017822900fa 0x31c527806b018e 0x1f72009c0c71462))) (q (q (w 0x1f602488c10046 0x74634484b90d29 0x61452488970ff5 0x42428d822f048a) (w 0x1ac54c802e8453 0x8a406380c3149e 0xbe0848043014e 0x61400f811f0fd1)) (q (w 0x10c0178a2f0306 0x1ef4431402f845e 0x73a08fc0891492 0x29c090422981aa) (w 0x1ac05382bf001a 0x79c30884b30ff6 0x79c30187fb00d6 0x4863fd806b005e)))) (q (q (q (w 0x194035884f0bfd 0x47a137c51b045e 0x9bc06280c3018e 0xbc22c81e70212) (w 0x47e053822f0086 0x60c22e801f0241 0x6c423481df0212 0xafc2ff8043023e)) (q (w 0x1e0c035806503ce 0x7e017851b014e 0xbe2b984bb0005 0x1b9208fc3d506c9) (w 0x35c0bf41218b2a 0x253215aca9b04df 0xa5423243cb88ca 0x10be36481ce87ab))) (q (q (w 0x10c630f80d10d1d 0x8ea09fc13f0fb9 0x1d5436e4449810a 0x18dc04286ea88a3) (w 0x117611b81ce88b7 0x11960bf80d70fa1 0x11a604b82b305f9 0x1ada237c4b30d2d)) (q (w 0x5641a744118822 0x17dc52180ce88e3 0x25419940cf8dfa 0x1a5c51286328667) (w 0x125651586b688e7 0x14224bc21b0e25 0x126613084410876 0x12fc38184910005))))) (q (q (q (q (w 0x127e21f843b096e 0x1eaa1dcc4b10771 0x40c07f81050af6 0x1b842a387128943) (w 0x12a628a86fe8947 0x131e33c857b0e1e 0x116438044c98946 0x134e21e843b0772)) (q (w 0x19e2233c3a308cd 0xee4380894d0026 0x132407f843b087a 0x20c24b82e28027) (w 0x175419987a90d22 0x19e406380130932 0xee4380894d0946 0x132407f843b087a))) (q (q (w 0xccc54c86908027 0x42425086790932 0xee4380894d09a6 0x132407f843b087a) (w 0x1a4424b844485c7 0x253400982e3014e 0x1c3c26483b90e02 0x10f421d86790af6)) (q (w 0x1c0a009c6d501fe 0x12cc25786bb121e 0x15f412f843b0e0e 0xa0454e42e38026) (w 0x1c1c48786bb066e 0x124438780030afa 0x1c0c3f086790af6 0x2b2c01a85450676)))) (q (q (q (w 0x4c3f282e3098e 0x97c220825b0876 0x41407f843f087a 0x1fca009c6d50206) (w 0x43401881df00ca 0xc17c8a9d132e 0xcdc3f081a90cf2 0xcec1fd84910d76)) (q (w 0x10ec5658035121e 0x10f412f844104b6 0x40c08280ff087e 0x158c00986f10daa) (w 0xab4247425b8e0e 0x1c3a12fc43f0876 0x128a171c10d08a6 0x1514389425b84b6))) (q (q (w 0x253212dc25b0e06 0x151437087030a5e 0x3fc08287e50a8e 0xcce21d843d0206) (w 0x40c07f81051595 0xc2bc82e28773 0x151438186790922 0xfec0d487e5006a)) (q (w 0x96c1998a9d0772 0x41407f843f0876 0x2a7201ac6d50206 0x10ec001894d07b6) (w 0x40c08280ff087a 0x182a12dc6790daa 0x76c032806702c2 0x1eac52e82df0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x4c37886d50af2 0x1f8429083fb0352 0x3fc08281030676 0xb8e21d84410cf2) (w 0x9fa199c4bf04fd 0xd437f427f8daa 0x1c0c12f86ba8773 0x1c3a12fc02f0982)) (q (w 0x297429b427f84fe 0x12e438086bb069a 0x124438183b9093e 0x1b5421f843d0876) (w 0x1c3c33c851b0026 0x1eac3f282e3067e 0xee608180ff020a 0xee4001825f039d))) (q (q (w 0x19e428d80350daa 0x40c07f87e505c6 0x17aa12fc579020a 0x1b540c281a10906) (w 0xd3a171c0130de2 0x4c37885eb01b2 0x16b415a43b985e2 0x1aec2e787850062)) (q (w 0x136417883b9062e 0x1b841e9843d05c6 0x1f9400986f104be 0x1c0c082810301fe) (w 0xad621f843b0922 0x3fc15a85790f55 0x1f8215ac103020a 0x130435d89db07fa)))) (q (q (q (w 0x1c0422b826504fe 0x40c07f843b020a 0x1b540018013087a 0x1b842bc870f0666) (w 0x40c07f87e504be 0x1b5415a8003020a 0x1aec1a6804684ff 0x96c24887030b92)) (q (w 0x19e42bc870f0a2a 0x9fc1fd80510352 0x110421d825f0dc2 0x1b5421f843d04c2) (w 0x182c06d87a884b7 0x10cc4a080830c5a 0xab437083d3025e 0x1c0c35d815b052e))) (q (q (w 0x1b5421d84b7097a 0x3fc10d80130de2 0xd41b6412f820a 0x96c348812f0daa) (w 0x41408180ff0fca 0xf32097c5790e1e 0x138c24286e10652 0x171421189b707a2)) (q (w 0x6a40418287067e 0x1c0c438813510a6 0x4bc00183f1097e 0x10fc220843b0a22) (w 0xd400986f10daa 0x1f9412d86910436 0x1c3c082810301fe 0x6dc1fd412f8af2))))) (q (q (q (q (w 0x1eac54c8135820a 0x1c0422c81090cf2 0x10f421d8579025e 0x40c07f825b0d22) (w 0xe2c1d6412f820a 0x146c33c415b83d2 0x4bc14e87ba84b7 0x40c07f87e50d22)) (q (w 0x19e40d8843b020a 0xb84381425f8d22 0x4bc38386d504be 0x41408180ff0fca) (w 0x96c09a425f826a 0xeec316413584be 0x1bc406b80d10c16 0x1f9212dc1350026))) (q (q (w 0x96c37086bb0ab6 0x1b3c380833b069a 0x19e428d85210a3e 0x3fc21e84410876) (w 0x4c3788103020a 0x1c0a009c12f0e0e 0x10fc21d84910b76 0x4bc38380350daa)) (q (w 0x1c1c1c88013026a 0xd436a8013025e 0x27c3b582e88027 0xac454440358026) (w 0xfe449d817a813f 0x157c37940ff8886 0x41610280068207 0x452039c0730cd9)))) (q (q (q (w 0x4d61bc812f883a 0x4d609a87e705b9 0x28413285210375 0x1c1948065025e) (w 0x4be00987c70572 0x81603683790229 0x1f1c1aa8135025d 0xde44c4412f8026)) (q (w 0x11446282ed0182 0xf0c454412f825e 0x96e1b3806c826b 0x8a20eac6d503a9) (w 0x97e37a86f3096e 0x15e412f801f0595 0x1bdc01a82b9053e 0xac4011847b03aa))) (q (q (w 0x96c0038379055e 0x1b5433b860903ce 0x7c49341d5825e 0xca4032810484b7) (w 0x4242a84105825e 0x8c0e781dd013e 0x1db407786d505ca 0xde4032829f04b6)) (q (w 0xd212dc0ef020a 0x4141bc825b0572 0x2a01ac57901de 0x1b5401a856310ca) (w 0x170c19c403580ca 0xca4157847b0cea 0xd60ea8035052e 0xac401a8579057d)))))) (q (q (q (q (q (w 0x3be36a85da806b 0xc9c3f4410588f6 0xd34493828f00fa 0x7dc3dc80a884b7) (w 0x1f444c83050142 0x73a054c0450daa 0x5ec01d80a906e6 0x96c14f82a10572)) (q (w 0x110c40380ff0212 0x4bc03286d5020a 0x4c23d804506ea 0x28541df86828153) (w 0x44c09187b9016a 0x272082c2f10006 0xc1405081f70f72 0xec082807d1132))) (q (q (w 0xa7c15082b902f6 0x110c40380ff04b6 0xee00980450daa 0x27613483f70239) (w 0x1224461826d0239 0x15c128809d00ae 0xa9401180a90076 0xdd415782b10042)) (q (w 0x75414b812f0652 0x254430b4035806a 0xd601a806c8077 0x9f202bc0b50141) (w 0x10bc418834f05e2 0x166449c8003013e 0xe01180450daa 0x99440688310901)))) (q (q (q (w 0x27636a81bb085e 0x2a600385210141 0xa1a04ec3290139 0x42422a81df0352) (w 0x3fc41a880c81ff 0x1b540c187dd0142 0x3fe011804506ae 0x1b94318811f0e45)) (q (w 0x209c417802f0af2 0xc054809d01fe 0x19406080e101b6 0x96416e8007025e) (w 0x1ac01080450682 0xe15782b1006a 0xd602280130fee 0x9941bc81bb000d))) (q (q (w 0xd204ec32900ca 0x12041754035812e 0x19dc34283d3008a 0x1c04e879b0a42) (w 0xd4001812f06f2 0x812001c00312fe 0x45201ac003018e 0x1c290809d018e)) (q (w 0xc050803500d6 0xddc1ce87688007 0xaac00b40358026 0x2a61c981ce813b) (w 0xe9a07fc01304c5 0x4c3e341058026 0x47600988d68227 0x41a08fc0130615))))) (q (q (q (q (w 0x4c4c341078026 0x5ee009873c825f 0x250a0c1c0131269 0x4c33041d58026) (w 0x96e009836a840b 0xba212fc0130601 0x4c0d142618026 0x3ae00980ea8347)) (q (w 0xf12131c01314c5 0x4c3a842698026 0x66e009819a84db 0xd7213ec0131481) (w 0x4c0dc427f8026 0xa600980288373 0x1e4a143c013081d 0x93c46c40138026))) (q (q (w 0xa76358828f849a 0x92c17a802f1391 0x1a1c23c86d3049e 0x1abc09c86a48543) (w 0x23b40018762854b 0x4c445282388557 0x93c1258249090a 0x15e435742b58972)) (q (w 0x1ac2171c51505bb 0xad615a82e58a8a 0x8cc026888905b9 0x12e412582490472) (w 0xad40c281a10bc2 0x77406383c6809b 0x15e435781e91112 0x8e4018816b02de)))) (q (q (q (w 0x93c1258249090a 0x1342ba84b9045e 0x136172869f05c6 0x25bc09cc1390d41) (w 0x93412484530212 0x15f417186af0d4a 0x6a4026846d0af2 0x4fe0cd813e82d7)) (q (w 0x15d411782e30b95 0x1ac40b58107027e 0xaaa09fc04d036a 0xb8c0e7416b825e) (w 0x5be01782e5045e 0x5bc0a381bf0099 0xa74357413f827e 0x4fc17182e50af2))) (q (q (w 0x1a9451286a2827f 0x36c07180970c42 0x19c40080c30c02 0x124343824d00ca) (w 0xd6c026813f0542 0x2544300416f85c6 0x68403583130f5e 0x1f41438983030a)) (q (w 0xa840b786a104ee 0xa3a026c04d027e 0x16bc13f413f8a86 0x1684130416f852a) (w 0x93c2a788908337 0x152435841a1849a 0x3fc1af82e6837f 0xa54186820b0676))))))) (q (q (q (q (q (q (w 0xaac13b819a84c3 0x15f4152419b855a 0x148412682490af2 0x5bc155428f8d42) (w 0x1a944db84c10d3e 0x194c351857d0d62 0x29c13082e30eb6 0x5be02686a9051e)) (q (w 0x15f435283870d61 0x71c351824d0496 0x5bc02686a9052a 0x4fc358404d851e) (w 0x13428d85790d5e 0x4fe28f813e809b 0x12f4329814f0d3d 0xd2c35189b7097e))) (q (q (w 0x18041c186b100d6 0x1abc2be86a5072e 0x92c1b1414f8af2 0xbec2f0416f849a) (w 0x1dc426c81930346 0xc2424684870d3e 0xb4417e88b306c2 0x24c1e8818307ca)) (q (w 0x1802049c2851422 0x90406b808d108a 0x1a8c04986870436 0x1ac416f8621136e) (w 0x1d8418881828127 0x17820c9c285055a 0x181406c826f0a52 0x1a7c0c986a307a6)))) (q (q (q (w 0x24c25f84bd0ca6 0x15e40a782df0c42 0x24e358857d0d4a 0xa14184830f11cd) (w 0x10b425b89b70d46 0x15e435380930d52 0x4e4358857d0d4a 0x1a9435881e9027e)) (q (w 0x15e42be822f0d5e 0x1a9c28f824d0492 0x6b4111404d809a 0x4e60d086868127) (w 0x24e126824b0125 0x1fe209fc7f90ca5 0x147c0a7c24f0492 0x92409f41938d4e))) (q (q (w 0x25d4357413f849e 0x6b62bd86a48347 0x1aac127824b08fd 0x1172130c6b1009a) (w 0x150c358428f896a 0x12d411b81cf053b 0x194c28d804d0d56 0x53e0a786a6854b)) (q (w 0x8d209fc563027d 0x151c3518099029a 0x4fc35382950d62 0x98435482a5009a) (w 0x1aac1478652827f 0x534162428f809a 0x1a84078832101fe 0xa3c28a85210d5e))))) (q (q (q (q (w 0x4fc0c986a9052a 0x4fe3298261054a 0x1a920c9c47f0d51 0x1f2435842618e72) (w 0x4fc34384b5046e 0x1343558653031a 0x3fc09882c4854b 0xa54358832103ae)) (q (w 0x63415286a901e2 0x1cc28d85150d5e 0x194c02686ab0ac6 0x1a8a078c13f0d0e) (w 0x53a0ebc4b50cc6 0x8dc0eb81c7052a 0x1a1c02686ab0ca6 0x4fc07882a10d52))) (q (q (w 0x4fc34380f10342 0x1a84290828e81e3 0x4fc34381bf01e2 0x121408886a881e3) (w 0x4c41a386a30aaa 0x12405389390d0e 0x12c4078824f0496 0x4fe02686ab0d4e)) (q (w 0x15540dd80650125 0x1a1a049c24d0492 0x1a843518093008e 0x2002049c0f1027e) (w 0x1a841268249051a 0x39a0a7c0f1027e 0x113406181d3018e 0x188434381bb00ca)))) (q (q (q (w 0x24c0a7808d0132 0x93412782490092 0x13435586a70962 0x12609f86a101e2) (w 0xfb41ec82ad13cd 0x1aac25880f1039e 0xc1c09c86d5009a 0x68a024c6a70092)) (q (w 0x1aac12782490af6 0x92413086a7009a 0x1a7c02686ab0496 0x6fc34340498092) (w 0x24e078804d07aa 0xa7404982e50d51 0xa541cf40938092 0x88c04d86a2827f))) (q (q (w 0x93412585bd0106 0x6862dd86a8829f 0x8bc02686ab029e 0x93c12a80f10126) (w 0x4e609c8093049a 0x188201ec03d0239 0x88c041808512ca 0x18020a7c24d0496)) (q (w 0xe3c032806711e2 0x53c35181c70d42 0xf5434382950126 0x13407880490272) (w 0xa541cf80f0829f 0x1a92024c0490272 0x8e439c8031029e 0x924024869f0966)))))) (q (q (q (q (q (w 0x68402686ab0496 0x8bc02686ab0126 0x158c0b786b08093 0xf540e340938092) (w 0x1a8c3588193052a 0x1aac127824b0126 0x1484350851b009a 0x3c4024851f0d4e)) (q (w 0x12428a86af035a 0xd0408f40498cde 0x464165404d84b2 0x15ec08f4093852a) (w 0xb1407f82750682 0xcda049c093052a 0x12b407d84770562 0xdc412182b90afa))) (q (q (w 0xa540498259058a 0xf2c1a240f18af6 0x15f425680fb08ee 0x24c12c82c50486) (w 0x24e078857b052a 0x3c613982a301fd 0x4e6049802302ad 0x9740a7c57d0661)) (q (w 0x55e04981390916 0x6dc14a80fd1299 0x64e07e81b682df 0x285a0b7c16f08ee) (w 0x5340b7833501fa 0x3fc252857b0232 0x55c0498139052a 0x122c12b814e82af)))) (q (q (q (w 0x24e0ab80930272 0xf641c9809b0fc5 0x4e61f68393029a 0x33a0a7c2950669) (w 0x33e31c8403122a 0x27da0abc0c90c71 0x22c06080d3006e 0x55e0ab87b1018e)) (q (w 0x34c31c81730bed 0x24ba037c06f0192 0xa140648639011a 0x5bc06b86fc82df) (w 0x1be0ab806f0272 0x88209cc09308f5 0x1e20abc2951106 0x1e60b387430f22))) (q (q (w 0x76a00ac0150da1 0x70c493416f8daa 0x252439541a18736 0xa5401082348347) (w 0x1bfa0d6c14d06e2 0xcf439441bf897e 0x74e36a89d8839f 0x101a0ebc6d50505)) (q (w 0x19044a441db83ce 0x88e36a8aaa8443 0x2852117c8870dfd 0x1b5422242358af6) (w 0x1cec0498318846f 0x90e0eb867e8473 0x9120bac6d502e9 0x1b5411f42458daa))))) (q (q (q (q (w 0x77636a81dc847f 0x77a120c6d50481 0x1b544db41df8daa 0x92e024858c8493) (w 0x2502126c04905b5 0x1b54170424f8daa 0x98636a897c84ab 0x3d205bc6d5016d)) (q (w 0x12404340f58092 0xa0e36a83ac810f 0x129a05cc6d50171 0x12423e428d8daa) (w 0xa3e36a85ca8093 0x160a14ec6d50779 0x1b5439f42a18daa 0xab636a87c8854b))) (q (q (w 0x14aa11ec6d50479 0x1b5411442b58daa 0x56e36a815a8453 0x165a054c6d50151) (w 0x1b540a442b98daa 0xb1636a88088293 0x1bfa0dcc0950371 0x11c15042cb84a2)) (q (w 0x2ec0ee42a184a2 0xb6e128867f0aea 0x96a165c73b0595 0x6a40b7425b8136) (w 0x3ec0fb854085bb 0x4bc07589dd06be 0x79c127872905b6 0x1dc430882150156)))) (q (q (q (w 0x1ac06087cb121a 0xb4446d86f7014e 0xf3c00e825b00ca 0xd1c33f82850792) (w 0x213416540ab8136 0x4c53a82af0052 0x25443a897911b6 0x8e2014c0ab050a)) (q (w 0x1bfc014874302be 0xa444381570766 0x44c50440ab8742 0x3ee01488270472) (w 0x221c07d8a150dfd 0x2ac1d083990052 0xa444382ca8157 0xa444382a101f7))) (q (q (w 0x8e411a86fe8227 0xa444381130556 0xaac15040ab8156 0x4be06686328227) (w 0x1bdc02f83bb1405 0xa4443811282bf 0x221c1b1872a8227 0x55c38f829b0dee)) (q (w 0xca408986c104f6 0x1b9c055837f06fa 0x9d407d41f78052 0x3ee1bf811303ee) (w 0x1bdc01481a30dcd 0x3ec1c180ab02be 0x87413284cc8157 0x77c1d481a906f6)))))))) (q (q (q (q (q (q (q (w 0x2ec0f387970c22 0x11c2ba874305b6 0xc032871704a2 0x2852023c67f0156) (w 0x249c1b986ff0342 0x11c1558029110e 0xa41174047814e 0x285402386c10982)) (q (w 0x149a07dc0a70aea 0x79c3c485f10912 0x57c1e9806b0c22 0x3ec395857b0dee) (w 0x1b9c33f80a70aea 0xa402386c10156 0x11e04e88a88053 0x1dfa04ec5130639))) (q (q (w 0x144411140ab8a26 0x44e258844a81f7 0x56a0afc51d1075 0xc1e7415b8a26) (w 0x6861578097161a 0x1ea0d1ca890dfd 0x1ee1a98359025a 0x1bfa096c4af0c61)) (q (w 0x80c39141f78a8a 0x1c9433e8695043b 0x8d605886fe8447 0xf2211cc00d0dfd) (w 0x24412f425b850a 0x1b6c55c815e8123 0x57e36d861700ce 0x30408880970f29)))) (q (q (q (w 0x110c17d8adb0aea 0xbec4cb82330062 0x97e36d826b097a 0x36c02582d5019d) (w 0xb3c0a380248097 0x9604c8b17093a 0x147425e81b30e49 0xaec21540998d3a)) (q (w 0x1c441c48385049a 0x1b6c13582330806 0x26423c8143097a 0xa5c02583b7004a) (w 0x12f413584030466 0x97c56d857501b6 0xf5c36d82fb02be 0x9634286db05f6))) (q (q (w 0x1bfa025c4b30e55 0x134437f409993c2 0x51e55986fe819f 0x1bfa0afc3d90dfd) (w 0x31c3ec41b38632 0x9360b287c08467 0x178c119c2330f81 0x5fc12685750982)) (q (w 0x93606c840301ae 0x15d426084890c45 0x93406880c70faa 0x17c259805a84bf) (w 0x9d614a834480b7 0x1b2c2ba8a4f00b5 0x16e20180c704be 0x24063803f09f9))))) (q (q (q (q (w 0x16e02d824d01a2 0x1dda12fc0310181 0x228c485427b8296 0x9ec15980970086) (w 0x12cc0e742978236 0x12cc37340a5814a 0x12cc36341cf8d6a 0x12c3d3429b8e56)) (q (w 0x81a025c1cf07a6 0x17fa103c4531116 0xa8634d8a5110f2 0x25ba157c10d03b9) (w 0x2a215dc1dd0212 0x7ee0fd82cb8a36 0x2ba167c0b50dfd 0x3d2057c39904c6))) (q (q (w 0x3d65168a870266 0x2532131c44703b9 0x11ec37f42d1852a 0xb6e36586fe85ab) (w 0xaaa170c4b50aed 0x1bf201ac205006a 0x1bca102c5f701b2 0x1bfa171c5ed01b2)) (q (w 0x2b4400742e580e6 0x2652174c0c70f46 0x1ac0b042f587c6 0x25c17a82e882c3) (w 0x35c2c842e9818e 0x293c2ba817f03f6 0x14a17ac1a1018e 0x10b41b080eb0526)))) (q (q (q (w 0x43c1f283e70306 0x28417a825b038e 0x1ebc3bc8037004e 0x9e17480c702c2) (w 0x11943e0806b0a01 0x25c17480c7004e 0x1ac29687c0804f 0x14d4029c0c708ca)) (q (w 0x9c403d80fe821f 0x1ac06381d506fa 0x119c007407b820a 0x177a082c3f306aa) (w 0x171400b416181a6 0x17d42fb821b0fb2 0x58406383d101a6 0x119c03d8046802f))) (q (q (w 0x4141f480170032 0x31c08e857b083e 0x22401580ae802f 0x31c1f5841f0746) (w 0x3e2b3800e8057 0xac00b4047818e 0x15f42d14017808e 0x13f40088413108a)) (q (w 0x5c06380890fb2 0x43c01380c7001e 0x640648008801f 0x5e087800f0912) (w 0x43c00b806b0f31 0x1cc2007c00f006e 0x58c2554017824e 0xae10a823e804f)))))) (q (q (q (q (q (w 0x5d42ce818f0dfd 0x30401880a70aea 0x282023c0c7001e 0x34c023407b8316) (w 0x6c035801900f6 0x30405f88b9003a 0x1b2c0638095122e 0x15f400780a70aea)) (q (w 0x11e063800f0fb6 0xeec3da405380a6 0x3e007804700a6 0x18c2023c1e703b9) (w 0x100c20a80d10912 0x1ee16e800a80a7 0x146c06581cd01d5 0x1ee0f5807a814f))) (q (q (w 0x74a057c26b0029 0x6a410f40d38436 0x416086858703be 0x7c412785570155) (w 0x1022087c5130dfe 0x4240ee411d858e 0x5860ad86e6824f 0x5d63468af1099d)) (q (w 0x60e38d84b70e45 0x18ca0c5c3f70bb9 0x5d4347412d825a 0x1cac257872482eb) (w 0x7360eb8006831f 0x1bf20eac1390dfd 0x3b437e41eb8406 0x87e5738a8083e3)))) (q (q (q (w 0x1a5a138c6cb0551 0x1bfa149c689056a 0xaac57842a9839e 0xaac00342e98706) (w 0xbd614183830716 0x1a3a078c34901e1 0xa0e174863d0506 0xf217ec1970489)) (q (w 0xa3201ec2ab04ee 0xe4c1144301896a 0x1a6c28782b48453 0xad634b86890726) (w 0x8da183c94f0e51 0x4d408f43098f7a 0x47e14a83df12aa 0x1a5a09ac2c704e9))) (q (q (w 0x20dc34e42838506 0x1c8c2578728858f 0xf8400980ea8617 0x7a400b401387be) (w 0x80c0c740eb8f2e 0x942fb430b8616 0x14dc2ab8236804b 0xc3e3eb80ec861b)) (q (w 0x1a22188c7850d39 0x8540de402d805a 0x1a3401683108627 0xc4621c86fe805b) (w 0x57218ec4a90d35 0x57622182ab0736 0xc8635b84b30ded 0x1baa193c46f0d11))))) (q (q (q (q (w 0xca627286ed09f6 0x9fa198c7fd0ae9 0xc13a427f875e 0xcd600781cc8667) (w 0x3c00385210aed 0x1ca425986c48673 0xbc029882e8677 0x14e02986f4805f)) (q (w 0xa5409a820b01fd 0x82e21a82e4826b 0x9a219ec1a10f61 0x15d2074c7b101d2) (w 0x89c2ba4297852e 0x25c159819e844f 0x146c2748328867f 0x19d2194c1b107b2))) (q (q (w 0xaac3a443458f0a 0xcac0ae43498706 0xd2e46685748657 0x27208cc1190ae9) (w 0x4fc2ba426b84d6 0x7d60fa8616827f 0x99e30b82670e61 0xb9203dc06700f5)) (q (w 0xd24511434d8162 0xd4e3ae86fe8693 0x15d20a5c14b0ae9 0x6042ba41418282) (w 0xd560b387428303 0x15d2021c0430ae9 0x59c41341998332 0xd66213857486af)))) (q (q (q (w 0x15d21adc1671299 0x28242ba435d8ca2 0xd860b3892686bf 0x15d21b1ca1f0ae9) (w 0x260c2ba43679002 0xdb63ce857486d7 0x15d21b8c9ef0ae9 0xe42ba43738ff6)) (q (w 0xdd63ee85748073 0x15d21bbc7a90ae9 0x1d42ba437b8a52 0xdf63f7857480eb) (w 0x15d20bec16702f9 0x1f542ba40018002 0x6e60dc8574870b 0x15d21c3ca4f0ae9))) (q (q (w 0x59c0e240b38166 0x4ee09d8574838b 0x15d20b2c1650ae9 0x7c2ba4287850e) (w 0x4460888574803f 0x15d20aac1550ae9 0x1f42ba43899136 0xade15b857480fb)) (q (w 0xb4213dc27b0ae9 0x59c01742d182ce 0x59e1038574805f 0x89a103c00f000d) (w 0x31c4dd438f818e 0x21c07c4391801e 0x3e606d87d8810f 0x59c032808306cd))))))) (q (q (q (q (w 0x1cc16241678ab2 0xe5e0738636858b 0xe0613280650701 0xd9a1ccca3b1045) (w 0x4240ee80650112 0x9040c287bd0302 0x1dc0f480731112 0x7a407386388737)) (q (w 0x170407b874681cf 0xbb42c48a9904ca 0xfc0c38189042e 0x17dc4448241062e) (w 0x1c743a2810d097e 0x1cc34e864d0e22 0x6fc34940f783d2 0x11e41cd80f70406))) (q (q (w 0xc3207bc57f00e6 0xcf407b41878d16 0x33e03980ce81ef 0x80c07b80730131) (w 0x61a04cc0f7019e 0xe043a340cf83d2 0x1084088810d03ba 0x1a7406781c7050a)) (q (w 0xe4c2b281e900e6 0x33e04c87b10cb2 0x44408681fd046d 0x26604c8659019e) (w 0x20c0ff81770179 0x774032806901ea 0x8fc0c4810d08a6 0x27c17540bd83d2)))) (q (q (w 0x9342d98317007e 0x26408880730dfe 0x19406e403f8afe 0x10408681e903ba) (w 0x44401f8659015a 0x26403980d101b2 0x86c05e8110807f 0x1bbc379875d0dfa)) (q (w 0x31c103803f0d1e 0x1cc201fc0730132 0x6fc088409981da 0x1cc01f8afd0e36) (w 0x7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,535960794941472800),(1,14161666199),(2,4612235521360111566877),(3,1753174),(4,1277980),(5,15704932475),(6,16711630971),(7,1761313),(9,8523409193480704680050),(10,8486511197880870289497),(11,9150639005135377711217),(12,123709487775768),(15,69823804979423092287135790),(18,64682844570178874350624800),(19,131957302051005),(20,1080982120619196528),(21,12684034096),(22,72543592885137672176615456),(23,1053965465556475937),(26,1040449725315358862),(28,129204428611630),(29,684615316772618272),(30,1058472921126330575),(31,9150643532931240771639),(32,102264246067216),(33,1171502),(35,531454995149824022),(36,15052993577442018517068),(37,8855419053356499083357),(38,74962071826273027373998194),(40,9003029041347177382002),(41,128657893703713),(42,1080977170468036632),(43,2031735),(44,136355549880457),(45,7449878561),(46,65288783476248604570755208),(47,1080987066341130273),(48,1053962169773678616),(49,65289816399338940839149704),(55,68177975582745),(56,594280739692317511422292131887),(57,126456320417847),(58,977394928928890926),(59,13892706350),(60,1117024664419254319),(61,70726698891498371206799385),(62,1040449725315547182),(64,14429659281),(67,2028466283285891480484579008274438),(71,37783433377478933802876977),(72,120410080870557),(73,1058472921126355058),(76,1116958682245431328),(78,544983388365709337),(80,54),(81,128657491189814),(82,9150666037728056860783),(83,571994494771524368191722020896),(84,102262501171310),(85,544999333096513592),(87,569520125813064405312535650375),(88,15704998011),(89,123705394077742),(90,16643973175),(91,544983387358937113),(92,136349642784800),(93,1080990361922691111),(101,977346544041123872),(105,562982392705581081),(106,16643973235),(115,5755942663875587399712),(116,4766878820253995739669037612589094),(117,74962256307206964721950775),(118,68723436617760),(119,1080992568865407094),(120,8671010159970490048597),(121,1117021364273741935),(124,13892821145),(125,4464575984431777832985),(127,14228750536),(129,1053968771675185248),(130,292184982321312132606376402966),(131,12081004712),(135,4612231014461949534233),(136,15772467246),(137,4464621029225151258671),(138,13893157024),(139,508960090381475865),(140,15772434478),(141,15772385499),(142,1121520566727778418),(143,5030631863957386559223814617219186),(144,1080992568060010586),(147,752166012715458582),(149,16174211127),(150,1080992563899260956),(151,1080949679992348689),(154,72846451641947975134429298),(155,128656685891695),(156,1040455223611449458),(157,71032029764226574193680430),(158,71032472341964206673969294),(159,1058472919917543470),(160,129204227498030),(161,53332220182560),(162,1085496717980688557),(163,1053955570690605103),(164,67077927714871),(165,15771983918),(167,9150643533478043730034),(168,1080993118353457324),(169,309521886154502435021900972058),(170,10537320494),(171,129208119640178),(172,1080987069696835665),(173,36876702119272117585764384),(174,9187518998432672448654),(175,119854687215726),(176,4868318083610231374757871583944736),(178,10537345070),(179,34396654795192360583279217923586408494),(180,302092128416821739677337133103),(181,1121523315238363340),(182,34760712756848120325087279),(183,531455546046693398),(184,4390572813913812189216),(185,117658281509009),(186,74961665939354409704570912),(188,14698094737),(189,14832836817),(190,69823804979442336157024303),(191,123155503128600),(192,96768164479022),(193,1117021365884354671),(197,43525941701105167991488544),(199,131957099823215),(201,12483715241),(202,531473140380385302),(204,97318390079534),(205,8892389116448727556303),(206,1080966175620202557),(207,986405979695562867),(208,1794255),(209,1053968764830138415),(210,544997681010171936),(213,75264635327072511286788210),(214,1080993118688862322),(215,9187514494833447780466),(217,1080992567254794358),(218,102816485367922),(220,1531950),(221,531472590289027094),(222,62126433886240),(223,67078128984111),(224,12483764403),(225,8523418198480667705551),(226,594280740356679538845523042351),(227,1017933926738903154),(228,1080947480969535511),(229,1008889885857865751),(230,117655932354615),(231,1080983771161682010),(232,1053955574985515066),(233,32989040082969),(234,8523409191824658415726),(235,67077591982135),(236,549472143847866410),(237,30239724085265),(238,531455546046595094),(239,531454995955236886),(245,8264686333357308960800),(246,1017933376915914866),(247,698125016478736434),(248,1008859097049006112),(249,120407060586638),(250,65892065537705279947989047),(251,68727396483179),(252,4243142982560129671193),(253,63229301055543),(256,995357646566055968),(257,563016477834666016),(258,123154967003169),(259,704545),(260,129205166882931),(261,8855491124149709914167),(262,6161892629037869097010),(263,549502383840256055),(270,74962034455341736399396896),(271,4422025854443397514377411166683165),(272,4868332966697140474703096249540640),(273,1117021362931449888),(275,14698151982),(276,136351925035118),(277,128653062004760),(278,128656685883470),(279,1080983765256110190),(280,1053968765031506022),(281,123159195025441),(282,128655343665262),(283,66524480462880),(284,136901680873582),(285,517946396431851546),(286,1080992565912584250),(287,4026990640),(288,4026990624),(289,1080930988295307351),(290,3758489632),(291,69520835334965726346870798),(292,563014831990120539),(293,1769969634775760968),(294,79172287078433),(295,66526963531801),(296,131956831346800),(297,8855364961782727139375),(298,68727396507755),(301,990912328974418034),(303,10738679823),(304,53330340937753),(305,569520122271037323437079388182),(307,74959009184814998086967351),(308,129207784661199),(309,4464575984433388511257),(310,1067469673812541582),(311,123155503652897),(312,4868288373049288597692715863760928),(314,1058472920119459954),(316,136355146326136),(317,129758144454702),(318,1058466322848104590),(319,74962071826276326110314610),(320,36574175471421786570547247),(321,41210936219633274094453655570752159776),(322,120410953375858),(323,1040449725315334190),(324,1080992565912526906),(325,126457663250569),(326,63229301317719),(327,68727396458543),(328,7969808679346279465096),(329,8855364999166592729146),(330,129208120270962),(331,131957167710254),(332,134704402956403),(333,131955220775023),(334,62126433763345),(335,15705333875),(336,614074480144502383548507308087),(338,8264979098123842814000),(340,8855419053357237452890),(341,127008090284239),(342,309521886117608928730123993135),(343,4353895502947090292758),(346,9150666037732687372346),(347,86321998733358),(348,136353804140654),(349,574474001627531454080950394902),(350,8855446074957014614063),(351,16644243513),(352,113813212414094),(354,8855473085557649104943),(355,56219515255634078189699128),(356,129206643695786),(357,102262299803703),(359,136347630026807),(360,8671014676761907445807),(362,128657491148910),(363,563003285104230429),(364,129207784521915),(365,1080977168454828079),(366,806209208243904534),(367,68725987016733),(368,531487985532100655),(369,1035951069262037025),(370,1035930177064779831),(371,1058466873409724530),(372,74961924220789191112073274),(375,136905641074802),(377,129205234262173),(378,4685749162496502157164535771234336),(379,129757607059571),(382,62126165327889),(384,517976085662195759),(386,131953543487632),(387,9150665990445163995168),(388,837755300718501920),(389,74962256307165729076469792),(390,309522188754941757547914649632),(391,9150593935602388262944),(392,1035951067785707616),(393,103911432511520),(394,563012078982660125),(396,131957100494959),(397,1117015862554853409),(398,9150422797168220258359),(399,124259109585010),(400,1080987069696565344),(401,1080987069898670224),(402,986407080079966322),(403,1080977172749738042),(404,74961444114490985252610103),(405,75264155648675650097758323),(406,113809990828177),(408,129206509420590),(409,8671010159969348804722),(410,67077591719969),(411,71032952232058840738758770),(412,517974434247008289),(413,1117024662808625263),(415,129207314858099),(417,8855473096552094556231),(418,8043343419422468915232),(419,120410953048178),(420,9150593980686123450457),(421,114363102478382),(422,1053968769125040183),(423,53332488618016),(424,1116975727226069046),(425,1008908579032121440),(426,131956831281199),(427,131957099716655),(428,15771942958),(429,1044962122310942767),(430,1058459725644046382),(431,118211460325422),(432,1040455773166624815),(433,1013423729169014830),(434,544988887400505376),(435,113809789468718),(436,113810192154769),(437,114363102445614),(438,129758144102446),(439,4501523518525920698394),(440,8670983144970063585326),(441,10335993902),(442,113811266027566),(443,113810192154670),(445,118207768829998),(446,129758144356398),(450,132501889753134),(451,10738704430),(452,91269868142638),(455,14697218081),(456,10336010273),(457,12483256435),(458,120410952876146),(459,9150287688076464947232),(460,8855274892534999277600),(466,1058473471284396146),(469,4612208499212188868637),(472,1008925627905581208),(474,981870487184031777),(480,4612167953620597694493),(492,14630740083),(502,15704481907),(503,123160135155868),(504,15839617250),(511,1008919575892967457),(512,981863890114265121),(514,1049405240141078583),(517,968391028141899890),(518,14429716633),(520,72543814300120753309139040),(524,72543555996159725750321294),(525,9150593986731289845789),(530,194620672491619),(532,1117015863091757145),(534,15705358563),(536,1008908581581832225),(539,495422350444281870),(547,1035951066040360999),(548,517963988886544413),(552,8265123215508995792923),(557,9150566931048664883227),(561,9150566928848098377817),(562,123155772538913),(564,129207314866290),(568,72543814246043466947330080),(569,72542412068296291466829906),(570,68723436617776),(571,1117024664621220008),(573,15705260155),(580,1286289),(586,8265105228602035347534),(589,15772123323),(598,131957301805228),(609,118478862892864009660907566),(613,136349911293980),(623,74961444159539076825546784),(630,67078129066031),(632,102264782938136),(639,14315123789751940145186),(641,4169401057656271274009),(651,117658080182414),(652,1116971876451999776),(657,544965794635972625),(664,8855446081551400108064),(685,4612194978517702271008),(696,113260167282749),(699,64878904459323),(704,126458467934310),(706,542264285204920222572702072854),(708,15089887040847405711394),(711,3187043),(716,15436791927),(719,508960090381475872),(725,128657222721642),(727,1085496717980852429),(729,126457662529583),(732,1121523315976560841),(735,562999985160208413),(745,68723436552224),(754,15704481846),(770,53332488683552),(797,15772287183),(798,136351924568121),(800,8855446079355061403737),(801,74961444524348241982791712),(802,1080987063321100335),(811,702640715096104976),(812,126456320450662),(815,72543592795042589885022240),(818,97315168149536),(822,126456320417850),(869,131955220668463),(870,136349105987600),(895,8188248174),(912,1053944577856069660),(922,1116976278860685344),(930,30789479956497),(932,9150621011629736509529),(933,9150666047626010296409),(939,113262180917326),(940,14429692057),(953,129208053055695),(954,8043465016612877893664),(960,128657491705979),(962,563003285842821152),(965,1035947769317416999),(967,16644751479),(968,16644882551),(973,119861129699418),(978,72544035688077829839183904),(982,9597583406),(983,123155504037921),(984,14631256187),(985,7600743167639337426976),(990,12483526717),(991,8486186877130685997079),(992,123155772473377),(993,65289853522526062886723734),(998,1080993118353580234),(1001,14362312823),(1005,13893066912),(1009,102815746965619),(1018,4612231017210325721117),(1025,136354475204704),(1029,8855446063958139985952),(1031,119856968982552),(1041,131953878589552),(1046,1053965465556877359),(1048,123159933321309),(1059,16644513965),(1062,131957099815024),(1067,1117021357562339383),(1068,13624410257),(1071,544992736026746935),(1076,136349642858551),(1078,1080992568060108912),(1081,4612194984015663161404),(1091,131956026073200),(1092,66524144861216),(1098,14698561738),(1116,131951059410991),(1117,14765744330),(1129,14698070158),(1139,14765744338),(1147,10738679953),(1157,131957301944492),(1158,120409141239978),(1163,15100756113),(1167,13892845718),(1172,67623992098848),(1174,119861331804371),(1182,120409141239986),(1188,563003285842886688),(1192,30239791251481),(1196,1053962166686457949),(1203,1121523315238314134),(1204,1117021362931589240),(1211,13892796566),(1218,113813011087406),(1227,463918595744325646),(1230,12617998496),(1232,1080992565912625264),(1245,117658482851992),(1266,508936997617008665),(1273,136351925067834),(1275,119856432111632),(1281,1080947480969617441),(1292,126454038716440),(1293,127008761233455),(1297,1117015867252736089),(1298,436899197137412125),(1301,7896134288640320413774),(1302,549472143847866394),(1306,1080977166776803382),(1309,62126165450784),(1315,8486430117692468551751),(1317,9150512885652569923662),(1321,120960977207453),(1336,4612194978516896579613),(1337,563012083009683485),(1339,1116978477548707933),(1347,549472143847800858),(1348,128658296397871),(1351,128655343706227),(1361,128657893843040),(1362,123159933050976),(1366,1080949679992873053),(1369,128656685785135),(1376,8043708236831480209423),(1378,1053944575707963435),(1391,128652525133840),(1392,837748703783444496),(1396,4169428079254035619857),(1399,128658296504431),(1401,1053968769125048378),(1404,1117024664419237999),(1405,136347697217627),(1406,136351925100664),(1429,806210860665462831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2ca04fc0e3044d 0x442056c5df0112 0xfc172857d06aa 0xdc417e80408167) (w 0x105c17340418f62 0x1d5c1358007044e 0x208c04f84f10082 0x15f40f487b10726)) (q (w 0x15f40d288228083 0xfc05986590082 0x2ce16281108083 0x11840748a470225) (w 0x2cc32c8823021a 0x104103807306aa 0x10601f857d0222 0x2bf40208af905c9))) (q (q (w 0x15f401f40418082 0x79c0fc403f8082 0x2f6006820e8083 0xada047c08f0ba5) (w 0x10c406c85df0112 0x3405940cf8d1e 0x289431c40b3807e 0x1bb419781f501f2)) (q (w 0x92206cc69d0dfa 0x15e405940dd897e 0x3841c2403f807e 0xf6404b827c8167) (w 0xcc204bc28300ee 0x58437540e984ee 0x3e4036815481eb 0x3d607a86dc81ef)))) (q (q (q (w 0x11cc512815b0c6d 0x1c2a780f5065e 0x18a4228823a81eb 0x25c0d080f701ea) (w 0xfc074803f016a 0x65c01c8ae0812f 0x1a5c1498245030a 0x25c2bb80398c7a)) (q (w 0x12cc3a540f5816a 0x5940a183211496 0x446190848902b2 0x73c08884490011) (w 0x25c01c829701ea 0x2b43de4039816a 0x1a5c4448241032e 0xe1a04bc69b0c7a))) (q (q (w 0x1fd414d40ad81be 0x2437f81cf0676 0xa5c1ec8097015a 0xe401f80b5007a) (w 0x68410f869c807b 0x1bfc19380ad0c3e 0xe4c34d8039016a 0xe5c07680e6812f)) (q (w 0x16fc39840e7815a 0x1bac19d80f90996 0xcfc073886903d2 0x2d404b81b10aee) (w 0xd6201cc03d0072 0xddc010814b0276 0xf602d83208043 0x31c01080cf03f6))))) (q (q (q (q (w 0x8415a40978072 0xe2073c039018e 0x15207ac0e70672 0x84004809f0192) (w 0xeac004409f818e 0x27c0e780a50536 0x25c07380f5070e 0x8601c80c70042)) (q (w 0x1a3c05a87590541 0xe405580068073 0xe631e869b0d1e 0xe4c3de80050c3d) (w 0x1a6c34e84fb0072 0x13e405540058d1e 0x89c0a5813c8073 0x7a4076808d0f5a))) (q (q (w 0x25c0748642812f 0x25e24481eb02ca 0x7a4076816504cd 0xfc1848097000e) (w 0x5944344097800a 0x116c1b740998132 0x3c4125409f8dd6 0x1b14261834b06d6)) (q (w 0xbc417f82fb0606 0x21a405985f5069e 0x2643988a7701da 0x15dc04b870d0df6) (w 0x2d42218479000a 0x25e01084c5007e 0x119204cc0c7070d 0x25c04c87c10166)))) (q (q (q (w 0x15f401040978042 0x3342fb4021812e 0x5b410740978c72 0x840f4854f048a) (w 0x29602d86448133 0x8434b84b50639 0x86c0b484748193 0x15dc25a872b01cf)) (q (w 0x2d40f483930192 0xb8439440c98042 0x8405a80c90d36 0x3a605a85768193) (w 0x18f434482e9058d 0xe0c26f40f18d36 0x130436282ab0336 0x163c27f85d281eb))) (q (q (w 0x44421283288223 0x1c0d080ed03c6 0x1bec362873101ea 0x3c404c864b0e1a) (w 0xfc05a844308f2 0x8411484c10192 0x2a204cc0c90afa 0x77a054c68f00b6)) (q (w 0x1bf2034c0690216 0x153c0f4805b01ce 0x8405a80a901d2 0x16c37d40218132) (w 0x2d405480e90042 0x86064857d0132 0x26614a817d02ad 0x1940ca82651435)))))) (q (q (q (q (q (w 0x3f423b82d08153 0x7b41a081b704b2 0xa54365826904ea 0xa5408c40c98132) (w 0x7a41cc86fe81cf 0x2d401080e70192 0xc1c34d40e9807e 0xfc01080e701d2)) (q (w 0x3c60db814e81d3 0x4d4235835b01fa 0x286a07ac0e7052a 0x5d207ec0ff04e6) (w 0x42e07a80e70132 0x217c22f819306b5 0xa5418f8099000e 0x840738021007e))) (q (q (w 0x16bc07e4111807e 0x44401c805081fb 0x3d404c8007052a 0x7a401f802101ce) (w 0x84074810b03d6 0x4cc0434039807e 0x78c03481d9145a 0x6a4028c0ed03ca)) (q (w 0x130436280fd063e 0x1c34398821b0dfe 0xe4375869b0c96 0x2d407480f50f62) (w 0x39c04c8007052a 0x46a01cc03f0042 0x1a604980f5023e 0xfc07380990072)))) (q (q (q (w 0x4941ad40398042 0x16614a8059074a 0xa444238123020d 0xe9203fc0a900fe) (w 0xe2c0bf807f080a 0x81c063829501ae 0x5cc232407f80b2 0x1fc1a940878f5e)) (q (w 0xe4007827f016a 0xfc01080e70192 0x78402e80f080ff 0x86c0bf8637047e) (w 0x1cc40c680d701a2 0x1fc34d87290df6 0x9fc07380c700b2 0x8401f8039001e))) (q (q (w 0x17602d86fe80b3 0xc7c13a81c10f85 0xccc48f407f852a 0x17437f84c10d6e) (w 0xe407380c7016a 0x8402c80f50f62 0xe40078069007e 0x8e4010c03f0042)) (q (w 0x13b434b40398a36 0x6843654059801a 0x15e4256803904f6 0x24430f40398042) (w 0x1a3c34e868914e2 0x84006820f0d2e 0x9ec16688ba80d3 0x1a2054c039054e))))) (q (q (q (q (w 0x1b2c10780910862 0x95c010800d0342 0x15e40548039054e 0x2f401040398042) (w 0x246256837c80d3 0x152016c02d0d1d 0xdcc0c2806b12a2 0x2a61f882f706da)) (q (w 0x16fc02a81650011 0x2a400380098082 0x1a414d81cf0362 0x2442568039005a) (w 0x10403480ce8083 0x1060488041007a 0x2a1a034c65f0d1d 0x1d407c80830f7a))) (q (q (w 0x4a414c85410762 0x11540c081a7060a 0xb242478131089e 0xd2c4c2835d001a) (w 0x97403b826d0656 0xe401080690546 0x8cc01f804106ba 0xaa2020c04106ba)) (q (w 0x74c02a40758a36 0x12c10d847106f6 0x12e0a483210536 0x1d40a480090535) (w 0xb40d8804b000e 0xada004c021001a 0xed410d840103de 0x81c14686ed0dba)))) (q (q (q (w 0x24067803d0362 0xe4010800d0082 0xf602c8020805b 0x146c02840418a36) (w 0xcaa025c21b0362 0x1b9c0258007008a 0x12d432387050e56 0x3401f80410292)) (q (w 0xc0434640418042 0x7ea022c2070d2e 0x1060208045014a 0x84006804585b6) (w 0x114016404b8a36 0xe428d8021001a 0xdd2016c0210af2 0xb40a080690332))) (q (q (w 0x1dc19540398342 0x1160d08021007e 0x1c06c866506e9 0x5040d08039008a) (w 0x684020402d805a 0xb60108579005a 0xb428d82db052d 0x2201cc021001a)) (q (w 0x15e401680390096 0x3414940098042 0x146c129838e805b 0x2428d8021005a) (w 0xb601085790342 0x18a201cc05b03f5 0x1bf436e85bf070e 0x31c06781b10072))))))) (q (q (q (q (q (q (w 0x10201cc02d0012 0xb401080390af2 0x104428d805c8073 0x2428d8021001a) (w 0x842bc8039005a 0xf2004c0210af6 0x36c319402d8a42 0x24b40d485bf00fe)) (q (w 0x9d40f680030682 0x12d439586e70442 0x1c405802d03ae 0x340d0813f0132) (w 0x2401f8021052a 0x24073803e8007 0x26436581cc805b 0x240068003005a))) (q (q (w 0x842bd803f0042 0x40412e81508007 0x9d40f681b70682 0xa5415987cc801b) (w 0xb414a800c805b 0x2401f8003001e 0x3ba001c0210af2 0x260018a8f0a36)) (q (w 0xc642dc807702b9 0x2894096400d853e 0x23a010c0030512 0x3e4096802d87ba) (w 0x86c25786f50c1e 0xe618c80ed03ce 0x3e4090832f0041 0xe437b86110342)))) (q (q (q (w 0x3400381e7151e 0xc640c780ed01d6 0x2416582890a36 0x3b4075857b0006) (w 0x146c165818f0512 0x3e450140098006 0x14c25786f700be 0x8341c4400d8632)) (q (w 0x6c403b83770186 0x31c16583190512 0x26001851b0012 0x24010c3570dfd) (w 0x2628d8003151e 0x5aa01cc0030479 0xf603b82770582 0x187c01fc08d04b5))) (q (q (w 0x21cc1e883dd0d1a 0x79c15240418b3e 0x1d642ef85ff032e 0x1a2402087bd0912) (w 0x1a74004868f007a 0x27cc00186950d2e 0xe43368521000e 0xe601c89f30af6)) (q (w 0x1a32020c1c30555 0x70c1b040459292 0x12e0b582ab04ba 0xf441e9803f0d19) (w 0x1a240de859f0f7a 0x148433680070096 0x1a740d2869b04aa 0xc34a80090d1e))))) (q (q (q (q (w 0x1a6a01fc0390d2e 0xe401f81a50af6 0x49c1c440398d2e 0x148411a403f80ca) (w 0xc1448039040e 0x2d400180ee8073 0x1c8404682b680a3 0xbf42f782410432)) (q (w 0x1e040f480531476 0x1444b489a10aa6 0x1062028c0390006 0x1f41af8115009e) (w 0x13e03b82770556 0x13c07b819d046d 0x1ca400182cf0632 0x1561d482aa809f))) (q (q (w 0x7c202cc00d0669 0xc058801705ea 0xe4075804f016a 0x14405a80030162) (w 0x2d400180b10366 0x2d400180b10042 0x2c400686fe802f 0x3600180b5002e)) (q (w 0x10c061803f0181 0x2c41054017818e 0x63c37f403f8006 0x8d2021c0030162) (w 0x34c307404f8006 0xb2028c31900aa 0x3dc096402d8436 0xe42578051005a)))) (q (q (q (w 0x10c01f800d0162 0xb6001804f0632 0x18cc556808502a5 0x3e411040518436) (w 0xf40d0812100a2 0x13c18c802d0e3e 0xc05880390086 0xe4000803f001a)) (q (w 0x1bf40008254805b 0xe401686f70dea 0xd5c1a640018006 0x8d2016c0030002) (w 0xf6000800306ae 0x6340018ac502e1 0x6342e9803d0002 0x3201ec0010072))) (q (q (w 0xbbc0d5403f8096 0xa1419280a7089e 0x18cc1e086e7038e 0xfc36080cb0912) (w 0x22e437f8521000e 0xf4395871f055a 0x2c401c8009005a 0xc0008357001a)) (q (w 0xc05880588003 0x2c416740018002 0xe418580098006 0x36000857b0006) (w 0xb62f780cd0c61 0xe605883350019 0x21641b1403d8006 0x12bc056802d007f)))))) (q (q (q (q (q (w 0x4001803d0632 0x4ba021c00d018e 0x14606385f1070e 0x14401e803f0631) (w 0x31c00080030086 0xd5c01c4001801a 0xd9a000c0010006 0xa1a006c0770712)) (q (w 0x6c40b3401f803e 0x27a01cc07703d2 0x3e40d086370836 0x1cc027403d951e) (w 0x2bbc1018182807f 0x174a021c00315e6 0x15e4021404f8322 0x1832021c001007e))) (q (q (w 0x12dc06b824d0166 0x14c01f802f0206 0x15f400080030086 0x2cc18d403f8002) (w 0x4ac00b81e910d2 0x15e400440178002 0xe439840098002 0x7c0794039826e)) (q (w 0x2401f80ed03d2 0x3ca00fc003053e 0x3b40f48869007a 0x2c401c801f000e) (w 0x7e00280090006 0x7c25d821d0e49 0x160048003000a 0x1400bc02f002d)))) (q (q (q (w 0x112002c0090006 0xdac0bd808904b6 0x1a7401f82770556 0x3dc004800303a2) (w 0x1a3c17482df0c3e 0xfc00181d10d3a 0xea002c0050012 0x1dc03e8035030a)) (q (w 0xe60b28308803f 0x2dc084806d0019 0x7c00380390c2e 0xfc00181370e62) (w 0x135415d400d8012 0xd4032836b057e 0x1dc143827700fa 0x80c079401f8ad6))) (q (q (w 0xb5a00fc01f006b 0x13c2c4403985fe 0x192c01c82df0092 0x79426586cd0e1a) (w 0x2cc07681e903c6 0x7c003873501f2 0xfc0048005001a 0x3418780030002)) (q (w 0x140068035000a 0x88a002c0090006 0x2400180050976 0x15f40048003002e) (w 0x28400085790002 0xe02083608003 0x294a002c3450d09 0x1c72004c0df07c6))))) (q (q (q (q (w 0x6d4000400d804a 0x7e0a68000802f 0x2012c09b0001 0x22c0004035812a) (w 0xee10880008073 0x201ec2130001 0x2434000403f85e6 0x10e4ce80008083)) (q (w 0x2022c2d90001 0x126c00040498412 0x1463f18000809f 0x202ac1450001) (w 0x6e40004059927a 0x1763ed800080b7 0x202fc1ad0001 0x3436340018052))) (q (q (w 0x28d4002400d8dfa 0xa657d86ea800b 0x6ec2c280af1455 0x16a034c599000e) (w 0x13b402d406d8042 0xacc00f849280e7 0x1de0a3805a80eb 0x242a03ec4ed0cfd)) (q (w 0x7c03a803b02c6 0x15c200fc11b004a 0x11201fc215007e 0xdc28b40758562) (w 0x29ca01bc8f701c2 0x146c050407f87ba 0x124041c3ed0dfe 0x122044c035010b)))) (q (q (q (w 0x2241ab808b806a 0x4c4020408980b6 0x2360de8437042a 0x11a047c5790111) (w 0x24633b8609088e 0x18141a882af0e91 0x98c33b409580ca 0x1ac15f8a1b012a)) (q (w 0xa7c1bc83d100ca 0x67c1e788bb018a 0x144011801b0092 0x3540af80d500b6) (w 0x4142fe4023811e 0x161424a8015071a 0x8a00ac00700d2 0x22c5594023806a))) (q (q (w 0x2a22034c05b0046 0x16c024829f06c2 0x1c92034c0690046 0x215c39180ab09f6) (w 0x124416867d0af2 0x12ec0448069000e 0x8e01a805b0046 0x146060801b00a1)) (q (w 0x8e01a8023018e 0x7a034c0c700b9 0x3941b4401f8afa 0x90432b85f68113) (w 0x2acc041408b8e8a 0x19f2041c05b0092 0x12ec30785ef03b6 0x224024805b010a)))))))) (q (q (q (q (q (q (q (w 0x142024c0230106 0xd4011804901c6 0x12651d80008047 0x16a028c9e50001) (w 0x17a024c0230092 0x96a041c0230af2 0x13a042c0250402 0x2a92044c00f0626)) (q (w 0x20c437f880f022e 0x16a047c6cb0072 0x22601180010112 0x16a04ac02300bd) (w 0x562cc8025002a 0x26630489e50ced 0x9402d8391002a 0x2ec023401580ca))) (q (q (w 0x5433f8611008f 0x562cc805b00ca 0x1b2c04dc18d0119 0x234c018805b018e) (w 0x11a04fc025017e 0x27c33f86110392 0x1664003805b002a 0x1dd200ac089012a)) (q (w 0x16c048826f05f2 0x144cb87be808f 0x31c01881cb05f2 0x11c03280bf018a) (w 0x11e02d86cb045e 0xaf4023808f045d 0x1c00a805f0b32 0x16c36580230112)))) (q (q (q (w 0xd0c04e8728802b 0x3c0118084808f 0x2160078a3a80bf 0x1600781e70009) (w 0x1430b855b0c0d 0x3c02d805f010a 0x16c04c80230002 0x1ecc0118001001e)) (q (w 0x16c0118001001e 0x17f411581d6800b 0x2a8c0eb405f8a06 0x8b40eb40858cee) (w 0x17e042805f0ce2 0x17c365884d0485 0x16c3658015010e 0x15e4002c005000e))) (q (q (w 0x85449486fe802b 0x17e05a800f009e 0x181432184891061 0x14da043c00f0852) (w 0x1bac231824f0aae 0x2d440780870a8e 0x2d423486ff0142 0x93a043c0230142)) (q (w 0x130430186c5007e 0x17a01fc05b010e 0x28401f86b70982 0x854020403f80b6) (w 0x8c23d8929068e 0x28405a86ff001e 0x5415f803f1566 0xacc022403f80b6))))) (q (q (q (q (w 0xcda020c023052a 0x5c083846d009a 0xa5402a804103da 0xb7402c40178046) (w 0x1160338261042a 0x11430b830d0c29 0x1bec07d86f2808b 0x112026c05b0c12)) (q (w 0x1c15f804d04de 0xfc00b8a230f1e 0x1a12022c005002a 0x17f433b8683021e) (w 0x5c2d98007008a 0x16c0028015007e 0x203c03381dc808b 0x1c15f805b0f16))) (q (q (w 0x5401f80170f1e 0x1bfc0508045000a 0xfc00b85b30f1e 0x1602d8005002a) (w 0x1bfc13c807b0455 0x2acc00a878f000e 0x28401f800500b6 0x203a00ac57b000b)) (q (w 0x2e201fc88713ca 0x9448b805b1172 0x26ea022c005002a 0x15f4022404d81ca) (w 0x15f40244045800a 0x15600a82bf000a 0x11e02d8a3b008d 0x16c0238a3b0c21)))) (q (q (q (w 0x24c02a80070afa 0xafc0028023008a 0x941c84045802a 0x1ad413586ea808f) (w 0x81c03785810a8e 0x16c2d980b50dfe 0x1844140860c80ab 0x81c02a86030c2a)) (q (w 0x15f4002405580b6 0x114023809300aa 0x28400a80050046 0x8c009825a808b) (w 0xafc1c8808a8027 0x940268009002a 0x282023c00500b6 0x8c023801900a2))) (q (q (w 0x9402d8391000a 0x18200cc0050afa 0x2acc37f886d13ca 0x11c051807c808f) (w 0x11402d80490f1e 0x11e00a82bf0032 0x11c007878f05a9 0x6402d80451566)) (q (w 0x16002857d002a 0x8c00ac29500e9 0x1160d080048033 0x12023c9e500b5) (w 0x11416a8023002a 0x1163208530802b 0x114023880f09d9 0x14842bc805b0342)))))) (q (q (q (q (q (w 0x16c025857b000e 0x11ea022c0050142 0x2d400a40478342 0x17ba00ac0450142) (w 0x18c401c832d03b6 0x1c941a4882d05be 0x12ec1ab860f0afa 0x2840228019002a)) (q (w 0x56002805b0886 0x684050803f00b5 0x16c1aa86ff000a 0x2794128403f802a) (w 0x15e4050803f1432 0x221a01fc01500b6 0x16c0d080791476 0x1400a803f057e))) (q (q (w 0x19401a8976808b 0x16c234878b03ba 0x5401f8791057e 0x543b980050046) (w 0x6fc38d4049800a 0x12fc188404d80b6 0x93c10a804e80a3 0x16c02886f280ab)) (q (w 0x1e4402a804c80a3 0x1142be8051007e 0x181a026c0150092 0x13430b860d01ba) (w 0x16c234857d00a2 0x8c00a803f0f22 0x543b98049008a 0x12022c0a1000a)))) (q (q (q (w 0x68a024c045008e 0xfc0248791008a 0x14034805b002a 0x56118871c800b) (w 0x18ea01fc1a903bd 0x694014404585e2 0x225416183f48093 0x8c08e828511ce)) (q (w 0x9e40d2884c809b 0x1560f4827880a3 0x26a009c0250025 0x159456f80338066) (w 0x8b40bc805988f6 0x16c23d884d008e 0x11e0418579000a 0x15fc00b806b02ad))) (q (q (w 0x5e00280230032 0x14011806b0729 0x3842918ade8033 0x940b78065017e) (w 0x179423d827900aa 0x11c00b800b0352 0x11e002805b0ac6 0x9406080310119)) (q (w 0x187202ac05b031a 0x14842d587d300fe 0x15406d80218042 0x1c1ab8005010a) (w 0x1484147405580b6 0x16c33f871f0e56 0x11c00c800700aa 0x10340024019812a))))) (q (q (q (q (w 0x17e01a88f680ab 0x14843e9818b0f35 0x1c042805f00e6 0x641ab804700aa) (w 0xea02ac05b012a 0x4400d82d3004e 0xd407f80c5003a 0x8c03589670816)) (q (w 0x840424011800a 0x11c1918011000e 0xfbc070805b06ae 0x254002805501b6) (w 0x148427640118032 0x4402580070142 0xda008c04700b6 0x36c0214019806a))) (q (q (w 0x19fc00081cc803b 0x16c04a83570022 0x9c2008c0470046 0x2d44018683146a) (w 0x4205800309da 0x14011805b00d6 0x11c15c8011008e 0x16c008801706ae)) (q (w 0x8605a80768023 0x16c035840b0006 0xe05080050046 0x282010c0210141) (w 0x25641b24027859e 0x9c25d882d0e46 0xc00380210342 0x11c0088579002e)))) (q (q (q (w 0xdc102400380b6 0x3c23d8545004a 0x3c00c401180a6 0x1484008806c801f) (w 0xc04a80a1040e 0x4437f40218af2 0x14840108017005e 0x16c00182070142)) (q (w 0x6404080048007 0x8c00080188023 0x860bc8004802f 0x6bc1bf828b00c5) (w 0x8c03587590752 0x17400c800501c2 0xc4200cc00501c2 0x11a4418834f154a))) (q (q (w 0x8c1aa80050eb2 0x1762012c05b0006 0x91a013c6230066 0x7cc10a8031053a) (w 0x1401380db0086 0x1ad2013c05b062a 0x9c3718ac1132e 0x1c00681c50f0a)) (q (w 0x56402d8355004a 0x1a017c0030032 0xbc000c00100e2 0xc00c802302b2) (w 0x114012401980b6 0x6400187730032 0x1e9427640198afe 0x16c3ac804d08f6))))))) (q (q (q (q (w 0x1b92012c42d000a 0x71412a8785004e 0x940038599001a 0x402d815906aa) (w 0x64001802302b2 0x12000c05b0022 0x1e9437f4007803a 0x64001835508f6)) (q (w 0x2132006c05b0022 0x403c822d00b2 0x64008800d0342 0x3c000c00300b6) (w 0x265c01c825e801b 0xb8c3e083ff02b2 0x31c1038069001a 0x22a000c0030002))) (q (q (w 0x148c014400d8d9a 0x148c398401993ee 0x22c26582250d0a 0x146410a8007001a) (w 0x44000805b0af2 0x6c01f803c8003 0x43405f80c100ca 0x81c050851d0072)) (q (w 0x417187c1018e 0x602d80030022 0x1c6c3948ae90d89 0x8c02080928007) (w 0x362bd8000800f 0x5c01080490141 0x7c000401180b6 0x5c00c80a0802f)))) (q (q (q (w 0x3402d80790022 0x42be8001000e 0x51c02885e48023 0x4402d80130f1e) (w 0x51a009c001001a 0x16c009813900ae 0x3401180110002 0x9e2006c0010afa)) (q (w 0x5400585e51656 0x402d857b00f2 0x42be800d0022 0x1400080e300ba) (w 0x36015804e8017 0x2404b81f70059 0x754004c2070a42 0x14840118007001e))) (q (q (w 0x1b2c00580a1040e 0x245a003c00100b6 0x7a4001400f806a 0x81c2bd800d0d9a) (w 0x3c45c80070142 0xe02d80010016 0x1b2c001800905a9 0x284103852100b6)) (w 0x15f4000800b001e 0x4071805d0002 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h32 h69 h79 h91 h95 h96 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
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
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568013 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1469 u157 157),(R u63 Z2399 63),Z3926⟩,⟨Z617,(R u34 Z1810 34),(R Z2722 u181 181),(R Z4047 u91 91)⟩,⟨(R u82 Z910 82),Z2028,Z2978,Z4142⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3317,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u32 Z1513 32),Z2488,Z3947⟩,⟨(R Z695 u142 142),Z1880,Z2768,Z4081⟩,⟨(R u82 Z997 82),Z2060,(R u63 Z3037 63),Z4159⟩,⟨Z1218,Z2255,Z3635,Z1218⟩⟩,⟨⟨Z336,(R (R (R u32 Z1629 32) u64 64) u160 160),(R u98 (R u82 Z2587 82) 98),Z3997⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1932 98),(R u63 Z2826 63),Z4110⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),(R Z3121 u123 123),Z1053⟩,⟨(R u82 Z1316 82),(R Z2302 u173 173),Z3774,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1742 98),Z2652,Z4028⟩,⟨(R u79 Z808 79),(R Z1984 u167 167),Z2932,Z4126⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),(R (R Z3201 u64 64) u190 190),(R u82 Z1119 82)⟩,⟨Z1394,Z2357,Z3904,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1478,(R (R Z2456 u64 64) u176 176),Z3931⟩,⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1828 98),Z2733,Z4053⟩,⟨Z917,Z2040,Z3001,Z4147⟩,⟨(R u32 Z1187 32),Z2228,Z3328,(R u32 Z1187 32)⟩⟩,⟨⟨(R u69 Z277 69),Z1534,Z2513,Z3952⟩,⟨Z712,(R u69 Z1887 69),(R Z2800 u126 126),Z4093⟩,⟨(R u82 Z1007 82),Z2064,Z3075,Z4163⟩,⟨Z1235,Z2259,Z3651,Z1235⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1663 1) 34),(R Z2616 u179 179),Z4011⟩,⟨(R u32 Z789 32),(R u98 Z1943 98),Z2869,Z4114⟩,⟨Z1064,Z2117,(R u63 Z3128 63),Z1064⟩,⟨(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3820,(R u82 Z1325 82)⟩⟩,⟨⟨Z532,Z1752,Z2678,Z4032⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),(R Z2938 u185 185),Z4130⟩,⟨Z1130,Z2178,(R u63 Z3240 63),Z1130⟩,⟨(R u32 Z1401 32),Z2368,Z3909,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1497 u95 95) u125 125),(R u128 Z2473 128),Z3936⟩,⟨(R u69 Z653 69),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z4058⟩,⟨Z950,Z2044,(R u63 Z3023 63),(R Z4151 u126 126)⟩,⟨(R u32 Z1196 32),Z2233,Z3496,(R u32 Z1196 32)⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1562 32) 63),(R (R Z2539 u81 81) u97 97),Z3956⟩,⟨Z721,(R u69 Z1894 69),(R u63 Z2811 63),(R Z4101 u126 126)⟩,⟨Z1023,Z2077,Z3091,(R Z4167 u126 126)⟩,⟨Z1248,Z2271,Z3668,Z1248⟩⟩,⟨⟨Z400,(R u34 Z1719 34),Z2624,Z4018⟩,⟨(R u32 Z793 32),(R u98 Z1950 98),Z2901,Z4118⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),(R u63 Z3138 63),(R u18 Z1081 18)⟩,⟨Z1344,Z2329,Z3857,Z1344⟩⟩,⟨⟨Z594,Z1777,Z2682,(R Z4038 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R (R Z2959 u123 123) u125 125),Z4134⟩,⟨(R Z1151 u151 151),(R Z2196 u171 171),(R u63 Z3244 63),(R Z1151 u151 151)⟩,⟨(R u32 Z1413 32),(R Z2379 u126 126),Z3914,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u32 Z1503 32),Z2479,Z3941⟩,⟨(R u79 Z660 79),Z1855,Z2755,Z4062⟩,⟨(R u18 Z971 18),Z2051,(R u63 Z3030 63),Z4155⟩,⟨Z1211,Z2250,Z3553,Z1211⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),(R Z3960 u126 126)⟩,⟨(R u79 Z755 79),(R u34 Z1906 34),(R u63 Z2820 63),Z4106⟩,⟨(R Z1046 u5 5),Z2091,(R (R Z3096 u64 64) u188 188),(R Z1046 u5 5)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u91 91),Z2278,Z3756,(R (R (R Z1285 u73 73) u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z4024⟩,⟨(R u32 Z797 32),Z1964,(R Z2908 u119 119),Z4122⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3186,(R u82 Z1107 82)⟩,⟨(R Z1363 u155 155),Z2341,Z3896,(R Z1363 u155 155)⟩⟩,⟨⟨Z600,(R (R Z1794 u67 67) u97 97),Z2700,(R Z4043 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z2965,Z4138⟩,⟨Z1156,Z2211,(R u128 (R u127 Z3295 127) 128),Z1156⟩,⟨(R (R Z1442 u91 91) u96 96),(R u63 Z2388 63),Z3918,(R (R Z1442 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1470 u157 157),Z2435,Z3928⟩,⟨Z618,(R Z1824 u164 164),(R Z2724 u181 181),(R Z4048 u91 91)⟩,⟨(R u82 Z912 82),Z2029,Z2989,Z4144⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3318,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u32 Z1515 32),Z2499,Z3949⟩,⟨Z701,Z1881,Z2776,Z4083⟩,⟨(R u82 Z998 82),Z2061,Z3042,Z4160⟩,⟨Z1224,Z2256,Z3637,Z1224⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2594,Z4005⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1936 98),Z2829,Z4111⟩,⟨(R u69 Z1057 69),(R (R Z2114 u73 73) u97 97),(R u63 Z3125 63),(R u69 Z1057 69)⟩,⟨(R u82 Z1319 82),Z2307,Z3794,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z4029⟩,⟨(R u79 Z810 79),Z1985,(R Z2933 u185 185),Z4127⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),(R u63 Z3237 63),(R u82 Z1120 82)⟩,⟨(R u32 Z1395 32),Z2359,Z3906,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1490,(R (R Z2458 u64 64) u176 176),Z3933⟩,⟨(R u79 Z647 79),(R u98 Z1829 98),Z2736,Z4054⟩,⟨Z934,Z2041,(R Z3016 u126 126),Z4148⟩,⟨(R u32 Z1190 32),Z2229,Z3388,(R u32 Z1190 32)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1552 u96 96) u126 126),Z2525,Z3953⟩,⟨Z713,(R u69 Z1888 69),(R Z2801 u126 126),Z4095⟩,⟨(R u82 Z1009 82),Z2065,Z3081,(R Z4164 u126 126)⟩,⟨Z1236,Z2262,Z3661,Z1236⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1666 1) 34),(R Z2619 u179 179),Z4013⟩,⟨Z790,(R u98 Z1944 98),Z2872,Z4115⟩,⟨(R u69 Z1065 69),(R u34 Z2122 34),(R u63 Z3135 63),(R u69 Z1065 69)⟩,⟨(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3823,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z545 79),Z1763,Z2679,(R Z4033 u126 126)⟩,⟨Z818,(R (R Z2008 u111 111) u119 119),Z2946,Z4131⟩,⟨Z1132,(R Z2191 u171 171),(R u63 Z3241 63),Z1132⟩,⟨Z1404,Z2370,Z3911,Z1404⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1499 u95 95) u125 125),(R u128 Z2475 128),Z3937⟩,⟨Z654,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),Z2045,(R u63 Z3024 63),(R Z4152 u126 126)⟩,⟨(R u32 Z1197 32),Z2235,Z3503,(R u32 Z1197 32)⟩⟩,⟨⟨Z310,(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨Z722,(R u69 Z1898 69),(R u63 Z2814 63),Z4103⟩,⟨Z1025,Z2086,(R (R Z3092 u64 64) u188 188),Z1025⟩,⟨Z1259,Z2274,Z3697,Z1259⟩⟩,⟨⟨Z401,(R u34 Z1720 34),Z2630,Z4020⟩,⟨(R u32 Z794 32),Z1955,(R u128 Z2902 128),Z4119⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),(R u63 Z3139 63),(R u18 Z1088 18)⟩,⟨Z1349,Z2332,Z3866,Z1349⟩⟩,⟨⟨Z597,Z1778,Z2696,(R Z4039 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,(R (R Z2960 u123 123) u125 125),Z4135⟩,⟨(R Z1153 u151 151),Z2198,(R u63 Z3245 63),(R Z1153 u151 151)⟩,⟨Z1436,(R Z2380 u126 126),Z3915,Z1436⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1504 32),(R u128 Z2480 128),Z3943⟩,⟨(R u69 Z664 69),Z1866,Z2761,Z4063⟩,⟨(R u18 Z973 18),Z2052,(R u63 Z3031 63),Z4156⟩,⟨Z1212,Z2252,Z3613,Z1212⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1623 32),(R u98 (R u82 Z2577 82) 98),Z3981⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1910 34),(R u63 Z2821 63),Z4107⟩,⟨(R Z1048 u5 5),Z2093,(R u128 Z3108 128),(R Z1048 u5 5)⟩,⟨(R u18 Z1290 18),(R Z2297 u173 173),Z3765,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨(R u79 Z804 79),(R Z1979 u167 167),Z2912,(R Z4123 u126 126)⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),(R (R Z3198 u64 64) u190 190),(R u82 Z1109 82)⟩,⟨(R Z1364 u155 155),Z2343,Z3900,(R Z1364 u155 155)⟩⟩,⟨⟨Z613,(R (R Z1795 u67 67) u97 97),Z2701,(R Z4044 u91 91)⟩,⟨(R u82 Z906 82),Z2020,Z2966,Z4139⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128),Z1161⟩,⟨Z1447,(R u63 Z2390 63),Z3922,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1471 u157 157),Z2446,Z3929⟩,⟨Z628,(R u98 Z1826 98),(R Z2726 u181 181),(R (R Z4049 u91 91) u126 126)⟩,⟨(R u82 Z914 82),Z2031,Z2994,Z4145⟩,⟨Z1182,Z2224,Z3325,Z1182⟩⟩,⟨⟨(R u69 Z244 69),(R u32 Z1516 32),Z2511,Z3950⟩,⟨Z707,(R u69 Z1882 69),Z2782,Z4085⟩,⟨(R u82 Z999 82),Z2062,Z3071,(R Z4161 u126 126)⟩,⟨Z1227,Z2257,Z3639,Z1227⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2595,Z4007⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),Z2859,Z4112⟩,⟨Z1058,(R (R Z2115 u73 73) u97 97),(R u63 Z3126 63),Z1058⟩,⟨(R u82 Z1322 82),Z2309,Z3813,(R u82 Z1322 82)⟩⟩,⟨⟨Z512,Z1746,Z2656,Z4030⟩,⟨(R u79 Z812 79),Z1988,(R Z2934 u185 185),Z4128⟩,⟨(R u82 Z1121 82),Z2166,(R u63 Z3238 63),(R u82 Z1121 82)⟩,⟨(R u32 Z1399 32),Z2362,Z3907,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u64 64) u176 176),Z3934⟩,⟨(R u79 Z648 79),(R u98 Z1836 98),Z2745,Z4055⟩,⟨Z935,Z2042,(R Z3017 u126 126),Z4149⟩,⟨(R u32 Z1191 32),Z2230,Z3488,(R u32 Z1191 32)⟩⟩,⟨⟨Z287,(R u63 (R u32 Z1557 32) 63),(R (R Z2537 u81 81) u97 97),Z3954⟩,⟨Z718,Z1892,(R Z2805 u126 126),Z4097⟩,⟨(R u82 Z1010 82),Z2067,Z3085,Z4165⟩,⟨Z1242,Z2267,Z3663,Z1242⟩⟩,⟨⟨Z362,(R u34 (R u1 Z1668 1) 34),(R Z2620 u179 179),(R Z4015 u126 126)⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),(R u128 Z2899 128),Z4116⟩,⟨(R u69 Z1069 69),(R u34 Z2128 34),(R u63 Z3136 63),(R u69 Z1069 69)⟩,⟨(R u82 Z1331 82),(R Z2327 u125 125),Z3849,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u91 91),Z1764,Z2680,(R Z4034 u91 91)⟩,⟨Z821,(R (R Z2009 u111 111) u119 119),Z2947,(R Z4132 u126 126)⟩,⟨Z1136,(R Z2193 u171 171),(R u63 Z3242 63),Z1136⟩,⟨(R u32 Z1407 32),(R Z2376 u126 126),Z3912,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1500,Z2476,Z3938⟩,⟨(R u79 (R u69 Z658 69) 79),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),Z2046,(R u63 Z3025 63),Z4153⟩,⟨(R u32 Z1200 32),Z2240,Z3517,(R u32 Z1200 32)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u63 Z1568 63),(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R u79 Z751 79),(R Z1899 u97 97),(R u63 Z2815 63),Z4104⟩,⟨Z1038,Z2088,(R (R Z3093 u64 64) u188 188),Z1038⟩,⟨Z1268,Z2275,Z3703,Z1268⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R Z1729 u2 2) 34),Z2636,Z4022⟩,⟨Z795,Z1958,Z2904,Z4120⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),(R u63 Z3140 63),(R u18 Z1089 18)⟩,⟨Z1350,Z2333,Z3868,Z1350⟩⟩,⟨⟨Z598,Z1780,Z2697,(R Z4040 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,(R (R Z2961 u123 123) u125 125),Z4136⟩,⟨(R Z1154 u151 151),Z2200,(R u63 Z3246 63),(R Z1154 u151 151)⟩,⟨Z1440,(R Z2381 u126 126),Z3916,Z1440⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1507,(R u128 Z2481 128),(R Z3944 u91 91)⟩,⟨Z671,(R Z1875 u5 5),Z2762,(R Z4064 u126 126)⟩,⟨(R u18 Z981 18),Z2054,(R u63 Z3035 63),(R Z4157 u126 126)⟩,⟨Z1214,Z2253,Z3632,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R (R u32 Z1627 32) u160 160),(R u98 (R u82 Z2583 82) 98),Z3993⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1916 34),(R u63 Z2823 63),Z4108⟩,⟨Z1051,Z2096,(R u128 Z3109 128),Z1051⟩,⟨(R u18 Z1302 18),(R Z2299 u173 173),Z3769,(R u18 Z1302 18)⟩⟩,⟨⟨Z497,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z4026⟩,⟨(R u79 Z805 79),(R Z1982 u167 167),Z2914,Z4124⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),(R (R Z3199 u64 64) u190 190),(R u82 Z1113 82)⟩,⟨(R Z1366 u155 155),Z2345,(R Z3901 u91 91),(R Z1366 u155 155)⟩⟩,⟨⟨Z614,(R (R Z1796 u67 67) u97 97),Z2703,(R Z4045 u91 91)⟩,⟨(R u82 Z907 82),Z2021,Z2971,(R Z4140 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1454,(R u63 Z2394 63),(R Z3923 u91 91),Z1454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1473 u157 157),Z2448,Z3930⟩,⟨Z637,(R u98 Z1827 98),Z2732,Z4051⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2039,Z2995,Z4146⟩,⟨(R u32 Z1184 32),Z2226,Z3327,(R u32 Z1184 32)⟩⟩,⟨⟨(R u69 Z275 69),Z1532,Z2512,Z3951⟩,⟨Z711,Z1886,Z2783,Z4091⟩,⟨(R u82 Z1000 82),Z2063,Z3074,Z4162⟩,⟨(R Z1234 u96 96),Z2258,Z3641,(R Z1234 u96 96)⟩⟩,⟨⟨(R u69 Z342 69),(R (R (R u32 Z1632 32) u64 64) u160 160),(R Z2615 u179 179),Z4009⟩,⟨Z777,(R u98 Z1942 98),Z2863,(R Z4113 u126 126)⟩,⟨(R u69 Z1063 69),(R (R Z2116 u73 73) u97 97),(R u63 Z3127 63),(R u69 Z1063 69)⟩,⟨(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3816,(R u82 Z1323 82)⟩⟩,⟨⟨Z522,Z1751,Z2670,Z4031⟩,⟨Z814,Z1991,(R Z2935 u185 185),Z4129⟩,⟨Z1129,Z2170,(R u63 Z3239 63),Z1129⟩,⟨(R u32 Z1400 32),Z2364,Z3908,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1496 u95 95) u125 125),(R (R Z2460 u64 64) u176 176),Z3935⟩,⟨(R u69 Z652 69),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z4056⟩,⟨Z938,Z2043,(R u63 Z3019 63),Z4150⟩,⟨Z1192,Z2231,Z3495,Z1192⟩⟩,⟨⟨(R Z299 u66 66),(R u63 (R u32 Z1560 32) 63),(R (R Z2538 u81 81) u97 97),Z3955⟩,⟨Z719,(R u69 Z1893 69),(R u63 Z2808 63),Z4099⟩,⟨(R u82 Z1012 82),Z2076,Z3087,(R Z4166 u126 126)⟩,⟨Z1247,Z2270,Z3665,Z1247⟩⟩,⟨⟨Z399,(R u34 (R u1 Z1669 1) 34),Z2623,(R Z4017 u91 91)⟩,⟨Z792,(R u98 Z1949 98),(R u128 Z2900 128),Z4117⟩,⟨Z1076,(R u34 Z2131 34),(R u63 Z3137 63),Z1076⟩,⟨(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3854,(R u82 Z1332 82)⟩⟩,⟨⟨Z565,Z1770,Z2681,(R Z4036 u91 91)⟩,⟨(R Z829 u96 96),(R (R Z2010 u111 111) u119 119),Z2958,Z4133⟩,⟨Z1141,(R Z2195 u171 171),(R u63 Z3243 63),Z1141⟩,⟨(R u32 Z1412 32),(R Z2378 u126 126),Z3913,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1501 32),(R u128 Z2477 128),(R Z3939 u126 126)⟩,⟨(R u79 (R u69 Z659 69) 79),Z1852,Z2753,Z4061⟩,⟨Z970,Z2047,(R u63 Z3029 63),Z4154⟩,⟨(R u32 Z1202 32),Z2242,Z3525,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R u79 Z752 79),Z1905,(R u63 Z2817 63),Z4105⟩,⟨(R Z1044 u5 5),Z2089,(R (R Z3094 u64 64) u188 188),(R Z1044 u5 5)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),Z2276,Z3706,(R (R (R Z1282 u73 73) u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨(R u32 Z796 32),Z1959,(R u128 Z2905 128),Z4121⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3184,(R u18 Z1094 18)⟩,⟨Z1356,Z2339,Z3895,Z1356⟩⟩,⟨⟨Z599,Z1789,Z2699,(R Z4041 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2017,(R (R Z2964 u123 123) u125 125),Z4137⟩,⟨(R Z1155 u151 151),Z2205,(R (R (R u63 Z3247 63) u64 64) u191 191),(R Z1155 u151 151)⟩,⟨(R (R Z1441 u91 91) u96 96),(R u63 Z2385 63),(R Z3917 u126 126),(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1510,(R Z2483 u111 111),Z3945⟩,⟨(R Z694 u142 142),(R Z1877 u5 5),Z2767,Z4079⟩,⟨(R u18 Z985 18),Z2055,(R u63 Z3036 63),Z4158⟩,⟨Z1215,Z2254,Z3633,Z1215⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u32 Z1628 32) u64 64) u160 160),(R u98 (R u82 Z2586 82) 98),Z3995⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1918 34),(R u63 Z2824 63),Z4109⟩,⟨(R u69 Z1052 69),Z2102,(R u128 Z3114 128),(R u69 Z1052 69)⟩,⟨(R u18 Z1303 18),(R Z2300 u173 173),Z3773,(R u18 Z1303 18)⟩⟩,⟨⟨Z498,(R u98 Z1740 98),Z2647,Z4027⟩,⟨(R u79 Z807 79),(R Z1983 u167 167),Z2927,Z4125⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),(R (R Z3200 u64 64) u190 190),(R u82 Z1115 82)⟩,⟨(R Z1367 u155 155),Z2356,Z3902,(R Z1367 u155 155)⟩⟩,⟨⟨Z616,Z1799,(R Z2721 u181 181),(R Z4046 u91 91)⟩,⟨(R u82 Z909 82),Z2026,Z2977,Z4141⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,(R u63 Z2396 63),Z3924,Z1464⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
