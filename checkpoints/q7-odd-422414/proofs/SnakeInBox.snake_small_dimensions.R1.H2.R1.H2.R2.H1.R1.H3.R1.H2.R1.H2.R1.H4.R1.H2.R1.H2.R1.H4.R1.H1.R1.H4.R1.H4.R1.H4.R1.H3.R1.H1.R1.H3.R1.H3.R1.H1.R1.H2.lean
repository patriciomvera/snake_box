import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2386676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1396146674501730326) (lf 53332555767837) (lf 3539321)) (node (lf 82814444134824463330082835) (lf 12953559217) (lf 199018853187658) (lf 126456722931776)) (node (lf 1417385) (lf 15906611405) (lf 1121530463204868280) (lf 1417385)) (node (lf 96768768688294) (lf 14295916693) (lf 3547567) (lf 96768768688294))) (node (node (lf 13355901063) (lf 35737953542169) (lf 1843297) (lf 113259361976336)) (node (lf 47832447000599) (lf 12027736546106405347334) (lf 62129722695729) (lf 136355548954736)) (node (lf 127005875314855) (lf 44535523123217) (lf 3162371) (lf 127005875314855)) (node (lf 62126769446953) (lf 118761685926086) (lf 3473751) (lf 62126769446953))) (node (node (lf 15944059559947) (lf 136901614280857) (lf 1612345848116297766) (lf 1277980)) (node (lf 14563877015) (lf 7047028807) (lf 1085497268139327664) (lf 14563877015)) (node (lf 12416524455) (lf 123709085573265) (lf 3522845) (lf 12416524455)) (node (lf 7084346957107568115856) (lf 53332287234073) (lf 3408231) (lf 7084346957107568115856))) (node (node (lf 927820697673220230) (lf 4362575901) (lf 66528037642281) (lf 2031736)) (node (lf 10537345169) (lf 614411) (lf 66528306077753) (lf 10537345169)) (node (lf 7315267629) (lf 679955) (lf 3408183) (lf 7315267629)) (node (lf 3825639445) (lf 136904298930329) (lf 3285391) (lf 3825639445)))) (node (node (node (lf 9799024774) (lf 828762948696850582) (lf 15101305037) (lf 3359103)) (node (lf 12013756563) (lf 1679561) (lf 1941613) (lf 126457662455886)) (node (lf 1368103) (lf 12322848423588720623630) (lf 1941725) (lf 1368103)) (node (lf 1450033) (lf 16443416725) (lf 3293509) (lf 1450033))) (node (node (lf 900812294115631238) (lf 66524816023577) (lf 12987084341976450695256) (lf 131951059927056)) (node (lf 118207768879251) (lf 113812943986823) (lf 13577380161132188991536) (lf 118207768879251)) (node (lf 127005875298439) (lf 62128917192781) (lf 3350935) (lf 127005875298439)) (node (lf 132503030849709) (lf 118211594469526) (lf 3359067) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 7084382990303170461848) (lf 15571148998) (lf 123155772080156)) (node (lf 1269787) (lf 14027399367) (lf 203417436438578) (lf 1269787)) (node (lf 15637881001) (lf 132506252353737) (lf 3309861) (lf 15637881001)) (node (lf 8855301943827363070096) (lf 123709622509781) (lf 3539303) (lf 8855301943827363070096))) (node (node (lf 97316511015053) (lf 12953559221) (lf 132506789404873) (lf 131953073193006)) (node (lf 15100780689) (lf 5436448843) (lf 13872528070710125199416) (lf 15100780689)) (node (lf 15906218155) (lf 14228807826) (lf 3522871) (lf 15906218155)) (node (lf 12685058227) (lf 6241804363) (lf 3391859) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 14832738461) (lf 3473791)) (node (lf 15944596496403) (lf 1630279) (lf 16175177933) (lf 126458199326806)) (node (lf 56628003266567) (lf 114363102478534) (lf 1056863) (lf 56628003266567)) (node (lf 35737416622121) (lf 47834326425623) (lf 3408207) (lf 35737416622121))) (node (node (lf 11476770955) (lf 136901614297269) (lf 15101305041) (lf 100065759117336)) (node (lf 118209782145159) (lf 127007486173319) (lf 132507057856721) (lf 118209782145159)) (node (lf 1035927981128999046) (lf 62128917192721) (lf 3547567) (lf 1035927981128999046)) (node (lf 132504104607919) (lf 66526963769431) (lf 3490139) (lf 132504104607919))) (node (node (lf 96216999387275) (lf 3422904347) (lf 15503769766) (lf 1425454)) (node (lf 221195) (lf 15638077641) (lf 8121131061) (lf 221195)) (node (lf 368683) (lf 8855378520966094717072) (lf 3359023) (lf 368683)) (node (lf 450611) (lf 136904298930391) (lf 3391851) (lf 450611))) (node (node (lf 11879456909) (lf 12684992669) (lf 136905372803273) (lf 117659958689846)) (node (lf 15101075609) (lf 7315529805) (lf 136905641238745) (lf 15101075609)) (node (lf 15906349229) (lf 6241820755) (lf 3473723) (lf 15906349229)) (node (lf 12416622741) (lf 1558297154291318810) (lf 3228021) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 35737953558553) (lf 6510338127) (lf 85771570872336)) (node (lf 117110136348821) (lf 56630687948871) (lf 131957301805228) (lf 131956428636256)) (node (lf 10847144912192706764806) (lf 1712209) (lf 8658034753) (lf 10847144912192706764806)) (node (lf 62125695688721) (lf 12617996332616565440534) (lf 3539279) (lf 62125695688721))) (node (node (lf 13624270987) (lf 136901614297257) (lf 1892455) (lf 123155503644696)) (node (lf 48932092846101) (lf 1035945575462789254) (lf 132506990739664) (lf 48932092846101)) (node (lf 7046832169) (lf 123709085573321) (lf 3277077) (lf 7046832169)) (node (lf 132503030833297) (lf 66526963769429) (lf 3490145) (lf 132503030833297))) (node (node (lf 113811198713999) (lf 172626681348122) (lf 62129454243881) (lf 1753174)) (node (lf 51131384569877) (lf 1663051) (lf 16712114357) (lf 51131384569877)) (node (lf 11678351531) (lf 696403) (lf 3506479) (lf 11678351531)) (node (lf 1482805) (lf 136903762043033) (lf 3539307) (lf 1482805))) (node (node (lf 1204243) (lf 1441222253865304120) (lf 1117020816129196200) (lf 136351656640566)) (node (lf 123158188490896) (lf 15906480331) (lf 136905574121688) (lf 123158188490896)) (node (lf 1360113478899384334) (lf 7852499029) (lf 3440961) (lf 1360113478899384334)) (node (lf 1499191) (lf 6510321741) (lf 3375481) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 53332555702301) (lf 3187075)) (node (lf 10403111059) (lf 12953526449) (lf 199018853187626) (lf 131954281152576)) (node (lf 1482921) (lf 8707854109071898132620) (lf 2007277) (lf 1482921)) (node (lf 96768768688270) (lf 14832836821) (lf 3178821) (lf 96768768688270))) (node (node (lf 13356032135) (lf 66524816023605) (lf 53332555800657) (lf 117657408552976)) (node (lf 10256632912558071889926) (lf 12027736550504451858438) (lf 70926084153393) (lf 10256632912558071889926)) (node (lf 100617059360903) (lf 62128917192783) (lf 3187075) (lf 100617059360903)) (node (lf 62126769446929) (lf 118761685926038) (lf 3490135) (lf 62126769446929))) (node (node (lf 24740957921293) (lf 106115288604825) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 12416393353) (lf 4899528713) (lf 6644457523) (lf 12416393353)) (node (lf 15637749927) (lf 132505178595473) (lf 3178789) (lf 15637749927)) (node (lf 8855234388183685070992) (lf 66526963769369) (lf 3424615) (lf 8855234388183685070992))) (node (node (lf 1187857) (lf 4094074909) (lf 13282196222757367775272) (lf 105564793733166)) (node (lf 12953297049) (lf 113813212455051) (lf 70926621024313) (lf 12953297049)) (node (lf 7315365933) (lf 118211795902611) (lf 3424567) (lf 7315365933)) (node (lf 7852204085) (lf 136903761928345) (lf 3375473) (lf 7852204085)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 123709890863261) (lf 3383707)) (node (lf 14161240211) (lf 1745097) (lf 7584194637) (lf 131955220676686)) (node (lf 56628003282983) (lf 12322848423588720590862) (lf 1941693) (lf 56628003282983)) (node (lf 35737416622125) (lf 9003002018649834406036) (lf 3342661) (lf 35737416622125))) (node (node (lf 900812294652502150) (lf 66524279021593) (lf 12987084341976450695248) (lf 136349106503696)) (node (lf 100615582834823) (lf 127008023060679) (lf 13577312604388730732592) (lf 100615582834823)) (node (lf 819750800968704134) (lf 62127843418129) (lf 3449251) (lf 819750800968704134)) (node (lf 106114751783081) (lf 1777753) (lf 3391835) (lf 106114751783081))) (node (node (lf 1171471) (lf 9150449853405433594024) (lf 15571148966) (lf 126454307012636)) (node (lf 1946378259) (lf 14564270279) (lf 203416228479026) (lf 1946378259)) (node (lf 15637749897) (lf 132505178546321) (lf 3326245) (lf 15637749897)) (node (lf 1466419) (lf 136903762043093) (lf 3309929) (lf 1466419))) (node (node (lf 9731956873) (lf 12953559213) (lf 132506789404841) (lf 136351119769646)) (node (lf 15101075613) (lf 6241755211) (lf 13872528070710125068344) (lf 15101075613)) (node (lf 12685025453) (lf 14363025554) (lf 3359035) (lf 12685025453)) (node (lf 12148170901) (lf 6241804315) (lf 3424627) (lf 12148170901)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 1008927826794610844) (lf 3506559)) (node (lf 29139004497941) (lf 47834058006599) (lf 16175177901) (lf 131955757547606)) (node (lf 56628540137479) (lf 114363102478478) (lf 25636634718) (lf 56628540137479)) (node (lf 26941189333009) (lf 12617996333166656897094) (lf 3440975) (lf 26941189333009))) (node (node (lf 13624254603) (lf 106115288719529) (lf 15101272273) (lf 105563317338136)) (node (lf 819738705199775878) (lf 127008023044231) (lf 132507057856689) (lf 819738705199775878)) (node (lf 3288670247) (lf 123709085573325) (lf 3383707) (lf 3288670247)) (node (lf 132503030849681) (lf 53332287348761) (lf 3539291) (lf 132503030849681))) (node (node (lf 113809185431691) (lf 172627352502314) (lf 1908841) (lf 1490998)) (node (lf 10470252690) (lf 15638143177) (lf 7852433461) (lf 10470252690)) (node (lf 385067) (lf 8855446076609772716176) (lf 3408175) (lf 385067)) (node (lf 417811) (lf 123709622509721) (lf 3441003) (lf 417811))) (node (node (lf 14026940553) (lf 1581121) (lf 136905372803241) (lf 123157516910646)) (node (lf 15101075601) (lf 7315628109) (lf 136905641238713) (lf 15101075601)) (node (lf 1433647) (lf 7852433491) (lf 3522875) (lf 1433647)) (node (lf 16443187381) (lf 1558297153620230170) (lf 3277173) (lf 16443187381)))) (node (node (node (lf 11208351879) (lf 66524816023607) (lf 778327) (lf 1179664)) (node (lf 1237015) (lf 47834057990151) (lf 1974385) (lf 136354475212896)) (node (lf 100617059377319) (lf 53331750412365) (lf 8657969249) (lf 100617059377319)) (node (lf 35737416605713) (lf 119311441748119) (lf 3359063) (lf 35737416605713))) (node (node (lf 11476885643) (lf 136901614297241) (lf 57731273252903) (lf 126454038577176)) (node (lf 10330428896601853558792) (lf 1646665) (lf 132506990739632) (lf 10330428896601853558792)) (node (lf 7046897705) (lf 132505178595529) (lf 3162391) (lf 7046897705)) (node (lf 132504104607913) (lf 53332287332377) (lf 3514795) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 1548349) (lf 66527500755017) (lf 1835104)) (node (lf 10478164998020038606868) (lf 630859) (lf 16443416757) (lf 10478164998020038606868)) (node (lf 11544125578) (lf 5704933395) (lf 3522863) (lf 11544125578)) (node (lf 3825639475) (lf 136904298930389) (lf 3178861) (lf 3825639475))) (node (node (lf 5570207763) (lf 1441222253865304112) (lf 1117024664621220008) (lf 113262583201856)) (node (lf 123158188458128) (lf 13758980237) (lf 136905574121656) (lf 123158188458128)) (node (lf 1360112928808026126) (lf 14564368595) (lf 3473729) (lf 1360112928808026126)) (node (lf 31339772796967) (lf 6510321693) (lf 3424633) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 101717107859607) (lf 15101305045) (lf 3219847)) (node (lf 12013723795) (lf 106115490054320) (lf 199018852991018) (lf 136352327729216)) (node (lf 1482925) (lf 1695823) (lf 2007261) (lf 1482925)) (node (lf 96768768655502) (lf 16443449557) (lf 3195205) (lf 96768768655502))) (node (node (lf 22541666230281) (lf 66524279119897) (lf 70925010313297) (lf 123154966773776)) (node (lf 10256777027746147745798) (lf 118211393167559) (lf 62129454063665) (lf 10256777027746147745798)) (node (lf 127005875364007) (lf 53331750412305) (lf 3293443) (lf 127005875364007)) (node (lf 106114751783085) (lf 972895731106496662) (lf 3539287) (lf 106114751783085))) (node (node (lf 42333143965709) (lf 136902151184553) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 14564139161) (lf 7047094345) (lf 203417436569682) (lf 14564139161)) (node (lf 12416589993) (lf 132506252353741) (lf 3195173) (lf 12416589993)) (node (lf 8855301943827497320592) (lf 66526426767385) (lf 3457383) (lf 8855301943827497320592))) (node (node (lf 10035389090457605750796) (lf 4094009373) (lf 13282196226605859799080) (lf 113261375242286)) (node (lf 15100780697) (lf 13691871370) (lf 66527500640313) (lf 15100780697)) (node (lf 11879686315) (lf 14363033811) (lf 3473719) (lf 11879686315)) (node (lf 93091568025198314593337364) (lf 8265118743802991411352) (lf 3457393) (lf 93091568025198314593337364)))) (node (node (node (lf 4764852231) (lf 101167352135830) (lf 15101304989) (lf 3408255)) (node (lf 14161436819) (lf 1745101) (lf 7584194605) (lf 136353267253326)) (node (lf 56628540153895) (lf 114912858267791) (lf 16443613405) (lf 56628540153895)) (node (lf 26941189365777) (lf 1761367) (lf 3162439) (lf 26941189365777))) (node (node (lf 5033287691) (lf 106115288719541) (lf 12987084341976450662480) (lf 85772107743256)) (node (lf 118209782161559) (lf 127008023109831) (lf 13577380161132188794928) (lf 118209782161559)) (node (lf 1035927981531660455) (lf 62128917192777) (lf 3482023) (lf 1035927981531660455)) (node (lf 132503030849705) (lf 53332287348821) (lf 3440987) (lf 132503030849705))) (node (node (lf 25839664226315) (lf 9150418326558640242840) (lf 127558852591782) (lf 131951865233436)) (node (lf 237595) (lf 15638012103) (lf 2007157) (lf 237595)) (node (lf 1400875) (lf 132506252353681) (lf 3162407) (lf 1400875)) (node (lf 434227) (lf 119311441764505) (lf 3342697) (lf 434227))) (node (node (lf 11879456911) (lf 12953559197) (lf 136904835915977) (lf 105565330604086)) (node (lf 12953264273) (lf 7315497035) (lf 13872496542763149099064) (lf 12953264273)) (node (lf 11879686285) (lf 1744981) (lf 3391803) (lf 11879686285)) (node (lf 16443154611) (lf 1558297154291384394) (lf 3506547) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 35737953558581) (lf 794719) (lf 3539327)) (node (lf 10182981059645284720658) (lf 56630151028807) (lf 132507057627309) (lf 136353804124246)) (node (lf 10846928735012546469894) (lf 114363102445710) (lf 8658034801) (lf 10846928735012546469894)) (node (lf 35737416622097) (lf 12617996333166656897046) (lf 3457359) (lf 35737416622097))) (node (node (lf 10403045515) (lf 106115288719513) (lf 123709823844560) (lf 113259898847256)) (node (lf 963853893275631750) (lf 963883583378350214) (lf 132507057660081) (lf 963853893275631750)) (node (lf 3825541159) (lf 132505178595533) (lf 3490065) (lf 3825541159)) (node (lf 106114751766673) (lf 48934106505241) (lf 3318163) (lf 106114751766673))) (node (node (lf 96216999387271) (lf 172627352502298) (lf 66528037642343) (lf 1572928)) (node (lf 10470252682) (lf 15638012041) (lf 1675405039931916340) (lf 10470252682)) (node (lf 352267) (lf 1728595) (lf 3440943) (lf 352267)) (node (lf 100617462112403) (lf 136903762043081) (lf 3457387) (lf 100617462112403))) (node (node (lf 14027202705) (lf 35738222010417) (lf 132506789159081) (lf 126456051843126)) (node (lf 105563586494608) (lf 14027432139) (lf 136905641107641) (lf 105563586494608)) (node (lf 1360113478899417126) (lf 6241853525) (lf 3350935) (lf 1360113478899417126)) (node (lf 16443220149) (lf 1810525) (lf 3342709) (lf 16443220149)))) (node (node (node (lf 13355835527) (lf 31339772715033) (lf 778319) (lf 95667175669776)) (node (lf 47830433718291) (lf 56630151012359) (lf 70926084186217) (lf 131956831289446)) (node (lf 127005338443943) (lf 44535523155985) (lf 8657969217) (lf 127005338443943)) (node (lf 62126769446957) (lf 119311441649815) (lf 3408215) (lf 62126769446957))) (node (node (lf 13624369291) (lf 106115288703129) (lf 56631493189671) (lf 131951596797976)) (node (lf 10330573028832560988180) (lf 5436416071) (lf 132506990543024) (lf 10330573028832560988180)) (node (lf 89464347826477860678582280) (lf 114912858284177) (lf 3375385) (lf 89464347826477860678582280)) (node (lf 132503030800529) (lf 66526426865689) (lf 3539297) (lf 132503030800529))) (node (node (lf 113811198697607) (lf 4362575925) (lf 66527500754985) (lf 1884262)) (node (lf 10478164998020038606860) (lf 647243) (lf 136355885252788) (lf 10478164998020038606860)) (node (lf 1417261) (lf 712787) (lf 3391797) (lf 1417261)) (node (lf 7852171315) (lf 136903762026649) (lf 3244397) (lf 7852171315))) (node (node (lf 1812127763) (lf 1441222253865271344) (lf 7315677227) (lf 117660629778496)) (node (lf 1008911880117485712) (lf 14832771277) (lf 136905573990584) (lf 1008911880117485712)) (node (lf 97318524510351) (lf 14832804051) (lf 3506497) (lf 97318524510351)) (node (lf 1396146674501828646) (lf 6241820701) (lf 3449251) (lf 1396146674501828646))))) (node (node (node (node (lf 1204363) (lf 100617327796375) (lf 123709890928797) (lf 3416479)) (node (lf 14161207443) (lf 178126521466952) (lf 199018181902378) (lf 123159127523406)) (node (lf 12081004712) (lf 12322848423588720623686) (lf 2007229) (lf 12081004712)) (node (lf 96218677297294) (lf 14564368533) (lf 3227973) (lf 96218677297294))) (node (node (lf 756688309946753158) (lf 66524816023593) (lf 12986944728738600517712) (lf 126453501706256)) (node (lf 100615582834835) (lf 127007486189767) (lf 13577380161132188991568) (lf 100615582834835)) (node (lf 127005338427527) (lf 62127843434513) (lf 3326211) (lf 127005338427527)) (node (lf 97318524526737) (lf 118761685827734) (lf 3211609) (lf 97318524526737))) (node (node (lf 112711552966797) (lf 136902151184537) (lf 128108608413863) (lf 113260167282716)) (node (lf 7969822186296669536392) (lf 7047159881) (lf 203417436569650) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 132505178579089) (lf 3260709) (lf 15637815465)) (node (lf 8855301943827497287824) (lf 103972048106303450790821912) (lf 3506535) (lf 8855301943827497287824))) (node (node (lf 10035389090457605750792) (lf 106115557138589) (lf 136905372803303) (lf 123156980039726)) (node (lf 12953297041) (lf 1679437) (lf 13872528070710125199448) (lf 12953297041)) (node (lf 12684992683) (lf 117661972979858) (lf 3506487) (lf 12684992683)) (node (lf 12416622771) (lf 9150562459341049888920) (lf 3482023) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 101167352037526) (lf 14832803997) (lf 3441023)) (node (lf 1220629) (lf 14228750536) (lf 1639371844329504812) (lf 123159664394326)) (node (lf 56628540203047) (lf 113813078204559) (lf 134156258083004) (lf 56628540203047)) (node (lf 62125695688749) (lf 48934106587159) (lf 3211591) (lf 62125695688749))) (node (node (lf 9597722763) (lf 101717107974297) (lf 15101305049) (lf 1245208)) (node (lf 118209782145171) (lf 118211393151111) (lf 13577380161131920359472) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 62127843385361) (lf 3514795) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 53332287348809) (lf 3473755) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 4094058539) (lf 127558852591782) (lf 136349911810076)) (node (lf 221203) (lf 14564335817) (lf 8121131093) (lf 221203)) (node (lf 3154485291) (lf 8265082710607389065360) (lf 3522857) (lf 3154485291)) (node (lf 3557187603) (lf 123709622509769) (lf 3359083) (lf 3557187603))) (node (node (lf 14026940559) (lf 12685058205) (lf 136904835915945) (lf 113261912113206)) (node (lf 15100747921) (lf 6241787981) (lf 13872528070709319761976) (lf 15100747921)) (node (lf 15906250925) (lf 5973385299) (lf 3440955) (lf 15906250925)) (node (lf 12685090997) (lf 1558297154291384346) (lf 3539315) (lf 12685090997)))) (node (node (node (lf 11208302727) (lf 35737953558569) (lf 6510338135) (lf 83572547584016)) (node (lf 117108525703317) (lf 56630687899719) (lf 15906480301) (lf 126458870415456)) (node (lf 10847144907794660253702) (lf 113813011087502) (lf 8658034785) (lf 10847144907794660253702)) (node (lf 62126769446959) (lf 12617996333166656798742) (lf 3490127) (lf 62126769446959))) (node (node (lf 11476787339) (lf 136902151184567) (lf 843875) (lf 117657945423896)) (node (lf 1253401) (lf 1035941177416278150) (lf 132506789224625) (lf 1253401)) (node (lf 3825606697) (lf 114912858316945) (lf 3391763) (lf 3825606697)) (node (lf 132504104607917) (lf 66526426882073) (lf 3375457) (lf 132504104607917))) (node (node (lf 113809185431687) (lf 172627352436762) (lf 62129454243913) (lf 1687630)) (node (lf 10403070090) (lf 8560262142083443769480) (lf 16712114389) (lf 10403070090)) (node (lf 96218878664843) (lf 5839167571) (lf 3457327) (lf 96218878664843)) (node (lf 12081062034) (lf 119311441666201) (lf 3506539) (lf 12081062034))) (node (node (lf 7674638247921714299016) (lf 1441187618913452080) (lf 1080992019110232232) (lf 131953610063926)) (node (lf 123155772539024) (lf 14832738507) (lf 136904835801273) (lf 123155772539024)) (node (lf 1360113478899417102) (lf 5973385237) (lf 3375425) (lf 1360113478899417102)) (node (lf 9002857885867424759956) (lf 6510321749) (lf 3252619) (lf 9002857885867424759956)))) (node (node (node (lf 11208417415) (lf 66524279136281) (lf 6376054863) (lf 105562780467216)) (node (lf 47830433718279) (lf 12027664488512367419398) (lf 62129722695761) (lf 136354877866086)) (node (lf 100616656707719) (lf 53331750412361) (lf 8657838145) (lf 100616656707719)) (node (lf 35737416572945) (lf 118211661586583) (lf 3424599) (lf 35737416572945))) (node (node (lf 13624500363) (lf 136902151184565) (lf 1612345848116297798) (lf 136349643374616)) (node (lf 12416393367) (lf 5973286983) (lf 132506722107568) (lf 12416393367)) (node (lf 11879653543) (lf 132506252353743) (lf 3490073) (lf 11879653543)) (node (lf 132504104607889) (lf 66526963769417) (lf 3359079) (lf 132504104607889))) (node (node (lf 783705509597364358) (lf 4362575917) (lf 66528037642313) (lf 1966192)) (node (lf 8117414155484147122316) (lf 5302214667) (lf 2039929) (lf 8117414155484147122316)) (node (lf 3288702989) (lf 5839151123) (lf 3359031) (lf 3288702989)) (node (lf 4094107701) (lf 136904298930377) (lf 3342701) (lf 4094107701))) (node (node (lf 5570256915) (lf 12953559225) (lf 6644391979) (lf 123158187999296)) (node (lf 160532187676712) (lf 15906513101) (lf 136904768684216) (lf 160532187676712)) (node (lf 97318524477583) (lf 16443416787) (lf 3522881) (lf 97318524477583)) (node (lf 1396146674501828630) (lf 6241755165) (lf 3473785) (lf 1396146674501828630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199e31281990ccd 0x1a8e0cc81a30cc5 0x1a8c30e81970c3d 0x1a8e167828e8c3b) (w 0x1a9618b82c90625 0x1552353c60b0b7d 0x1aae2e186a98bfa 0x1ab634b84550d35)) (q (w 0x15da357c3c30c75 0xf0c31e46b18c16 0x15fa359c6a10d32 0x1abc34b457f8a62) (w 0x17f42fd46af8d3e 0xa3a2bcc5790bf7 0x182c2a843d787ae 0x1ad622a84e68aa3))) (q (q (w 0x14ce29986090a25 0x182235bc60b0bf1 0x144c2db86b98c16 0x17e235ec42d0d77) (w 0x1ad421f86bf8d4e 0x182c2b546c188aa 0x1a7419886268ad7 0x197c198861a8c4f)) (q (w 0x16242da85488d87 0x1712362c28701fe 0x1b2622286c78a5a 0x144c35cc6b90bf1) (w 0x1adc2af46cb8d6a 0x1b360a1847a8d6f 0x1a8a367c0190629 0x178a368c31505ea)))) (q (q (q (w 0x1b5630486d38c16 0xcde19b833d051d 0x5d219ec5bb0a69 0x65c13e4535821e) (w 0x1b6630985128daf 0x10b236dc09b0419 0x1b4418b46dd8662 0x1b7e20a865a8da3)) (q (w 0x1944370c15302ed 0x10b427284ae8dc7 0x15dc2db85e304fa 0x1b9e10d81fc8dcb) (w 0x1ba6166844708f1 0x12ea375c2e30621 0xe9a376c4bf05fe 0x16fa377c2c9059e))) (q (q (w 0xa3a2dfc4a70da6 0x1bc616482b7066a 0x112a379c4670975 0x1a0423386f5824a) (w 0x1a1434186630cda 0x1bde1ec84fe8cc7 0x15f42dcc5bb0b71 0x16562f385948afb)) (q (w 0x1be632d851f0ca9 0x156437dc5bb0b2d 0x14ae29585628dfb 0x16dc2d4c60b0b51) (w 0x1c06303856c8dff 0x3fc29c85e10a8d 0xab41884095812a 0x183e30785128a73))))) (q (q (q (q (w 0x1c0e2048405051d 0x194a1ebc3cd07ad 0x14b42ab470583a2 0x35400380d28e0f) (w 0x356100866c81a7 0x1962384c333051d 0x157a385c657083e 0x14bc2b3455f8c16)) (q (w 0x167e2fe859e8e1b 0x18422cdc60b0b35 0x155e28985570bce 0x164a2adc5310ab5) (w 0x55c0c1470f8b3e 0x1c4e09282108e23 0x13f22cdc59b0b6d 0x86c34d471587b2))) (q (q (w 0x41a38bc6730cfe 0x160c1434719834a 0x3fc294854a8e37 0x152e0d587188a53) (w 0x15822bec57d04f5 0xd2438147198e02 0x1c7e30385aa8e3b 0x1c7432f47218b3a)) (q (w 0x195428c86608e47 0xa3c1a284348e4b 0x13fc26b84710e06 0xab418a472789fa) (w 0x1cae1ae83ee8e53 0x1cb628a851d0d09 0x1982397c30b0cad 0x1a12398c65b0a2e)))) (q (q (q (w 0x1a6a399c67f0a2e 0x1cce399851f0a32 0x1cd633985170cf1 0xc5239bc6c70b41) (w 0x1aa42b1473980b6 0x14bc2cb872e8ac7 0xe402f452f8ab2 0x164a2cbc3150622)) (q (w 0x106c32c46a98bfa 0x1cee09281868e5f 0xc5418982b9007e 0x1ac4304473d80b6) (w 0x110a358c51304f6 0x145c34f473f88aa 0x1bc425f47418d2e 0xf341b183a28de3))) (q (q (w 0x12ec1688478879b 0x7b40eb4743897a 0x184e2dd86128e8b 0x1d1e16782d3097d) (w 0xc5c16782f506a5 0x14b42f24749862a 0xa2c14683528e97 0x1d3630585ce86a7)) (q (w 0x9f23a7c15304ad 0x17f42f54751832a 0x173a2b7c56f0ea7 0x122425d45cf8da6) (w 0x17be29885ee8da7 0x4b23aac1450381 0x181c2b0412d8282 0x1d662fc84ee8eaf)))))) (q (q (q (q (q (w 0x14823adc3190629 0x42a1875d8c06 0x133c275475f81fe 0x1d8e30385e88ec3) (w 0x23b2c15302f5 0xae2290c5230a42 0x8418a45238592 0xc5c29183128ecf)) (q (w 0x1da60b2815a8a47 0x15b43b5c6070aa5 0x86410d863e8edb 0x19ae0a9866a8edf) (w 0x15ca3b8c33b051d 0x43c22245318a62 0x1dce29685648ae7 0x12ba3bac21b04f9))) (q (q (w 0x13ba3bbc3310332 0x14b42bd477988aa 0xcc4257452d8bca 0x1c640fe457b88aa) (w 0x1c6610d86548bcb 0x13723bdc1d10995 0x1dac2f4477d870a 0x1dfe2f385d48bd3)) (q (w 0x5ac0c147818ae2 0x4fc0c1478382ce 0x7f43b985c48f0b 0x54c24245c5888a) (w 0x1e063c082568ee7 0x15843c3c6070ba1 0x1e2e1a180fc8f13 0x12623c6c33b0629)))) (q (q (q (w 0x10dc243478f896a 0x17ac2fe85d28f23 0x1e4e26284810bd7 0x12e23cac5eb090d) (w 0x1dac2e8479788d2 0x1dae0c484be8ba3 0x6123ccc33f0869 0x654314479b8312)) (q (w 0x1de2314c61d0cd2 0x87c34246698a22 0xf3c15283a68ef3 0x1e7e0f9850e8f3b) (w 0x8322fec5fd0b85 0xc5a3d0c12f0282 0xd418947a3855a 0x1e9e1c1828e8f4b))) (q (q (w 0x17be2b485ef0995 0x11e23d4c1050391 0x1eae25c84bd028e 0x1eb61e483cf051d) (w 0xa3a3d7c2af0751 0x1d5c2d547b187be 0x1d5e0e582108b57 0x1afe33486bf0881)) (q (w 0x7123cdc79b095d 0x11da0e2c1c70202 0x71e27c84fd0292 0x1c223d9c77f0909) (w 0x1e8410847b58672 0x43ae85828f43 0xd241474583850e 0x1ede22984fa8ebb))))) (q (q (q (q (w 0xad23dcc56b0bc5 0x15f421447bb8596 0x52427e457d8a3e 0x75410647bd89f2) (w 0x144c35c84ea8f7f 0x1ae635d842889d7 0x7fa35dc71f0c19 0xd740e883ef0b56)) (q (w 0x1f061e883a28b57 0x1f0e24382510995 0x12fa3e2c467097d 0x13bc0c487c788a6) (w 0x1ec23e4c22904fa 0xd143ae47b187b6 0x17542f385ae8ebb 0x175616e848707da))) (q (q (w 0x4740048157020d 0x125414745e7824e 0x61a3e5c7470976 0x6c2cb47858f0a) (w 0xf43d247cd862a 0xfbc37f84288f4b 0x1c3638685a28f9f 0xc8c25347d183fe)) (q (w 0x1f561fd86b88fa7 0x4ba3ebc31f0859 0x184c2d147d9827e 0x183428946138a26) (w 0x162e2c582868c1b 0x13e22dfc5bf087d 0x16dc21547db8962 0x182628986090c16)))) (q (q (q (w 0x18522d1c5bb0b45 0x182e28982590a62 0x18542b4c5810ad1 0x87c3eec51303fe) (w 0x841d147df8142 0x7418847e18742 0x1f9619f87e38626 0x1f9e3f082b70741)) (q (w 0xae23f4c3230855 0x71a3f5c3110fc6 0xf4421a47ed87a2 0x83400f812e8fdf) (w 0x1f6c21a47f18416 0x1b5636a85128fe7 0x8323fac455087d 0x50427f47f7810e))) (q (q (w 0x112a3fcc46f0896 0x1ff623787fb8242 0xad22c3c587050d 0x1ffe224844b0046) (w 0x1142158c2b108a1 0x1832366c4490d9a 0x95c2b6c56d0c0e 0x200e23384f89003)) (q (w 0x11da402c01b0629 0x162414348078286 0x16c62dd85b08b13 0x170a2b6c56d04a9) (w 0x1aec1f745c38d52 0xa6418346a98a26 0x202615683a08d77 0x9f2405c4670971))))))) (q (q (q (q (q (q (w 0x8dc27e480d8432 0x18a61398628901f 0xf3235ac5150d69 0x146c36e40a98152) (w 0x1b0628a86c0879b 0x1b9236ec4150f9d 0x149400046e58a32 0x629380008a4b)) (q (w 0x3fa040c5370101 0x151407f45278a86 0x150e2a380fe8a6f 0x4f207fc54901fd) (w 0x15740f2413d8a9e 0xa1e2c2828683cb 0x144a2a2c6150a25 0x181c04045138c22))) (q (q (w 0x79630381e48103 0x150229fc5bb0a7d 0x160409e45418b02 0x151e301858c827b) (w 0x153229dc6030a75 0x181429b45498c06 0xa1e30282868a6f 0x161a2a6c5f70be1)) (q (w 0x17842a1454f8bee 0x14962da85248a87 0x22aec5b50b11 0x50c37440018aea) (w 0x160617f878e8aeb 0x16aa2c2c0030e79 0x7dc08345878836 0x163638f860c8b13)))) (q (q (q (w 0x16422d5c2dd0d75 0x98413c45b58e3e 0x178618084bc8b77 0x116e22d845d0d89) (w 0x17c600280870f41 0x1eaa2fbc5330aed 0x1c841f946038922 0x181e01c82e48c0b)) (q (w 0x144a308c3150622 0x16341f846158efe 0x17dc13e458d819a 0xd9e04383668d77) (w 0x114c13e857909dd 0x15e625e84b90312 0xfb2374c13f0415 0x16c42e345b58b6a))) (q (q (w 0xb7414c843f07da 0x8fc12281068e7b 0x1e862fb82788f1f 0xe400182b90629) (w 0x1fac408c2e50f9f 0x205605083949027 0x131240bc01b0011 0x15742e54819899a)) (q (w 0x12043bf85a08b97 0xb7414c84370726 0xe4004481b86ba 0x9f429684ae903b) (w 0x207e11b84fe8a5b 0x16b22f8c08d0be1 0x114c25c48218ea6 0xa8e00682a29047))))) (q (q (q (q (w 0x20962078411051d 0xe82413c5290bbd 0xda2414c29106aa 0xe9c1d0882b810e) (w 0x20be2348448905b 0x12e2418c2ab0891 0x12ea419c2cd0592 0xc1a41ac4bd05a2)) (q (w 0x1af2151c3090546 0xc8c21648378646 0x20ee14883a69073 0xbce17982eb0901) (w 0x112a41ec5290b99 0x10fa41fc451059a 0x9842be48239046 0xace15983a68afb))) (q (q (w 0xe4a420c57704f9 0xb2441648438532 0xaac41648458516 0x62436942ab8516) (w 0x211e11b82848da7 0x112c22480230255 0x83c0f381d69093 0xeac27e484b8422)) (q (w 0xa3a427c213109b 0xf2c147485188e2 0x11b4224485387aa 0x20c6236883090ab) (w 0x215e22482cb0ffd 0xf761f183dd051d 0xf8e1c182fd0d45 0x1a8e1d38447041d)))) (q (q (q (w 0x216626c823109f5 0x216e30787530989 0x217617a82f70fdd 0x210a42fc271020d) (w 0x184e309884386ba 0x1122430c7530c1d 0xb2c3f54863855a 0x10dc21f48658622)) (q (w 0xe9a434c29110cf 0x71a367c2af0d9e 0x1352435c28b09ae 0x77626284cb03ba) (w 0x2052436c4d7051d 0x207418a48158766 0x44150481d8d9e 0x20b2150c3950726))) (q (q (w 0x163a437c28b054a 0x9a40834871850e 0x14a243ac26b10e7 0x11020cec19d0342) (w 0xc4a086c45d021a 0x6c09541a185b2 0x1e9e17b87a688bb 0x1dc243bc2cd0621)) (q (w 0x51425f4771866a 0x14e4303831490f3 0xa943084607855a 0x121a43ec28910f7) (w 0x4a4158487f82aa 0x22061bd83688563 0xab41d380871011 0x112416986cc9107)))))) (q (q (q (q (q (w 0x17b62d185ec910b 0x4aa42ac2a710a9 0xbfc1474887827e 0x222e14684989113) (w 0x10b427784a504f9 0x14cc2dc85fb0aee 0xe52252c6d90c1e 0xd741c9488d86ba)) (q (w 0x224622a84ae911f 0x1842449c1cb0415 0xfba44ac2890596 0x142425c4897819a) (w 0xa1244dc4711133 0x142c3c784fb0966 0x13f244ec5030926 0x1bfc213489f89b2))) (q (q (w 0xb742da85aa884f 0x228637d85d68b6b 0x228e14783010971 0x1122452c0a10b0d) (w 0xccc3d848a788ce 0x22ae12284fe9153 0x122456c4f10971 0x21c004404985f6)) (q (w 0xabc1d342fb803e 0x78403d8094915f 0x4dc0af80b906ee 0x9ec06e80db07de) (w 0x15fc2a085a904f2 0x1ee13085bd0b6e 0x19e204ac3d3074d 0xdec36840b98452)))) (q (q (q (w 0x36e3d782af074e 0x10d42058407051d 0x974110827881bb 0x6c0bf8886826f) (w 0x7861fd86dc82bf 0xc5a110c1a90305 0x4c40c3437780b6 0x1da40c344078f0a)) (q (w 0x56c0c0440b830a 0x16a60d981848a83 0xb921b3c37b06cd 0x1814421476985ea) (w 0x1c841c9460586ba 0x50c098472187e6 0x22c60b584bc910f 0x86438b83d90c71))) (q (q (w 0x208e36388229167 0x22d62e985fd0881 0x2245bc1850ca1 0x194445cc05b00ba) (w 0xe8417d83a69177 0x22f60e881fe85f7 0x1d0a3c0c781090d 0x60a45fc1010352)) (q (w 0x156c0bb48c1896e 0x22d608488b49187 0xabc3d78881074d 0x1ebe0428008855f) (w 0xada3b4c7690629 0x23161d483a30596 0x101a463c125041d 0xc5418982ad007e))))) (q (q (q (q (w 0x11440a1812a880f 0x54c0ba412b8892 0x1db63b682569193 0x1892459c8b30ce5) (w 0x65c0ca86990686 0x17962f282549197 0x11422e8c5d10909 0xab409548cd855a)) (q (w 0x233e1aa84ca8257 0x40c0a081d70419 0x1d7a468c84b025e 0x1322088c1110216) (w 0x21c414f48d383a2 0x23563b184c890e3 0x7f246bc55b02e9 0x65c40648d983a2))) (q (q (w 0xb4c16683a6901b 0x2376027817891b7 0x1ef40f7827f0491 0xeac41d48df89fa) (w 0x6c00e84509077 0xa24377887a91c3 0x94c08488928ddf 0x21ee2ad853102ea)) (q (w 0x112a3c6c2a90f19 0x4240ba489388ce 0x1f1e18c87c691c7 0x1d5a472c2a70e05) (w 0xbdc17247578212 0x23a616682b891cf 0x1d7a475c2cb0571 0x12e2021c0410086)))) (q (q (q (w 0x114423b475f88e2 0x23be027861a91db 0xf4438548f18cae 0xa64185470b8dbe) (w 0x23d619384ae91e7 0x20e247bc7d11029 0x51427d48398a36 0x1f4e28d87d291f3)) (q (w 0x60c0c08035102d 0x23ee1be8368902f 0x60215ac83f0569 0x22fa47ec1450282) (w 0x48c0c348ff8926 0x236e46d84789203 0xc1a481c75d097d 0x48c108490585ba))) (q (q (w 0x3f606f80fc920f 0x2ca484c4370ce9 0x612485c3a30fc2 0x612093c8e1024e) (w 0x41a486c019003e 0x24460d6890f8352 0x13ec27e82d3100d 0x61401b815a9227)) (q (w 0x5140a0810111fa 0x245622a84a891fb 0x1c3c1834917832e 0x1bec18449198726) (w 0x246e20e82dd0db2 0x147c30787530995 0x247e28f86b8923b 0x1402490c4210dbe)))))))) (q (q (q (q (q (q (q (w 0x12e425f850d028a 0x1c0c39183df08e6 0x11cc43c45018936 0x21e628f86bc8e47) (w 0x131a491c75d0869 0x19740e8843710c2 0x50411c844b0ca6 0x2186266847309fe)) (q (w 0x218428f88ab0ca9 0x1ef421086df08e6 0x14be297817890c3 0x248c455c4d70f79) (w 0x1406430865b0a02 0x143a430c4d909f1 0xe2a3f9c7030fe6 0xa3c3a981d1119e))) (q (q (w 0x143c248860f086e 0x15ac0e88254919f 0x98406682790aee 0x147c46788250c82) (w 0x194c3f986df0cb6 0x7c411f82310caa 0x200c32e821303de 0x218427e847109b2)) (q (w 0x1406280810709b2 0xc0c0a982d90f01 0x3340d980710ca2 0x9a425e864101ea) (w 0x143c21b825b04de 0xf8438183450922 0xfec48f40718f62 0x9bc13486410caa)))) (q (q (q (w 0xd7448e456b8a1e 0xa140fb86550396 0x19641c3850b086e 0x12442598853051e) (w 0x1b7c27b83ab0ad6 0x13c423880710cb6 0x195a0fbc4670cba 0x1964432835d0e7a)) (q (w 0x19540df80f707b2 0x12f421b81890afa 0x196c36f865d0756 0xa3c24882f70c82) (w 0xfd441283e30706 0x41c32e807103ee 0x11cc238846709e2 0x2262038c50108a6))) (q (q (w 0x7de038850107c6 0x12e425f850311f1 0x1c2c43c865a8ad7 0x13ec26b87710eba) (w 0xeac0dd81450caa 0x19522bec56b0632 0x135c27d824510f2 0x1ec414786df0cb6)) (q (w 0xeac2be84bb0922 0x41c2b582cf0632 0x13ea2b5c0710a02 0x15f626c850f03de) (w 0xd7405081d111ed 0x216427d86530426 0x18bc32d86df09b2 0x214c1ee87b10cb2))))) (q (q (q (q (w 0x7dc2b5857d0922 0xfc2038c50100e2 0xd2c14741f785ba 0x14061bf87b48697) (w 0xda44168005056d 0x524169847a8ad7 0x54c241470b89ee 0x2186237844a8f03)) (q (w 0xc4a43cc03d01ad 0x13fc33048cf80b2 0xae417b861091ef 0x9c428748f98fd6) (w 0x8dc105491d904a 0x147c10c86ba923f 0x10dc3648512924b 0x249e1ae88968d93))) (q (q (w 0x11ea494c02305f5 0xedc31c492b85a2 0xecc34d492d8762 0x18da31fc92d0c7e) (w 0x18ba497c68f0786 0x2340eb49318786 0x230423b493383da 0xa341a848c185a2)) (q (w 0x24bc34a49358516 0x7b4105463f8c7e 0x24de05780088d2b 0x24e61d082cd0fcd) (w 0x69449dc26b0509 0x24fe01b8180927b 0x83c105808503ad 0x250e24c850e9283)))) (q (q (q (w 0xfca4a2c28d080a 0x2b432c48299052 0x101e02d8406928f 0x41a49fc93f0309) (w 0x23c24a4c1bb036e 0x132a4a5c33f069a 0x17b61ae888d0bda 0x23a647488c10629)) (q (w 0x253614482e50d49 0xd9a2c0c16f0b01 0x22c47d43678736 0x126019804891f7) (w 0x1d7a496c92d125d 0x106c446492f8676 0x241e0588906929f 0x21122d5c41d0b55))) (q (q (w 0x10744214845859e 0x225616788949087 0x1fa2459c2731165 0x145448b47e98a36) (w 0x254628f8278922f 0x101a309c41d0c25 0x145436544078006 0x175620e85d48d97)) (q (w 0x1c82302c41d0c09 0x107c48c47218836 0x1cf620f873c9233 0x20e22bcc5190af1) (w 0x14643e448398832 0x105e20b88148f93 0x21ba40ac41b111d 0x10643f4488f87aa)))))) (q (q (q (q (q (w 0x203628e880c8fd3 0x206a2dac41f0b69 0x1e14474481b883e 0x1ee066807a8f0b) (w 0x1262474c2610d61 0x48c425449982d2 0x25560b186c492a7 0x1b124abc4370881)) (q (w 0x9a414249598916 0x2576083895b845a 0xfc4afc16902b5 0x60449f895e92c3) (w 0x258e116828492bf 0x8cc4b2c22d020d 0x75c002812e92cf 0x142c25d49699282))) (q (q (w 0x25b6186845092d7 0x1d0a15bc2b7074d 0x83a4b7c1250236 0x49448949718032) (w 0x25d64a682b892e7 0x83a4bbc03f0a45 0x20fc23d497992e6 0x3cc30d447b8896)) (q (w 0xc8c193897b8cb6 0xdf41a8843492fb 0x162a4bfc28b051a 0x20f42314981899e) (w 0x20f623384fa88c7 0x260e31283270d0d 0x11424c2c1d50415 0x253c34742b5856a)))) (q (q (q (w 0x262616e8486930f 0x1824c5c37f0745 0x26360c2893f0032 0x263e1a1833f01ed) (w 0x83203bc05900ed 0x251c3174991815a 0x264e07981c2928f 0x11ea4cac1431281)) (q (w 0x6ac1424997824a 0xb4443b4999848a 0x1154274487788ee 0x2676073861a9337) (w 0x162a4cfc021041d 0xe7405a49a1833a 0x269621a865a9347 0x25c2483c907126d))) (q (q (w 0xb3c27f49718036 0xf8405a49a785a2 0x2b431749a987a2 0x26b63b184c69357) (w 0x1cf20ccc1990c35 0x2bc106473d86ba 0xdc01f8312935f 0x10dc22a84409363)) (q (w 0x26d614c86569367 0xe84043881d0621 0x8e4083481d874e 0x43c33749b78462) (w 0x99408849b98d12 0x1cf621b873c9377 0x26f614281b700e1 0x17460a985d10dc1))))) (q (q (q (q (w 0x10dc3c085eb098d 0x119c42445eb83a2 0x131c2f48174937f 0x270643a89bc8bd3) (w 0x11cc4e1c50709f5 0x1a1a4dec9c1137a 0x9fc4de49c185ba 0x11c427b87f2938b)) (q (w 0xa0c25d49c789e6 0x26f44e289c71393 0x135c2868922938b 0x271424887b109f2) (w 0x11c413f87f28a1b 0x12443d8850d09e6 0x41a286c9bd138a 0x1e240fe47f38926))) (q (q (w 0x74421b810f0f02 0xbb41b985ca8f13 0x131c160813908ca 0x110422284870996) (w 0x10dc0a9878902ea 0x15943bf86c70e0e 0x7440fe85610ec6 0x1e3c4de4561821e)) (q (w 0x61403780f68b97 0x1e3e0028131123a 0x27160048131127d 0x27143f088a50d21) (w 0x192c20980cd06fa 0x18ec48e867507ea 0x168c20b8648914b 0x22f42c38567019a)))) (q (q (q (w 0x196420bc0a106ba 0xecc21383ee938f 0x19c4339835d019a 0x109e36f89c70c86) (w 0x3341f788210995 0x18dc1ae81d1086e 0x1b7c21386310c5a 0x2474147837d0fc2)) (q (w 0xc6441a88a5138a 0x1e3c25e82fd07ea 0x119c27b850f0ca2 0x12ec41a84bd09e6) (w 0x91412382370426 0x9ac0db850d137a 0x1a42213c89d0b96 0x158431d478f8ac2))) (q (q (w 0x16d220bc78f082e 0x19d4338866f06ba 0x104c1be87e7082e 0xfd424d80e70686) (w 0x247407b82fd0632 0x20d425e846709ee 0x84c26f85050976 0x14344de8247046e)) (q (w 0x109c44e85cb036e 0x143c27984ba848f 0x172c0db826b048e 0x1822123c9bd113a) (w 0x158434f44138a2e 0x8b442484178cf2 0x109e109849b020e 0x1e243c087350c29))))))) (q (q (q (q (q (q (w 0x1ae2286c4370dbe 0x1b7c34b86af0e82 0x8f408345b58a1a 0x194410988490b6a) (w 0x143432545b592ca 0x1e2434b45cb87f6 0x8b442485cb0ce6 0x172e3288213020e)) (q (w 0x1a5a30ac5170d79 0x1e24318450d8a1a 0x185435783c30ce3 0x41c11688490a1a) (w 0x16d421385cb01c6 0x109e36f86510426 0x19c41e185610cf1 0x185420b45b58d5e))) (q (q (w 0x504225850d0b6a 0x194421382430466 0x90e36f82130936 0x105e36f86150cc1) (w 0x18c446c85690a89 0x1a32213c5170786 0x11244318291120a 0x172e00189288b6b)) (q (w 0x15942ca85b50262 0x18fc213867911b2 0x1b7c10984170756 0x270418344178212) (w 0x112443182910d0e 0x18fc2e58131084f 0x109a2dac6df0756 0x56c0c144278dbe)))) (q (q (q (w 0x1a3a2e5c0030036 0x11242138291102a 0x168c2da85cb0262 0x23642b285670b2a) (w 0x42411e84170ce6 0x259c47e895f020e 0x8f624482130486 0x195a121c0cd0c81)) (q (w 0x241432b4417883a 0xb7432b4427882e 0x90c20b83f30acb 0xd5421385910e3e) (w 0x93414781f10716 0x112c22481410522 0x4b42e58130884f 0x1e2432e412d8282))) (q (q (w 0x4b44af86510ca6 0xc642448213084e 0x10cc4b38349067e 0xc6411e80f101d6) (w 0x12442818283097e 0x4b612389c90926 0x4b609685091391 0x236211ec52b0b25)) (q (w 0x109e08781750ac6 0x1b4c339869702a6 0x25ac142450d8a1a 0x138c2204563825a) (w 0x155438385fd0a26 0x43c286817509c7 0x19cc36f8697086e 0x5cc42481530d36))))) (q (q (q (q (w 0x12243c4450d8ca2 0xcfc31784b9043e 0x105c330865301e2 0x194442482470cba) (w 0x16d62b181bb0362 0x138e08784e31191 0x1c04075824304b1 0x19ac0e881750aa6)) (q (w 0x138e087843709c6 0x1a7c10f80f10c75 0x109c32e44e389c6 0x1bf4184442782a6) (w 0x138c213466b82ee 0x158c0c481b10ca2 0x14342da8653048e 0x6ec0c482471092))) (q (q (w 0x1212213c5630362 0x12e4189848905b2 0x1b84025894b11e2 0x9642b887070efe) (w 0x6fc0c481530486 0x3ac2b181b10ca2 0x6ec0d887f10396 0x962271c12d0ac6)) (q (w 0x154c380850d82a6 0x42407582431192 0x6240d886510896 0x6dc43945718ac6) (w 0x14ba2dac5630376 0xc6419f894b082e 0xf9c1c385888a5f 0x140c21a82cb073a)))) (q (q (q (w 0x3c429784b90a12 0x15c40e5820d0b6a 0x112c22481090522 0x6dc0c4824709c6) (w 0x158c0dd81b10ca2 0xb2e213865b025a 0x132a213c8d70a89 0x72c088860b00fe)) (q (w 0x1e0443d820b02c6 0x197408784370ca6 0x4244a4844b03b2 0x54c3708175009a) (w 0x1e1c30787530312 0x1b7c2a2855b0c1a 0x145c0df861b0842 0x6c416586510cc2))) (q (q (w 0x1fe123812d0ac6 0x234a165c4d90e65 0x133442644e386ba 0x147428c86a08a5f) (w 0x15c610d86ba8ac7 0x1f5a2c4c22912a1 0x2ac10745b5877e 0x117e22f858a8ce3)) (q (w 0x5d40bb800b0231 0x45e00781168233 0x46629385490231 0x120a0d0c04b0341) (w 0x16c0c146798efe 0x1b4e47082b48d77 0x218237ec3e109f9 0xd3425e4735823a)))))) (q (q (q (q (q (w 0x1e262b488d88e83 0x188a3c7c1a311e9 0x8fc27e457b8af6 0x1f5e19489a0847f) (w 0x10d23f0c01b110d 0xfec44b484d8f6a 0xdce1b984d490c3 0x226a26ac5490a4d)) (q (w 0x21ce38184050eba 0x8fa443c3fb0c11 0xb04232423f89b2 0xa3a232c441088a) (w 0xc0625e87470602 0x132a44dc4d70ee1 0xc021b9c4c706e6 0xcfc25f43018706))) (q (q (w 0xa1c2d383c6913b 0x12fc24a8850850f 0xd1c1a543c7897a 0x94a24ac3c70697) (w 0x24343d745a782a6 0x494463820b127e 0x229621b84ca90a3 0x143a2a0c93f0a81)) (q (w 0x13f2469c3f504b6 0x216426c847705a6 0x1fee0a487fa91eb 0x123a413c827091d) (w 0x65c358490d85da 0x25462fa83729253 0x2596088852903a6 0x10dc3068787090d)))) (q (q (q (w 0x7a40f7820a92cf 0x11d623a828e938b 0x1dca434c45310d1 0x46c4a0477385ba) (w 0x54c471844a938f 0x54c3b686e091c7 0x1dd60ca87748edb 0x5c60b8816b0de5)) (q (w 0xf92014c2d50051 0x13f427d838305a6 0x11cc0de84be85ab 0x2e431849c98686) (w 0x1de431940b98ede 0x28431746318ede 0x136412084fc8c67 0x1b5636a84ae8483))) (q (q (w 0x16f23b7c13f1091 0x187a2dec10911ae 0x1a023bcc67b009e 0x176a46bc67b0b56) (w 0x10042c549cb8a42 0x147c33e44018806 0x334323467d8d1e 0x273609089408d1f)) (q (w 0x1984329821b0f41 0x273e23384fe8f43 0x182438f82e907e1 0x1b5a174c3f90c1a) (w 0x135c27e49d18bee 0x24a628e892893a7 0x132a4eac10f0cb9 0x23a24ebc1d106ba))))) (q (q (q (q (w 0xd5c2c149d98a3e 0x132c2b7825886af 0x160e1fd86448adf 0x41a4edc4911015) (w 0x43c4ab416582ca 0x6660cc865e93bb 0x277e08181050385 0x19024f0c4370f01)) (q (w 0x6dc14249e387f6 0x279e118889e93cb 0x25024c7c98f0979 0xcc44ce49e9938a) (w 0x11424cec6410cbe 0x12f24f5c205073e 0x27b6303853905f2 0x70c07b826712c5))) (q (q (w 0x54c2134267820a 0x27c622384be93df 0xab444282ab0d99 0x212c01188d08557) (w 0x40c4e649f38be2 0x20b24fac233139b 0xdfc41649f7888e 0xe9a4fcc2ad1012)) (q (w 0x9ac4f249fb855a 0x1d66299875893cb 0x143c4fec4b300fd 0x27fe134896303da) (w 0xa12500c4550eb1 0x82e10587f1027e 0x250a501c2ad0da1 0x75a4a1c10504d2)))) (q (q (q (w 0x50c09787f1000a 0x207c27e84d91282 0x1df44c584dc940b 0x1f363e688cc9317) (w 0x5cc0cc88f10dc5 0xf342de8940940f 0x5cc0cc861b04ce 0x2de32f80b70842)) (q (w 0x2dc07387d50c81 0x8dc4e68153137a 0x135c4fb894084cf 0x207c27e865909b2) (w 0x8dc13383ab0766 0x16f607389e284cf 0x1af435c83310c36 0x197c1338a050756))) (q (q (w 0x99e0b98237137a 0x139c25984cd0a1d 0x41c229826912c6 0x2da4dec9e500fe) (w 0x1ae41fa89bd0b7a 0x14cc2fc81530786 0x2de4e682670cc2 0x3fc24984610cbd)) (q (w 0xfd4177855d0a1e 0x16e421686b9058a 0x1344135815d0db2 0x1d642758107099a) (w 0x84c11682330ec2 0xf0c29985f9016e 0x1fc205bc2670cc2 0xb164f2810713fe))))))))) (q (q (q (q (q (q (q (q (w 0x122416281bb0979 0x19740b984370f02 0x63c132887a858b 0x39c07f8641029e) (w 0x134430d822b0aba 0xf341968759099e 0xb1432f84550d96 0x1ae418c83f505de)) (q (w 0x16dc2a283c30c2a 0x197430687870a66 0x53e1338661016e 0x114c22a812d0cbd) (w 0x19740a782130eb2 0x99c33083c3016e 0x841ce87ba816f 0x53e0b781c2825b))) (q (q (w 0x1efa0c7c5a3129d 0x7d442340a7814e 0x11543bb41f593be 0xb16011812e84cf) (w 0x1fc22dec4550da9 0x38c31746d592d2 0x1a8c37b4761816e 0x1fc2351c3d9015a)) (q (w 0x2dc317477788e6 0x1e460a98790816f 0x16c41fd82430e55 0x8d435186590db2) (w 0x1a8e3b08641016e 0xd7432b85390cb1 0xfbc25b81f705b2 0xa141fd82430b1a)))) (q (q (q (w 0x2794083807f04d2 0x1d8432080b7046a 0x281a395c6d90b62 0xc640d047bb81da) (w 0xfec443858d02f6 0x1cac3dd847b0212 0x1a8c4e685450ab6 0x190405b823502a6)) (q (w 0xeac3ea41a18ec2 0x26ea23dc235140a 0x95c1b0844104c6 0x90c1f782e108a6) (w 0x54c320807f07f6 0x16c421b8153090e 0x1e1c2a285310db2 0x197430785fd0c1a))) (q (q (w 0x19822c6c7610342 0x14cc23d85e304ce 0x6842c6865d0cbe 0x2dc32080ed0c36) (w 0x31a05bc1730ec2 0x21ec2a241a18702 0x1864198864c84cf 0x107e20f88f288f7)) (q (w 0x1e3a2c6c41d1209 0x105443046198a3a 0x1a8e28e86d6882b 0x245220cc4190b69) (w 0xdec4bf45b58a2a 0x106628b84188daf 0x1dd20fbc41d03ed 0x106c2f6441d8a32))))) (q (q (q (q (w 0x15c628c85708bdb 0x41a24ac1b90929 0xfec23d472b82d2 0x78223dc6b90d7a) (w 0x124c25e41e1819a 0x9a44ef89628ec3 0x40c11989948eeb 0x3fa3c7c07f11b6)) (q (w 0x8ac267855d091a 0x139c195832f044a 0x17ec25484af0eb2 0x12a6289874b0c1e) (w 0x62418c84530981 0xa64370841f087e 0x2dc32d44c1809e 0x1eee1db862e89cf))) (q (q (w 0x26d432e47bf8cb2 0x21860c786d88fab 0x6644c784c10cad 0x2602260c61b0312) (w 0xd7440a885b052e 0x13040bb804d0002 0x259c3c0848905da 0x18bc1db861b086e)) (q (w 0x1b642d186fb0cb2 0x1dfc36385450ab6 0x4f2026c1530a26 0x42416181930456) (w 0x42c580ff08a6 0x98c22484510a4a 0xb8416d83fd04ca 0x225c40082910cba)))) (q (q (q (w 0x20540a9804d07e6 0x27404f835d0486 0x15142d185b110c2 0x186c07586410db2) (w 0x3c431783b701e6 0x196433080b70cb6 0x4240cc89ee809b 0x91c3ba82371282)) (q (w 0x5cc27380f3009a 0x6640a98266809b 0x24b43568758813f 0x99e066864a827b) (w 0x157214bc8510ca1 0xf3430d42c3865e 0x150216dc5330b6e 0x4c43844c18286))) (q (q (w 0x26cc32e45258882 0x4fc36a48518cbe 0x424428487b9282 0x122c08586c4912f) (w 0x3fc19582c291e7 0xcae4ef887a8587 0x194243dc103138d 0x1ca447844e789ce)) (q (w 0x1f32394c04b1296 0x21ea3e6c2ad067e 0x238403049058466 0x2456079865a91c3) (w 0x194405b82830656 0x110426888f28657 0x13a41de83c50f02 0x5743568a01086e)))))) (q (q (q (q (q (w 0x1a6434b869b0c72 0x17ec3068787020e 0x21c2274c60f0bfa 0x2c1de83c50916) (w 0x280437187810fea 0x18bc21b88510332 0x156c328865f0cc2 0x17f430687870a8a)) (q (w 0xe34182865d0c1e 0x156c27480f3140e 0x84c11a82330a8a 0x13405b828512c6) (w 0x255a195c32b0ca2 0xef634c86970d5a 0x17f41de80f3013d 0x9fc4f4860f0212))) (q (q (w 0x194405b832b04b6 0xcae37487f0813f 0x133c161c48d0585 0x1b2c2da822b095e) (w 0x18e409e86250d5a 0x1d2c16d86970d36 0x62432f863f0a26 0x76407b826d050a)) (q (w 0x27c49e887b020e 0x9a40d7828481ef 0x24f443d810701ee 0xcbc36240f7813e) (w 0x133c09a82c2827b 0x1b2c50085b5095e 0x1a5c289874b0d5a 0xef431286990d36)))) (q (q (q (w 0x9a4142818908f6 0x183c2fe810703b2 0xb0e04f893d10f6 0x1a4c1d8857b0d21) (w 0x62432d86610762 0xb0c0838269050a 0x1d2c07b80ed01c6 0x27c49e887b0a26)) (q (w 0xb0e2d1888c81ef 0xb0c04d8897041d 0x133c246813c8587 0x197c11582c30c46) (w 0x18b209ec2f103c6 0xfd409e8637124e 0x16d425784890a1e 0x3cc2d881890502))) (q (q (w 0x3ac32f865d08aa 0x1ad450084cd01e2 0xa1430785fd0bf6 0x1d2c32f887b10ea) (w 0x1efc36c865d0a26 0x27c07b80f10cc2 0x1984500865c81ef 0x8d433087bf0cbe)) (q (w 0x24f207bc0f70426 0x1a5c0838a010426 0x134426786c4827b 0x84c3ac84eb08c2) (w 0xcb4083815d127a 0x4f435c86bd05de 0x39c1fd864e827b 0x1a6c35c83cd0c56))))) (q (q (q (q (w 0xef20f1c6d90b72 0x1ab425442c38212 0x62416d86390c4a 0x78c09e895b035e) (w 0xb0a178c09f120a 0xbc4056820f05b6 0x4f4116895b035e 0x78c30785fd120a)) (q (w 0x4f632f809f01ee 0x6be14881090e7d 0x2b411a83a7041e 0x17f41e183ab0c5e) (w 0x221c32541e38c1e 0x1abc07680e30c4e 0x196c07b813d03c6 0x132c3ab844483c7))) (q (q (w 0xe8c1d383550522 0x78e0f186608587 0x7da16dc93d020d 0x3341fd87e90dfe) (w 0xa4408486c885e3 0x2b411a83a7041e 0x78c1d5869d0d66 0x143a09ec0f7027a)) (q (w 0x115443341e3892e 0xa44217882c846b 0x16d424482350a1e 0x9a44ad89450312) (w 0x84c266893d020e 0x280436585fd0e96 0x1974482860f0a26 0x198404f80f7027a)))) (q (q (q (w 0xc5c01f8186846b 0x2bc14880091172 0xb0c08487f50162 0x18343b18851086e) (w 0x1fd2161c60f0bfa 0x195c12182dd1052 0x16c42fe82c3086e 0x4f407586d90c1e)) (q (w 0x27c07b82350756 0x27e32f865d0cc2 0xcfc03f88690b2d 0x24c0f240f781e6) (w 0x13440e68263044a 0x1e0424382ed104e 0x10dc0c6819302a6 0x1b8c320862f0c36))) (q (q (w 0x194424d80f711e2 0x1e1c07980f101d6 0x156c2fe865d0cc2 0x1514306860f0162) (w 0x27c328804d0f1e 0x2414083409389ce 0x24c0d888ff12b6 0x155c5034093813e)) (q (w 0x3cc04982ab0ca2 0x27e328804d09ce 0x24c04f8905132d 0x1e1c4138772813f) (w 0xc740c9818d039a 0x1514461860b0c1a 0x195c30d80cd1236 0x1f3424d81530c82))))))) (q (q (q (q (q (q (w 0x139c07580f30e52 0x24c04f8651009a 0x1bc1868060809b 0x24fc0c28761003a) (w 0x4944ad810708a2 0x27c4fa804d0362 0xc8c20f404d8126 0x844046884a80df)) (q (w 0x27e43086588127 0xca4113822312a9 0x178c37286a3122e 0x65c29989290aee) (w 0x4f6026865481ef 0x3dc1dc84cf0d95 0x19440cb85bd065a 0x196207bc13d0cba))) (q (q (w 0x6361d583b10746 0x234207bc0f70cbd 0x58c2da41938136 0x162c0ce85290d62) (w 0x1b2c113822306f2 0x58e29985e31402 0x1ae4194832d0cba 0x42442541e58c2a)) (q (w 0xe9c148865d0e7e 0xec41e186591356 0x17f400381e50756 0x79602686550c1e) (w 0x1ae4194832d02c5 0x42420541638c2a 0x16418a82910e7e 0xf3418c867b0c3e)))) (q (q (q (w 0x14cc2db8615106e 0x24a112c60f0bfa 0x2bc0c683a7035e 0xeac1d88659035f) (w 0x183c2fe8009044a 0x19640d78008844b 0x8940b183ab0762 0x13432e860f0bfa)) (q (w 0x116a07bc1e501ee 0x162409b875904be 0x58e29985770452 0x3de33080f70cbd) (w 0xcb41b781db1341 0x9e435c82e90ada 0x27640668887082a 0x14cc2bb826107f6))) (q (q (w 0x1d420d7c6d90b62 0xdec15b41db8bee 0x22920f2c3690516 0x1b24340422586ba) (w 0x9f40c486f0846b 0x253a15bc2350bee 0x1b642d180070326 0x195a0c9c6590762)) (q (w 0x1f244a342c39086 0x15dc30785fb0caa 0x185418c838d0a66 0x3dc026800711a2) (w 0xf0c4d588d085d3 0x64e003819305d2 0x2312174c00711a1 0xa4439c41e583ca))))) (q (q (q (q (w 0x61a18ec6c90586 0xb0c084805b1362 0xc6436c85a3063a 0x19641d886150cba) (w 0x19540b1862e863b 0xfe41fb80ad0cba 0x1b2432541638d72 0x8340eb81eb01be)) (q (w 0x1ac413e825b0426 0xcc1488189046a 0x42418983150306 0x794425805b1362) (w 0xfd41fd831902c6 0xc7400386b90c2a 0x1972019c5330aee 0x212c14881090d92))) (q (q (w 0xeac1e189ab074e 0x13418e80070066 0x180c14740338326 0x54c17089668327) (w 0x4415e871b0a42 0x234403c894f102a 0xfdc216809f0136 0x14cc2db842907f2)) (q (w 0x194436c85a30cb2 0x18441488814813f 0x34416f83f283d7 0x1c6c2a385210542) (w 0x253c40a8011057a 0x27c004835d00f2 0x1b642d885a30cb2 0xfe41fb842d0066)))) (q (q (q (w 0x27e29985b70852 0x2a631780a90325 0x225405487c90ca9 0x2bc2f883a3118a) (w 0x17e42bb809f0012 0x10b418c80f70066 0x27e02685330b6e 0x26ac1d389f30319)) (q (w 0xeac1d883c30cb2 0xbe43d5409f813e 0xc7630883110512 0xb0c34087c90145) (w 0xaf438d853b063a 0x253c40a82910022 0x2403c831903f2 0x17e42d183f707f2))) (q (q (w 0x1b6435c86bd0aee 0x19641d880f70a66 0x2a2008c04d0066 0x9f203cc0af0dde) (w 0x84c46d80a38ed6 0x23404989af0236 0x2bc3e48079118a 0x15dc2fc8319027a)) (q (w 0x3dc00485330d7a 0x1e6019809f0022 0x27e14683350325 0x4242ba8213056d) (w 0x2340498291135e 0xeac0c683a706c6 0x4400480af00f2 0x4607b8033009a)))))) (q (q (q (q (q (w 0x75c0f681e90a1d 0x6b408d81808067 0x2a604687f680f3 0xb0c1f982dd0d11) (w 0x1964291813d86ba 0x35c01a88790192 0x1b642d885a30022 0xc4c0b181e4856f)) (q (w 0x4406b803510f2 0xadc02686bd0632 0xade137850e82c7 0x23fc40b81070b02) (w 0xec42588d10236 0x23ec1b487a506fe 0xf0c4a3818d03ca 0x35c06983b10cb2))) (q (q (w 0x34e07b801102c6 0xc7415c828903d5 0x1b642d885a3027a 0x63406486bd0632) (w 0x4406980830116 0x8d2064c65901ee 0x84c08485750146 0xc6414889af0422)) (q (w 0x3dc29986bd0aee 0xea4026818d0112 0x34c04580c90106 0x7dc32b40118022) (w 0x22621b89888107 0x254a045c35f06ad 0x1415740a3800a 0x32639780b1082e)))) (q (q (q (w 0x3d2069c2290a59 0x1c4408340dd81ba 0x90c3b640f78a96 0x10d209ec6510332) (w 0x63636f81638e06 0x6320f5c3cf10dd 0xabe36f886b0f6a 0x83408482130d7d)) (q (w 0xd9c1b4808d0126 0x1b7c1e483ab08aa 0x1bac49b83a8811b 0xb0e20b872f0192) (w 0xa040c181530ca1 0xc3c243850f029a 0xc3e20b82d905f2 0x17c194c87b05b5))) (q (q (w 0xcbe106800903aa 0xc4c197805b05d1 0x8a432a80f3061e 0x1e1c2fc86690426) (w 0x1fd426685c10d4e 0xb0c148839d0d82 0x105c06487ad0f6a 0xf4c31783c90756)) (q (w 0x197421b808d0dbe 0x90c3a7408d8e5e 0x96c22085c90a62 0x10dc4a0820b0212) (w 0x129a161c6510cba 0xba628884810b9e 0x9fc14081830585 0x1b7c4a180eb03ae))))) (q (q (q (q (w 0x6240c1862883af 0x75c32a82290a5a 0xfc17484890a1e 0x115428882d90072) (w 0x10dc19983410632 0x1ed41d0837f0cba 0x2436f8417086a 0x2b431780c9015e)) (q (w 0x1cbc32f808d074e 0x178c3a6878083af 0x96c2878489094e 0x194432f8511027a) (w 0x195430e80d2827b 0xc5c025813d01d6 0x2431781d706ee 0xe8405780ad06fe))) (q (q (w 0x11543978511074e 0x10d43da83410632 0x197c04680c9082e 0x34e32e84370dbe) (w 0x83409ec1ef020d 0xcc287811b0f06 0xe7c1bf89f30126 0x3d20ebc72f06c6)) (q (w 0x41c4ad84db056e 0x24fc0c1811b02ae 0x2b400481990ca2 0x6240eb83a3015e) (w 0x1a9c24485e3095e 0xa4418687f50b7e 0x1cbc288843701a6 0xd0418c865d08aa)))) (q (q (q (w 0x32420b84350f6a 0x1c0c36f865f011a 0x1b7c397841703d6 0x105c0f582ae811b) (w 0x1b7c046866107a2 0x141427c408d8e5e 0xf241e7819281a7 0x6320ebc33f07a2)) (q (w 0x1b7c19f81d710de 0x23620b872f011a 0x1f320c6c8830011 0x233409289ed00da) (w 0x6341e883cf0d9a 0x14e415683150072 0x1cbc04680c90dbe 0xcfc20b40c9882e))) (q (q (w 0x13f2161c0c90dbe 0xba640482ab13d6 0xab43d683a713f2 0x105c19982c3011a) (w 0x23639786df0192 0x194a064c7fb1399 0x3c432a42c3811a 0x1b7c10f821b0c5e)) (q (w 0x57c25e430f8586 0x2334501860705f2 0x2fc059432f8a72 0x23341d384fd003e) (w 0x23415689f91106 0x1cbc36f83d1082e 0xcbe19782aa86af 0x14da1afc1d70dbd)))))))) (q (q (q (q (q (q (q (w 0x6ac2c7810703b2 0xaf432a829f034a 0x6040c484af04fa 0x1204243848d029a) (w 0xa44328831105b2 0x434084810f0226 0x1d343a584410fea 0x17e42ff857f0d4e)) (q (w 0x197c33484550c02 0xcbc32e843706be 0x10d41d583c9061e 0x1cbc20d808d0a22) (w 0x1b7c1618417060a 0x1cbc36f87ef0cc2 0x178c3cd8650811b 0x17143538109021e))) (q (q (w 0x1444148830d0fea 0x197c22a83190586 0x44e20b86df067e 0x26c1aa85ef03fd) (w 0x74408983a70742 0xccc3d6830f0586 0x10dc20b86df0e5e 0x198439782ab0cba)) (q (w 0x105c36f808d067e 0x44c1ab82ae8227 0xcfc19c83330f5a 0x1b7c20b872f011a) (w 0x44e0748640811b 0x1c0a14fc6330cb1 0x1c0c36f42af854a 0x105c397887d011a)))) (q (q (q (w 0x23604686df0862 0x215a161c00305c9 0x1f6c287430f88ce 0xd5e16483a0865f) (w 0x12f21afc6310cd9 0x2343d0436792be 0x7400c83a686df 0xdde04686d8803b)) (q (w 0x17821bdc3230cbd 0x8ec4c842fd85fa 0xf160468608877b 0x1a3220bc08d0d71) (w 0x1a0a20dc67b0a32 0x195a222c72d0ac6 0x88c293437b86f6 0x146c28f868288b7))) (q (q (w 0x198428a865e88c3 0x956121825488f7 0x10a2253c0b904f9 0x2343584429811a) (w 0x133e04685568953 0x2742273c0e30499 0x23435444e9811a 0xe4e046839289d7)) (q (w 0xf32216c08d0859 0x2341f843cd811a 0xfbe04683ee87e3 0x10aa1f6c08d07d9) (w 0x2341cb442b811a 0xe660468398872f 0xfca1cac08d0729 0x23437243f3811a))))) (q (q (q (q (w 0xc2604683088a23 0xc1a185c08d0615 0x2343ee4307811a 0x14de04687de8a5b) (w 0x1512299c08d0a65 0x2343074545811a 0x158e046860c8aaf 0xa8a289c08d0a25)) (q (w 0x23430542a3811a 0x1ee046807a8adb 0x1af2150c08d0541 0x2343644575811a) (w 0x1626046885a8af7 0x23a22c7c08d1249 0x23433545b5811a 0x15c604685708b7f))) (q (q (w 0x104a2e2c08d0c29 0x2344434413811a 0x173e04689668b93 0x2002213c08d084d) (w 0x23449445e1811a 0x2de04680b68bdf 0x1d622f8c08d1401 0x23402645f7811a)) (q (w 0x460468010809b 0x8d20edc08d03b5 0x23441b4235811a 0x129604684a48bff) (w 0x6ba2dec08d0b79 0x64480408d811a 0x1fac17c8810835f 0xe5a301c33f097a)))) (q (q (q (w 0xa7c32946078b46 0x18263e88394853f 0x182e18a8023133d 0x239a306c1530a69) (w 0x183e47c87eb0006 0x61230ac01b0261 0x1876098893f00c2 0x187e0c087e10305)) (q (w 0x2ee10e80250175 0x162a00ec01d0319 0x92210ec3bb0782 0x54c2df43bb83e6) (w 0xd144ed45bf85ba 0x84c0c482968c47 0x8c434a84fc852f 0x14e02983148c4f))) (q (q (w 0x22ba0eac1d5135d 0xfe421546298162 0x51443d462b8636 0xc00380b48c5b) (w 0x5d609a81748c63 0x200a319c4931161 0x5bc3e2463789ae 0x4ec23146699016)) (q (w 0x4660ba811888c7 0x15120bac81f0099 0x54c2b6466b8afe 0xa3c1c284fa8d1b) (w 0x11bc22588550282 0x6be0d780b48d23 0xfca349c769062d 0x210a34ac4cb1042)))))) (q (q (q (q (q (w 0x1142353c41f0e1e 0xcfc33446a9824a 0x13ae1ae84ea8d5b 0x1982358c35d07e5) (w 0x272c24746b380e2 0x1ae611d80f48d6b 0x1af63cc81eb0e05 0xb2c08346bf8e66)) (q (w 0x11c4360c49309f2 0x1af437c46c9925e 0x1a6428e867e8d97 0x1ed440e446188c2) (w 0x1ed421a82af08c2 0x2512157c6cb08c2 0xba412488df020a 0x135c27e80bf0f7a))) (q (q (w 0x111443589fb08c2 0x1a042b0866c85d3 0xabc36582e88d9b 0x1a5c2b08672855f) (w 0x1b2c28f86cc8d97 0x4c449f86510d97 0x41c36782310012 0x143c24984b30962)) (q (w 0x137c24d836306fa 0x84c3de84f90d7a 0x1afc31b84d709fa 0x147c32d42e985d2) (w 0x1af6019820c86c7 0xabc32a83d106c5 0x1b3631981c08d7f 0x143a36cc17f08a1)))) (q (q (q (w 0x70408286330efa 0x12f425c846b0db2 0xa3c1568a030922 0xf241e781930e06) (w 0x1afc3998445067e 0x1e5c18e4193855e 0x1e6419f87031066 0x1e642848733088a)) (q (w 0x13e20e0c4450e66 0x26c40ad42af89ae 0xc02d8976879f 0x1a0235fc15902b6) (w 0x143a36cc6970a3e 0x184236fc49302ce 0x60432846e591ca 0x95c22081530212))) (q (q (w 0x16cc2d785310d8e 0xd7421b80cd082a 0x1be22d7c67f0c8a 0x11c440946e9867e) (w 0x12f43e284bf0922 0x4f6319813c8dd7 0x12cc279860f0a1d 0x183e375847108ce)) (q (w 0x4f430786c10971 0x70437487230326 0x1c0c284892e8d83 0x1b060e086c10f32) (w 0x54c36c84370905 0x1bc625984fe8ddf 0x85c10a88270bd5 0x275a2f5c51f0ce6))))) (q (q (q (q (w 0x17ac33684370f2a 0x194436a86cb02a6 0x1364083815d0352 0x19f436c84fd099a) (w 0xb9417382f7086a 0x1fac23982d90f9e 0x1bc4497880b0972 0x126c37486eb0d82)) (q (w 0x7060e084df0326 0x19540e0851d0cbd 0x1ccc391813c8383 0xbde44a81c0827b) (w 0xf6c3f58623051d 0x5fc22545eb867e 0xa3c1c2883d0eaa 0x119c40586690922))) (q (q (w 0x1c943f583130dd6 0x1b060c981c105ee 0x5cc339851f0cc5 0x126c11889bf11b2) (w 0x198e109843909be 0x41c24981710a1d 0x4242d285690cc6 0xa44348844b102a)) (q (w 0xeac233883d114e 0xcd41f181930cfa 0x198e0e08771070a 0x114c1b1c3630b5d) (w 0x247412d816b0976 0xbdc24986df0a1e 0x7041c281930cfa 0x1afc1b145af8db2)))) (q (q (q (w 0x41c287825b04de 0x114c23984b1096e 0xd8e36c867d09f6 0x7bc083814512d5) (w 0x6c11881308d23 0x23f44af8183020e 0x19444db86ca8dd3 0x143c25a86bf0dd2)) (q (w 0xd8c10984f70d22 0xf8c26f849b0b5e 0x1b043318771070a 0x64c0e082f70bd6) (w 0x147432a43638e4a 0xd8e1b184b58cbe 0x13c423986cd0a1d 0xcd424886eb0972))) (q (q (w 0xada2d7c1c10326 0x12e408380f509e2 0x204215bc1a9035a 0x1ccc222833f013e) (w 0x11161b182f70326 0xf8437582b70b5d 0xbe417b87a70326 0xd8c22281c10f62)) (q (w 0x1c2432a851d0cbe 0x111417b81c107b6 0x4f407e41938df2 0xf41c28387107a) (w 0x124172828f07ba 0x202c33487a70922 0x70439984610cc6 0xf60c9836305ee))))))) (q (q (q (q (q (q (w 0x1261ae80cd0e41 0x3f63d886230969 0xf439281930382 0x3f607e8434807b) (w 0xf41a1834108c1 0x20cc03683148327 0x1b2a0e0c703097a 0x202c27e82310426)) (q (w 0x704399810709be 0x51c0dc81b30ca2 0x142428284bd0972 0x12d424d8193007a) (w 0x13f409e850e8383 0x12f40dc81070596 0x70421a87331392 0x4f625a803d0326))) (q (q (w 0x183c0f882e90715 0x41c14784f909fa 0x124c248850b0a06 0x1ccc4e486c9027a) (w 0x64c01e81c1086a 0x1dfc377413d896a 0x168432888591092 0x1bac40a81b30966)) (q (w 0x184442982910cfa 0x12242498491020e 0x272409e83ab0326 0x70625a803d0e66) (w 0x214c47582c310c9 0xa4436841f18c22 0x17f4370843f0096 0xade2ec85d30ab6)))) (q (q (q (w 0xb6418180690625 0x7c414682b7090e 0x1b64328843702a6 0x202c0c481b308a6) (w 0x1ccc0e084bd0972 0x4f425a8193007a 0xb94038809e80d3 0x180c43281b90f9e)) (q (w 0x12d409e889503ae 0x27e01e80690326 0x1a404f80fd0e49 0x1c439940698326) (w 0x1a418087030372 0x64c25a813d112a 0x147c343403d807a 0x1682034c03d0cf6))) (q (q (w 0x206c42184891046 0x189204fc4370532 0xdc4212854f0642 0xdcc12881f707e6) (w 0x6a42a6810703b2 0x123c32885dd0366 0x16344c4815102a6 0x1bec2d887870ec6)) (q (w 0x137c21f85c70b82 0xb74230849b0e66 0x1a5207ec43700d2 0x1ad209ec36103a6) (w 0x7da0a8c15502a2 0x16c40c9c25711a6 0x26242ec85d70a62 0x70616e813d02a2))))) (q (q (q (q (w 0x17543a983790989 0x1c6c4c483590ba6 0x344067852102a2 0x3f414a829d0382) (w 0x10dc03484610936 0x7741bc879281fb 0x12042e9875307d6 0x3440aa819282a3)) (q (w 0x33e067813c81a3 0xd641f9815107d9 0x33c00085f50b16 0x10fc009829501a2) (w 0x14c42fe85b10882 0x12042ec85d30bae 0x114c278847301fa 0xb9c24884bd0972))) (q (q (w 0x10dc04f867d10a6 0x1ccc26f84610756 0x4e36c806905ba 0x202c248885310ad) (w 0x1ccc01e801308ce 0x7442f4401388c2 0x147c31240cf821e 0x1a401e804f0ef2)) (q (w 0x3f60c486e081a3 0x1bec18482dd00d1 0xc6403480fd0ab2 0x1a9c36c40fd8026) (w 0x1a423087330de6 0x1e1c3b9413d8632 0x1a416e83090b22 0x19f409e84890632)))) (q (q (q (w 0x3f4399834b0796 0x4f600984610756 0x54628784f10dd9 0x54c18488a1090d) (w 0x1b64034843705ba 0x4f41a782ff0de6 0x1184399803d01fa 0x3f600982cf0632)) (q (w 0xa4414c88a70db1 0xc641d5835d1232 0xb7439983cb0cfa 0x1a423080130696) (w 0x34607e80d1027b 0x1bcc39a857d121d 0x3f6230873308ce 0x6a40d6857d020d))) (q (q (w 0x5562308733096e 0x42418485c30881 0x1e0c0c9c1810096 0x64c0c141c18dbe) (w 0x262445a893e8327 0x7040c9814d02b6 0x114c278843705ba 0x1b640aa81510976)) (q (w 0x4f41a782ff01fa 0xf8c16780d10ca2 0x118403480130632 0x10cc009c03d0e66) (w 0x3f605c835e81a3 0x4f600987b10e49 0x18ec33a821904ed 0x1b6c4a741518d02)))))) (q (q (q (q (q (w 0x16b42bf859f02a2 0x7a413383f30b66 0x41c1ae82dd04de 0x54612d803d0d12) (w 0x26c2208737129d 0x7a44e2820d0212 0x64e0e8860882ab 0x55433780a10432)) (q (w 0x19ec31a835d086e 0x544083803d013e 0x13c427b850f0c66 0x12e40c48453028e) (w 0xc3c2048491097a 0xf441f08659027a 0x4c1d5803d0e4a 0x1792009c4b501a2))) (q (q (w 0x1474345409f83a2 0x1942068c03d0cf6 0x140c27c413d8dea 0x556279894082a3) (w 0xd920e0c93909f1 0x142425e41dd8ad6 0x1c0c249875e83d3 0x137c25a84310d66)) (q (w 0x1b7c46041f78e4a 0x40426b8637055e 0xd1426f86b3051e 0x10d44a586510692) (w 0x1c94025801303ee 0x12e20fbc6f9096a 0x1c9437c84710692 0x1972128c4b50926)))) (q (q (q (w 0x8ec30f86510f22 0x59c27c84fd01ea 0x141c138817102d6 0x1e1c25a834d0e4a) (w 0x10d418c83090b22 0x7dc16e80130df2 0x143c26b892281eb 0x1be4392801301ea)) (q (w 0x94438184b50926 0x7bc39340f58df2 0x12d407a807083df 0x7bc19740f58e4a) (w 0x19420f7c4d9086a 0x1a24337861f0ac2 0x247436f82130d72 0x11cc25b81070e4e))) (q (q (w 0x19ec28e8519055e 0x10d41a6834903de 0x4c491863709ae 0x34401e841b00d2) (w 0x248c26b87db01ea 0x1a401e841b086a 0x21cc00980f501a2 0x34401e841b00d2)) (q (w 0x1544471401381ea 0x6a433287510aee 0x125437986210312 0x4c33d81070926) (w 0x13643fc84670c6e 0xf64e782131006 0xf43b88669020d 0x200c31b87f909b2))))) (q (q (w 0x1a62998840807b 0x1fca068c1510971 0x41a07ac0d108e6 0x19d20a8c0d108e6) (w 0x19720f7c43703a2 0x12c18a829110ce 0x144c2fe87070dc2 0x114c00986510aae)) (w 0x12f40d4818901a2 0x68c0f502a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(8,74961887142613322904313953),(9,1572993),(14,8523368657784717566090),(20,1049431081818857606),(25,129757137494162),(30,9187564043225643089998),(33,15717511525130361974661126),(36,396364600931041309),(38,136352395354240),(41,936862535235281035),(52,70373106712624),(55,100949475365906288218857486),(56,16712081580),(59,62871780364736984255660168),(60,1085468127255675049),(61,13023977827374754963485),(63,16175136961),(64,126033542186047456325828627),(65,190229336784922),(68,199018517487658),(69,3210107309380807507974),(70,576522881220485149),(73,116010759012502),(74,1013428126947156118),(79,270246767659106330),(81,100617059221639),(83,828762948898070675),(84,116010826260627),(91,869295341987176495),(92,1116992773347090489),(93,84626836699533480374206481),(100,15503646889),(103,35062649239486433507794986),(104,616566985831226324096548077748),(105,136904768725208),(106,93698835389548385819475990),(109,968387729405624455),(110,68010047283621420145508496),(123,7121253956603356496011),(126,1116998272919207993),(127,222104838832168),(134,13208413748962376736809),(136,31131758528153741401669642),(137,15100682268),(139,10847144907794660253719),(140,6125540257300004097690147737665578),(147,127005405601927),(149,8523364149785366216838),(150,119310837670039),(155,1441222253865246745),(158,127558852468782),(167,8855504605810728960144),(170,9187582058721449509030),(175,100067437764751),(177,123709555343560),(178,98967926169768),(184,1121528813870096557),(186,1044953873759264896),(198,8523368657784717525126),(199,235851150450710),(201,3247018815224197603350),(204,131951059410991),(206,1842034374364004401),(208,65289853522526062416937096),(215,64684283645937042022654098),(224,75264635318065312367788238),(226,1080969475564880016),(227,9187577558973267247304),(234,968375087236817043),(235,8892366595151921602767),(237,576496490189807633),(238,8486475167988299972808),(240,576514084523622429),(241,1098999269116313773),(242,8486470661086043586694),(244,132505983910064),(245,123709488226505),(247,126456051818547),(248,9187514495932623872204),(250,616568195125877223662843969680),(261,69520355917831526730317998),(270,1837521980254421017),(272,1085463729074946190),(274,203416564064306),(282,8486367035408291201062),(286,2744631),(287,136903694753973),(288,136903694655641),(289,1277979),(291,16712081601),(298,172633795035186),(307,126454307012635),(323,36271058496239748084465688),(331,1040432123062132782),(335,117659959230487),(336,846849518089030855946956030024),(337,827042477460455760500823244872),(341,1117024664487125199),(343,136904768684245),(344,127007486042247),(345,1040450275608019079),(346,1040449175492542598),(354,1035937327380496551),(362,75264635291046463315312792),(365,869295895233290408),(376,62128917176349),(377,199018182058061),(381,972895730300936330),(382,132505983885488),(387,1504246261309063238),(388,1504246261309063182),(389,1504246261309030414),(398,9150670554527931424966),(404,869295895434657967),(405,8486331036855090684078),(407,75264635367607107359219900),(411,116562259992721),(414,3514641),(421,132505379938449),(425,1080987070167130256),(427,972895731106586825),(435,1085481871218172070),(439,1116992771736477756),(441,13726043988679308247090),(443,3506304),(445,131955220553809),(457,1540279456911474758),(458,1540279456911474710),(459,1540279456911376406),(460,1540278906820018198),(477,9039769388963176186008),(478,1121514516997619865),(482,70375254491216),(483,9187564032779745624237),(486,1585329197751664657),(487,114363102232747),(491,119311441690777),(494,136903761952921),(497,14832836817),(503,190221686292506),(504,190221686226970),(505,190221015138330),(512,1837521980522823709),(515,7933036814229268979851),(517,96218408665226),(521,66526963794000),(522,190222021836829),(523,70375254491224),(524,1585333595798102089),(526,11806461178466844139537),(527,12322888959833724805134),(531,576487143736950822),(532,1585337444088905816),(533,1585337444088905808),(534,1585337444088873040),(557,14315218372491477352488),(558,819750800968704143),(559,15053088161831360036940),(561,36271648864101102483046444),(562,891425031574052344718489354278),(570,1085495617529675945),(573,16644964481),(588,131957301805227),(594,38690090848694061415014456),(595,96723215973969597569703984),(596,70373106745392),(608,1049435481946030249),(615,2482304),(618,162181455118376),(625,203417436479543),(627,74960522092585459421347997),(628,576522879072927791),(629,70374918905882),(640,1103505617925578959),(646,172626681389082),(648,124523824041332732282282032),(649,3473536),(656,213856219643910),(657,8486466158039661658246),(658,59485062437019035034756677438475403335),(659,213308745809960),(660,224853617901608),(661,3449143),(662,576491542320398358),(663,136901546647641),(664,3547451),(665,3383424),(666,11142297321521979711530),(667,4722911466257004249113),(668,1040449725382910154),(669,3186967),(671,3514649),(672,96768768704678),(673,220455571390504),(674,3539072),(675,3187015),(676,3186983),(677,106114953126063),(679,218258695880776),(683,3440768),(685,3547439),(686,222656742391880),(687,3383607),(688,4427723037477165260847),(689,3408000),(690,1687627),(692,3547447),(694,70372099964954),(695,441397846814834714),(696,66524816007216),(697,13208332681418425950255),(698,70375254458448),(700,72846488431799447537066040),(701,70375656964134),(703,3547457),(704,15906513073),(705,864776896872423488),(706,64685206127272410331078795),(707,3394592753520155508758),(708,70376529608786),(709,224306009833544),(710,183623811194950),(711,436884901674221593),(714,3481935),(715,7674777888649368436870),(717,2892119),(719,3449175),(721,3514711),(723,172627352502319),(724,1085463728604979342),(725,1504258906229702735),(728,3514715),(730,70373106647069),(732,3514721),(733,1441222253865271325),(734,4722911480553876881456),(735,360331404120547342),(738,66526963761232),(740,70375254392861),(741,792729753228730503),(743,70375656996906),(744,486429444907851790),(752,70372771053594),(754,2213861520664204460058),(755,8523206506205483950226),(758,441401147832811542),(759,62126769537071),(760,4722911480553876947000),(763,576527279736946744),(765,3449209),(766,3449191),(767,576522881220673615),(770,3800425643785434251290),(771,1932092624492609558),(773,7674777880953391005831),(774,1360143716006101039),(776,114363102494918),(777,576517383058546767),(778,1035927981128999055),(780,13577312602188029632529),(782,569514684466392652439331405958),(783,8597218666330316988586),(787,1121515066753458342),(788,972895730905047175),(789,1585337444088799309),(790,100617193644201),(792,117657945956491),(795,1121528813870317781),(799,1117015867252736089),(819,8264925050529462878257),(820,1121528813870252205),(821,2629760),(824,828762947891437703),(828,233653469462570),(838,70372100005914),(839,113260167282715),(841,113812742193290),(849,1441214007528063023),(850,113813011112078),(852,127006882062511),(853,2941231),(854,9187564043226247192749),(855,9150621011629736509529),(856,190221350682650),(857,16174645368),(859,3088695),(861,932341891634380939),(862,8707854095876281778322),(865,131951059804241),(866,3099395317540793450536),(867,3481959),(871,972895730972352647),(872,977397681265098894),(873,1040449175492542607),(874,8486331036855224877224),(875,8855450582408893153424),(878,4722803382616941281306),(880,166029477404686),(881,166037933129742),(882,8523409193479966417100),(883,11437526296992653131814),(885,9187564033879257505968),(889,1121528814205984944),(890,127558852468911),(891,1121523864993988761),(893,3514703),(894,1121530462734844057),(896,3416379),(897,15101305032),(898,1490995),(899,3481903),(901,131957033476281),(902,2810167),(905,1040432131183337622),(906,1121530462063755417),(907,9150593972441799458873),(908,105561236906039),(909,213310893555784),(910,132506252452049),(911,3416411),(915,1121528813467664568),(917,130304208887976),(920,16644833409),(925,1040432130981970062),(926,468430992270090319),(927,13208413754460270542886),(928,1085497267669303441),(929,9150670557827942449320),(930,16443138194),(931,132505715417264),(932,72543814295617704243101838),(933,3481969),(937,3449203),(941,113812742193233),(942,132506252378321),(943,1121528814205796553),(944,132505111232685),(945,3416435),(946,166029410222094),(947,936862532081139847),(950,270242369075625998),(951,8560329681782592356519),(952,132505379938511),(954,8855306450726129352848),(955,616566985941969825737838313646),(957,203416228479031),(958,136355885293748),(959,3481963),(960,199018853187631),(962,576949579437753854169768378502),(963,3416427),(964,238048025960486),(965,72846045714492564115259544),(966,1085481323139809415),(972,1085491220020134095),(974,1013428127551529110),(975,1062970470956474549),(977,1040449725315760270),(979,121510599155912),(980,8855301946026721869968),(981,9150670557827942711496),(982,123709622509772),(983,98416425255046),(984,136904298930380),(985,233653469265962),(986,123709286916303),(987,136905573728361),(988,3023163),(989,83571004612695),(992,1121520016703504534),(993,13652220971491749609499),(994,1121528813870252208),(995,132502963167313),(997,8892375597952793968813),(999,69521130771167260804972683),(1001,13577312604388730871887),(1002,126457662332999),(1003,279803768429039432424491483185),(1004,1035925232752582790),(1009,114363102478471),(1010,1085491219147604103),(1011,8486475169637500305608),(1012,1585329197751697487),(1013,8486466158589753508040),(1014,75264635363109005894017224),(1015,1121520017039089872),(1017,132507057422504),(1022,136904701305001),(1023,1044962121505947848),(1025,1121530463808970968),(1026,936862535235461255),(1027,1080992019110232231),(1028,1040450275608510671),(1030,11806425149669825175577),(1031,1121530462130938039),(1034,188022394642502),(1036,203426093613138),(1039,1121523865061171383),(1040,3039579),(1042,14832697501),(1043,4132561606655254822952),(1045,14228807831),(1046,118761685942470),(1047,132506654941382),(1048,136904701567177),(1049,132506990485703),(1050,132506990485680),(1052,1585329197751664719),(1053,118207567044679),(1054,1121530463808970936),(1055,15503794342),(1058,14430118089),(1059,1121502422705299632),(1060,1044962119358202024),(1061,100616455241874),(1062,1013430876934668495),(1063,136905572950073),(1065,136903762043084),(1066,136904701501641),(1068,136904768413877),(1070,1121520016703463627),(1071,103915929796765),(1073,127558852731087),(1075,196819561537606),(1077,1121528264047395029),(1078,136905641001160),(1082,12953559208),(1083,8855486620551492485288),(1085,101167352111273),(1087,199018181902347),(1088,14564352146),(1090,1117024664487141574),(1092,130306356682952),(1093,131957301878956),(1095,136903627759817),(1096,111225898316026437949849648),(1097,136905372786854),(1098,14564319433),(1100,132506722214096),(1101,1121531013564604623),(1102,1085495068646301872),(1103,136903694680245),(1105,8892375600151817486536),(1108,1121520016837714127),(1109,136903694917801),(1110,9187582063123053093072),(1113,67707852753721205614714937),(1115,96768164479022),(1116,113811198722191),(1117,113809252540462),(1118,170428060852246),(1119,9150670557827942441133),(1121,1950085030084952078),(1122,8486470663288824971398),(1123,1040432681274695830),(1124,166029477404710),(1125,67707557569739948162424879),(1126,127008023109798),(1127,936862535503962257),(1130,229255959691314),(1131,100953792367942524675424320),(1132,170428060852262),(1134,11142189231282564939793),(1136,1040444773285093514),(1141,1035947225669755014),(1142,8855486604058213810342),(1143,79170139185167),(1144,113259361722383),(1146,75264487744095128357609640),(1147,127557845844088),(1150,12416573609),(1151,1117025214175502509),(1153,1085495068646342832),(1154,106115154436265),(1155,7932924208295196156042),(1156,126456051818550),(1157,7969961829223346929810),(1158,1639371844329496620),(1160,132503232192687),(1161,9187577558973266985127),(1162,12953198688),(1166,1099008064873668765),(1167,1121502422369714342),(1168,53332488683585),(1169,1085491220020134100),(1173,1117024664621293736),(1176,83571004678233),(1177,16443400371),(1178,1080981022584717456),(1181,106115221553325),(1182,106115221545133),(1183,96768768655499),(1184,101167352152230),(1188,132504104632497),(1190,113812943519882),(1191,188022394642454),(1192,15054209561986395963442),(1195,196819561537574),(1196,34156176172663297475444776),(1197,106115154485424),(1198,869295345209016488),(1199,130303940485286),(1200,15906463915),(1202,61479228949250066016293922292340416522),(1206,1040446426780582031),(1207,74962293209700666021634215),(1208,101167351849095),(1209,75264635363083714307678375),(1210,69521130766659259036942470),(1212,75264635363083714307678358),(1213,12952797200),(1214,106110456045647),(1217,8265069165717538734161),(1218,828762948898177171),(1219,12618581870388051640342),(1220,199018181943338),(1221,1117027412192166038),(1222,7600851288121161212048),(1225,72543851081002966320513192),(1227,9150666051476381884584),(1228,1121502422705234089),(1229,113643749955257346237980728),(1230,1080970019951222812),(1233,8006783227888810475654),(1234,120960776274016),(1235,136903225057464),(1236,9187491977930661314694),(1237,118209782145048),(1238,229255959822386),(1240,114363102224523),(1244,8486430115490425069607),(1247,9187564043223361241256),(1248,123159127523403),(1249,136904768463032),(1250,103916131229862),(1257,136903694917816),(1258,126447528566823),(1259,203416228519991),(1262,1612345848115945519),(1264,199018853228591),(1265,10469777501),(1266,132504104665261),(1267,136903694672053),(1268,103916198355110),(1272,8892371089404491858087),(1274,127006546518185),(1277,1040450275608486038),(1278,132507057529009),(1281,8523373161384681005198),(1283,1360219042686828591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386676,get4 s2386676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34407ac10500e1 0x5461ae839881a3 0x19fa01ec03d01a1 0x19ac13c86450b92) (w 0xf419f83190026 0x14ca068c85f04b6 0x1dc20fbc5b70026 0xf4068821313a6)) (q (w 0x19fc2dd864881a3 0x84c1e282518026 0x1dc426b84fd0cd6 0x9de19f83190026) (w 0x1dc441284d7065d 0xf406882770676 0x344455877081a3 0x9e2068c0f5007a))) (q (q (w 0x9c44f140f58cd6 0xcfc26f86b30cb6 0x3441fa889b065e 0x1d4c2ab403d807a) (w 0xf432b40d1898e 0x1ffc164844884ef 0xa763a58512852b 0xc2215bc0f30025)) (q (w 0x23542b142c385ba 0xb2e3d985128593 0x197a174c46b097d 0x190432b865b05e2) (w 0x13e41dd84fe85e3 0xc063bf851285ef 0x6060c186150301 0x1862187c3310855)))) (q (q (q (w 0xfec1f8432188a6 0x12fc186844c865f 0x11a44814331830a 0x11921a2c703080a) (w 0x1bec1bb41fb83f6 0xd3e0af83148693 0xfca165c2dd0595 0xd6632b835d05ba)) (q (w 0xd7e1d683af0b15 0x253a1b0c3490b55 0xd8e1d9842d0b36 0x12a2197c0cd065d) (w 0xd9613982610026 0xa641b8c60706ed 0x66c0cf845a86f3 0x9a0cdc27b04f2))) (q (q (w 0x50403580150186 0x13fc16b844f062a 0x561ef846d054e 0x121a013c0130ac5) (w 0x1a432a406b8602 0x133c0bc40c38026 0x40424987428283 0x84c1428716833f)) (q (w 0xc060e8856c85af 0x2841cb870d1179 0x54c213438b876e 0xf4437e80b48733) (w 0x34621b80d0875b 0x197c1ddc51b0cb5 0xfb621b869687d7 0x106e3da88a910d5))))) (q (q (q (q (w 0x1d22212c40905c9 0xdda222c3150866 0xdfc1b4444d8026 0x274a22dc88109fa) (w 0xeb427e446187b6 0x10dc4d68026875b 0x4fc4a044658cba 0xe5e050839688d3)) (q (w 0x1112239c7b109fd 0xb6a24ac0c11346 0x8344bc811b03da 0xb6e0268237041e) (w 0x12d6083811b0a81 0xa144f4850712e5 0x1252267c04d046e 0x2d224ac4450042))) (q (q (w 0x11dc22888cd0042 0x189c42c80c105a6 0x8dc48f8941010a 0x13642a54519809a) (w 0x13411b851912e6 0xb6c32b84cf0356 0xc5c17a83148357 0x13ec223844485b7)) (q (w 0xbd60268237101e 0x280c14883710cb1 0x26c1d58385088a 0x178c257865e86e3) (w 0xc5418c84458a66 0xdc40ba8453088e 0x4fc08381b505ea 0x13411b81890656)))) (q (q (q (w 0x24ec0834175840e 0x13411b81750242 0xdc628389128657 0x8dc0ba82850656) (w 0x7d417a4175809a 0x2dc48a41f5809a 0x40c09781f505eb 0x5d600f865102ea)) (q (w 0x81c11b83710415 0x14e4280880883eb 0x3c44d483ad0c62 0x17c00380390cb6) (w 0x2dc0fa801f046e 0x1340ba82f50ca2 0x2dc32d41758ca2 0x25c401086d083eb))) (q (q (w 0x1d1440783ad07b6 0x247c042823703ea 0x2163288175009a 0x23242a987010b4d) (w 0x6241cc41758332 0x19440ba825b108e 0x83c10681cb0212 0x3cc0268237010a)) (q (w 0x5d60848398810b 0x194405b80850cb5 0x211a042c1ab0cae 0x25ea0d5c26b036a) (w 0x214031865f0a36 0x4841b8828480c7 0x40c4a08233027e 0x486042847b0466)))))) (q (q (q (q (q (w 0x6ba09fc47b0109 0x11dc24a88cd02fa 0x25cc16980c1130a 0x21644ad889f12f2) (w 0x30611b877509b2 0x143c3d383e30621 0x213432d417d89e2 0x5f4407850509ae)) (q (w 0x8dc3ba8941088e 0x130c1c9417d90aa 0x121c12182590cb2 0x1c043c3859f02a6) (w 0xc0c2a9855505b2 0xeac07588a91192 0x135c148828f0cb6 0x207c43184490a0a))) (q (q (w 0x53c0b6817d09f6 0x41c13588470312 0x250436a810910aa 0x195c11b87750ca2) (w 0x146c09f812100c6 0x23b2042c0850cbe 0x25e44b982d3025a 0x5b626c8859113e)) (q (w 0x5f611b893d020e 0x8dc09280c11281 0x30447a81068183 0x18c042893d02fa) (w 0x18e09f82370242 0x21605a839d0b2d 0x30609782c51009 0x91c090c7310099)))) (q (q (q (w 0x1fcc25e412f80c6 0xa0c119822d067e 0x7540588084827f 0x1df40f683e7041a) (w 0x1fc259850f070a 0x12f2042c2470502 0x1e6404282850a16 0x4fc19f80f10e06)) (q (w 0x156c371408581e6 0x90c2d983ee82fb 0x6be32c835d02fa 0x14c428641ed8096) (w 0xb6412183f10b66 0x8240e581ed0626 0x2d619f8651016a 0x2d4003805f1299))) (q (q (w 0xa9425f87d90312 0x184416682a70552 0xa2444a879907ea 0x3c409f80f3010a) (w 0x18c097833f01d6 0x25b40c2405f8cae 0x41c0cf8761024a 0x6c411682370466)) (q (w 0x21449e895c810b 0x40425a40858362 0x195c0d880850206 0x201a02fc06300be) (w 0x3443404063888e 0x11d448140858026 0xa3c3a38922816b 0x4be1d8842881a3))))) (q (q (q (q (w 0x4fe18288530079 0x3020f6c0530b2d 0x91c13b41f5823e 0x5619c8014840f) (w 0xc3a053c22f014d 0x145c00842098a36 0x82e1ed82ae8023 0xe2a106c7cf0fd5)) (q (w 0xc0f6422d843e 0x8be28a85bc83db 0x9ea119c51f0949 0x4213dc2730026) (w 0x14542f8401189be 0x8d60098234854f 0x17fa154c23111e9 0x6c432842af8a36))) (q (q (w 0x23628f808c858b 0xc4a17ac7190ca5 0x23ba181c6a51112 0x8ac276430f922a) (w 0x17441328601104e 0x13c0a9876d1186 0x143c32881d9099a 0x62414081b11292)) (q (w 0xa3c1738491097a 0x3c4317842112f6 0xb7422986610936 0x3ac32080cd00be) (w 0x1fc16984330756 0x13c3b241d98242 0x114408481250ca2 0x16cc32e82910ab6)))) (q (q (q (w 0x19641ac86050092 0xc141d581d90792 0x17c16e842112f6 0x4840758641019a) (w 0xfcc26189888093 0x14c438f878704b2 0x54c18485990b22 0x6120ecc2dd009e)) (q (w 0x25bc3a1893f11c2 0x12dc0ec8651120a 0x12421a83190962 0x17c182807f019a) (w 0x1904210897b01e6 0x6ba024c12101d6 0x13c2848833105a 0x17c0c481b10ca2))) (q (q (w 0xfd4210897b01d6 0x1242028703085e 0x2d43a1404f8242 0xd1420484050a12) (w 0x1260908049009e 0x126024847b0099 0x1361ff83fd0ab9 0x404027c93d0da9)) (q (w 0x10e40248237020a 0x4864be805e816b 0x10e402482a9020d 0x12411b8468835f) (w 0x8dc4a041d98206 0x5e2132c0490457 0x46c22186510946 0x6bc08182650212))))))) (q (q (q (q (q (q (w 0x16642c9855b0bfa 0x17c14c8121083e 0x46c32840b5816a 0x41c4fa865c8237) (w 0xf94445850e8243 0x8dc07980ed05aa 0x4b422841af8092 0x1dd44bc8973025b)) (q (w 0x9a4154846d035e 0x40c26c8859113e 0x8dc02f83050242 0x2d605a838d0092) (w 0xc144c189c10611 0x1322090c51b00be 0x10c2c581cd09a6 0x602080450002))) (q (q (w 0x32c04881d30101 0x1040458001013a 0xa6c1498025008a 0x25ec185806700ca) (w 0x484078862f12fa 0x15643b1833d0df6 0x250408481790aa6 0x24f414286510312)) (q (w 0x146c02f81ab04d6 0x12411b80b5020a 0x20b416680628003 0xf4427f89e71282) (w 0x1964024823708c2 0x8aa000c3bb0002 0x1942012c04912b6 0x17c49e81ab11de)))) (q (q (q (w 0x46a020c049046e 0xc14079802511e2 0x1942021c1d900be 0x10c478810702da) (w 0x8dc02f830501e6 0x146c020865b0092 0x8dc19440018002 0x432f40418092)) (q (w 0x407586408003 0x632f851b0cb6 0x12411b81051281 0x227c09682a88087) (w 0x83c02f83050206 0x92022c049046e 0x12411b884706e2 0xaa40278106804b))) (q (q (w 0x13e024823703b2 0x23c40a04025804a 0x624000830501e6 0x18e084805f0ca2) (w 0x76403180431325 0x49402281068087 0x7640218045927a 0x10e0128049046e)) (q (w 0x256c13589f5020d 0x1240128043108e 0x189433388dc804b 0x1a642898707122a) (w 0x194413280b70212 0x17c4ad80250002 0x112012c95b0082 0x13c0ec8049046e))))) (q (q (q (q (w 0x24543ba4041804a 0x40208651016e 0x10c0ba82648087 0x62400080410ca2) (w 0x960248247004a 0x195a020c35d0591 0x10e37d88f10586 0x35a022c0250ca5)) (q (w 0x1c0304035806a 0xbd43304049800a 0x197c0d1861a809f 0x37a031c65500bf) (w 0x26c2017c02f006a 0xf8c4514035867e 0x8a433040658706 0x98412a40678c5e))) (q (q (w 0x22b428740818c82 0x27602f84a88123 0x20ca05ac4890f55 0x12dc23b40b78a12) (w 0x16d432040cb85a2 0x62406bc0130caa 0x13fc10980c28237 0x1bd2090c1890196)) (q (w 0x404090812502aa 0x714082828d09ba 0xbdc22984448243 0x62408d80e50242) (w 0xa3426e83190202 0x48603a8013020a 0x144c034859511ad 0x484287412d8cb2)))) (q (q (q (w 0x4860b5816f086a 0x194447885bf0cad 0x6241998121034a 0x48621a80750632) (w 0x404168886d1255 0x129c14f80d48283 0x35a06ac01301fa 0x15a406a80d781ca)) (q (w 0x69400985450afe 0x112c42488090212 0x82c1bf81010312 0x24d428781210282) (w 0x5ac0b7843500ea 0x1984117865c81ab 0xc640c480d50cbe 0x143c09081410416))) (q (q (w 0x3560b5816f086a 0x11cc14180d70491 0x4140c480d509ba 0x10d409081410202) (w 0x3560b5816f0a1e 0x11cc42282130259 0x41426e828f0f6a 0x1a1206bc0130632)) (q (w 0x1a434186811336 0x4b600985330bf2 0x1a0c34088910d09 0x115c4ac41558026) (w 0x5b625784ad08b2 0x8a432680e50c79 0x117a0bac6a106ca 0x4ec34f85290916)))))) (q (q (q (q (q (w 0x5d425784ad02da 0x4b40aa84a903be 0xdb410585130e96 0x4c0e286f501ae) (w 0x4840a080d5004a 0x143c266815d0312 0x5bc21a80750632 0x10c22640d582d6)) (q (w 0x6a40db833f0ca2 0x10d403a831901aa 0x35623687030087 0x35e27586110d1d) (w 0x90c0a987050add 0x4c00081a50ca2 0x1a22000c35d01ae 0xfd400084370c22))) (q (q (w 0x60218409081a 0x114c000873d0cb9 0x1c0c16684710196 0x10c08083f501aa) (w 0x32e41686588003 0x101438182cd0002 0x602180d30086 0x5f412185b30105)) (q (w 0x7ac32883f511e2 0x6d420681890e06 0x46a069c043034a 0x10e02180d3081a) (w 0x34e1ac88210449 0x195206ac7d502a1 0x198204ec013013a 0xe40c640d78f76)))) (q (q (q (w 0xe63678539062a 0x178208dc525087d 0x1102090c0cd04c2 0x15d2096c13b026a) (w 0x52c01441358762 0x4ee11d86708053 0x12ba0a0c0250ca9 0x89432e414b853a)) (q (w 0x48c001840a82a3 0xe24147405d80ba 0xf7406389a709fa 0x8ec05580c105b6) (w 0x47c094801b00ba 0x5e09d80170046 0x4c03481970cbd 0x84c00dc651004a))) (q (q (w 0x31e1d9862e8047 0x4c2ba83190c15 0x19640638971004a 0x17bc32f40c7802e) (w 0x8c063865a823f 0x106a011c05d0282 0x8418a80c7867e 0x1dda010c2b10032)) (q (w 0x9f425c80330426 0x1ec43d381890922 0xcfc01e86eb07be 0x9400983050fca) (w 0x17400281410562 0x1e9c17c86bc8067 0x4a600283df0f62 0x4a421a840d0c81))))) (q (q (q (q (w 0x106c10982610fc6 0x15fc019801b023e 0xac401280130a8a 0x8402e86510282) (w 0x6c1e886288037 0x8600c87668037 0xac411c80c11095 0xce010805d000a)) (q (w 0x8401981f5041d 0x18a2010c05d0562 0xce010833510a6 0x7da060c1db0c49) (w 0x76c30b411f804a 0x30408f842d0766 0xd0c18c80250026 0x194432c81410042))) (q (q (w 0x6c019801700ba 0xc141d58276802f 0x12c427d4033804a 0x96c412889b0a1e) (w 0x232c1b284a90c92 0x84c01985750676 0x50402e8651002e 0x9400980210632)) (q (w 0x15d436180178036 0x18a41d580250026 0x8600b801b0046 0x15c019c0b101b5) (w 0x5c00d80210046 0xc7200bc01b0cb6 0x40c3d4401b8ee2 0x8e1ae81928043)))) (q (q (q (w 0x218c46684b7069d 0x7c06d40c1855a 0x36e466812b08ba 0x1f9a08fc2db051d) (w 0xab408f412986ae 0x59c0b8861e823f 0xfdc18f858a8277 0x18ac10e84170aea)) (q (w 0x8ca0aac3770b72 0x6b419841678786 0x80208ec46b023a 0xedc1cb416b843e) (w 0x5be08084c082db 0x1a4a0bac1e70e25 0x420bcc317007e 0x1122091c123024a))) (q (q (w 0xd6c265417d861a 0x1774290854f039e 0x128424788270bb6 0xb400681610272) (w 0x255c0bd84270582 0x144c36385450ab6 0x1ac17685630ec6 0xd242c6402d886e)) (q (w 0x6361b4890a82c3 0x64e1fb83f90e35 0x196a0d1c1970c19 0x10b20d5c6610b8a) (w 0x2844c341ad8a2e 0x157c29e41af8c72 0x14d435589dc836b 0x143a0e7c7b7038b)))))))) (q (q (q (q (q (q (q (w 0x4a0ecc4090922 0x24cc1d14045808a 0x7ae19f831283cf 0x102438180b70c21) (w 0x4a05bc71d0cae 0x11ac06d41f580fe 0x1e64009802503ae 0x1984116862e81b7)) (q (w 0x9430882910ca6 0xf9c1468013048e 0x1e6416980db0cb2 0x7d432b80f1067e) (w 0x4c1238173016e 0x40427389e4816f 0x36e1238025020a 0x75e00982470e61))) (q (q (w 0x142c14240b7816e 0xb3400d41f58026 0x1fa00dc4790516 0x3c412641f788a6) (w 0x82e0098025050a 0x196414f80230ca5 0x1eb4011c013004a 0x12c410984350756)) (q (w 0x1fc28481f501e2 0x27f424881d70026 0x10c43cf41f58026 0x1fc25b82850416) (w 0x75c0fa8013048e 0x20e1218082841f 0x23c40bb85530e3e 0xfd405b830502a6)))) (q (q (q (w 0x62415b81d7081a 0x7d410781d7097a 0x198410f84ec843b 0x5dc2aa85fb008a) (w 0x3c41d5862f11e2 0x8742878435099a 0x1fc25e84530312 0x54c0fa82b7041e)) (q (w 0x2dc1828013048e 0x5de009887503ae 0x7d6210830f0025 0x154c380824304ad) (w 0x5ec4ea8652841f 0x1fc23581f5041e 0x75c05b8153004a 0x4c136825b02ee))) (q (q (w 0xa140a4807e816f 0x2dc00981770376 0x84c26681ce816f 0x120c24e8561019e) (w 0x10dc0e285530f0e 0x112a067c4df0a6a 0x2dc1f541498ede 0x13c4217850e82ef)) (q (w 0x11bc0a781c30002 0x52600980250292 0x6240a980cf0cb9 0x5cc05b81770292) (w 0x526009817701e6 0xc6412c87b90955 0x143c21a80cd0912 0x2dc0a9865f0e06))))) (q (q (q (q (w 0x5cc424845303a2 0x19040cc8013004a 0x212423684f709e6 0x91405b8173004a) (w 0x664067414f8026 0x33e05b81530cba 0x3ac0798285029e 0x194c0bb80130292)) (q (w 0x270a0a4c013004a 0x9fc08380cf08de 0x4c0a4826904d6 0x11ec0bb82b7008a) (w 0x23f41054045816e 0x4c0228651050a 0xa7c0c740b78e62 0x23643d685670cb2))) (q (q (w 0x12c421a83ab0ca6 0x42423d81d900fe 0x2dc0f9850f12be 0x3c41428213004a) (w 0x1cc400980450ca2 0x2dc21881e8816f 0x11ea05bc47b0e62 0x11432880b70362)) (q (w 0x135c42640b78026 0x21dc27c40cf8a0a 0x10bc21886e5084a 0x55c395850f0812) (w 0x4c05b82471332 0xfaa0a4c0450ca2 0x53e00980b7048e 0x34c002818d0cb1)))) (q (q (q (w 0x1944012865d0c3a 0x1632002c013008a 0x42414888d9047a 0xc64002844b0892) (w 0x141406784350cae 0x3c44cc84d709e6 0x84c07981a5016e 0x90c012865303a2)) (q (w 0x11432880eb127a 0x3fa067c14f0026 0x14fc02680d90176 0x159c1318587076a) (w 0x179432c829f0046 0x42435d801d11b2 0x5a44af83510306 0x1c0c2878435092e))) (q (q (w 0x6940ae824708da 0x10844bd821301e6 0x74432080f10c5e 0x24f412180250ca6) (w 0x4c022865101d6 0x2dc06784f9029e 0x21ac0a48004803b 0x2664067801d0302)) (q (w 0x41405b80f1048e 0x194c0e880f3034a 0x19440758243004a 0x160a78013008a) (w 0x1ec427a842f03c5 0x1944009893d000a 0x160a780b7008a 0x1c7c12c847f0d61)))))) (q (q (q (q (q (w 0x17b42d2859d0a62 0x196414f81d1129e 0x3ac1d583d10486 0x943298107047e) (w 0x2dc0a780f11332 0x1400980450ca2 0x760098281000b 0x8e00988750009)) (q (w 0x914002816f1385 0x114328801d0046 0x5bc03f40058026 0x7401180450ca2) (w 0x16002847b0026 0x4e32a805f0185 0x1024372401d809e 0x116002814a8047))) (q (q (w 0x9f2026c9310cc1 0x14277405f800a 0x2ee002842a816f 0x12ba067c00504f1) (w 0x1420b40d3800a 0x3fe002852c81b3 0x1b720a4c0050a6d 0x14299414b800a)) (q (w 0x5de0028544829f 0x158a0bdc0050aad 0x141bb418d800a 0x6660028512831f) (w 0x1ea0d2c0050c25 0x1409b407b800a 0x6ee0028574826f 0x16220e1c0050af5)))) (q (q (q (w 0x141e241c5800a 0x75e00284a8839f 0x173a0ecc0050b91 0x1421341e3800a) (w 0x7ce002836e83d3 0x17da0f0c00503c1 0x140ed41f5800a 0x82e00284ea83b7)) (q (w 0x16ea034c00500d1 0x14180420f800a 0x8ae0028362843b 0xde20cdc0050335) (w 0x14035422d800a 0x8de00282ca80d7 0x4ba11ec00506c1 0x14164412f800a))) (q (q (w 0x4860028120847f 0x1a3207ac00501e9 0x142744245800a 0x10600280408493) (w 0x4d20aac00502a9 0x140164135800a 0x160028160805b 0x190432d808d0cbd)) (q (w 0xf640f341618caa 0x8ec38a83bd015a 0x95613080f483cf 0xda212bc52b02f5) (w 0x95c46c42598dae 0x2e605c806884af 0x19ba131c1d101fd 0x101a132c7a3046e))))) (q (q (q (q (w 0x8dc0c2866f0b02 0x122408182650262 0xfec33941318006 0x8dc337820b03d6) (w 0x190c06681310cb2 0x10dc33c41318912 0x7743f3420b8332 0x257c259844a83bb)) (q (w 0x99604c80de846f 0x6643bf85650909 0x196a136c14d0912 0x53c2bb42778376) (w 0x78403d80ba84f3 0x1a6c342864f07f6 0x4bc2cd881480f7 0x27a0f0c3fb0762))) (q (q (w 0x19fc33980cd04c2 0x205204fc1e105ae 0x7441d886e70e1a 0x27c32186490c8a) (w 0x169203dc35d00f6 0x84c40a81310f12 0x1ec103883d0756 0x4942f3865904ca)) (q (w 0x142c182814d0f46 0xec00385030a12 0xc6418180350062 0x258401b83170522) (w 0x24fc08484b100fe 0x56c13689b10b02 0x192203dc16902b2 0x70c325409f8242)))) (q (q (q (w 0x27e11a809f03b2 0x1abc10081b50179 0x26c0e186750c76 0xe0404b83a301fa) (w 0x37c25a808f070e 0x148c09f809f04ca 0x1fc49f810900f6 0xc6425885810522)) (q (w 0x26c401a83170606 0xc01d8031006e 0x12440ad815912c2 0x5a40a6850b0a12) (w 0xbfc1e7403184da 0x5a413680310932 0xd64f0865c8063 0xde34d84150c9d))) (q (q (w 0x196201dc14702dd 0xd5414883910752 0x6744a8407b8136 0xaa203fc05f026e) (w 0x168c0c7408f8206 0x11441488815012f 0x11da04fc6590756 0x10201dc2d30076)) (q (w 0x13644a081c503de 0x1d6a05ec35d099a 0x37e37080450096 0x1d4c48481d102a1) (w 0x442090c65902f6 0x1e040f1848d05c2 0x54c0e981cd12ae 0x275c26586770cea))))))) (q (q (q (q (q (q (w 0x1dfc2fe835d0242 0x19640bd87530332 0x11dc32881031282 0x13ec22982d30076) (w 0x27e32c809f017a 0x236421e80c50c75 0x14ac10989d70142 0xe5440a817b0ea6)) (q (w 0xeac1ae818f0b46 0x54205ec6530cb2 0xe5404d82110396 0x168c3a980bd06ba) (w 0x19641d5818f02f6 0x27e04f870b0896 0x2f61fb832d0fad 0x24842c781bb026e))) (q (q (w 0x942088c1770afe 0x2472090c1770afe 0x68c3394131892e 0x51e47e82390ca2) (w 0xaa433981d100fd 0x4840988147020e 0x1a641f68639051e 0x5ec3a9821309be)) (q (w 0x9cc0bb855b0afe 0x257c4f0865080ff 0x96c1fa850f0912 0x3d406c877f0312) (w 0xeac03f819900d2 0x13d410983cb07aa 0x1fe04f83d907a2 0x6ec06c825d0179)))) (q (q (q (w 0x1a5c05ec06901ea 0xf441d5807f0d3a 0x267203fc09f0426 0x196c0dd80d907f6) (w 0x1fc1d586550243 0x21203fc09f07a2 0x19b2042c66d03a2 0x36432d413193ba)) (q (w 0x51e26681c507d2 0x18ec34e81110ce9 0x56604789408223 0x46a0b4c1d108c9) (w 0x1204157832d093e 0x5a44848677028e 0xbbc1fb80850222 0x133432d81bb01b2))) (q (q (w 0xf441ec838d0756 0x1dfc0bd85fd013e 0x21603f81590332 0x2772098c1310d01) (w 0x5a60bd81478bfa 0x26e2088c1110d2d 0xabc0cb829101be 0x19dc339886712ae)) (q (w 0x1944098811102d2 0x21427d84530076 0x5ec0bb85fd0ab6 0x27c1e883d90756) (w 0x48201dc07f02b2 0x27c1e8803b0756 0x196c1bd81ba8077 0x27c1e8803b119a))))) (q (q (q (q (w 0x744122403b8756 0x21609b819c80ff 0x33a04bc097129d 0x2264287409f8436) (w 0x247413882d3059e 0x33e082877d0926 0x135c3ae80911245 0x9c4249840d0a1e)) (q (w 0x156c306869681bf 0x194442481770376 0x1f2c18c81890352 0x7e41d584f10122) (w 0x124c28784d70202 0x44642281dc8123 0x1964020c1d10081 0x26fa088c3050222))) (q (q (w 0x48608086f30352 0x1d4c0ee84e30cb1 0x484088817b0ebe 0x135c0488207060a) (w 0x124c0fc850f099a 0x2092048c0df04e2 0x44604884930ebe 0x142d582910195)) (q (w 0x6640e785950d2e 0x32e103840f07ea 0xc6406585051005 0x32e04880df0222) (w 0x5ec06c859f035d 0xeac42983dd0cb2 0x2441fa84110196 0x32e067809181be)))) (q (q (q (w 0x124c4128833105d 0x7e417a80fe819f 0x37e1d1809b03a2 0x33c28784cd0081) (w 0x1962020c49304e2 0x32c06d804101be 0x24408284dd06fe 0x124c13880cf0a1e)) (q (w 0x1a7a020c0910cc2 0x183434040cb8c1a 0x5dc2ad80cb0ae2 0x23fc0cf86510312) (w 0x10604880db0082 0x137414782fd0a1d 0x2462498835020a 0x196c1d8835d0295))) (q (q (w 0x278c32d40cb8486 0x32e32c86610196 0xe8c287837d0121 0x31405f80cb1316) (w 0x6dc4f2824d01e2 0x4140fc824704d6 0x24602084930202 0xf5c062c1a10745)) (q (w 0xd1c131809b0696 0x3e40dc84bd00e6 0x1ce04880410926 0xa615980290189) (w 0x1d74014809b04c5 0x1d040cf84bd0976 0x124c03983d30086 0x4040fc81050496)))))) (q (q (q (q (q (w 0x15e432740298122 0x6ec2c18319041e 0x10e0bb857f01b2 0x10c1d8838f006d) (w 0x15a438f8251117a 0x19640bb818d0afe 0x104121807e806f 0x42412b40438ca2)) (q (w 0x12f401b833f056a 0x124c0d488bf024e 0x10c01480910082 0xa60fc8091009e) (w 0xde33d82550c8d 0x194432280cd00fd 0x7e40c481a90172 0x114414880048087))) (q (q (w 0x7e407e88d90212 0x1ce18c81770ad2 0x1cc01b833f0f15 0x124c021819f097a) (w 0x7e401480fd0082 0x55c35d40298122 0x1dfc0448266806f 0x143a021c199043a)) (q (w 0x10c10384f107c6 0x4040c0813b029a 0x7e401481210082 0x10e24984bb097a) (w 0x1fc0bd814704cd 0x12ec22980430ca2 0x124c01481210082 0x43c0f4404383f2)))) (q (q (q (w 0x194403f815304ce 0x10402181890352 0x7e424980290242 0x17340fd83728053) (w 0x85c2a185290be6 0x45c0fe4041842a 0xcd425e404383fe 0x27143cf40738922)) (q (w 0xc3425e8911130a 0x22e409286a9046e 0xeac1d889a48113 0x195417a84b70af2) (w 0x5fc0d886590896 0xbd42f240918182 0x96c13782690486 0x1dc408484db0a1e))) (q (q (w 0x74404884bd0a82 0xa4359811d020e 0x12c40be40918ca6 0x2e44f886108173) (w 0x244248823702be 0xd7415040898112 0x2e602e80108123 0x1902058c0b10145)) (q (w 0x21c1b540c581ca 0x84c1d680668197 0x33401280c2819b 0x1e6421a834100c6) (w 0x1954415837f06fa 0xe6c31480ad004a 0x2332031c0870196 0x30e0e384fd040a))))) (q (q (q (q (w 0x30c330806702cd 0x196c4d586550cbe 0xa2c1bf80ad004a 0x30e065839b00c6) (w 0x2b4012806301f5 0xd0c02940638196 0x18a4004839f00c6 0x30c04380cb0736)) (q (w 0x265a029c08706d2 0x6434940638192 0x32c1cf80870012 0x30e0bc81868033) (w 0x1d4c1aa84370ef5 0x14c329865d02f6 0x38407b81608193 0x33615583530482))) (q (q (w 0x5e406680c10d75 0x50c059812b1172 0x233422482fb003e 0x21c0648039105a) (w 0x32c1cf839b00a6 0xcfc1a0801c803f 0x195402782488073 0xe40f640c18cbe)) (q (w 0xc05980f1073e 0x7c04380530032 0x2fc22d40398196 0x6400180b30072) (w 0x7201cc08700a6 0xdfc07880bf0e2a 0xc541a087b5067e 0xc059803900b6)))) (q (q (q (w 0x32c1cf801f0032 0x5aa001c08700a6 0x113c32e40198142 0x424148843b08a6) (w 0x87c00c816d03ea 0x168c0bb85690c5e 0xa7c1154019831e 0x6200fc62f0cb2)) (q (w 0x6626f865901ae 0xe6404800313f5 0x1eaa029c6c70331 0xf4401c40a19066) (w 0x8e01184348167 0x3fc04b84cd109d 0xd541d24097847e 0x2fe21f84cb0522))) (q (q (w 0x1982064c3b10359 0xafc00240cb826a 0x2502066c4230326 0xf6415540cf930a) (w 0x91c09f40db8072 0x3de2e5854081bf 0x1942003c007005d 0x654371402f8146)) (q (w 0x28e32886550c36 0x3e6012862d0391 0x3f6153883b0e7d 0x186a029c05312ad) (w 0x35432c410181d2 0x15602a85a881ab 0x23da082c2df10fd 0x144410983ab08a6))))))))) (q (q (q (q (q (q (q (q (w 0x53c03482af008a 0x77c1638462808b 0x16dc13d805f1072 0x5d446341118aee) (w 0xc2417581ce822f 0x4760c786fb0636 0x1942090c1bd05d1 0x5140b241278816)) (q (w 0xe2095c185030e 0xc1d041318756 0x1942001c79d054a 0xabc31e405980b2) (w 0x1bdc1d588b30c6a 0x194209dc21309fe 0x1f1c0fa413f80fe 0x51610f81438376))) (q (q (w 0x2e005800d0385 0x462006c1a90ca1 0x97c13d411984be 0x2442a38192828f) (w 0x6ec2d18815057a 0x195a048c18f01b2 0x52e32c865d034a 0x23620a6c2210ca1)) (q (w 0x2de22980b70d6e 0x198402782330cbd 0xcb40dd41598caa 0x58609588c682bf) (w 0x582021c4d50085 0x83a08bc125022e 0xee42c541618452 0x45c024884a82cb)))) (q (q (q (w 0x45e09886588093 0xc54084804b0ec9 0x42405b413188a2 0xe446688630756) (w 0xec401c8658816f 0x44406941678756 0x49402440d38646 0x34e2f180d28093)) (q (w 0x34a031c0630ca1 0x1942069c577028e 0xe7c04941118d52 0x5a60678008828f) (w 0x2c4008416b824a 0x4d432c416d8ca2 0xce019801082df 0x2a4084821301f9))) (q (q (w 0x2c446281e50126 0x30e06186508153 0x1942017c0ab005d 0x243403540ab8172) (w 0x17d41b9824f0906 0x97412f85290bbe 0x14a05cc17b0ea6 0x1a405c81390266)) (q (w 0x8b2029c43701ea 0x10fc08a84e5001e 0x2e621b82990386 0x60c1a6800700c1) (w 0x11e401884bf113a 0x1034068828b0132 0x1942003c4910206 0x21644df403180ba))))) (q (q (q (q (w 0x1f1409081070366 0x18da02ec4670cd2 0x1741a582950796 0x494095405d88ce) (w 0x4ac4a0406193ce 0x2664f381250da6 0x1142068c23103a9 0x8e443d40fd828e)) (q (w 0x71c1aa88188207 0xf2c08f41158fce 0xefc0af411f8072 0x36409781168243) (w 0x15ca08bc18f0b72 0xd421b810f005a 0x1e1c0bd85fd0cba 0x32a016c153031a))) (q (q (w 0x1234294403586f6 0xdd43e9858b09a2 0x48408682f3098e 0x10dc15787e908aa) (w 0x197432f866103a2 0x178c0c785b90cae 0x5ec3a985fd029e 0x22a086c18d0f0e)) (q (w 0x196403783af0016 0x132c26683550382 0xeac08282f3098e 0x74415787e9086e) (w 0x1bec32b865d0cbe 0x5ec3a9818f0b72 0x434005c18d0f0e 0x3342a382a280df)))) (q (q (q (w 0x22e0c786fb05ba 0x197421b84550235 0x100c1d586590072 0x8241e680c906ea) (w 0x38c30d86c30c82 0x63c2dc830501da 0x197c090817b0bfa 0x1964155865c8193)) (q (w 0x13410f8149054e 0x197c33080c90c5e 0xb6446740c983a2 0x764197813f0632) (w 0x16c407386410486 0x10dc26340cd831e 0xe40e3865d099a 0x39e0bd8753111e))) (q (q (w 0xeac32080e3003e 0x186c36183cd03b2 0x74432f8025019a 0x196c064818f0b72) (w 0x7c07182f0803f 0xecc1e0808a8193 0x1bc21c80c90c5e 0x73c32b865f055e)) (q (w 0x7e00f865b06f6 0x4244ab84e111b1 0x194426381b10a82 0x1974016843703a2) (w 0x1d4c2fe81770ad2 0xb601486b302f6 0x7dc0fa406f803e 0x18bc10f8247009a)))))) (q (q (q (q (q (w 0x7c01486b301c6 0x1acc1fd81168193 0x32c04580ba819b 0x10e430d83250356) (w 0x22e32b818f0b72 0x3b4317804d0289 0x195c20c808b037e 0x1bc0c785b9019a)) (q (w 0x7c01486b3048e 0x7e32d80c90c82 0x74445e809b017d 0x17f40bb8569086e) (w 0x1964037c17b0ea6 0x87c15383ab01ae 0x198422a80f10c5e 0x22e00f865f0cba))) (q (q (w 0xc43587031099 0x10dc4eb400387a2 0x1d4c32e80030cb2 0x21c12c400382f6) (w 0xa441e883a70742 0xc9c11e858d0cb2 0x3cc30d80030cae 0x63c37d865f0cba)) (q (w 0xb400f808b0007 0x19841558018805b 0xd5444283a0810f 0xc1c1f980190522) (w 0x21c32b82dd12fa 0x16c407880eb0486 0x197c330818f0df6 0x1942043c02d003e)))) (q (q (q (w 0x5fc328408b824a 0x16e02d86508177 0x1942028c0510ca1 0x55c32840bf834e) (w 0x32e0b985968193 0x1942066c5850ca1 0x244432840e391fe 0x41649f865081db)) (q (w 0x1942086c96f0ca1 0x1cec328407780ee 0x45e4b98650821f 0x194208dc7850ca1) (w 0x241c32840f781ee 0x1e603c86508243 0x1942092c1730fb1 0x12d4328412f86ce))) (q (q (w 0x48e09186508273 0x1942044c0890ca1 0x8dc3284037806e 0x5162a08650827f) (w 0x28a07cc0f90ca1 0x4ac32840a382e6 0x15602a86508257 0x1942003c0070ca1)) (q (w 0x40c32840498092 0x26604c86508207 0x1942030c0610ca1 0x263432840a98152) (w 0x5260b58650828f 0x25a058c0b10ca1 0x21b427e409786ba 0x7c329415788da))))) (q (q (q (q (w 0xa7c04b401f804a 0x6204bc0b30cb2 0x25c330821f016e 0x94078862f03a2) (w 0x51200cc01f005a 0x236403f8109058a 0x3c4317821f0486 0x5dc2b4866101d6)) (q (w 0xb60438029003e 0x1ec075824307e5 0xa4422881090406 0x5dc00285b10ad2) (w 0xc9c0e882dd031e 0x6432b865f0c36 0x7c0798003003e 0x194c0168247005a))) (q (q (w 0x9840894003804a 0x122405040058026 0x7e00186548033 0x223c429886b051d) (w 0x1904072862e804b 0x196c1d88158805b 0x56432d407b8cc2 0x195400281f2810f)) (q (w 0x10a002c66105ea 0x236412f825d0266 0x5dc2b480f500d2 0x55c27f404383a2) (w 0x6741af409787ba 0xeac22a806e8143 0x1ec043865f0cb2 0xc330865d009e)))) (q (q (q (w 0x2c32d406f83f2 0x864317400b80de 0x39c1d583d9017a 0x195432f81510cb2) (w 0x74403780030cb6 0x2e005817b0ea6 0x1fb2037c4370cb9 0x8942668659111e)) (q (w 0x3a4040407b898e 0x1ec0fc8003003a 0x14c400f865d086e 0x2c0bd875302ee) (w 0xf440e0401d83a2 0x7e4001800480f7 0x7440a88658800b 0x1403d817b0ea6))) (q (q (w 0x132c2638355099a 0x5ec3a981d100de 0x1982002c00b003a 0x2e0a78577013e) (w 0x10c0fc8003009d 0xf3430b401d8872 0xeac459863d00b2 0x20c401c80db023e)) (q (w 0x9d423e82528073 0x197c2f187d301a6 0x18bc38a84cd098e 0x4ec22986570cb6) (w 0x53c2db81f90072 0x5ec3a981770a62 0x86410d821303a2 0x7c00e84390086))))))) (q (q (q (q (q (q (w 0x14bc0484039800a 0x5ec3a9830509c6 0x284069406f8cb2 0xb9c03786571072) (w 0x196c32f862f012e 0x53c2db80390cb2 0x86410a821b0426 0x7c00e84390086)) (q (w 0xf843174039800a 0x186a011c7b50046 0xf8407784ff0642 0x8c32f862f0cae) (w 0x118410c814f0bc6 0x10c109801d0072 0x8e0028439003e 0x1ba01cc0030181))) (q (q (w 0x10e432d862f01b6 0x20340fc80050072 0x53c2bb86a30426 0x195a021c01f0046) (w 0x65c021865b01a6 0x137c00f814f0872 0x7e400280230072 0x98401640058cbe)) (q (w 0x53c2bb85ef101a 0x8c00f80050cbe 0x14ec1d880a4800b 0x97c0c485270286) (w 0x1b9c007800b0ae2 0x74407f81770ad2 0x6240a2400f800a 0x8e37385710212)))) (q (q (q (w 0x1a7c21b804100a5 0x126c005825f0046 0x5dc2b4801f0052 0x1d4c0c687870bfa) (w 0x7400281d102f6 0xf0c007400b803e 0x1fc45e807d0286 0x9740bb85690cc2)) (q (w 0x1a40c8818901ea 0xc00281f9009e 0x3e32d801f0016 0x107410781130c35) (w 0x19840a78577001e 0x7c00181f9009e 0xa4038400b8016 0x1c9a002c0050016))) (q (q (w 0x341e3400b87a2 0x1984055865a801b 0x194a007c0050ca6 0x3c00ec00500c6) (w 0xa600286528047 0x3ec19b80bf00ed 0x79c015828d008e 0x5c001888f004a)) (q (w 0x1f0c35840258206 0x5ec3a9818f0b62 0xae1ae818d0f0e 0x16427d82130025) (w 0xac16c852310ee 0x19641ae84c5099a 0x10dc0468641004a 0x197c32e865b020e))))) (q (q (q (q (w 0xc0bd8753003e 0x8c0478103002e 0xdc09c40258052 0x18402c8012805b) (w 0xec4f389410426 0xa404580230006 0x1d407c4023804a 0x49c45b80c91362)) (q (w 0x19a012c08b021e 0x2740098261018a 0x42414880c300b2 0x10dc2fe8957087e) (w 0x197432f817b08aa 0x8c00186610caa 0xb94000802c806f 0x217415c40018f62))) (q (q (w 0xc5418980010512 0x8c04780c7020e 0x58a000c1030062 0xb61e8888f018e) (w 0x131406784cd022d 0x4c45d84370426 0xd740bd87530cba 0x8c001802d0cb2)) (q (w 0xa401b800100b2 0xde4ba86928003 0x37201cc01d0001 0xc340a4823b09ee) (w 0x44409e805900b6 0xa40188003004a 0x40118039002a 0xb6400c84808003)))) (q (q (q (w 0x5619f81eb062a 0x82c12784e108c9 0x624244827b00be 0xa4444e84b9087e) (w 0x56c03c831d0036 0xcfc32a866101c6 0x5ec2fe814f0aee 0x6343c3801500b6)) (q (w 0xa4007865d086e 0x41a007c0030002 0xfc0a6811b10b2 0x40188523006e) (w 0xb8c0688008802b 0xcd40068313020e 0x400a80df0796 0xc6413b400d8062))) (q (q (w 0xc01e83ab03e2 0x5600783050002 0x12e405d84f702d1 0x124403983350033) (w 0xc4006805b002a 0xc01e80290206 0x56182800f0002 0x1bac10684910031)) (q (w 0xcfc01681f1001a 0xc01e8895002a 0x40c0008031060a 0x18fa006c029001e) (w 0x3b42bc8703014e 0x4097813f0112 0x22c41f88cd0282 0xa4088830d0cc2)))))) (q (q (q (q (q (w 0x5240048213001a 0xa40458031024e 0x12dc0664009801a 0x233441f8009020a) (w 0x340458001027a 0x22c00088930052 0x1b0a000c029001a 0x1904072865b01c2)) (q (w 0x924117836500ce 0x198432a865d032e 0x2600080030cbe 0x39403381db0201) (w 0x186a006c0030caa 0x9ec317819501de 0x34320826102c2 0x15dc32a86610002))) (q (q (w 0x1212006c003029e 0xc643f182d9016a 0xcc3c68659026a 0x196c00880270f0e) (w 0x194c3308009001a 0xc0008153000a 0x12c02b80a28013 0x3432d80110012)) (q (w 0x194c33081770ab6 0x260018001000a 0x9242ad825d0231 0x3e0cb81770bde) (w 0x24200ac2ad0261 0x5432c8439060a 0x5dc2e2855b0632 0x198400481670002)))) (q (q (q (w 0x24006865a8013 0x3621c800e8013 0x42c3b182e112c9 0x9c03581df04be) (w 0x54c03481d703d2 0x197c32e8437032e 0x2426f8003003e 0x1954002800d0002)) (q (w 0x40a9865f0006 0x13c44f4850e801b 0x124409284b909ee 0xfd418c81f100e6) (w 0xa400b80d90376 0xc01e83ab0002 0x561828009001a 0x19a40b8889b0a1d))) (q (q (w 0x1943fe81070926 0xc1401e8859112a 0x5432d401988ce 0xa400480030032) (w 0x1b40654015801a 0x1bac3d888eb05b6 0xcfc182803d005a 0x340018001002e)) (q (w 0x60048029002a 0x5400086ad00e1 0x112000c00d0012 0x5b432c4009832e) (w 0x4330803500c6 0xa1c042858a801b 0x10dc17981150576 0xe3426f865f0cba))))) (q (q (q (q (w 0xdd41d5814f0aee 0xe8c3d78120802b 0x22c07e8105002f 0x1d8c1d58189002a) (w 0xabc0e780450f0e 0x195c1918003004e 0x2c4006865f0002 0x56014801f0cb6)) (q (w 0x70c00cc1091281 0x18bc32e87d50476 0xeac1d989e70132 0x195c00a8659055e) (w 0x432d800d0cbe 0x3f400b400d8052 0x3200ac08b0162 0x197c32d83230012))) (q (q (w 0x26000801f0cae 0x19640a580ef01ad 0x66436380090152 0x115430c861b0052) (w 0x53c2f186570cc2 0x195432f80010cba 0x584089400d8006 0x3404d80d51356)) (q (w 0x178c2d186190c36 0x53c0c784550aee 0x198432a86570cbe 0xc00080090cba) (w 0x4240e1400d8052 0x1f041d380930522 0x24006802907a2 0xfd42068082802f)))) (q (q (q (w 0x21ac1b481290fde 0x63c2d88017015e 0x341e880010052 0x6200bc65d0012) (w 0x1f540e1808f0426 0x4e00080030026 0x24074824306b1 0x5c0c785b10cb2)) (q (w 0x196401480130002 0x3632e800d002e 0x3400480e9140d 0x2600081990e0e) (w 0x7c2f782610c81 0x2600680090cbe 0x144095400d803a 0x189c04c8941002a))) (q (q (w 0x2404580010076 0x1a410989408027 0x1240a381890042 0x50404580010006) (w 0xa400980090052 0x54c007400d801a 0xc00286550872 0x2632f800d0012)) (q (w 0x50a006c12300a9 0x624074865b009a 0x384033866100d2 0x3e00186550012) (w 0x194c32d802f0021 0x394009c661000a 0x434003865a802b 0x3dc0a281390022)))))))) (q (q (q (q (q (w 0x3d40c4825b033e 0x2400a806700d2 0x195400286530cc2 0xee436240078006) (w 0x88c113825f077e 0x4740eb81ab002b 0xc940ca866103b6 0x186c47886570cb6)) (q (w 0x5e00186550002 0x39400cc06703b5 0x186c32a8007002e 0x122003c003001e) (w 0x143298001015a 0x39432d832502de 0x186c00086570cc2 0x12200bc007001e))) (q (q (w 0x402f8189028e 0x194c04580030caa 0x5c0338279000a 0xc003800f0caa) (w 0x47400a81d6800f 0x196c33081ab00d2 0x195c072865b064a 0x1c0ca800111e2)) (q (w 0xc007861b0caa 0x3c30d80070032 0x42003c0030caa 0x3bc32d400d801a) (w 0xa4404a400d801a 0x42432c81c3015a 0x195c07181450172 0x89c0cc86c70cba)))) (q (q (q (w 0x66c2a481d70312 0x14329800d0c36 0x53c2bb86610012 0x407a80670026) (w 0x195413080030caa 0xa5c0eb400d8006 0x3432a826101ea 0xc32980070c82)) (q (w 0xc6c0b2400d800a 0x1064200841301b2 0x186c29480ef0cb6 0x88c11381950316) (w 0x113407a81d70b72 0x195c32a82610cc2 0x3d403380010006 0x1954003864104c2))) (q (q (w 0x14a2003c003001a 0x10dc0ae8053025a 0x137c24d815500e2 0x15dc09b81990d8e) (w 0x19540138787029e 0x197400086570006 0x194c00481e70c5e 0x14a006c007000a)) (q (w 0x137c24d800b0426 0x196c32e86550012 0xc0138787001a 0xb74015400b800e) (w 0x19740008657086e 0x194a005c00b0cb2 0x242338005027a 0xc640ca85be800b))))) (q (w 0x174334861b11e2 0xc32a800900e2 0x2c00280010cae 0xe) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h29 h31 h55 h59 h79 h80 h125 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2386676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1366 u31 31) u59 59),Z2342,Z3864⟩,⟨Z429,(R u80 Z1646 80),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4073⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R Z3123 u128 128),(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3620,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1406,Z2435,Z3906⟩,⟨Z522,(R Z1769 u33 33),Z2872,Z4163⟩,⟨Z952,Z2018,Z3317,Z952⟩,⟨Z1200,(R (R Z2217 u111 111) u123 123),Z3721,Z1200⟩⟩,⟨⟨Z249,Z1436,(R (R Z2616 u55 55) u59 59),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u80 Z598 80),(R u34 Z1802 34),(R Z2911 u128 128),(R u80 Z598 80)⟩,⟨(R u82 Z998 82),Z2046,Z3458,(R u82 Z998 82)⟩,⟨Z1229,Z2241,Z3786,Z1229⟩⟩,⟨⟨(R Z348 u79 79),(R u29 Z1503 29),Z2665,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u80 Z814 80),(R u53 (R u45 Z1872 45) 53),Z3086,(R u80 Z814 80)⟩,⟨(R u18 Z1089 18),(R u57 (R u45 Z2083 45) 57),Z3574,(R u18 Z1089 18)⟩,⟨(R u18 Z1302 18),Z2268,Z3823,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1388 u95 95),(R u126 Z2369 126),Z3880⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),Z2753,Z4108⟩,⟨Z917,(R Z1982 u55 55),(R u126 (R u125 Z3211 125) 126),Z917⟩,⟨Z1182,(R u98 Z2163 98),Z3639,Z1182⟩⟩,⟨⟨(R Z190 u66 66),Z1413,(R Z2458 u16 16),Z3914⟩,⟨Z542,Z1779,(R Z2881 u55 55),Z542⟩,⟨Z963,Z2025,Z3328,Z963⟩,⟨Z1212,(R (R Z2222 u111 111) u123 123),Z3733,Z1212⟩⟩,⟨⟨(R Z296 u66 66),Z1441,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3952⟩,⟨Z618,(R u98 Z1826 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z618⟩,⟨(R u82 Z1011 82),Z2054,Z3495,(R u82 Z1011 82)⟩,⟨Z1234,Z2250,Z3792,Z1234⟩⟩,⟨⟨Z382,(R u126 Z1539 126),Z2679,Z4030⟩,⟨(R u80 Z818 80),(R u34 Z1906 34),(R Z3093 u59 59),(R u80 Z818 80)⟩,⟨(R u82 Z1109 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3579,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),(R u45 Z2281 45),Z3835,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),(R u126 Z2375 126),Z3884⟩,⟨Z460,Z1746,(R u126 Z2793 126),Z4118⟩,⟨Z936,(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63),Z936⟩,⟨Z1187,Z2185,Z3682,Z1187⟩⟩,⟨⟨(R u65 Z226 65),Z1424,(R u80 Z2476 80),Z3923⟩,⟨Z558,Z1791,Z2897,Z558⟩,⟨(R Z967 u81 81),Z2031,Z3339,(R Z967 u81 81)⟩,⟨Z1217,Z2229,Z3739,Z1217⟩⟩,⟨⟨Z329,(R u29 Z1464 29),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u98 Z1837 98),(R u57 Z2969 57),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2060,Z3536,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2255,Z3803,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u80 Z393 80),(R u126 Z1546 126),Z2690,Z4039⟩,⟨(R u80 Z822 80),(R u34 Z1917 34),Z3111,(R u80 Z822 80)⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3594,(R u82 Z1120 82)⟩,⟨(R u82 Z1328 82),(R (R u45 Z2300 45) u61 61),Z3845,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1400,(R u63 Z2390 63),Z3896⟩,⟨Z504,Z1763,(R (R Z2802 u114 114) u117 117),Z4137⟩,⟨(R Z941 u17 17),Z2011,(R u63 Z3271 63),(R Z941 u17 17)⟩,⟨Z1192,(R Z2196 u59 59),Z3688,Z1192⟩⟩,⟨⟨(R u65 Z233 65),Z1429,Z2594,Z3931⟩,⟨Z581,(R Z1796 u97 97),(R (R Z2906 u119 119) u128 128),Z581⟩,⟨(R u18 Z983 18),Z2042,Z3417,(R u18 Z983 18)⟩,⟨Z1224,Z2235,Z3762,Z1224⟩⟩,⟨⟨Z336,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2654,(R (R Z3970 u15 15) u79 79)⟩,⟨Z690,Z1852,(R u126 Z3004 126),Z690⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u57 (R u45 Z2070 45) 57),Z3542,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨Z1288,Z2259,Z3809,Z1288⟩⟩,⟨⟨Z406,(R (R Z1629 u16 16) u31 31),(R Z2697 u114 114),Z4048⟩,⟨(R u80 (R Z827 u79 79) 80),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R u80 (R Z827 u79 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3616,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1341,(R u45 Z2331 45),Z3858,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),Z2344,Z3866⟩,⟨(R u65 Z443 65),(R u80 Z1649 80),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4075⟩,⟨(R u82 Z907 82),Z1955,(R u126 (R u125 Z3208 125) 126),(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3632,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1407,Z2446,Z3907⟩,⟨(R Z533 u15 15),(R Z1770 u33 33),Z2877,(R Z533 u15 15)⟩,⟨Z960,Z2019,Z3318,Z960⟩,⟨Z1202,(R (R Z2219 u111 111) u123 123),Z3722,Z1202⟩⟩,⟨⟨Z261,Z1437,(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨(R u80 Z608 80),(R u34 Z1803 34),(R u57 Z2932 57),(R u80 Z608 80)⟩,⟨(R u82 Z1000 82),Z2047,Z3488,(R u82 Z1000 82)⟩,⟨Z1231,Z2242,Z3787,Z1231⟩⟩,⟨⟨Z353,(R u29 Z1506 29),(R Z2671 u50 50),Z4019⟩,⟨(R u80 Z815 80),Z1882,Z3089,(R u80 Z815 80)⟩,⟨(R u18 Z1094 18),Z2094,Z3575,(R u18 Z1094 18)⟩,⟨(R u18 Z1303 18),Z2269,Z3826,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),Z2370,Z3881⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u53 Z2756 53),Z4110⟩,⟨Z924,(R Z1983 u55 55),(R u126 (R u125 Z3212 125) 126),Z924⟩,⟨Z1184,Z2166,Z3641,Z1184⟩⟩,⟨⟨(R Z191 u66 66),Z1414,(R Z2459 u16 16),Z3916⟩,⟨Z546,Z1780,(R Z2882 u55 55),Z546⟩,⟨(R Z964 u81 81),Z2027,Z3333,(R Z964 u81 81)⟩,⟨Z1213,Z2223,Z3735,Z1213⟩⟩,⟨⟨Z300,Z1442,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3955⟩,⟨(R u29 Z624 29),(R u98 Z1827 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u29 Z624 29)⟩,⟨(R u82 Z1012 82),Z2056,Z3496,(R u82 Z1012 82)⟩,⟨Z1235,Z2252,Z3799,Z1235⟩⟩,⟨⟨(R u80 Z384 80),(R u126 Z1541 126),Z2680,Z4032⟩,⟨(R u80 Z819 80),(R u34 Z1910 34),(R Z3094 u59 59),(R u80 Z819 80)⟩,⟨(R u82 Z1113 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3589,(R u82 Z1113 82)⟩,⟨(R u82 Z1322 82),(R u45 Z2283 45),Z3837,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,(R Z2377 u109 109),Z3885⟩,⟨Z471,Z1751,(R u126 Z2794 126),Z4120⟩,⟨Z937,(R (R Z2008 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z937⟩,⟨Z1188,(R Z2191 u59 59),Z3683,Z1188⟩⟩,⟨⟨(R u65 Z227 65),Z1425,(R u80 Z2479 80),Z3925⟩,⟨(R Z559 u79 79),Z1792,Z2898,(R Z559 u79 79)⟩,⟨(R u18 Z971 18),Z2039,Z3341,(R u18 Z971 18)⟩,⟨Z1218,Z2230,Z3741,Z1218⟩⟩,⟨⟨Z330,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2647,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1839 98),(R u57 Z2975 57),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2063,Z3538,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2256,Z3805,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u80 Z397 80),Z1606,Z2691,Z4041⟩,⟨(R u80 Z823 80),(R u34 Z1922 34),Z3112,(R u80 Z823 80)⟩,⟨Z1129,(R u34 Z2125 34),Z3596,Z1129⟩,⟨(R u82 Z1329 82),(R (R u45 Z2302 45) u61 61),Z3847,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1401,(R u63 (R u45 Z2394 45) 63),(R (R Z3897 u15 15) u79 79)⟩,⟨Z512,Z1764,Z2859,Z4139⟩,⟨Z948,Z2013,(R u63 Z3272 63),Z948⟩,⟨Z1196,Z2200,Z3716,Z1196⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z2604,Z3934⟩,⟨(R Z586 u16 16),Z1799,(R (R Z2907 u119 119) u128 128),(R Z586 u16 16)⟩,⟨(R u18 Z985 18),Z2043,Z3422,(R u18 Z985 18)⟩,⟨Z1226,Z2236,Z3763,Z1226⟩⟩,⟨⟨Z342,Z1500,Z2655,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z694 u16 16),(R u53 (R u45 Z1860 45) 53),(R u126 Z3010 126),(R Z694 u16 16)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u57 Z2074 57),Z3543,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u18 Z1290 18),Z2261,Z3810,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1630 u16 16) u31 31),(R Z2699 u114 114),Z4067⟩,⟨(R u80 (R Z828 u79 79) 80),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),(R u80 (R Z828 u79 79) 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3617,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1343,(R u45 Z2333 45),Z3860,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1375,(R u126 Z2367 126),Z3868⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4077⟩,⟨(R u82 Z910 82),Z1958,(R u126 (R u125 Z3209 125) 126),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3633,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z158,Z1410,Z2449,Z3909⟩,⟨(R Z534 u15 15),Z1777,Z2878,(R Z534 u15 15)⟩,⟨Z961,Z2020,Z3325,Z961⟩,⟨Z1210,(R Z2220 u123 123),Z3724,Z1210⟩⟩,⟨⟨Z262,Z1438,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨(R u80 Z610 80),(R u34 Z1811 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u80 Z610 80)⟩,⟨(R u82 Z1007 82),Z2051,Z3489,(R u82 Z1007 82)⟩,⟨Z1232,Z2243,Z3789,Z1232⟩⟩,⟨⟨(R Z377 u16 16),(R u29 Z1508 29),(R Z2673 u50 50),Z4022⟩,⟨(R u80 Z816 80),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3091,(R u80 Z816 80)⟩,⟨(R u82 Z1103 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3577,(R u82 Z1103 82)⟩,⟨Z1311,Z2271,Z3829,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1390 u95 95) u123 123),(R u126 Z2371 126),Z3882⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R u53 Z2757 53),Z4112⟩,⟨Z926,Z1991,(R u126 Z3220 126),Z926⟩,⟨Z1185,Z2170,Z3642,Z1185⟩⟩,⟨⟨(R u1 Z207 1),Z1421,(R Z2460 u16 16),Z3918⟩,⟨Z548,Z1789,(R Z2883 u55 55),Z548⟩,⟨(R Z965 u81 81),Z2028,Z3335,(R Z965 u81 81)⟩,⟨Z1215,Z2224,Z3737,Z1215⟩⟩,⟨⟨Z303,Z1444,(R (R Z2643 u113 113) u119 119),Z3957⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z1828 98),Z2965,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1023,Z2057,Z3498,Z1023⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2253,Z3800,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R u80 Z387 80),(R u126 Z1542 126),Z2681,Z4035⟩,⟨(R u80 Z820 80),(R u34 Z1911 34),(R Z3095 u59 59),(R u80 Z820 80)⟩,⟨(R u82 Z1114 82),Z2117,Z3591,(R u82 Z1114 82)⟩,⟨(R u82 Z1323 82),(R (R u45 Z2297 45) u61 61),Z3840,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1395,(R u63 (R u45 Z2385 45) 63),Z3886⟩,⟨(R Z483 u2 2),Z1752,Z2795,Z4122⟩,⟨(R Z938 u17 17),(R (R Z2009 u111 111) u119 119),(R u63 Z3269 63),(R Z938 u17 17)⟩,⟨Z1190,(R Z2193 u59 59),Z3684,Z1190⟩⟩,⟨⟨(R u65 Z231 65),Z1426,(R (R Z2482 u111 111) u128 128),Z3928⟩,⟨(R Z560 u79 79),(R Z1794 u97 97),Z2901,(R Z560 u79 79)⟩,⟨(R u18 Z972 18),Z2040,Z3397,(R u18 Z972 18)⟩,⟨Z1222,Z2232,Z3756,Z1222⟩⟩,⟨⟨Z332,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2652,(R (R Z3966 u15 15) u79 79)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1841 98),(R (R Z2991 u50 50) u62 62),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2064,Z3539,(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1264,Z2257,Z3806,Z1264⟩⟩,⟨⟨(R u80 Z399 80),Z1617,Z2692,Z4044⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 Z1932 98),Z3113,(R u80 (R Z824 u79 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3613,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u82 Z1332 82),Z2329,Z3849,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1402,(R u63 (R u45 Z2396 45) 63),Z3900⟩,⟨Z516,Z1765,Z2870,Z4154⟩,⟨Z950,Z2015,(R u63 Z3273 63),Z950⟩,⟨Z1197,Z2205,Z3718,Z1197⟩⟩,⟨⟨(R u65 Z238 65),Z1432,Z2610,Z3936⟩,⟨(R Z588 u16 16),(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),(R Z588 u16 16)⟩,⟨Z995,Z2044,Z3432,Z995⟩,⟨Z1227,Z2239,Z3764,Z1227⟩⟩,⟨⟨Z345,(R u29 Z1501 29),Z2656,(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z695 u16 16),(R u53 (R u45 Z1866 45) 53),(R (R Z3015 u114 114) u121 121),(R Z695 u16 16)⟩,⟨Z1076,(R u57 (R u45 Z2076 45) 57),Z3564,Z1076⟩,⟨(R u18 Z1297 18),Z2265,Z3813,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1631 u16 16) u31 31),(R u53 Z2707 53),Z4068⟩,⟨(R u80 Z829 80),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),(R u80 Z829 80)⟩,⟨Z1158,(R u98 Z2148 98),Z3618,Z1158⟩,⟨(R (R Z1363 u31 31) u59 59),(R u45 Z2336 45),Z3861,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1381,Z2368,Z3875⟩,⟨(R u65 Z447 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4105⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1979 u55 55),(R u126 (R u125 Z3210 125) 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3635,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z188 u66 66),Z1412,(R Z2457 u16 16),Z3912⟩,⟨Z541,Z1778,(R Z2880 u55 55),Z541⟩,⟨Z962,Z2021,Z3327,Z962⟩,⟨Z1211,(R (R Z2221 u111 111) u123 123),Z3726,Z1211⟩⟩,⟨⟨Z293,Z1439,Z2630,Z3949⟩,⟨Z615,(R u34 Z1813 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z615⟩,⟨(R u82 Z1009 82),Z2053,Z3493,(R u82 Z1009 82)⟩,⟨Z1233,Z2247,Z3791,Z1233⟩⟩,⟨⟨(R Z378 u16 16),Z1538,Z2678,Z4025⟩,⟨(R u80 Z817 80),Z1905,(R Z3092 u59 59),(R u80 Z817 80)⟩,⟨(R u82 Z1107 82),(R (R Z2112 u97 97) u109 109),Z3578,(R u82 Z1107 82)⟩,⟨(R u82 Z1316 82),Z2273,Z3830,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),(R u126 Z2374 126),Z3883⟩,⟨Z459,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2779 u50 50) u62 62),Z4115⟩,⟨Z935,Z1997,(R (R u126 Z3229 126) u128 128),Z935⟩,⟨Z1186,Z2174,Z3644,Z1186⟩⟩,⟨⟨(R u65 Z221 65),Z1423,(R u80 Z2474 80),(R (R Z3919 u15 15) u79 79)⟩,⟨Z554,Z1790,(R Z2884 u55 55),Z554⟩,⟨(R Z966 u81 81),Z2030,Z3337,(R Z966 u81 81)⟩,⟨Z1216,Z2228,Z3738,Z1216⟩⟩,⟨⟨Z310,(R u29 Z1452 29),(R (R Z2645 u119 119) u123 123),Z3959⟩,⟨(R u45 (R u29 Z637 29) 45),(R u98 Z1836 98),(R u57 Z2968 57),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1025 29),Z2059,Z3515,(R u29 Z1025 29)⟩,⟨(R u57 Z1245 57),Z2254,Z3801,(R u57 Z1245 57)⟩⟩,⟨⟨(R u80 Z388 80),(R u126 Z1545 126),Z2682,Z4038⟩,⟨(R u80 Z821 80),(R u34 Z1916 34),(R Z3096 u59 59),(R u80 Z821 80)⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3593,(R u82 Z1115 82)⟩,⟨(R u82 Z1325 82),(R (R u45 Z2299 45) u61 61),Z3841,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1399,(R u63 Z2388 63),Z3895⟩,⟨Z498,Z1754,(R u126 Z2799 126),Z4135⟩,⟨(R Z940 u17 17),(R (R Z2010 u111 111) u119 119),(R u63 Z3270 63),(R Z940 u17 17)⟩,⟨Z1191,(R Z2195 u59 59),Z3686,Z1191⟩⟩,⟨⟨(R u65 Z232 65),Z1427,(R u57 (R u53 Z2499 53) 57),Z3929⟩,⟨Z565,(R Z1795 u97 97),Z2904,Z565⟩,⟨(R u18 Z981 18),Z2041,Z3403,(R u18 Z981 18)⟩,⟨Z1223,Z2233,Z3758,Z1223⟩⟩,⟨⟨Z333,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2653,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1850,(R u126 Z3003 126),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z1052,(R u57 Z2067 57),Z3540,Z1052⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2258,Z3808,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z402,(R (R Z1627 u16 16) u31 31),(R Z2696 u114 114),Z4046⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 Z1936 98),Z3117,(R u80 (R Z825 u79 79) 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3614,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1337,(R u45 Z2330 45),Z3854,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1404,(R u63 Z2399 63),Z3903⟩,⟨Z521,(R Z1768 u33 33),Z2871,Z4156⟩,⟨Z951,Z2016,(R u63 Z3274 63),Z951⟩,⟨Z1199,Z2211,Z3719,Z1199⟩⟩,⟨⟨(R u65 Z239 65),Z1433,(R (R Z2615 u55 55) u59 59),Z3938⟩,⟨(R u80 Z597 80),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),(R u80 Z597 80)⟩,⟨(R u82 Z997 82),Z2045,Z3437,(R u82 Z997 82)⟩,⟨Z1228,Z2240,Z3784,Z1228⟩⟩,⟨⟨(R Z347 u79 79),(R u29 Z1502 29),Z2664,(R (R Z3977 u15 15) u79 79)⟩,⟨Z722,(R u53 Z1868 53),Z3071,Z722⟩,⟨(R u18 Z1088 18),(R u57 Z2080 57),Z3572,(R u18 Z1088 18)⟩,⟨(R u18 Z1299 18),Z2266,Z3817,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u80 Z1644 80),(R u53 Z2719 53),Z4070⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1161,(R u98 Z2151 98),Z3619,Z1161⟩,⟨(R (R Z1364 u31 31) u59 59),(R u45 Z2338 45),Z3862,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
