import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 138553095848026) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 846779546229620890) (lf 139103053717661) (lf 3506487)) (node (lf 14429905047) (lf 127008023109831) (lf 136904835670185) (lf 3162467)) (node (lf 1482921) (lf 114912858300615) (lf 1666395641519685682) (lf 1179744)) (node (lf 1482805) (lf 12617996333166656798742) (lf 141304224719085) (lf 16241770610))) (node (node (node (lf 5033385995) (lf 16912449637) (lf 5033385995) (lf 5033385995)) (lf 103916399665309) (lf 12986944728738600517712) (lf 3547567)) (node (lf 1286299) (lf 15638077641) (lf 1071986469458690250) (lf 3285391)) (node (lf 126456052383911) (lf 6510223437) (lf 68727329415221) (lf 119856968712216)) (node (lf 16443154581) (lf 66526963769429) (lf 210014103650366) (lf 12482797626))) (node (node (lf 1237141) (lf 466977) (lf 893029) (lf 3359055)) (node (lf 103914654638229) (lf 129206509478091) (lf 1135037413527748780) (lf 3375481)) (node (lf 128654538801323) (lf 14698586323) (lf 9298276040562678857908) (lf 10469769244)) (node (lf 101167352135846) (lf 1117012018962432152) (lf 3482023) (lf 1876035))) (node (node (lf 99516339658901) (lf 125358554317000) (lf 131407143526599) (lf 3359067)) (node (lf 1318945) (lf 15906480331) (lf 7449976913) (lf 3383707)) (node (lf 63225610018867) (lf 14832804051) (lf 141303956185273) (lf 15435874339)) (node (lf 136901614297241) (lf 53332555817045) (lf 3309861) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 15704342624) (lf 2617434119) (lf 2617434119)) (lf 102816283967642) (lf 1135028616763703452) (lf 3440955)) (node (lf 48932092846101) (lf 1646665) (lf 59930565173323) (lf 3424615)) (node (lf 1876149) (lf 113813078204559) (lf 134706483585203) (lf 15704653930)) (node (lf 4094107701) (lf 118761685926086) (lf 141304224653501) (lf 12214362166))) (node (node (node (lf 112161730035853) (lf 136354877866086) (lf 112161730035853) (lf 112161730035853)) (lf 139100906021021) (lf 1859683) (lf 3260741)) (node (lf 14698127515) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3457393)) (node (lf 12416524425) (lf 114912656949392) (lf 112434676543674628493180980) (lf 126454038577176)) (node (lf 31339772796967) (lf 66526963769369) (lf 17249042680) (lf 12483035194))) (node (node (lf 1269911) (lf 680003) (lf 1941733) (lf 3490127)) (node (lf 8117414155484147122316) (lf 128656686547147) (lf 909391) (lf 3473785)) (node (lf 15906218155) (lf 16309215443) (lf 66527500640313) (lf 128653330300956)) (node (lf 1515577) (lf 51133398212635) (lf 3211535) (lf 16643981379))) (node (node (lf 47830433718279) (lf 56630687899719) (lf 1071984270166999206) (lf 3490139)) (node (lf 6509830169) (lf 15906611405) (lf 909393) (lf 3506559)) (node (lf 11289920813158069854242) (lf 16443449557) (lf 1153058410180968632) (lf 16912449571)) (node (lf 1116994424494424216) (lf 68725718605853) (lf 3326247) (lf 126458199326806)))) (node (node (node (node (lf 110511187435657) (lf 15435874405) (lf 110511187435657) (lf 110511187435657)) (lf 8389107771) (lf 6510338135) (lf 3277117)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 13355938164705535279146) (lf 3342697)) (node (lf 1324087979878400006) (lf 1071971074416623758) (lf 134156727763122) (lf 85772107743256)) (node (lf 12416622771) (lf 118211594469526) (lf 1153060609204256988) (lf 12214599734))) (node (node (node (lf 13892722831) (lf 138554169589866) (lf 13892722831) (lf 13892722831)) (lf 1135011022027194524) (lf 106994141370980030466244642) (lf 3211591)) (node (lf 14698373275) (lf 58829979623499) (lf 7315742797) (lf 3391859)) (node (lf 58827831861259) (lf 63228026200147) (lf 136905641320629) (lf 138548666662936)) (node (lf 11437260579666835947558) (lf 119311441764505) (lf 3227907) (lf 128655343566906))) (node (node (lf 1728667) (lf 696397) (lf 57731273482279) (lf 3359063)) (node (lf 10805764239) (lf 6241755211) (lf 16040943847) (lf 3375485)) (node (lf 131403384971407) (lf 5973385299) (lf 1693419987324829752) (lf 1425443)) (node (lf 66524279136281) (lf 12765570287405265141786) (lf 3277083) (lf 13825212494))) (node (node (lf 1253527) (lf 56630151012359) (lf 1908841) (lf 3318163)) (node (lf 88521223381137) (lf 44535523139655) (lf 860241) (lf 1179683)) (node (lf 133602945179827) (lf 9003002018649834406036) (lf 2072701) (lf 13825851470)) (node (lf 11584834534455804051498) (lf 53332555702301) (lf 3309867) (lf 138552827412566)))) (node (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 8389107765) (lf 6376054863) (lf 3440961)) (node (lf 1269787) (lf 14564270279) (lf 130307900334251) (lf 3506539)) (node (lf 127005875314855) (lf 5436465229) (lf 68727597867123) (lf 102264782405656)) (node (lf 12416622741) (lf 66526963769431) (lf 1139544861982818492) (lf 128655075131446))) (node (node (lf 936828446616682632) (lf 4228325409) (lf 133056612303075) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 99739700883462732043010058) (lf 139104127639725) (lf 3277173)) (node (lf 129204361732267) (lf 120410953392339) (lf 139104933028053) (lf 10469531676)) (node (lf 101717107957927) (lf 136903762026649) (lf 3326211) (lf 13825065027))) (node (node (lf 10537345173) (lf 1876169) (lf 13208364209916567142438) (lf 3490135)) (node (lf 10738679958) (lf 5436448781) (lf 16040911023) (lf 3473789)) (node (lf 130853629116558) (lf 7852466261) (lf 136905641238745) (lf 14362001443)) (node (lf 101717107974297) (lf 120960977551514) (lf 3522845) (lf 128656685744206))) (node (node (lf 14429659287) (lf 98531217821732469624815622) (lf 8121032777) (lf 3473761)) (node (lf 417827) (lf 100949364644900102929465414) (lf 64329148555315) (lf 1179715)) (node (lf 12550856883) (lf 48934106488855) (lf 1711436585663037532) (lf 1425509)) (node (lf 103916399648939) (lf 121510733455517) (lf 3359031) (lf 126458467762266))))) (node (node (node (node (node (lf 1543626759) (lf 827488) (lf 1543626759) (lf 1543626759)) (lf 103366643826858) (lf 139103053652125) (lf 3522871)) (node (lf 14429905047) (lf 117661570236615) (lf 1049465172316979368) (lf 3309923)) (node (lf 1876137) (lf 114912858300559) (lf 1666395090623021106) (lf 1179749)) (node (lf 3825639475) (lf 12617996332616565440534) (lf 141304224719069) (lf 16644423800))) (node (node (node (lf 5033517067) (lf 16913309820) (lf 5033517067) (lf 5033517067)) (lf 139100906021045) (lf 12986944728738600517664) (lf 3178821)) (node (lf 12550643867) (lf 15638143177) (lf 1071986469458690218) (lf 3375473)) (node (lf 12416524455) (lf 6510223433) (lf 68727597867093) (lf 10201333784)) (node (lf 9002857885867424759956) (lf 53332287332377) (lf 2105583) (lf 113262180548666))) (node (node (lf 1269909) (lf 1441185969646010400) (lf 958565) (lf 3408207)) (node (lf 121508719763613) (lf 129207314784459) (lf 1957999) (lf 3408249)) (node (lf 128655344107691) (lf 16309199059) (lf 2039929) (lf 10469810204)) (node (lf 101167352135830) (lf 1117012018828214424) (lf 3514795) (lf 15435874371))) (node (node (lf 117108525703317) (lf 1630279) (lf 131407143526567) (lf 3391835)) (node (lf 2214830105) (lf 13758980237) (lf 909421) (lf 3408255)) (node (lf 63225878454323) (lf 16443416787) (lf 141303956054201) (lf 15704342563)) (node (lf 136901614280857) (lf 53332555817037) (lf 3326245) (lf 14362083414)))) (node (node (node (node (lf 4764917767) (lf 16241279072) (lf 4764917767) (lf 4764917767)) (lf 1548349) (lf 1135028616763637916) (lf 3473723)) (node (lf 119307817394325) (lf 5436416071) (lf 58830516477995) (lf 3457383)) (node (lf 125356406571176) (lf 1071971074416656582) (lf 133605898215603) (lf 16241524850)) (node (lf 3825639445) (lf 118761685926038) (lf 141304224522429) (lf 113261912113206))) (node (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 139100905971869) (lf 63229100089443) (lf 3293509)) (node (lf 120409073885339) (lf 1663051) (lf 1071985919098699946) (lf 3482023)) (node (lf 15637881001) (lf 1728595) (lf 112434676557187076642734132) (lf 128653061865496)) (node (lf 34638441930791) (lf 103972048106303450790821912) (lf 3162371) (lf 12483076154))) (node (node (lf 1466519) (lf 811075) (lf 2007269) (lf 3162451)) (node (lf 8117414157133615890572) (lf 128657491853515) (lf 7449960551) (lf 3506553)) (node (lf 15906349229) (lf 16309248211) (lf 1693419988130267224) (lf 133051376877596)) (node (lf 3825655861) (lf 12765570287955625001034) (lf 3277077) (lf 16912449603))) (node (node (lf 47832447000599) (lf 56629748359175) (lf 1044962122311188646) (lf 3539291)) (node (lf 10805813401) (lf 15906480269) (lf 7315726417) (lf 3539327)) (node (lf 11289920815357093109794) (lf 14564368533) (lf 1153058410180837560) (lf 12215238710)) (node (lf 1531963) (lf 68725987057749) (lf 3162411) (lf 128657222615126)))) (node (node (node (node (lf 110512261243017) (lf 15436914790) (lf 110512261243017) (lf 110512261243017)) (lf 68723570860085) (lf 6510338127) (lf 3350935)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 13355938164155175485482) (lf 3359083)) (node (lf 1324114368157466630) (lf 1071970524325265550) (lf 1099011914909499570) (lf 10200834072)) (node (lf 12685058227) (lf 1777753) (lf 1153060609204256956) (lf 12214640694))) (node (node (node (lf 113811198713999) (lf 136355683172466) (lf 113811198713999) (lf 113811198713999)) (lf 516155) (lf 133606435250403) (lf 3260743)) (node (lf 14698373275) (lf 58829979639883) (lf 8389501005) (lf 3424627)) (node (lf 1342104577679573002) (lf 63228026216531) (lf 139104664576213) (lf 11678220316)) (node (lf 11437260579666835947542) (lf 136903762043081) (lf 3260675) (lf 133053390143546))) (node (node (lf 1728691) (lf 11953940565911115726914) (lf 57731273252903) (lf 3408215)) (node (lf 10403111055) (lf 7315497035) (lf 16040943823) (lf 3391869)) (node (lf 130853629149350) (lf 6241820755) (lf 141303956283625) (lf 12214255651)) (node (lf 3825639449) (lf 121510733373595) (lf 3293467) (lf 13825253454))) (node (node (lf 12282175639) (lf 56630687883271) (lf 8121032807) (lf 3375457)) (node (lf 88521156264080) (lf 61028331806795) (lf 1657385143260479568) (lf 1425552)) (node (lf 12550840499) (lf 1761367) (lf 68727329366109) (lf 14362722390)) (node (lf 11584834534455804051482) (lf 68725987057693) (lf 3326251) (lf 14630518874)))) (node (node (node (node (lf 2885804043) (lf 16242221170) (lf 2885804043) (lf 2885804043)) (lf 8389107741) (lf 53332555800657) (lf 3473729)) (node (lf 50031738724379) (lf 15638012103) (lf 131407411962059) (lf 3539307)) (node (lf 127005875364007) (lf 53331750412361) (lf 66528306159701) (lf 10201096216)) (node (lf 16443187381) (lf 53332287348761) (lf 909407) (lf 133053121708086))) (node (node (lf 936836693155233932) (lf 499769) (lf 1876069) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 99740291179273090748661770) (lf 130307900154029) (lf 3309941)) (node (lf 129205167038635) (lf 133605092925651) (lf 139104933028021) (lf 113260167282716)) (node (lf 101717107957911) (lf 136903761928345) (lf 3350935) (lf 14362001475))) (node (node (lf 14295441557) (lf 1745101) (lf 13208364209366475784230) (lf 3539287)) (node (lf 10738679950) (lf 7315628109) (lf 16040714415) (lf 3506557)) (node (lf 1071952929991475342) (lf 5973385237) (lf 136905641238713) (lf 14630469667)) (node (lf 136901614297269) (lf 990912328639266970) (lf 3178789) (lf 133054732320846))) (node (node (lf 118209782161559) (lf 118211393167559) (lf 13282196222757368004680) (lf 3490145)) (node (lf 811043) (lf 100949364644900102929465358) (lf 64329148424243) (lf 13825605710)) (node (lf 133603213631667) (lf 47834326425623) (lf 1711436585663037500) (lf 1876142)) (node (lf 103916399648923) (lf 139103053766861) (lf 3408183) (lf 128657491050586))))) (node (node (node (node (node (lf 2617368583) (lf 1876064) (lf 2617368583) (lf 2617368583)) (lf 103366643826842) (lf 1135028616763703500) (lf 3359035)) (node (lf 1253401) (lf 126457663258823) (lf 1117020815994978472) (lf 3342691)) (node (lf 1482925) (lf 114912858267791) (lf 134706483716307) (lf 1876112)) (node (lf 4094074931) (lf 119311441748167) (lf 141304224719037) (lf 16912859260))) (node (node (node (lf 95118293082253) (lf 128658296356966) (lf 95118293082253) (lf 95118293082253)) (lf 103916399599773) (lf 12986944728738600452128) (lf 3195205)) (node (lf 14698127515) (lf 14564270217) (lf 8781713157805590528170) (lf 3408241)) (node (lf 11342766217) (lf 114912858316945) (lf 68727597867061) (lf 10201374744)) (node (lf 1499191) (lf 66526963769417) (lf 2097390) (lf 117660227125306))) (node (node (lf 1466517) (lf 581699) (lf 1876195) (lf 3440975)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 909419) (lf 3424633)) (node (lf 12684992683) (lf 133605361377491) (lf 66528306077785) (lf 15369207836)) (node (lf 101167352037526) (lf 1794139) (lf 3547567) (lf 15704342595))) (node (node (lf 954862087519273109) (lf 47834058006599) (lf 127008828350631) (lf 3440987)) (node (lf 53328528777241) (lf 14832771277) (lf 7449944145) (lf 3441023)) (node (lf 63225878470707) (lf 14295916693) (lf 136904835801273) (lf 16241279011)) (node (lf 136901614182553) (lf 68725987057755) (lf 3162407) (lf 14362124374)))) (node (node (node (node (lf 4765048839) (lf 16643981408) (lf 4765048839) (lf 4765048839)) (lf 4094124085) (lf 1135028616360984732) (lf 3506491)) (node (lf 119309428072601) (lf 5973286983) (lf 13355938164705535475786) (lf 3506535)) (node (lf 1368103) (lf 936862535504150670) (lf 134156727894226) (lf 16644178040)) (node (lf 7852204085) (lf 972895731106496662) (lf 139104664395965) (lf 117659958689846))) (node (node (node (lf 148435076464646) (lf 133056611369066) (lf 148435076464646) (lf 148435076464646)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 1532059) (lf 50033081294923) (lf 1941613) (lf 3506545)) (node (lf 15637749897) (lf 50033618231379) (lf 139104933028083) (lf 133051108442136)) (node (lf 31339772698647) (lf 103972048137830297449857048) (lf 3187075) (lf 15369453626))) (node (node (lf 1728663) (lf 630857) (lf 1892455) (lf 3277139)) (node (lf 10805797015) (lf 1679437) (lf 7449960527) (lf 3187075)) (node (lf 96218744414351) (lf 1089990970954121427) (lf 1693419988130267192) (lf 136349911810076)) (node (lf 3825655833) (lf 12765570287955625000986) (lf 3277079) (lf 117661569302606))) (node (node (lf 47832446984199) (lf 56630687948871) (lf 1071984270166769830) (lf 3244381)) (node (lf 10805813393) (lf 8707854109071898132620) (lf 893033) (lf 10201727000)) (node (lf 102816619602099) (lf 16443482325) (lf 1121530463204868280) (lf 12483674170)) (node (lf 33539064487979) (lf 53332555767837) (lf 3195179) (lf 133055269191766)))) (node (node (node (node (lf 109962438246537) (lf 15704342629) (lf 109962438246537) (lf 109962438246537)) (lf 68723570860061) (lf 6376087639) (lf 3375425)) (node (lf 7969822186296669536392) (lf 7047159881) (lf 131407546245347) (lf 3391851)) (node (lf 100617059377319) (lf 1712209) (lf 133605831098546) (lf 11678187544)) (node (lf 16443154611) (lf 53332287348821) (lf 1153060609204125884) (lf 15369420854))) (node (node (node (lf 13892968591) (lf 138554706460786) (lf 13892968591) (lf 13892968591)) (lf 516151) (lf 128658297356515) (lf 3293511)) (node (lf 1286173) (lf 50033081278475) (lf 13429788191944845590604) (lf 3506547)) (node (lf 1342130965958639626) (lf 12470404365078758056002) (lf 139104664576181) (lf 100066027552796)) (node (lf 11437260579666835849238) (lf 119311441666201) (lf 3285391) (lf 136351925076026))) (node (node (lf 945853788618670228) (lf 1679561) (lf 13208364209916567371846) (lf 3424599)) (node (lf 87971266216078) (lf 6241787981) (lf 16040943791) (lf 3416479)) (node (lf 1071952929991475342) (lf 7852433491) (lf 141303956283609) (lf 12482723875)) (node (lf 8120639541) (lf 120960977617098) (lf 3326235) (lf 15369617486))) (node (node (lf 14429659287) (lf 98530627489893313900199942) (lf 7047274569) (lf 3408225)) (node (lf 319523) (lf 61028331806791) (lf 1990771) (lf 12214992950)) (node (lf 133603213615283) (lf 48934106587207) (lf 68727329235005) (lf 14631157850)) (node (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3162419) (lf 14630559834)))) (node (node (node (node (lf 5033287691) (lf 16643981413) (lf 5033287691) (lf 5033287691)) (lf 68723570810909) (lf 53332555800609) (lf 3506497)) (node (lf 1270046982634954762) (lf 13490512009) (lf 131407411962027) (lf 3178861)) (node (lf 100067236446375) (lf 5436465225) (lf 66528306159669) (lf 113259898847256)) (node (lf 12685058197) (lf 66526426882121) (lf 909375) (lf 136351656640566))) (node (node (lf 936836693155233928) (lf 4094107681) (lf 827491) (lf 3293515)) (node (lf 103914386186389) (lf 99740291233316286277107722) (lf 1135037413930598604) (lf 3342709)) (node (lf 129205167055019) (lf 14430150867) (lf 9150688575524852891828) (lf 117658213859356)) (node (lf 101717107859607) (lf 977398781112287384) (lf 3416479) (lf 14630469699))) (node (node (lf 12147990677) (lf 1876173) (lf 128108608643271) (lf 3178841)) (node (lf 10738647182) (lf 14027432139) (lf 1076488969238724782) (lf 3539325)) (node (lf 1466419) (lf 7852499029) (lf 136905641107641) (lf 786467)) (node (lf 101717107875993) (lf 120410617757850) (lf 3227941) (lf 136353267253326))) (node (node (lf 1499287) (lf 127007486189767) (lf 136904835915977) (lf 3514795)) (node (lf 160535408967714) (lf 100949364644900102929432590) (lf 1666395641519816786) (lf 14362476630)) (node (lf 16308953267) (lf 12617996333166656897094) (lf 1711436585662906428) (lf 15436464230)) (node (lf 103916399583387) (lf 121510733389981) (lf 3424567) (lf 133055537627226))))) (node (node (node (node (node (lf 4764852231) (lf 15435874400) (lf 4764852231) (lf 4764852231)) (lf 103366643761306) (lf 995415378645057692) (lf 3391803)) (node (lf 31338296188951) (lf 126458200129735) (lf 1925227) (lf 3359079)) (node (lf 1876141) (lf 131405532717255) (lf 134706483716275) (lf 15436218470)) (node (lf 7852171315) (lf 118211661586583) (lf 141304224653533) (lf 102266795671606))) (node (node (node (lf 112161729937549) (lf 133056342933606) (lf 112161729937549) (lf 112161729937549)) (lf 139100906021037) (lf 12986944728738332016672) (lf 3227973)) (node (lf 12550643867) (lf 15638012041) (lf 1071986469458493610) (lf 3441009)) (node (lf 15637749927) (lf 114912858284177) (lf 112434528969722038816768052) (lf 15369175064)) (node (lf 34638441930803) (lf 53332287234073) (lf 17249050873) (lf 119859250413626))) (node (node (lf 1728661) (lf 614467) (lf 1908965) (lf 3457359)) (node (lf 8117414157133615939732) (lf 119860593524939) (lf 909415) (lf 3449251)) (node (lf 11611234445) (lf 14698602707) (lf 66528305946681) (lf 126454307012636)) (node (lf 100617260679318) (lf 51133398278219) (lf 3383707) (lf 16241279043))) (node (node (lf 1237015) (lf 56630151028807) (lf 1071984270166999238) (lf 3473755)) (node (lf 6509830173) (lf 15906513101) (lf 909417) (lf 3473791)) (node (lf 11289668611578937106466) (lf 14832836821) (lf 1153058410180968664) (lf 16643981347)) (node (lf 833265998702641304) (lf 53332555816989) (lf 3309863) (lf 15369683030)))) (node (node (node (node (lf 92919001391241) (lf 16912449632) (lf 92919001391241) (lf 92919001391241)) (lf 4094124061) (lf 6510338139) (lf 3522875)) (node (lf 6789122479188201341064) (lf 7047028807) (lf 13355938164705535475754) (lf 3309929)) (node (lf 56628540137479) (lf 1071971074416656526) (lf 134156727894194) (lf 16912613500)) (node (lf 7852236853) (lf 118761685827734) (lf 139104127525053) (lf 119858981978166))) (node (node (node (lf 11745239183) (lf 136355146301546) (lf 11745239183) (lf 11745239183)) (lf 851282596235411612) (lf 106994141352965631956762658) (lf 3162439)) (node (lf 1794203) (lf 58829174317131) (lf 8389501035) (lf 3359091)) (node (lf 1400875) (lf 63227757764691) (lf 136905641320661) (lf 136349643374616)) (node (lf 30239992635415) (lf 136903762043093) (lf 3195139) (lf 126456320278586))) (node (node (lf 1466523) (lf 696393) (lf 57731273482311) (lf 3342675)) (node (lf 10805797007) (lf 5436448843) (lf 7449927759) (lf 3219847)) (node (lf 131403384971431) (lf 1744981) (lf 1693419988130136120) (lf 138548935098396)) (node (lf 8120639543) (lf 12765570287955624935450) (lf 3244315) (lf 119860592590926))) (node (node (lf 1252030384833748998) (lf 47834057990151) (lf 1071983720075411622) (lf 3342685)) (node (lf 10805780625) (lf 1695823) (lf 893009) (lf 10470162460)) (node (lf 12282405043) (lf 16443416725) (lf 1153058409375531192) (lf 1425475)) (node (lf 33539064422427) (lf 68725987057741) (lf 3244331) (lf 136353804124246)))) (node (node (node (node (lf 109962438312073) (lf 15705350250) (lf 109962438312073) (lf 109962438312073)) (lf 4094074909) (lf 6376087631) (lf 3408193)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 130307900334283) (lf 3457387)) (node (lf 127005338443943) (lf 53331750412365) (lf 2007157) (lf 100065759117336)) (node (lf 12685090997) (lf 53332287348809) (lf 1153060608667254972) (lf 126456051843126))) (node (node (node (lf 113261375783055) (lf 138555109113976) (lf 113261375783055) (lf 113261375783055)) (lf 4228341815) (lf 133056343867619) (lf 3342663)) (node (lf 33537319477275) (lf 58829174300683) (lf 139104127639757) (lf 3539315)) (node (lf 102816082665643) (lf 12470512453668838203458) (lf 134706483601589) (lf 102265050841116)) (node (lf 11437260579116744491030) (lf 136903762043033) (lf 3293443) (lf 138550948364346))) (node (node (lf 1243039680132481045) (lf 1745097) (lf 13208364209916567371814) (lf 3473751)) (node (lf 87971266216078) (lf 7315529805) (lf 16040911055) (lf 3441021)) (node (lf 130853629149326) (lf 6241853525) (lf 141303956283577) (lf 13825064995)) (node (lf 8120639513) (lf 120960977617050) (lf 3490077) (lf 126457662455886))) (node (node (lf 12282175639) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3440993)) (node (lf 352291) (lf 61028197556295) (lf 64329148555347) (lf 12483428410)) (node (lf 16308936883) (lf 48934106587159) (lf 68726792364093) (lf 1425504)) (node (lf 11584834533905444192282) (lf 139103053766869) (lf 3277107) (lf 15369715802)))) (node (node (node (node (lf 2885902347) (lf 16644874360) (lf 2885902347) (lf 2885902347)) (lf 11658900734477227950108) (lf 53332287299617) (lf 3522881)) (node (lf 1270064574820999178) (lf 14564335817) (lf 129207851638955) (lf 3244397)) (node (lf 126455515512999) (lf 6510223439) (lf 68727329415253) (lf 117657945423896)) (node (lf 16443220149) (lf 66526426882073) (lf 778303) (lf 138550679928886))) (node (node (lf 936836693155217544) (lf 499745) (lf 860261) (lf 3342667)) (node (lf 121508719730843) (lf 120410416455883) (lf 1067481769849749676) (lf 3252619)) (node (lf 102266259734699) (lf 133605361361107) (lf 9298262528114529304756) (lf 119857237147676)) (node (lf 828762948696850582) (lf 1117012018962530456) (lf 3449251) (lf 786499))) (node (node (lf 14295474325) (lf 1876181) (lf 128108608413863) (lf 3211609)) (node (lf 10335993998) (lf 14832738507) (lf 7449976937) (lf 3359103)) (node (lf 32439284441139) (lf 14564368595) (lf 141303956185305) (lf 1876003)) (node (lf 136901614297257) (lf 1810525) (lf 3260709) (lf 138552290541646))) (node (node (lf 1761431) (lf 127008023060679) (lf 136904835915945) (lf 3539297)) (node (lf 1417385) (lf 100949364644899552838074382) (lf 1666395641519816754) (lf 14630912090)) (node (lf 16308986035) (lf 12617996333166656897046) (lf 1711436585126035516) (lf 15704899690)) (node (lf 102816351084699) (lf 139103053766813) (lf 3473719) (lf 136354072559706))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d241cc3450711 0x104c17c483b8882 0x1f5a41ec31f0992 0x1c1a41fc4c70992) (w 0x2106263877d0066 0x210e122824b08a9 0x211607a80fb08ad 0xc3a423c29f04c1)) (q (w 0xe22424c313052e 0x131c3be484b8692 0x213e3708686909b 0xe2a428c3250de5) (w 0x11cc406485380ea 0xea43944855900e 0xc3a42cc47310af 0x1b2242dc033064a))) (q (q (w 0x2176345854d0b82 0x1bb230fc5c50c3d 0x215c403485f8752 0x1fc1c548579052) (w 0xb04250850510c3 0x112c2d1827b04c2 0x218e1c985330b02 0x1864432c6c70d89)) (q (w 0x1b1436386a690cf 0xe4c431884a8d4f 0x218e21984669097 0x8cc3bb813d0f51) (w 0x21ae03a839090d3 0x1daa436c3b504c1 0x1b1c33b486f846a 0x109c439c6c510e3)))) (q (q (q (w 0x152a43bc54f10eb 0x12c28a487988e6 0x168243dc3490722 0x1b0443ec5c70dbe) (w 0x220637086c090ff 0x1414441c07f0721 0xf0c430487b90f6 0x221e4328878910b)) (q (w 0x1b7a444c6e10ce5 0x1684339888b8dc2 0x8d4447c427111b 0x1ffc3ce84c7081e) (w 0x224e42786c09123 0x131c239887908aa 0x18163708604912b 0x83c21381f50ce6))) (q (q (w 0x224244bc40f046a 0x225c3a34891912a 0x22443fc87970f5e 0x37c07080eb0132) (w 0xc3c18a807901ba 0x4fa448c5a70b46 0xc141768147006a 0x4bc14082631122)) (q (w 0x129c2d38517110a 0x16042d184a10852 0x984160858307aa 0x1a2a176c44b04f6) (w 0x221622d83058b82 0x4f43be88950f05 0x98c2d3851705da 0x128421484a70502))))) (q (q (q (q (w 0x112c13d82610582 0x47a176c5810b46 0x70c091810b0272 0xbb403f8891838e) (w 0x16042d184a70502 0x112c13d82610582 0x203444a880685db 0x10a4282850705da)) (q (w 0x9ec13082c10942 0x212c43d82630502 0x169c28b844b0b46 0xbb629a85330b02) (w 0x1e34425c2350b41 0x5f408e487b82fa 0x49c0858139112f 0x226613e846f08ce))) (q (q (w 0x49c08581390ee5 0x226e13e846f08ce 0x21fa445c88b0d81 0x227e43c889d898e) (w 0x171c450c6c10a99 0x228e3c686df039e 0x11cc26388910b42 0x229628b844b089a)) (q (w 0x8cc452889b0fd1 0x14402682050f4a 0x1fbc29a85850a12 0xb0413084a30b4e) (w 0x1f84207844b0a66 0x1f8c2d184a1058a 0x226244dc58105da 0x228c43d48998b46)))) (q (q (q (w 0x22042fc487b82fa 0x11cc263887a9147 0x226c28a88990fd2 0xb043f08261081e) (w 0x168c25084a3058a 0x14d429985170896 0xbb43f185a70fde 0x1dc0e1487b8b02)) (q (w 0x229616283d49137 0x8d40e7887f0a99 0x72442e8456914f 0x1f40e381c3021a) (w 0x1f8420788a70f1a 0x1fa423984c7114a 0x10a421985050a0e 0xbb43f787e310f6))) (q (q (w 0xbb62c185a70a2e 0x145242ec1270909 0x1e41e1487b8692 0x1cac03d8798914f) (w 0xe4c1d481cf0716 0x22a623988790a9a 0xc3c455c0310e11 0x22be02783d6915b)) (q (w 0xc44458c2dd108d 0x22d602583909167 0x5f436f884b0f31 0x131c45486c10b8e) (w 0x103c45a8281104a 0x145c28a88af0ff6 0x20242d3882f0b06 0x1a8a425c2ed0fd6)))))) (q (q (q (q (q (w 0x22d636f88a98dc2 0xbb43f583491095 0xf5c12a82ca9097 0xe2403a80490786) (w 0xc9438448b78722 0xc2c14f88b984c2 0x14141408389116e 0xbb43f5884b086a)) (q (w 0x160c2d3844b0b46 0xc9c13042ed8a66 0xc2c384884b864a 0x22e245bc44b0b46) (w 0x70a45cc44b052e 0x22e445648bb82fa 0x22b629985a3116e 0x98417180590195))) (q (q (w 0x1d2413e872b01e2 0xf9c41281d70e12 0x1b0421188790a9e 0x32e28b844b0ce6) (w 0x7240e788bb0f31 0x145423281c69173 0x13a42d048bb82fa 0x209445d8799046a)) (q (w 0x16b43408431112a 0xc8c19082530c46 0x1f143b184f50a2e 0x153a45ec263102a) (w 0x19dc2df86c51172 0xcb403388bd084e 0x194436f837d0702 0x160c28b80cb0b8e)))) (q (q (q (w 0x20bc1cc85330b0a 0xbb440484110b4e 0x1452065c263115a 0x98413e8435009e) (w 0x36a45ec3d7057e 0x39c3a488bf8142 0x22f43fd80cb01c2 0x14cc2c1844b0612)) (q (w 0xf5a065c8ad1012 0xb7416588bd815e 0x1cac03987989183 0x22e60eb81cf1172) (w 0x32c46088ab0621 0x32e2c185a3115a 0x11bc08b82550909 0x20943bf82cb08ce))) (q (q (w 0x168413184c7116e 0x8cc32886df06fa 0x81436087b10b8e 0xd2c45c80510a9e) (w 0x161428b844b0b46 0x169c41783990a66 0xcac17688090822 0x32e06585050a12)) (q (w 0x12d431386bf0d3d 0x4f40ad48ab84a6 0xf5428284a0915b 0x160c2c085a3058a) (w 0x22e60bd8202916f 0x18cc2da85cd00dd 0xdfc122800b04ee 0x1ddc208839906fa))))) (q (q (q (q (w 0x153436085c70ca2 0x7240f480850f06 0x4e408e81a50386 0x49c195804d0216) (w 0x119c237851508e2 0x984144827d1132 0x113421984a10582 0xbbc28b844b0b46)) (q (w 0x160429a85330b4e 0x39c45f874680df 0x13a4213408581c2 0x173442080848b9b) (w 0x16fc36f86770b42 0x153c36086c50b8e 0x1cc0be8890810b 0x73c39487970c67))) (q (q (w 0x1ebc119808503ae 0x10441cc877d027a 0x145c2258829100e 0x1b1603785350b4e) (w 0x227a44cc87f10f1 0x104436283990a2e 0x230e37485a09183 0x22460be807d1121)) (q (w 0x23162d085c50dd5 0x1d32463c0350f05 0x26405081f5041e 0x16f430388c701be) (w 0x169c20885a10dc6 0x1ed409e87828b7b 0x4bc03885bd1193 0x73439785a7098e)))) (q (q (q (w 0x112c46088910f3a 0x1b1403785350b4e 0xe0413183129183 0x127c32a839b118e) (w 0x1c428a85bf0e5e 0x19c025804d0dca 0x4bc2d185bd0b42 0x131c46485a70822)) (q (w 0x12406d45bd8b4e 0x22742a748c781ba 0x104446085bd0732 0x8122dec6c50a2e) (w 0x1e4244ec17f015a 0xe7c0e787230c66 0x171c36088790a9a 0x145c22585a10dbe))) (q (q (w 0x169c42a880d0a6a 0x16f43f98415098e 0x16f6362806f116e 0x8d444e88910f0d) (w 0x112c03785bd0466 0xc42037c5350b0a 0x98c37b8031064e 0x1ebc3da8399112a)) (q (w 0x16f62d385a30f52 0x1e5a319c233113d 0x75c0e787291136 0xe6431980850392) (w 0x55a042c4110466 0x2142d18783006a 0x7043c840858a2e 0x115c0e481cf021a))))))) (q (q (q (q (q (q (w 0x16fc36086890a9a 0x168436f86e50b8e 0x21543f984c7082a 0x8cc042880d100e) (w 0x10a42d385170b7a 0x80c2c085a30946 0x141c16082610b0a 0x1bc25184a70866)) (q (w 0xbb4299844b0b46 0x1be06588b70b02 0x21611982350f0d 0x32e20784110fc1) (w 0x32c3f184150fe5 0xbb645983128197 0x464236812b0381 0x8cc3b645078b46))) (q (q (w 0x1f8414087f88b03 0x17d636685f48b7b 0x5a607e81690bb6 0x6c2319c08301bd) (w 0x66c2a046c5839e 0x1494109857a9123 0xa5c14f838e9167 0x13cc4548686916f)) (q (w 0x230630286149153 0x1cfc39d82c50e91 0x232e08d84689193 0x233636986d50ce9) (w 0x362467c07901b9 0x234e3b988d180f2 0x36a46ac0350f99 0x171c36848d7806a)))) (q (q (q (w 0x236e33e867a91b3 0x192246ec6ab0c8d 0x16fc2fe46498cfa 0x1b4c36a861691bf) (w 0x238e370866091c3 0x170c30648e58ce6 0x23a636a860691cf 0x203a473c8e70cd1)) (q (w 0x177a475c7a90452 0x15c07e85cb0d42 0x172e2dd862c80af 0xc2a476c5e304a6) (w 0x1b942d048ef8502 0x2316462860291e3 0x23ce1fd82bf07b1 0x1f82436c3b110d9))) (q (q (w 0x1f8a47ac4170832 0x1dda47bc4130832 0x1dca47cc7d1006a 0x23e420887cd006a) (w 0x106405787e091f3 0x1b842fc48fb882e 0x180247ec6150bf3 0x112c2c845c38b86)) (q (w 0x1b1c32a48ff8892 0x240e37086509203 0x1fba482c9010c89 0x71a483c78d039e) (w 0xfec13049098236 0x1e341cc879c9217 0x240c339490d8f22 0x244636a86d2921f))))) (q (q (q (q (w 0x2032489c1270215 0x17da48ac791039e 0x5ae2ef816b0b6a 0x94a2dac7e70215) (w 0x112c2c945f78c46 0x208c08549178892 0x3f42dd85e29233 0x94c0c5862d0b77)) (q (w 0x246e03880d88bc7 0x14b42b5491d815a 0x112c2988912923f 0x143a489c56b0ade) (w 0x248e22289218896 0x129a492c13d02a5 0x8d43c84927827a 0x24ae01a80de9253))) (q (q (w 0x17ea496c4db0b49 0x6dc0f9892f91d2 0x24ce296850e9263 0x36249ac4330945) (w 0x46c0ac4937815e 0x24ee20884249273 0x19cc49ec6e10c81 0x250636a8662927f)) (q (w 0x25161e689438ca6 0x19124a3c4330a29 0x136423649498d8e 0x46c0ad494b8236) (w 0x209c19987f882b7 0x844107874e929b 0x1ebc1078746929f 0x1d2c10787b292a3)))) (q (q (q (w 0x1ccc10d878492a7 0x255e239845892ab 0x25663e684cf0fd1 0x14324adc42b1011) (w 0x12924aec4450896 0x136c16081390976 0x257e19e838a894b 0x19f437449618762)) (q (w 0x111c225856892c7 0x259e0bc81c292cb 0x1704354496980e6 0x25ae262877e8b83) (w 0x25b63b983990f05 0x1d0440783e90fe5 0x5140a584a692df 0x95c12d832892e3))) (q (q (w 0x1a4e370869292e7 0x25d627986a70aa1 0x1aba359c6c70d65 0x3ac06c49778dc2) (w 0x8124bdc07912f3 0x12bc2bf497d82f2 0x15f4470824292ff 0x123434986d091c3)) (q (w 0x260e0ae82029303 0x1542357c8d90d5d 0x181436048d98d82 0x6440cb8204930b) (w 0x262648886c2930f 0x7ca4c5c13702ad 0x1fca4c6c2431182 0x16aa4c7c7d1082e)))))) (q (q (q (q (q (w 0x42ed89918d9a 0x146c2a7499381fa 0x1ac636a86b0932b 0x5247cc8f711f1) (w 0x16ac00042a5854a 0xa5c14345ab8b5a 0x265e48886a48b5b 0x5940f8892f036d)) (q (w 0x228c2a8492f9016 0x16b418748a3836a 0x3bc37e45ad8626 0x266e368897e9333) (w 0x90a4cec3610819 0x73c397499f8416 0x73c3b549a1839a 0x269605883d69347))) (q (q (w 0x263c20784130f9d 0x269e2578578931f 0x15f24d4c4af0919 0x5940fb49ab8422) (w 0x171430749ad8b3e 0x26be0e6871e8b8b 0x10da4d8c1cf0fb9 0x18143684437888a)) (q (w 0x26d622881b09367 0x1f324dbc02f0e01 0xb144dcc7d10822 0x1bea4ddc8f70196) (w 0x11cc2a849bd805e 0x270628b8590937f 0x26362cf820f1319 0x270e28b820b0b29)))) (q (q (q (w 0x140a4c6c1651319 0xfdc48549c582ca 0xf724e3c3d51217 0x23dc4dc49c9815e) (w 0x2cc1a383dc91ef 0x272e02680d89373 0x273612188fd0365 0x270627e84ad1381)) (q (w 0x242a4e7c5170b29 0x1aac34b49d184f6 0x55a4e9c60b0d2f 0x5940f949d5828a) (w 0x2766207877493af 0x123a34ac6d50d29 0x3ca4e9c1f513a6 0x10ac24949db8072))) (q (q (w 0x277e256859693bb 0x6c24f0c5c503e1 0x1ea22dfc5bf0bfa 0x2bc05687a7081e) (w 0x201c20787f88bfb 0x192e366864a93c7 0xd44f2c0310de5 0x18e6366863893cf)) (q (w 0x27a612982b90c46 0x1a8a4f5c0af0ffd 0xdac03249ed9206 0xe3a0ccc0550332) (w 0xd141ee49ef84f6 0x27ce363868893e3 0x135c4fac2810625 0x23be26b88ee93ef))))) (q (q (q (q (w 0xc3a4fcc36704c1 0x19024fdc03509b6 0x5740e348819102 0x27fe07f81e893fb) (w 0x159c2b7819b0a7d 0x280e0c9822e9403 0x153a502c6d50ca5 0x166c4e94a07873e)) (q (w 0x270424649d38b3e 0x15ac09584829383 0x26042bf4a098ace 0x1a5c24849818b36) (w 0x283608e84689417 0x283e26d80350625 0x70c508c123023d 0x15fa50ac1c71427))) (q (q (w 0x188a2e3c5c70da2 0x188e12980011322 0x264626c84d50869 0x71a4c9c15f1325) (w 0x10543e64a1782f6 0x82247ac8f50f9e 0x23b407e4a1982f6 0x26164c289be9437)) (q (w 0x1dca50ec20b0b2d 0x1cf250fc7710832 0x1dd2510c7e10136 0x1c52511c773082a) (w 0x10d2512c76b039a 0x104c3bb4435888a 0x96c2054a278ee2 0x19f435644098812)))) (q (q (q (w 0x28a61a2838a8817 0xf5c515c36d0a19 0xb141854a2d867e 0xecc2b34a2f89a6) (w 0x4ac2b54a318902 0x16543c24a338ace 0x5ae0b580fc946b 0x27d249ac4d11269)) (q (w 0xda42a049f58b46 0xf5a51bc5110716 0x145251cc3dd05be 0x119421b4a3b82f6) (w 0x5be0b781c2947b 0x222e2d0888b0a9d 0x22342114a3f8a32 0x290e4a086e29483))) (q (q (w 0xf94522c5a10796 0xad43114a47881e 0x10cc2864a49855a 0x293616483d49497) (w 0x16440cb814b0215 0x90a527c56b1466 0x142429e4a518436 0x2c41024a53832a)) (q (w 0x295e43785a094ab 0x171e1e585c70cc1 0x2c41ee849f0411 0x26a626289a894b3) (w 0x4a400bc29d002d 0xe044878426853b 0x2976196862294b7 0x80a52fc11108b5)))))))) (q (q (q (q (q (q (q (w 0x1542530c195033e 0x21d623983a910ea 0x298e40785a71019 0x286a532c0ed118d) (w 0xe420b0c32f02c2 0xf941e74a678502 0x29ae037851094d3 0x108a536c4db02ad)) (q (w 0x18fa537c3cd11ca 0x415d85b90c26 0x29ce0eb855094e3 0xb0453ac4b70941) (w 0xc41884a778b46 0x37253dc26314f3 0x29fe0188a7d81de 0x29fa205c40b0cf5))) (q (q (w 0x178407e4a8180e2 0xd640c78a1a9507 0x2a1636885790afe 0x1604543c17b0a1d) (w 0x1484121878110de 0x2a2610c8517031a 0x2bc545c07f01bd 0x10443b98031151b)) (q (w 0x109411f857e951f 0x864544857a9523 0x11d419184f29513 0x2a5605180da9527) (w 0x2a3e2078a8f0ee9 0x108c07e835911d9 0x19cc3bc87510ede 0x2a52476c3230642)))) (q (q (q (w 0x15e254ac0e10062 0x2a3c368878511da 0x23b618f87710de6 0x169c3c183a11435) (w 0x1de43a8876f11da 0x19cc21183230642 0xc7c3b886f3151e 0x2a3e0c6824291db)) (q (w 0x3b454bc0a501b5 0x1dd401889551533 0x1e142078a270afe 0x23b410c857e9537) (w 0x1e143798a9b084a 0x29fa476c6d10ce6 0x14bc2424a9b80f2 0x2a7e0ae8510953b))) (q (q (w 0xbe2462c8c50365 0x1962550c427127e 0xf9c39945c38b86 0x2a7e28b8a9e9547) (w 0x26fa552c54f0366 0x194437089bf8d82 0x11cc22a4aa78702 0x2aae11a81b29553)) (q (w 0x195632a88710845 0x1cca438c31f09e5 0xc6c2134aad81ce 0x19cc18f8426955f) (w 0x2ac62d086df0dc2 0x1152559c5810b41 0x2aa255ac6830862 0x168437286c70d12))))) (q (q (q (q (w 0x16844b18658956f 0x2ae637185a092c7 0x21e255dc3f31481 0x15e436986d50d86) (w 0x8a43994abd87ca 0x2afe1f283e70f0a 0x290251ac3e5146a 0xf7c51a4ac187ca)) (q (w 0x1b4c36a86e2946b 0x15e4562c5a11587 0x2b2618f8424958f 0x1c52316c62d04a5) (w 0x2b2e04380e10126 0x153c21183810392 0x1b5436186750ca6 0x1e141f285790da6))) (q (q (w 0x145c1b4853306de 0x1b4c50283808ca7 0xf94329857900ce 0x281628b85330f0a) (w 0x120a566c31f0841 0x2041c54acf81fe 0x2ada569c36915a3 0x1ec38a4ab7909a)) (q (w 0x2b4c0be851095ab 0x2b5e056820695a7 0x12c1c54ad98296 0x14bc1d7851115b7) (w 0x1b044d1854c95bb 0x10a422a86870dc2 0x130423981490956 0x14cc1c48263109a)))) (q (q (q (w 0x96c3bd851706d2 0x154256fc77d09a6 0x213423984551126 0xe441318ae18efa) (w 0xec438a804b03a2 0x10a4288876b0726 0x2b82571cadf0a1a 0x2b961c482631346)) (q (w 0xea4573c0790e29 0x10a4571838b15ca 0x2b743c18adf0a1a 0x22a422a4ad395a6) (w 0x2b4e56987769153 0x96c56ec0310651 0x134c143830b0626 0x2b8e0e8855095bf))) (q (q (w 0x25d2569cad315bd 0x7442678473063e 0x20c38a84ad0ed6 0xec41d787770f06) (w 0x1df41c883890726 0x1ac0748a5a8763 0x2b7e07080d892eb 0x105c558804f0096)) (q (w 0x2b96437877d099e 0x1b8433986d11521 0x1e141f285a10dbe 0x2b941c98a090b4e) (w 0x12b43bd831f10de 0x14bc3be8417099e 0x1b7c444842095cb 0x1e142d083e51113)))))) (q (q (q (q (q (w 0x133c2d285a70b02 0x2ba618f84170efa 0x7842608acf0ad9 0xe6c50487150b4e) (w 0x96c3bd8ae90726 0x1ddc2978ae502f6 0x14bc2868511092a 0x11cc18f88a8959f)) (q (w 0x19f432c48a9899e 0x1684561857e8cb3 0x2b962c082111587 0x281428684291151) (w 0x25b4256841704da 0x2b3c3bb87830ee6 0x1dc414283b10ee6 0xec63be877515a6))) (q (q (w 0x16840fb85c50dd5 0x2b4e4d9857e959f 0x6da1d8c9c90761 0x194c11b845306f6) (w 0x1db42a583cb0ed6 0x17ec330817d0096 0x1b54370817f0d86 0xf942bc86d30da2)) (q (w 0x57428b82ab095a 0x1e1429787830a2a 0x1ddc24b850d0a66 0x1dda1bdc7750efa) (w 0x14bc511837b12da 0x22bc3b984970a1a 0x14541b4836d15b6 0xdee1d884970a1a)))) (q (q (q (w 0x11cc43c86a709e5 0x180a1d8c77d109a 0x3a452044538c42 0x180e2d485a48bf7) (w 0x194e38a81e10ad9 0x2af2353c5a70b49 0x1e1429787830a2e 0x1b6c2bf46c38a66)) (q (w 0x7ca55ec67b0cfa 0xc7c1d84ae9842a 0x13cc20584208763 0x2bb637385a095d7) (w 0x80c3b64aef8d56 0x2a7444b846895e3 0x1304268843301fe 0x14cc28a877b04b6))) (q (q (w 0xdee1bd84330a1a 0xe4c44bc2850711 0x295c0bd8ab2953b 0x15e436986d50dc6) (w 0x1e1428685150a2e 0x2bd65498a8495e7 0x108257bc9e5061d 0x1b8433986a315ea)) (q (w 0x1dbc43785a10dbe 0x1df442687790ea2 0x2bdc57ac771063e 0x2bee143830a95f3) (w 0x1db257ec0830721 0x213457c817b15ca 0xfa572c3e5081e 0x77c0e086f3024a))))) (q (q (q (q (w 0x11cc3c185310216 0xc7c21284f301c2 0x1a9452b8af70ee2 0x1b4c36a86e30cea) (w 0x2b9428885170af2 0xb342568af3092a 0xbac25d82e705c2 0xf94207884d0efa)) (q (w 0xdec13084b70f0a 0x11c45754ae58ef6 0x28240ef85690726 0xfe01f86f295e7) (w 0x1dd2572cae50eed 0xba41708ae507aa 0x2b963bd837b04c2 0xf944b6831f15d5))) (q (q (w 0x12ac0bf813e95f3 0x2b9421984d10a2a 0xdec13082e10976 0xd2457d437b8ef6) (w 0x12b457a84d315cb 0x2bcc0854af586f6 0x1082284c50902e2 0x70448986750726)) (q (w 0x42c36981df0daa 0x143c28b85310af2 0x134c3b8831f0a12 0x12b43bd85a3092a) (w 0x7c224ac84d06f6 0x4bc119821115a6 0x142c0bd84ab0eda 0x12541bd84ad02ba)))) (q (q (q (w 0x244e02681c28a13 0x8445784ad38aae 0x11c43294af38416 0x1094279839301d2) (w 0x1b5433a86a50842 0x1264579857f0da6 0x14242d28ad30a1e 0x12545728771063e)) (q (w 0x12ec3c283e515ea 0x12b416684b705ce 0x1256426840f06f6 0x80c2bf85811589) (w 0x52c255850b15e6 0x1e1426083e50292 0xd8c50485a30b4e 0x1dec24a826106be))) (q (q (w 0x2134207837b095a 0x26407088d2892b 0x199c33c83cd084a 0x1aa41d486ab0e2a) (w 0x2be42798aeb06e6 0x103c2698771063e 0x1e1430183e50f06 0xdec19584ad096e)) (q (w 0x12543c18473109a 0xdf2284c77d0eee 0xc7c13684f313da 0x7240338aca8ca7) (w 0x19e42a8837f084e 0x1aa435586c90cae 0x134c57d831509e6 0x1dcc4b686530ee2))))))) (q (q (q (q (q (q (w 0x98419d836506be 0x12543c184730a12 0xcac256877b109a 0x1ddc207877d06f6) (w 0x2dc063873286cb 0x1256070820b0132 0x982284c17b0b01 0x1dec17086538686)) (q (w 0x1dd21b2c36506f6 0xdec1b286798696 0x1a96052873286cb 0x1682354c4d315f5) (w 0x14240e146c9916a 0x11a4091856e916b 0x12ec08549ed88fe 0x12ee1b1853104c2))) (q (q (w 0x2b1623f811908d1 0x5c629881710a1d 0xd7c1b08a4f0b29 0x293e25b852d04c2) (w 0x19d421180e1007d 0xf942bc86d30daa 0x11a40928679081e 0x1e1423f82e705d6)) (q (w 0xd8c29684bb04c2 0xdec256877b0a2e 0xfe1b284d10866 0xfc565c0530a1d) (w 0xfe1bd83650866 0x1dda527c5a7149d 0x189c129403f807e 0x1afc1cb83950c4f)))) (q (q (q (w 0xaec140863b0ee6 0xf3426480210ee2 0x1b8c3308a570796 0xb3423386d50dc2) (w 0x11fc56286d30da2 0xd8c25d857904c2 0x121c3bc876f0a2e 0x1344219832b095a)) (q (w 0x1e141f2840f06ca 0x12ee3bd837b149e 0x12ec287805306f5 0x1ddc01f83650866) (w 0x15e201fc37b0cf2 0x180a25dc4f3132e 0x13443bd8261096e 0x119a01fc03f06ca))) (q (q (w 0xd0c01f43658506 0x2174237403f86f6 0x11c4279437b88ce 0x181c36a8ab88c07) (w 0x1692330c1f50c0f 0x2bf452b46798aaa 0x108433d867d0dd2 0x217620783e50da7)) (q (w 0x14b42c883df0da5 0xfc142885d0f0a 0x225c1c9840f109a 0x168c2698771063e) (w 0x217610881f08da7 0x265e2d3852d0b21 0x20428886790715 0xc5457b467982fa))))) (q (q (q (q (w 0x1b7c37086730842 0x103c42683e50b42 0x2b163538784949f 0xb0433c886f149e) (w 0x19e41c988608cf3 0x21bc1428afc8cf3 0x19ec33e86e90b42 0x103c42683e50842)) (q (w 0x225c1c98771063e 0x9843698679158a 0x2bc51c46798ef6 0x98433c86d38eea) (w 0x134c2d246798ef6 0x1dda562c897149f 0x15740e146798cf2 0xb044288afa8abb))) (q (q (w 0x43c5244ad389a6 0x19c4341843108b6 0xe5c1ca82530c56 0x1a243238421107a) (w 0x1b8436386ab0ce6 0x104436f86e50dce 0x295e52b831f04da 0x1dbc5698ae58ee2)) (q (w 0xb3424387790ea2 0x1df4426877b04c2 0xf943b984110ed6 0x1ddc3bd82610da6) (w 0x1dda369c67909ea 0x1aa43ba8a2315ca 0xf7c16f82e51216 0x1dac3698785132e)))) (q (q (q (w 0x13d43bc87510ede 0x1dec13082cd090e 0xfc33c8773109a 0x1422d46d38efa) (w 0x1a0c2f3843114be 0xe54129862b0ce2 0x191c21082fd072e 0x1b1c35586730d12)) (q (w 0x1b7c37286e70dc2 0x10443bc87510ede 0x2ad252fc31f04da 0x29742db84750ce2) (w 0xe0415a80030002 0x194441e82fd06fa 0x19f4370868d0c82 0x1044210867b0ce6))) (q (q (w 0x120a328c31f04da 0x1dc45a4ab5824e 0x19441cd871503c2 0x2b4c3b88a5f0b42) (w 0x13d43bc87510ede 0x1df442682cd090e 0xf943b98411034a 0x28e40588580916b)) (q (w 0x21342d0877b04c2 0x1dc452f87730822 0xf541ef82e50d52 0x13d445a87750586) (w 0x1dec13082cd090e 0x1df433c8773109a 0x1b4e3bb86d3034a 0x1dd43bb86510ee1)))))) (q (q (q (q (q (w 0xb9448583930d52 0x265c50483df05be 0x1b4c3c285a70a5a 0x13d43bc87510ede) (w 0x984166877d090e 0x19e43b9884d0ef6 0x295c3b54679807e 0x1b4e3bc87510ede)) (q (w 0x22d61c0890f0841 0x144451b81a100a9 0x1db40bf80ad00fe 0xe420d0c77b046e) (w 0x11541318389114e 0x1b943638689114f 0x128421481a10b42 0xfc3bd82610582))) (q (q (w 0x1ec1e141a189a6 0x1bca51bc3890722 0x20c1c583c31536 0x11cc20781a10ed6) (w 0x6863bb85710f06 0x4fc28881050a81 0x1dd451c80b3009e 0x134c16084a70342)) (q (w 0x15c43bd8261007e 0x18ae31582528343 0x178422a867104ce 0x149428680fd0852) (w 0x1a3443c85170a46 0x108433d867d0d96 0xf522f0c31f08e6 0xf7c1f287750586)))) (q (q (q (w 0x289c44b83930bc2 0x1dbc3bb81a10ee2 0xb343be87790ea2 0x1e0c426877b04c2) (w 0x75c38a41a18cf2 0x297e214850c94af 0x21e422a8a9b8a2e 0x1b8436386c10d12)) (q (w 0x2b9623986df0dca 0x143428a81950a81 0x94c2e585e895e7 0x9a413981ab0222) (w 0x168422a84570a46 0x1ba434688790aa2 0x108433d867d0d96 0x1dc416086a9062a))) (q (q (w 0x1dbc4b683e50bc2 0x11cc16687790ea2 0x1dcc20a877d0f06 0x10a442682610eee) (w 0x1dec33c857115e6 0x25b42f041ab8342 0x1aa43bb8771143e 0xb0c1ea83df05ca)) (q (w 0x1dbc0d081ab0eea 0xb343be87790ea2 0x1e0c426877b04c2 0x29ac2d241a18cf2) (w 0x2acc269848702fe 0x6ae34586ab0dce 0xb042508429114e 0x1dec130803f09a6))))) (q (q (q (q (w 0x12d22e5c777081e 0x145c36683b10d3a 0x10a4218850d0d02 0x13d43bc87510ede) (w 0x8e421343b1890e 0x1a1c37085a10ce6 0x2134572845515c2 0xc7c207877d08e6)) (q (w 0x8e4131886a8473 0x225c1c983c30762 0xb343bb85cb0ee2 0x11cc426877b04c2) (w 0x1e143be86790f06 0xb0c4e344b58342 0x9b41d882388b97 0x1df44b68ad30ee2))) (q (q (w 0x1dcc3ba8783059a 0x1ddc3bd87850b96 0x1e142e58775096a 0x19e43bd82610342) (w 0xec6439854a8343 0xe4c1d48ae70715 0x172e44485a0896b 0x39c46980a10e65)) (q (w 0x2b6a33cc37301c2 0x190441e467b875e 0x194433982ad0dc2 0x265c3c283e50842) (w 0x9b418f839306ce 0x168c26987711412 0x1de43a8876f0986 0xfc24384f50ef6)))) (q (q (q (w 0x1694374c52f0efa 0x21ae1e28a230ee6 0x1cca334c67d0cd1 0x2174073876d152a) (w 0x1884339860f084a 0x168436f86eb0dc2 0x22262d3878507ca 0xca2284c50910dd)) (q (w 0x288c35483151112 0xca64268777078a 0x9b441e82ad0da5 0x1db40bd83290ee2) (w 0x13d4253812f10ba 0xf940ae803f090e 0x1bac310860f0eee 0x168437386ab0c8e))) (q (q (w 0x1e143be87730a12 0xf14511884d0b4e 0x11542758a848653 0x10941cb83750642) (w 0x1b7c37086731482 0x168437286c70d12 0x1c5454082c68c1f 0xf2c30780e90de6)) (q (w 0x1b5433183290556 0xf9428485a10dc6 0x21ac2d38785109a 0x1d443b787770dd2) (w 0xf14511825b0ef2 0x10a433d877d0ee6 0x68429785110a1a 0x28241b383d48653))))))))) (q (q (q (q (q (q (q (q (w 0x1db2307c5a30936 0x4bc04c81ff159e 0x7fe0ae84a707ba 0x191e41e8aef0c8d) (w 0xaac162877104da 0x14bc288850903fe 0x213433d87730822 0xca43ba860f0eee)) (q (w 0x14443be803f0ef6 0x7fe0d0852f0a1a 0x2262194c4d30941 0x12cc328460f909a) (w 0x2814328c4cf07ca 0x25b4527877104da 0x1d443b78adb0ee6 0x1e0c24384f50ef2))) (q (q (w 0x1e141b4877d03fe 0x1df2331c1a10a66 0x183c3be467b956e 0x25b413688948c1f) (w 0x293c3b888970ee6 0x1df433185150852 0xda428b81ff0f06 0x220443c46638342)) (q (w 0x25b413686c7907a 0xb143b888970ee6 0x198c3ba83d50556 0x145c3be81ff0f06) (w 0x1ddc0d0836d06d2 0x288c4528a1e8cc7 0xda41b68663158a 0x12cc57546638342)))) (q (q (q (w 0x1dd41f285e10da7 0x126c1ea831f08e6 0x133c3bc87510ede 0x1ddc52787710b4a) (w 0x14343be81ff0f06 0xd9c2c887850726 0x1b5601f86630342 0x1e0c3bb896d0471)) (q (w 0x1dcc136850d0852 0x1b7e3be84d30ee2 0xf7c3bb896d1599 0x19cc36f877507aa) (w 0x9b422a86870dc2 0x1dc444b877308e6 0x1df426184d30936 0x143421481ff0f06))) (q (q (w 0xdc224dc6d50cc6 0x126c2d2466380c6 0x126c5278a268937 0x1aa456e83128937) (w 0x1bcc53f87148dab 0x108c1c0808700ce 0x1b8435586730cae 0x2b8422a86870d16)) (q (w 0x21e3be8473109a 0x126c343c5710b51 0xc54354468b83fe 0x1df413682388d53) (w 0x75c07488748473 0x98c1888715062a 0x168c04380311502 0x1df43bb86f30ee6))))) (q (q (q (q (w 0xf7c02283708d57 0x25b411c87710d56 0x143428884290eee 0x126c0ff87830342) (w 0xb1c25046ab8ee6 0x1dbc32887708dbf 0x194624387790ea2 0x108c53484950af9)) (q (w 0xf9433b86650dae 0x108415586a8892b 0x221c1f28677092a 0x1ddc4b686c30ca2) (w 0x14cc1b7836d0f0a 0x68427a86ab0a2e 0x1dcc3be81ff0f06 0x125630381f286df))) (q (q (w 0x1bcc11c8a810ee1 0x143421487770782 0x1dcc1b7839306d2 0x8e60ff87830342) (w 0xdbe3be884d1551 0x11cc2f0831f0da5 0x268c0eb8ad48bc3 0x98c0d5836e8ca3)) (q (w 0x213411c88970712 0x143421481ff0f06 0x68434587850a66 0x154443382428357) (w 0x1c5410581d701d2 0xe4c1b3886d0b32 0x1ddc23985090356 0x1a2c3c285330a22)))) (q (q (q (w 0x96c01f877b0472 0x1df40ff87830342 0x22a42b988948357 0x1b5211cc26d0bc2) (w 0xb141ef808704c6 0x1dbc11c8771114a 0x1df412d87790ea2 0x25b428684290b46)) (q (w 0x6ac3ba87730eee 0x7fc0d087830936 0x39c5504087909a 0x2f4136831f0e66) (w 0x22942cc82ab0ee2 0xfdc1b883d507ae 0xfc42680870f0a 0x1dcc3bb896d0efa))) (q (q (w 0x7fc0d081ab0eea 0x1ddc4b686c6810f 0x2294155877104da 0x21c28b836d07aa) (w 0x1df40ff87830342 0x21e3b981ab0eea 0xdbc41e89490d11 0x1ddc155877104da)) (q (w 0x14341ea88a50852 0x1dcc043836906ce 0x7fc3c181a10efa 0x225a043c1ab0eea) (w 0xd9c45740bd914a 0x6ac3ba8087112e 0x27220ffc5110342 0x1dd40ff8239858a)))))) (q (q (q (q (q (w 0xdb405e41ff8356 0x1dd404381ff06d2 0x1dd2043c1a10356 0x289c3bb840f0472) (w 0x16443c24087810e 0xf3205ec3df07ca 0x26c0d0c5a11486 0x7fe24f83128357)) (q (w 0x20f21b7c26d05f1 0x121450643f784da 0x5fc09f817d01fe 0x7e40a2813e8937) (w 0x1786238854a8a13 0x1a263c1836512da 0xe2224dc77b0935 0x14bc24d468b8502))) (q (q (w 0x10cc2868515126a 0x126e04384d1007e 0x11421080c91545 0x1b0434484b5009e) (w 0x20f432086e10ce6 0x1dec3c1837b04c6 0xd9225ac771063e 0x16942aa855315b6)) (q (w 0x14242868517096a 0xb8c3ba8a270a2a 0x98416182df0582 0xaac3bd87770936) (w 0x24d421984d10942 0x362043c03f010e 0x258c1be449b8132 0x1426225853c896b)))) (q (q (q (w 0x224229ec44b0a7d 0x112c2a0453f8896 0x12fe22484be8a83 0x120a320c841107d) (w 0x111c2424483888e 0x130622484c0890b 0x294a25ec4490979 0x3dc09a46898896)) (q (w 0x14a62218528826b 0xaf213cc24504f1 0x91c15d42bd848e 0xae612382b88577) (w 0x14aa23dc43f08f5 0x110c293452b8886 0x59e07c81668a4f 0xcda088c0f50221))) (q (q (w 0x92419a43378492 0x4ce07b8132866b 0x9da089c0f50225 0x91413a4277848a) (w 0x10be07d842e84eb 0x10c2216c0fb0859 0x1d44b0443181f6 0x1aa626d885a80eb)) (q (w 0x1b12355c40f14d1 0x3e40b446c3846a 0x1b161238a7082d3 0x296a363c2371261) (w 0x91c52446d38822 0x1b5e2098aa08dab 0x2972370c40f1581 0x104445a46e38492))))) (q (q (q (q (w 0x1b9e2078a6e8dcb 0x582374c39b12e9 0x16dc00041618492 0x16e62dc80008b6f) (w 0x22d7c5af0001 0x16cc00045b18b62 0x16ce2ed80fc8003 0x3f22edc5dd01f9)) (q (w 0x189412940fd8bbe 0x94e31482528bbb 0x175a2d0c6eb0b41 0x18842ec45d78cfa) (w 0x177e36686808bb3 0x1792310c6cd0c5d 0x1b342f545e58d9a 0x17b636785ec8bd7))) (q (q (w 0x17722d7c6cf0b5d 0x1afc2d845dd8d9e 0x176e35f85da8b63 0x2312c6bf0c4d) (w 0x1a8407e40018d42 0x94e350825281fb 0x18d22e9c6710ba5 0x19c431e46278ce2)) (q (w 0x16de33885b68c53 0x1752315c6710c55 0x184c2f445d58c26 0x17ce30985f28bd3) (w 0x10ba2dcc6130b71 0x92c216442f8496 0x10c61258430885b 0x10b2217c43d085d)))) (q (q (q (w 0x10f4218442d887a 0x10e622284388863 0x1a22309c4451321 0x3e40b0462f86c6) (w 0x18d6131830a82c3 0xdba31ec4d10b49 0x2ba21b7c4cb0566 0x8ec2a646718136)) (q (w 0x21f448886c10af6 0x21f44df467d9572 0x1a2610782428d03 0x286a350c2911435) (w 0x514118447788ee 0x8140a281408d7f 0x1b3e02886cd8412 0x268a375c87d0c29))) (q (q (w 0xafc57d48418386 0x217648282fe90b7 0x1452433c3611455 0x26a2435c50f06c6) (w 0x1692440caed0d2e 0x22263b8888789ae 0x22462ca814b097d 0x22063bf896b1101)) (q (w 0x9bc13282db0c45 0x123424983cb0036 0x1a5c33482fb05f2 0x1de457688c311ba) (w 0xacc26687510ede 0x2266471899a912b 0x297a364c6c909e5 0x10a44d448a78656))))))) (q (q (q (q (q (q (w 0x23bc3b848a98d2e 0x144245ac2ab0566 0x25260ae89318656 0x2586238810d08d9) (w 0x1dfc4b584af1585 0x264603e81c292eb 0x8c15c499b82fa 0x1db250fc48f140b)) (q (w 0x90c39982110156 0xd7450d4a2394a2 0x28ae1a48390944f 0x290e27e86b30c89) (w 0x90a524c26305f1 0xacc2e34a538c3e 0x19a434645c7895e 0x19c427d83cc94b7))) (q (q (w 0x13ec2be4a5d8afa 0xf1c524838889f7 0x5242604a498656 0x29a625084ab14bf) (w 0x13ca537c06b06fd 0x1692538c591095a 0x145c27e4a7f8986 0x1a3a550c429152b)) (q (w 0x1a5c32b4aa38c56 0x9b4215837d091a 0xe2a559c3330566 0x2b061eb8ab78092) (w 0x13ca561c4b31435 0x22442c84ac5895e 0x42a566c5391123 0x165425c8ad3832e)))) (q (q (q (w 0x14e4519856b0b22 0xaac1ea4ad58ef6 0x19241c182f90656 0x2b8647888c31202) (w 0x2972534c2c514d1 0x142252ec3e90136 0x2b962c88597033e 0xbec137801b0dc5)) (q (w 0xacc44a8493107a 0x1a5418f87510ef2 0x132446186491572 0xec01582fa8dc7) (w 0xb9c3bf86f30566 0x108405e82eb096e 0x1324461864911b6 0x1dec085403b863e))) (q (q (w 0xf7c55f859685d7 0x7240ae8840912b 0x13341598a449083 0xf2c1788420948b) (w 0x24044a088db06fa 0xbc64788ab91186 0x19d41be82f50841 0xbd633289411202)) (q (w 0xbdc210890f06f9 0xbc417a83cb05e6 0x9e6003827885e3 0xc7c26482fb107a) (w 0xbd628e8a8285e7 0x172a17bc8db0841 0xbc22e5c4c9063e 0x16e431b46658666))))) (q (q (q (q (w 0xbec1798019000e 0x2afe18f83cf107a 0x13f4574c32b10a5 0x1004201826095df) (w 0x26401580d695eb 0xcac13183cd05fa 0x107c03c8853071e 0xc7c33c8424883f)) (q (w 0x1284214850295f3 0x2bfe19583ca95fb 0x192446d841f0849 0x107e55c88c31282) (w 0xbcc41e844f09e5 0x1a5432486a3091a 0xacc55c88c310fa 0xe94256803f0efe))) (q (q (w 0xe4c2e542f38732 0x9e2581c7771603 0x177417d82f90c62 0x1c52582c3a50836) (w 0x3a41214b0781d2 0x2c2e33c87149613 0x172c212896d0752 0x362586c31f0f06)) (q (w 0xdfc0338b0f8142 0x1c5433c87730666 0x90a33cc42701d2 0x14740ea8501030a) (w 0x1074524862b1506 0x19e41c9896d074a 0xf8c1f083e70e66 0x1964324831f161a)))) (q (q (q (w 0x168430f88c311b6 0x1e0c26488f10d66 0x19e63bc876f0ea2 0x1ccc38a80f10de5) (w 0x109421383e70752 0xcac1c44a4981c2 0xf2c588c263161b 0x292433c4b13907a)) (q (w 0x132418f88c311b6 0x1341c446798f06 0x1bca58bc38f162b 0x3a45854b1981de) (w 0x98c03c838e9617 0x230c46d8af89637 0x25b426483a90e2a 0x9e417c4af98f06))) (q (q (w 0x1344431427985f6 0x2be657c85ca90c7 0xbfa58ec43315e5 0x1b542d583cf0032) (w 0x10c41c0845b0012 0xc5c31585f70d06 0x250432488db0842 0x2ae4461890113e6)) (q (w 0x9b4178832d11e2 0x1dfa58fc77d099e 0x9fc1598b2190c6 0x11c4239877d160a) (w 0x2bb432485c109e6 0xe6426482f31186 0xe942ee86310836 0xf841f1876f0ef2)))))) (q (q (q (q (q (w 0x1e406b42f3895a 0x2c9621984a09647 0xacc3bf8b2789a2 0x1de43be8b050556) (w 0xe641f083e30ede 0xf4404c8b229653 0xacc17d802b15d2 0x2ca423984f31076)) (q (w 0x192446d85c11492 0x2ae44618aed1282 0x106c1c983e50992 0x189434f83a90e2a) (w 0xf8c3b78779074a 0x25b43c082f307c2 0xbce57c87830cf2 0x1a7e2a8818d0a51))) (q (q (w 0x236c524cb0b084d 0xbcc264831f1186 0x14cc19d850c9647 0x1a7e34f854a9653) (w 0x2cae1be83c71079 0x1df421786e31641 0x1de431586830f02 0x1a7c238826d0ede)) (q (w 0x98c13282530d72 0x240443286491656 0x1de426488f11186 0xf841f283e30ede) (w 0x2be43c18b230ee6 0xe3a179c2f30cf2 0x14d4287467980f6 0x2c862828a368dc7)))) (q (q (q (w 0x2c8e16a82d105f1 0xbe400e80030b71 0xcdc1be4b2d85fa 0x9945968380965f) (w 0xfd4336866f0c4a 0x2cc605280d68cdf 0xe0419b8b2d0c9d 0xc6c132833786fa)) (q (w 0x3840158b309667 0xa241294b3180ce 0x2cbc195864d010e 0x1e043b7877906fa) (w 0x98419f80868c9b 0x272c1eb4b2f8ef6 0x13fc0c18a82966b 0x11e43158683085a))) (q (q (w 0x1acc28c8a3f0a96 0x152a59bc8f110ca 0x218a59cc4f30ae6 0x2cdc3c0864d04c6) (w 0x1d443b78779090e 0x2cde3be88f11202 0x4ca59dc241147d 0x123c15b8a831166)) (q (w 0x12bc59d842f1102 0x1d443bc8b370efe 0x132455c89110d2a 0x18ac2f784730d06) (w 0x2ce423884790c4a 0x1dbc3bc83ef07d6 0x2bb42e088f110ca 0x132446188db084e))))) (q (q (q (q (w 0x39c3374b37863e 0x19be3a8876f0ef2 0xf5a59cc22b05d5 0xdfc1958b3b8152) (w 0xb4439982fb1662 0x1dd433783df07e2 0x109c32488f11202 0xc7c26488c311b6)) (q (w 0x1e0c3b9896d166e 0x19b41fa466f85e6 0xcac28643f58c4a 0x2bc1ec466d86fe) (w 0xbec59ec2ab166f 0xd4c399837f1662 0x236c213866f07da 0x23c446189010c92))) (q (q (w 0x1dcc4b684c9063e 0x19be1ef82f30eea 0x2ada598c33509f9 0xf541eb82c310da) (w 0xd1c1ea4ab78ef6 0xbe400e82bc967f 0xd1459d42bd85fa 0x2d061f9873307be)) (q (w 0x236c337831f1491 0x2ada524c4c91186 0x13343bf8b43868e 0x2c141558b3e968b) (w 0xe841b9876f0ef2 0xf7c1d48715168a 0xcac55b4b3f87de 0x1dfc54181830a02)))) (q (q (q (w 0x2cfc239842b0a9a 0x1acc43286491662 0x192c5a288f11186 0xfbc28c862b0bee) (w 0x1dd43a8876f0ef2 0xe841d2837307be 0x1c5255bc3a90e2a 0xf7c3ba83a91686)) (q (w 0x1de459e8b04967f 0xe841b983df0ede 0x4ca582c8c30c92 0x14042f68a8302c6) (w 0x151431886270036 0xbec13c84910656 0xb6c1688a4d09e6 0x2cfc3bf8b05059a))) (q (q (w 0xdcc17787510ef2 0x23c4359841b074a 0x230c3248ab90d2a 0x29242648aed0b82) (w 0x1dd41ef866f0f06 0xb6c455401b85e6 0x11cc455c4f30bdb 0x1dbc3bc8487160b)) (q (w 0xb442464b3f8f06 0xbd459842db85b6 0xb6c31585f70c96 0x6c59f877f0856) (w 0x2bb435986950b82 0x2adc26488f11572 0xdcc3a8876f0ef2 0xe841d282f30cde)))))))) (q (q (q (q (q (q (q (w 0x6e3c18a490836 0x1e0255bc3451581 0x29241c98ab70036 0xbcc3ba83df0cde) (w 0xbce2dd86908037 0x108a337c2c3165d 0x95c0434a49919a 0xe22560c77b163a)) (q (w 0x21c13f88630546 0x6e00d8af8967f 0x142257cc519134d 0x9542604509832a) (w 0x2c94255803f0292 0x11a25a1c4d10866 0x8125a2c46f0536 0x1b5a2c6c5110b1a))) (q (q (w 0xaac1fb46d7863e 0x2d260558204968f 0x1b7a5a5c19f0a81 0x2c962198b2505be) (w 0x2d3629a81750a1d 0x70a5a7c05107b1 0x2d4e0248b51809e 0x15f429285231585)) (q (w 0xaac57f4b558afe 0xdf257fcb431582 0xcac1be4b5784da 0x1b3e02986ce96b3) (w 0x1dfa5adc20b0af9 0x218c3be4b5d895e 0x2d8625984f296bf 0xa5c58b4b638632)))) (q (q (q (w 0x2d9e13f8b1696cb 0xbd25b4c32b0a01 0xb241ec42f58c56 0x702526ca4d00a2) (w 0x89c1754b6b82f6 0x222c4e1824296db 0x6e00d87769387 0x14a45b7c5bb0d79)) (q (w 0x24ee46d893a96e3 0xac1f986a501ad 0x236c03382fd084a 0x2bb44618ae111ba) (w 0x13ca352c4cf04da 0xcac27e857308f6 0x1a3c35283d7085a 0x18ac07580a50bbe))) (q (q (w 0xfbc38a87330bee 0xe6c1ca839707e6 0x170446d8427084a 0x23c457688c30d66) (w 0x1dbc3bc84c9063e 0x121c3bb801b0a86 0x35a347c7810f0a 0xaac17d802b009a)) (q (w 0x1ccc05283d707b2 0x2bb446e80e101ce 0x1a3c352c4c9063e 0x24ec461468f8eee) (w 0x98249dc4c9063e 0x246a1fec3fd07f2 0x3840738733014a 0x12ac1748a5e95c3))))) (q (q (q (q (w 0x2b8438a4a5f8942 0xf7c49d85cb0736 0x4d2347c7770d1e 0xf5a49dc5db0bde) (w 0x1ccc0528ae1868e 0x230c46d842507e6 0x1a943c284c9063e 0x2dd6446842496e7)) (q (w 0x2de62648b77863e 0x1a3c3b98b7307be 0x1fc06c4b738eee 0x2bc070877316f7) (w 0x18f2347c68f16e6 0x2df600d8b738b4e 0x2dfe15e86390bed 0xfdc1cb826d05a2))) (q (q (w 0x2e061ab831f099e 0x2e043b980af15c1 0x236c18f8425084e 0x133c57688c311ba) (w 0x1dbc3bc8b7d0efa 0x1dd435284870eea 0x2de60738b788d4b 0x236c18f80e70849)) (q (w 0x2de43994b7d9186 0x1a3c35283df07fe 0x11ea347c7750eee 0x3b437946a59546) (w 0x2de605280d91547 0x2e0e05280ed1669 0xfcc10a8abd0849 0x1dcc1cd8714957b)))) (q (q (q (w 0x2e1606c807f00e2 0x2945bc804d07ad 0xcac15589c096f3 0x37a4e0c3d707b2) (w 0xbec0158b87809a 0x13341eb83d90556 0x2bb446e80af0eea 0x27025c4c775099a)) (q (w 0x2ae43598695015e 0x2e224e0c42b11e2 0x2ab25c4c77f063e 0x2e243bb4b8b814a) (w 0x12bc5484b898d1e 0x2ae4461891111b6 0xf7c18f877f099a 0xe4c2b54a918f0a))) (q (q (w 0xf7c5644b8d8392 0x1ccc07388c311b6 0x13345c48a9107fe 0x1dd43bb868f0efe) (w 0x22c61af88b08d1f 0x2a461d983af04c1 0x10825c4c47d08cd 0x1db25c7c3eb072a)) (q (w 0xa641b24b9182ca 0xee41304b9388ce 0x2a2450d4b958776 0x1d443b787791526) (w 0xd9c17288469513 0x2a865508566908f 0xbaa5cbc19705d5 0x159c2b7853b03ca)))))) (q (q (q (q (q (w 0xe5c38a88ab08e2 0x109421383570736 0x169c2b8876f0ef2 0x2e6e10882429733) (w 0x2e7627982950d49 0x4cc290816309fd 0x1d443bc85f30b76 0xfac28f8578973f)) (q (w 0x2a4c2478b9f0c5a 0x220425782b7055e 0x1a8c215876f0ef2 0x23c4359887d0da2) (w 0x1dfc2668ab90d2a 0x287650e8242855f 0x169c238855914e1 0x14ec0ed856894e3))) (q (q (w 0xd4c3164b9f8b4e 0x2e8e1618a749743 0x77c38a86e90ed5 0xa401c46e983ca) (w 0x1ba637482ea974b 0x10da5d3c98705d5 0xa845004ba989a2 0x13bc2bf4bab84ae)) (q (w 0x16cc2f58132975b 0x2ebe25786028267 0x2ec647886b309f9 0x2e125d9c47108cd) (w 0x19a458c83cd0132 0xe6c38a84c91186 0xf943c083330cca 0x2c663bb868f0f0a)))) (q (q (q (w 0x2dd25dac179038d 0x1dcc264831f1616 0x1a3c3c283e51632 0x2cb41c14b198eee) (w 0x1d4436a826f063e 0x1de4156862d0666 0x67c29e4bb78ede 0x12e411685969773)) (q (w 0x159c2168a949777 0x22ac31584710d06 0x2e6420e8b2b04ca 0xf841f387331776) (w 0x1dbc3bc83df07c6 0x11342d38571090e 0x99618f84c90666 0xf2c1cb8395176d))) (q (q (w 0x19a435982650cca 0x19cc35186490cb2 0x132443e88c311e2 0x1e04347801b0666) (w 0x2ce2132cb190eee 0x2ce62d385951466 0x98430a84b71439 0x11b4074827f10fa)) (q (w 0x7240f281230e2a 0x14ec175847f0ade 0x2b543998bbb1672 0x169c3bd83df07ce) (w 0x107c38a4a1d89a2 0x109407085cb01d2 0x132450e887d0ce6 0x6c34782650ee6))))) (q (q (q (q (w 0x9963bb8b19063e 0x15bc5cf81df05d5 0x12b425c84f308e2 0x2cb4316441f8b4e) (w 0xdf41c1841b072e 0x1dbc3bc833304da 0xf841f184cf0ea2 0x6144da84fe943b)) (q (w 0x1c5407482431506 0x11c42b781c903ca 0x2a4c279876b0c56 0x1dbc3bc84ad083e) (w 0x7d220fc5a70ea2 0xad41e485eb026a 0x99c41d883d0d3a 0x15bc23888ab09e6))) (q (q (w 0x1dbc3bc82430392 0xc7c1f083e3099e 0x79400780968bd7 0x3a438a86f300f2) (w 0x1db410585eb01c2 0xc7c20f88950b2e 0x2ce428b853b05d6 0x1ccc5dd8a1d0ee6)) (q (w 0xf7c1f183e107ce 0x169c2b88777090e 0x1a8c30a8b190036 0x230c32c864910fa) (w 0x23a447886b311be 0x133c3c0868f1572 0x2cb204bc2650efa 0xe54156862d063e)))) (q (q (q (w 0x19941e58383072e 0x1dbc3bc833304da 0x19a432c86490ea2 0x133c3c0868f1186) (w 0x17ae29d82ea883f 0x14ec17581e5160d 0x13cc23885670ade 0x19962d384ad0972)) (q (w 0xc7c3398b0b0849 0x21f404b841f0ee6 0x1ddc132877d099e 0x1c54035876a812f) (w 0x267a132c1df03ca 0x13dc25d441f81c2 0x1334440831f095e 0x1a3c1f28a450566))) (q (q (w 0x12ee238877f0f02 0x1b442b38517134d 0x1dfc266801b10fa 0x1e1425d868f07ca) (w 0x191a34ec0970eee 0xabc3be846704c6 0x1e1425d869d0b46 0xacc26684390f02)) (q (w 0x1ddc34780970efe 0x8ac11682ea855f 0xf9c39985970977 0x2afa323c5a707be) (w 0x29142e58333051a 0x20f427984ad0c8e 0x1dbc226847f063e 0x1ddc159801b0ea2))))))) (q (q (q (q (w 0x21f43518471055e 0x133446186690c92 0x1e0434780970efe 0x1db409885b88d3b) (w 0xf8c1f088950c5a 0x124c3a8876f0ef2 0x291241dc48d095a 0x99c3b9883b161a)) (q (w 0x1154131826d04e2 0x1a5434e877d0856 0x1e044788ab913e6 0x25c3bf82b3099a) (w 0xabc2d387770d1e 0x1a92138c4710036 0xc7c41e84f3051e 0x150c3b78779095a))) (q (q (w 0x48c235469d889a 0x1a7441e82630c8e 0xf841f185a70ade 0x78458487148c8f) (w 0x13fc0f681650ed6 0x159c2b785170392 0x124c25688950eda 0x191c3be842b091a)) (q (w 0x1a8c32486b30d2a 0x230c4788ab90c2a 0x133421c878110fa 0x1a3c04b877f0566) (w 0x6c15785a70eee 0x2c4c3b9427184e2 0x291432486690666 0xacc26687811186)))) (q (q (q (w 0x1ddc34780970efe 0x13ac246409784e2 0xf94580809684e3 0x12ec2ca42af8d1e) (w 0x191e1ef83e70e66 0xf7c1f38bbb0e65 0x108c47283ce8d3b 0xabc5b987849157)) (q (w 0x2b7c213499f8036 0xf440338099063e 0xe4c3b9833306fe 0x196443e8673012e) (w 0x1dfc26688c30cd2 0x269e3c0868f133e 0xc7c4dac0e9084d 0x269c1db8715143b))) (w 0x1dfc266887d0ce6 0x6c04b8393133e 0x133f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(11,109412682498185),(13,1116988371408379966),(29,2854839791712855948101773873193395277454237758),(31,1094505017351143598),(43,3689727145700193665045),(55,9482765999298917818474),(58,14430150809),(66,12483739711),(67,1094503916161794222),(75,8929197004858755506238),(94,77380255529389413523759195),(101,14631485535),(126,220458792681506),(136,161631833481222),(137,161635054706694),(153,3689610052110486093834),(154,163834346430474),(173,8781690611216728539278),(176,284756435391235138336974102579),(179,1378133375436881971),(180,513465336725930035),(181,4206308040657842102306),(183,101167352160406),(184,1121529913046130869),(204,537329452481481841116341010582),(208,33248928441669358700707866),(213,272375221794155386476199108637),(255,71939757259216007539810446),(284,129207314825423),(297,14794739153262386675778),(306,9187311810307273973783),(312,109411845440763047478698058),(314,12027664488512367419398),(315,12027736546106405347334),(316,55501881161928667857851224503502848072),(334,109413823348873),(338,119308287082633),(343,73146432116626002037825598),(348,12175256455500821782538),(349,12175328513094859710474),(350,55501962291568291390370549320192196678),(365,13355938164155175641165),(373,98967724851368),(374,71939498959765728715653262),(376,1967626492090249237537052034719806),(377,198468560125986),(378,2454461274771351941361429457158178),(379,15827743316089871466576),(386,3481959),(404,1062978719843999946),(410,1522266157846528083),(411,255945292821161923365500848101129107824864879958310946),(434,71939646596776410226475208),(439,826976288808761382545797021775),(445,74962182506742967994745030),(472,1589837196700745816),(506,2515266406971510306941989988876316),(507,12322888965331752706122),(510,1026942225773822109),(516,138553297944732),(517,3023201),(527,1441255795412418616),(534,194620672491619),(535,194621209362531),(536,194621209395299),(538,15705358563),(539,16242229475),(540,16242262243),(553,3547447),(571,2454431560583631633390943951290402),(573,1621361843598311496),(577,128108541313192),(578,136355079848104),(586,33248928306544325905760282),(589,10738647067),(594,8670987641972487217325),(602,33248928423652761168035902),(605,1139514621251879069),(606,138554371817676),(607,130307833036972),(608,138554371571884),(637,114852565067372739238002739),(643,9482666894264565645481),(644,1117027414004367539),(659,13724918087124272185396),(660,13724936101522781667380),(661,13724936103172250435636),(670,1135041812513849524),(671,1135043461982617785),(672,1135043461982617780),(686,9187582049925356470422),(704,12483674175),(710,76473524203656097062863002),(720,237501894344766),(725,1751936541212622854),(726,8781686124661679145102),(727,1769950939722104838),(728,1787965338231586822),(729,213311967100962),(730,963869287847886934),(731,1823994135250550790),(732,1842008533760032774),(733,224856839192610),(734,8043712770668483002454),(735,15532437764030356406310),(736,3481969),(737,2810167),(738,3547451),(739,309517352055422027111600873532),(741,3579091739248066945086),(742,12987007780782785364000),(745,3318043),(746,3350811),(747,3514653),(748,3547421),(749,218259769425954),(750,14499591248083033849922),(751,3187043),(752,1693481561117065304),(753,247613398103517356857225396245),(754,3186983),(756,3350823),(757,9335174032306101125288),(758,307042076882518961542083969090),(761,3350827),(762,3186995),(763,14315123807345938333762),(764,3383607),(765,33249039131141550371225625),(766,10402652218),(769,1657452763359838288),(770,3383611),(771,173180464119870),(775,69519654639778161364762686),(777,16040878255),(783,3547457),(784,3187015),(785,247613398103517356855681695750),(786,14647165200672710262850),(787,3318087),(788,3318091),(789,14942313105852063088706),(790,15052993570294320398402),(791,136355885244595),(793,118209782169742),(794,1071971074416656455),(796,3187019),(798,17181794535),(800,15436210287),(803,633901773675000152714562478171),(804,3514703),(805,3187027),(806,465545327549641549699088304010208299548742),(808,968369587530702905),(809,1094500067938238664),(810,12654903335411828588576),(812,3514711),(816,33248928306544325905694746),(817,73752592536779443454320793),(818,500937685993894962102816890337133280755745),(820,3514715),(822,846824740312332085432238661654),(823,8966176086145422131374),(824,94905288935628472513347613),(828,972895730301067417),(829,69519654639768265759965246),(830,309521584107528491697550639166),(832,36574064790961193207971896),(835,17249009789),(836,11806195462790361382941),(837,1040450275608510671),(839,8929007809693672398910),(841,3383659),(842,3416427),(843,3481963),(846,633901773342958762136569618523),(847,931043344219167655751412547668),(848,247614909555980318217855205410),(850,297137347494842347175700660290),(851,16980582638),(852,932357836364963985),(853,12765709902292852490266),(855,3121523),(856,3416435),(857,3449203),(863,1135011022027186332),(865,1396182408629731366),(866,32039412254177977467748358),(867,18136064257745605194104854),(868,4058770142156770902078),(870,1053945129088696474),(871,128657021952174),(873,29319698144468883111936022),(874,247615514018881117783834509318),(875,33249039104112804841963552),(879,71939794188743398680805580),(880,37782990583552575351013408),(881,1139544311555596466),(882,29319845722928921377816598),(883,29319845736440270149648410),(884,41375974060293190865166422528324403270),(885,176478999003198),(1052,1094495120471548102),(1053,33069329384391758708348538049668048641037345292294),(1054,1504255607157899334),(1055,15436726383),(1056,783708806655189043),(1057,1612349146718330947),(1058,1612349146718330915),(1059,125359158403281),(1060,1071970524325290126),(1061,1026937277300465809),(1062,15436464239),(1063,3383655),(1064,114912858316974),(1065,118761685926041),(1066,136354877743200),(1067,1117019161626460249),(1068,8486186887577254764633),(1069,589328980015106640997672132808),(1070,103669447739032468481163278),(1071,684626316318482521),(1072,14497276114),(1073,1094503917638443206),(1074,3449209),(1075,133605831188693),(1076,129204092665919),(1077,133605831123122),(1078,1026940026482163865),(1079,12215238719),(1080,13577299093589848760399),(1081,3088737),(1082,299612622926008835875686055961),(1083,299616551934922587820161171488),(1084,1693419988130259032),(1085,133605831139506),(1086,227056533880894),(1087,207265324580926),(1088,70728580477397293444186174),(1089,14430126278),(1090,15680227915243555700774),(1091,17181761743),(1092,140752991928398),(1093,36574286183415275114184760),(1094,194071185047614),(1095,33249039131139350811099168),(1096,9445872510601139028172),(1097,3088743),(1098,633901773379910797628900352091),(1099,8486475169637500305608),(1100,1562817797355700284),(1101,101167352135833),(1102,16308994235),(1103,4464634540025644253246),(1104,1855549574715605048),(1105,299612924825278217823925354518),(1106,1058466873409683663),(1107,134156726853715),(1108,1914154644591697994),(1109,240188780772735502628161847322),(1110,8781708627814261244046),(1111,120960977617075),(1112,1026940026213769419),(1113,14020088512500382261301),(1114,69823399119540917132550219),(1115,118211527385238),(1116,1094478076094898346),(1117,8966158066798841749654),(1118,14765744338),(1119,10738704526),(1120,2629947),(1121,235302871089214),(1122,33248928306542126614069270),(1123,1310862),(1124,7490080713748104462364),(1125,8781695141208057634991),(1126,3121505),(1127,118208238657678),(1128,118208238665881),(1129,783714306428706902),(1130,963866537121988686),(1131,113811198836890),(1132,1855549573910167608),(1133,3514721),(1134,3481935),(1135,3449143),(1136,37783211921947516931080224),(1137,3383643),(1138,2892123),(1139,2842939),(1140,3416379),(1141,851266649558089786),(1142,1020140275153006285306267926560),(1143,1040449725382910154),(1144,230904824578110),(1145,1139531116141191322),(1146,119861130412127),(1147,14362984543),(1148,14362468447),(1149,117658146824271),(1150,2629943),(1151,140754468774108),(1152,3449175),(1153,3383639),(1154,2810191),(1155,1117010367546572857),(1156,1040432131183337622),(1157,1139536064883155144),(1158,1117010367546597430),(1159,2892119),(1160,3416445),(1161,116010826260658),(1162,136351656443961),(1163,140754468774076),(1164,1135006073687965820),(1165,10738679961),(1166,12550668441),(1167,9445872513350522044600),(1168,133606032556210),(1169,16309330098),(1170,1071985916481233062),(1171,8781713157803979792559),(1172,12214599743),(1173,113811198787734),(1174,17181565103),(1175,4908580827311811114666230200713238),(1176,134156727500883),(1177,1139547611231699122),(1178,1094504467595583658),(1179,14698152086),(1180,1071983717189542030),(1181,3911160132179350274058),(1182,3383631),(1183,2892111),(1184,3416411),(1185,2842967),(1186,12654889823513367691290),(1187,1094503917571162290),(1188,134156726722611),(1189,1044962120432017583),(1190,8929260079443331440723),(1191,138548934582331),(1192,1035930179346415677),(1193,1089973374874959933),(1194,138550143320125),(1195,13208413752811003101222),(1196,1035945575864721494),(1197,1053905541636317280),(1198,16309330130),(1199,118761685950614),(1200,1071983718195601447),(1201,188573626908734),(1202,140754200338616),(1203,102816686727318),(1204,102816686727321),(1205,15704899695),(1206,1117010367009792089),(1207,1135026963334561885),(1208,1071985917487980717),(1209,14295900304),(1210,70728580477395094286614588),(1211,3383667),(1212,86321998798998),(1213,118208037339289),(1214,103366643867802),(1215,1711436585058926652),(1216,309517654766519300482801418300),(1217,103366643761203),(1218,1418700409988120632),(1219,102816753819802),(1220,3121529),(1221,1071959527396843662),(1222,284754923200821343185275166746),(1223,14631419999),(1224,12349530290),(1225,247607957310063223078268256262),(1226,13872496542212319518776),(1227,1139547611231781084),(1228,117658549952598),(1229,16308961463),(1230,1135028616293875868),(1231,599232800900110636383143018558),(1232,136349642858551),(1233,100067236061241),(1234,120960977617083),(1236,1630371791766306890),(1237,1711436585662906427),(1238,94904920018759747295854618),(1239,963853888912826423),(1240,1117005962520502327),(1241,3121467),(1242,12986944728738332016665),(1243,11745222752),(1244,120410953302203),(1245,129206979223647),(1246,113261442883662),(1247,1855549573843058744),(1248,42540427859506842022976898229468905534),(1249,435603970086660710456275354343698753585184),(1250,13651108582383788974135),(1251,9335079442422691348680),(1252,14698561738),(1253,14161281178),(1254,18740564065547416412356630),(1255,1153060607593250933),(1256,76472970801338835457925319),(1257,267427390867306544109615136794),(1258,1071960626908471438),(1259,94904919870141509616984090),(1260,119858445164639),(1261,62870083174197565844455560),(1262,109412029921715683303440426),(1263,1153060607593250925),(1264,15975159623998677336106),(1265,126458467762271),(1266,13892960399),(1267,1695887),(1268,2028463814962558657141726528421898),(1269,136349844701274),(1270,77380440005868694613459113),(1271,972895730905194646),(1272,1094495120404332698),(1273,3449191),(1274,9482666903612025290894),(1275,1040449725315760270),(1276,1026942225639637192),(1277,114363102478511),(1278,100616455241779),(1279,1116994424494465176),(1280,633901471628318969762189869268),(1281,851282596168302748),(1282,12175256455500821782571),(1283,13872496542762007986201),(1284,77380440032889742756085960),(1285,15680227917992938782762),(1286,71939646596776408078729384),(1287,113813011087535),(1288,126456253759655),(1289,8486326530506415726742),(1290,1035928531555958934),(1291,1094477526070509718),(1292,1094477526070542490),(1293,30226244885683271100694562),(1294,12986944728738332008473),(1295,60154260276816101888095061556719091787),(1296,8043744272225300602907),(1297,792347820251432341199559000096),(1298,100067236315193),(1299,289708195769706060924267692066),(1300,1094495120471548054),(1301,133605092802710),(1302,1094498968963555482),(1303,1058466322915647686),(1304,9445854496201354322089),(1305,1153058410180837545),(1306,77380255308713031782604891),(1307,74961333870937287085834423),(1308,120410617782426),(1309,1094498968359362743),(1310,133056142303399),(1311,309521584070634995852476137528),(1312,33249039131141550371225632),(1313,1508769654561849426),(1314,32342234076958386819817534),(1315,37782990583552574948458558),(1316,14056855885013754511392),(1317,1099011915513651410),(1318,1053963273782280396),(1319,17181794511),(1320,11806479191216153165853),(1321,1950092727538876448),(1322,120409141239986),(1323,95667713155129),(1324,8670992152169519997106),(1325,2941275),(1326,517286693199630297392364062807907637878813),(1327,9298230999068712870090),(1328,134702725243050),(1329,141295566651488),(1330,10537279630),(1331,1040449725517127830),(1332,76171108344370895697600716),(1333,77682819057231393572929642),(1334,113811198918798),(1335,103366625961301253300871193),(1336,911200342659658516002432204880),(1337,1693419987324829721),(1338,9335124487216131842250),(1339,9482765993800218829005),(1340,1071971074416623761),(1341,1071971074416189511),(1342,84122707042446),(1343,2097263),(1344,13892788369),(1345,222108060123170),(1346,68457777351548898939083333834094690338),(1347,1099011914909311159),(1348,34714767659324457821126503750359917959325371957280),(1349,14429667470),(1350,14698602638),(1351,11806443162419402809376),(1352,1121521666105204940),(1353,13577299093589781651529),(1354,1666466560019808338),(1355,120407261945998),(1356,120407060521102),(1357,133604756594787),(1358,8486470663288825380953),(1359,133604756594739),(1360,916153009511160248322505990226),(1361,11678261405),(1362,62480003950570510207043353807260409878),(1363,299612622815301353684894941206),(1364,13208413752811003330630),(1365,1396146674501828630),(1366,95667981393953),(1367,106389051217824415813804064),(1368,33249039131139350743990304),(1369,19109883771891958408508358980631453775),(1370,1049465172316979367),(1371,1094495670428696791),(1372,228705801322558),(1373,309518258860476208074383949853),(1374,309517654397566396361548759069),(1376,76171477315286115515252910),(1377,309517956739656724067249455138),(1378,13577366648683972329552),(1379,37783212003037601273184318),(1380,12986944728738600443936),(1381,134156727894227),(1382,77380587629362529055711436),(1383,33248928306543775545901082),(1384,118761685926071),(1385,1026924631305846952),(1386,633901773859742341624216854702),(1387,12617998506),(1388,130304678666410),(1389,118761685926067),(1390,941366135265755279),(1391,10335993889),(1392,120960977658010),(1393,13872496536165005320217),(1394,77380587624863328548651220),(1395,118209178165272),(1396,118761685459027),(1397,272379453477272923644187312208),(1398,233103847833662),(1399,111833608276151081496371298),(1400,846774598158860346),(1401,76171477315282266889027794),(1402,1139536064882999453),(1403,1071971074416656558),(1404,14020088512500852416604),(1405,71939572733229025648525512),(1406,916147568865370133622979969074),(1407,57494222599009442124136836958010441819),(1409,8006670606008329035838),(1410,4103505916690432207298126115512691330491416642),(1411,95667712958497),(1412,11806353090426855424025),(1413,118209177722913),(1414,118761685827667),(1415,10738704534),(1416,118761684885575),(1417,57495885677360311474191558061884825674),(1418,118761685827735),(1419,14497276102),(1421,118761685459015),(1422,623996742166823858302160109778),(1423,11550933895322546395350033814970417237414776665387917646479394),(1424,5030644245775483433262286930231479),(1425,100949364644907249755070534),(1426,601710798886883559748635672782),(1427,1094504467595583690),(1428,1139544311555875029),(1429,56831271384801554034188340985368010822),(1430,67963555881686665011508213253602033687),(1431,8966176086145489240238),(1432,916177787583101432530488442964),(1433,255945292821161923864042481110949666140391914426875938),(1434,120960977207450),(1435,14765744330),(1436,626472924513675448412299165853),(1437,120960977617053),(1438,14765744203),(1439,8966176092743297286318),(1440,73450324183862592932683869),(1441,9298253517067185111214),(1442,1071983720075436198),(1443,12323339328593695793231),(1444,986391685037965469),(1445,1135043461982617789),(1446,1139544311555645621),(1447,120960977625290),(1448,101167351947414),(1449,12349530267),(1450,7707625170971151912696707281289250),(1451,103366958029716727928602703),(1452,12618523257621661278278),(1453,1711471770639171676),(1454,128654538416237),(1455,8966176093291911954534),(1456,13577366648683770806349),(1457,13577366648683770798157),(1458,118761685917897),(1459,127008090284233),(1460,1666447868389384242),(1461,1094477526137757862),(1462,9334903784443024359592),(1463,205065629892642),(1464,37481017459632091190165538),(1465,139104932946151),(1466,33249039131141549834354720),(1467,33249039131141549767245856),(1468,120960977322141),(1469,14429716634),(1470,33249039131141549767245853),(1471,30510073364564858432969282645061969920210143592514),(1472,3724368744994027469424911262669225794040619074),(1473,120960977182865),(1474,783714306428248153),(1475,14161232014),(1476,9187550532427432140998),(1477,986383986308423713),(1478,1153058410179797049),(1479,106390084249006641502658640),(1480,837765195920498739),(1481,71939646596776410427867342),(1482,1121521666105114777),(1483,851282046076944552),(1484,275402448356743908844728495969655666670363178240180256),(1485,11806479191216354689056),(1486,500915584758890674237648517873380423729218),(1488,123314123368387317909225538),(1489,9335124487216131956941),(1490,62871669666247698128421000),(1491,6899915545167491563674),(1492,133056947904739),(1493,633901471628318967562361249993),(1494,1711436584052203580),(1495,13577853045690266902608),(1496,35063092015411040652771390),(1497,1071983720075411561),(1498,102816619479190),(1500,1135041812513849533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267c159863d0efd 0xabc3c285a70d1e 0x172a157c7770036 0xccc5ab499f87ca) (w 0x19cc50e8776934f 0x1dcc1db871510fa 0x133c4618659134e 0x1a3c1c982af0efa)) (q (w 0x25e04b801b0f02 0xabe2678963134d 0xa645c98385010d 0xe16431843309a2) (w 0x28322aec55d0a1d 0x19bc5a1468f93da 0xd2c28a466f88fa 0xfc592899692c7))) (q (q (w 0x265a4f6c4d108fa 0x28763bd803f1216 0x2afe49e88e31625 0x2ab2580c4ad0b25) (w 0x93c23d4aad8976 0xb841ea424f8a4e 0xfec4cb4b1385d2 0xd145898a9087f7)) (q (w 0x39c46d84269633 0xc7c53887330d5a 0x1ab61c9847f0976 0x26d2538c2e504c1) (w 0x26d60f087150736 0x1dda5abc17b0409 0x2c7a4cfc393133e 0x121c04383850512)))) (q (q (q (w 0xbbc3a8876f0ef2 0xbc4195809709ea 0x172a178c3930eee 0x1dd41c987771682) (w 0xaf258fc097133e 0x10c43418629063e 0x195c46e830508aa 0x2c9c3be826d06fa)) (q (w 0x2cbc19582cd0586 0x13d42438087007e 0xc7c562403f8eea 0x9b45ac850c958b) (w 0x2b125a0c77d086a 0xfc3bf887d0d46 0x1ddc23882a30992 0x1dcc04b899f0726))) (q (q (w 0xfac19b403f963e 0x230c2e586490cb2 0x2e4e18f826d099e 0x1ddc27a87510ede) (w 0xe143be899f0726 0x1dcc1778097007e 0x5d4288403f963e 0x2ccc3524b9f8a62)) (q (w 0x2e4c2e58b8f07de 0x1a8c339831f158a 0x230c32c864910fa 0xfc3bf86a5899a) (w 0x1e144cf8b1f0ee6 0x150c3a8876f0ef2 0x1ddc00d809709ea 0x133c520403f8726))))) (q (q (q (q (w 0x1ccc59380e50efa 0x265c1ef840305be 0x2a441db84b70e2a 0x6c1c987770ef6) (w 0x11524cfc097007e 0x195c2148b1f860a 0x9b4029837d0a1e 0x27b4043877d0656)) (q (w 0xe4c17784710546 0x2caa4f6c7730a5a 0x230c17886490cb2 0x1df413683930eee) (w 0xfc1e289ed070a 0x1dcc17780970036 0x94415e42f1933e 0x240c59683370c7e))) (q (q (w 0x10843728673127a 0x12e40cb86e884a3 0x9441ef89970b2a 0x15a41c2877d04da) (w 0x1dd450e82a3063e 0x267c3b984c905e2 0xbbc3a8876f090e 0x169c1c9877709ea)) (q (w 0x25c01f801b0a5a 0x11fc32385ca84a3 0x14b42d383930eee 0xbc604b803f0036) (w 0xf7c2ca841f0075 0xbc42b481c91606 0x14b42d383930eee 0x185404b803f0036)))) (q (q (q (w 0x9443bf84cd10fa 0xec26e85a48077 0x169c177877b1522 0xbc6128803f0036) (w 0x2f432380ff097d 0x169c3bb803b1606 0x25c01f801b0a5a 0xbc43b98b4104a2)) (q (w 0x14b41c988c30cb2 0x133404b803f0036 0xfea01dc2510efe 0x81a178ca911632) (w 0x25241bf43378162 0x18542fc89030366 0x1c543b580e90486 0xbac0f2826503be))) (q (q (w 0x1ab42b481c9032e 0x265c2ca820b0296 0xe4c3bb8b0307be 0x1dfc266852d0b4e) (w 0x1dd4178877304a2 0x6c04b803f0076 0xcac25a42658ef6 0x1df421a826d0a1a)) (q (w 0x1dd4178877304ca 0x9443bf84cd0076 0x1dec1c9803f0a5a 0x2c1a01dc01b012e) (w 0x2e1201fc2eb03c6 0x38407387330142 0x1ddc18f85cb084a 0x1ddc1f2887d0ce6)))))) (q (q (q (q (q (w 0x2e12128c7850992 0x3840738733014a 0x98c1368b5e84cb 0x172c1328424870b) (w 0x9443ba8777063e 0x2e4a132c87d0ce6 0x1dfc337877d1702 0x1d443b78779158a)) (q (w 0x1a8c3c2877709ea 0x1dcc461864910fa 0x132413283df156e 0x25c12887750036) (w 0x18921fdc4710076 0xaf4326863b072e 0x1dbc3bc8487070a 0x8642dd438589ea))) (q (q (w 0x113421a8a88883f 0x12bc3528b9d083a 0x1de418f83850efe 0x13d42a187510ede) (w 0x21f436886a30c2a 0xfac46186590c92 0x1dcc3bb878507de 0x132413283df156e)) (q (w 0x25c12887750036 0x36a128c3fb0076 0x38407387330156 0x13cc5568b0084cb) (w 0xe1633986a3084a 0x265c2c98229080d 0xe121fdc52d0b4e 0x28cc3bb831f10fa)))) (q (q (q (w 0x14b42b384c908e2 0x9442d380970076 0x65c5b644b58036 0x16540a58b9689bb) (w 0x15ac25a83df132e 0x9442d3852d1466 0x6e00d80970076 0xc2a01dcacb0a19)) (q (w 0x25e14082c110a2 0x18d2128c031061d 0x85452e44b58556 0xc407680da8c4b) (w 0x26404d87330c6b 0xdf425a83ca8c77 0x2bda25ac90311c6 0x19be1dc82610582))) (q (q (w 0x2cda352c85111dd 0x211c59b46ad94be 0x1ba605187328dcb 0x126a428c0e90dc1) (w 0x19a41bf83cd00ce 0x230c4a4c0e10cb2 0x267e3b983330dc2 0xee413082bf15ed)) (q (w 0x287611f897493db 0x3a438a83bb0cdd 0x1dec25a86730846 0x293c3b8466f8726) (w 0xa042334a5d8036 0x214438a4a5f89ae 0xe4c4cf8393076e 0x29401880da90a3))))) (q (q (q (q (w 0x38407287330de6 0x1c541dd89ec933f 0x6c3b8877b133e 0x19cc21083151482) (w 0x1e14428877510fa 0x27a24cfc3930f02 0x15e4247851f0046 0xc8c190888113d3)) (q (w 0x135c3be842b095e 0x1b4434a8421133e 0x214443e8ab90ce6 0x6c3b8876f0ef2) (w 0x29743bf87810726 0x1ddc52e896b0f0a 0x267e1af88a490a3 0x1c540748a7f1481))) (q (q (w 0x27b61c98777076e 0x252646189491481 0x27b43b9833314fe 0x27b61c987810eee) (w 0x984544c2bf166d 0x2b2e1dd83b91216 0x3a452e896b1481 0x1dd456587150726)) (q (w 0x6c3b8877b13da 0x2522428c8510eee 0x25c4b549ed8666 0x2a4458586e1109a) (w 0xe4c00d87710ef6 0x18dc1268276812f 0x842dcc5b90d8a 0xdf41e583cd0016)))) (q (q (q (w 0x240c471863786fe 0x19bc18a84210ce6 0x27b426284c712d6 0x1dbc04b87730666) (w 0xe4c00d87710ea2 0x1a9442640978f02 0x2a4458582bf1482 0xe4c00d87710ef6)) (q (w 0xeec1fe8b828cdf 0x39c38a87330de6 0x27221ddc77b01d2 0xc2c131837d0656) (w 0x25ac48182c50dca 0xeec2118a410ce6 0x25c3ba866f0ee6 0x21442d185a70f0a))) (q (q (w 0x6c3b8877b0726 0x1fc4af40978eee 0x19be0a4813e8777 0x286a352c07504c1) (w 0x13cc167851f0a42 0x12bc44085791526 0x135c3bf877d0856 0x1a8c36885a509a6)) (q (w 0x1d443b7877910fa 0x11c43c0801b0ee2 0x2d7228fc78514fe 0x1b442bc85a509a6) (w 0x1e1400d877110fa 0x213428f85670a2e 0x159c50083630d16 0x6c3b8877b0a3e))))))) (q (q (q (q (q (q (w 0x1b1629c8a088a3f 0x10dc25084b704c2 0x1b9618588ef04f6 0x984428c40115a9) (w 0x1b1612b86c492bf 0x1daa4e4cb0b1481 0x13c42124a01821e 0x27241d580e91597)) (q (w 0x13f419885dd0cbe 0x282423a82cd0a2e 0x98c13d845504c2 0x1df421586c5162e) (w 0x169426984d70efe 0x23c433989f30d66 0x1dbc3bc877b10fa 0x1e042a1801b0ee2))) (q (q (w 0x25c53f851f06e6 0xc0453a451f8eee 0x29d65b28b1704c2 0xaee2fb86390575) (w 0x18c06280250de5 0x15ac5198733007e 0x98428b820b016e 0x1e145d585790afe)) (q (w 0xfe07080990ef6 0x13cc25084711541 0x109457b803f0cca 0xaec16682d3059e) (w 0x1dc43b78779090e 0x8415587810666 0x6c57b8770807f 0x15bc4da868e80c7)))) (q (q (q (w 0x9cc22a40b7975e 0x145c2b385ab08e2 0x14aa169c42b09fa 0x61e27e8503030e) (w 0x2dc0c384891739 0x18c18a82d30efa 0xac42fb82530d72 0x1de401f877f0872)) (q (w 0x150c00d87510ede 0x1a8c3398395072e 0x1acc4f9887d0da2 0x27b41cd871511e2) (w 0xf2c1e680210556 0x1e0419988c30cd2 0xac416985f6807f 0x134c26b877f0efa))) (q (q (w 0xf2c1e68021007e 0xe5433489f30d66 0x27b446188f1072e 0x1dc43a8876f0ef2) (w 0xfe3c083330036 0x2de07089e501b5 0x59407386e90ed9 0x145c2b589b50ed6)) (q (w 0xac627e8503016e 0x1ae4341842d030d 0xc42169c2530c56 0x2c2dc466593ca) (w 0x16e6010837d06fe 0x9607880250189 0xfa05bc099016d 0x25c28f877314fe))))) (q (q (q (q (w 0xe6c537403f8eee 0x147e00d8888818b 0x1a3e2b781e10d1d 0x2c5a374cacd04c1) (w 0x22263b9845504c6 0x11c42b3851715dd 0x109407487151112 0x12bc4f44a6f8ee6)) (q (w 0x6c3b787791102 0x2ae434a887d0da2 0xd1c1c449e98efe 0x27cc3b9845504c6) (w 0x27441ea4aa191e2 0xaac27e832b0712 0x13ac2b3848d0a2e 0x27a43c28aa108e2))) (q (q (w 0x1a5453783210646 0x2ae433989f30d66 0x25ac215887d11e2 0x1dec3b98a4f0efe) (w 0x1e043ba801b0ee2 0xe16277838493a3 0x27a42b382cf0c05 0x12bc2bc8a930a2e)) (q (w 0x1b44351842b1102 0x1dfc3be84cb10fa 0x1dc44f2830c8c07 0xe12186c2630036) (w 0x5843b5438590fa 0x13f427f815d0382 0x12041c285170ab6 0xafc24682610962)))) (q (q (q (w 0x9a4086830d0556 0x1dec238845508ae 0x10ac00d87710ef2 0x1a5447886b313e6) (w 0xe163c084cb1572 0x39c43e86731595 0xc341ff84550e66 0xc3647889f3166e)) (q (w 0x29040988aad15e1 0x1dbc13983750b56 0x9ce09784cb0ea2 0x13ac0b089b50ed5) (w 0x4a42fb827308aa 0x98415484b10512 0xafc183848d0926 0xcbc0ae830d0556))) (q (q (w 0x15bc28b84fd09fe 0x1e1436283850ace 0x1de43bd85a50c06 0x21f4339842b0ede) (w 0x1a5447886b313e6 0x293c3bf84cb1572 0x1dc43ba877d13a2 0x2e42094c7810036)) (q (w 0x13fc3b589e504ca 0x159c2b78517136a 0xac41ba845508e2 0x4a418a84250842) (w 0x23c433989f30d66 0x1dfc265842b10fa 0x147c3be89d1149e 0x6c3b8803f0eea)))))) (q (q (q (q (q (w 0xfe04b87810eee 0x812094c281162d 0x13bc54241618096 0x19cc21283230642) (w 0x4a442686e110fa 0x1d443b787791616 0x25c3bb801b0ee2 0x1dd401f85a70f0a)) (q (w 0x291c1558af6812f 0x9ce199801b0ee2 0x250433a84e90849 0x1ccc53286f28563) (w 0xc364f2830781ce 0xe1628b81c90ad9 0xaac1e5830d0561 0x6c3b8827300c6))) (q (q (w 0xccc2d387850b46 0xf3405b84248563 0x2ae443e89410ce6 0x2bf205bc01b0ee2) (w 0x81409d815d0982 0x82c108876d040e 0xaec16684b30afe 0x16e40108397072a)) (q (w 0x24441e583cd0132 0x19d448188e312ee 0x1de418684250ce6 0x168c3b887510ede) (w 0x121c22683330f0a 0x19d418384248043 0xaac18183cb1282 0xc5419987710042)))) (q (q (q (w 0xac418a80b712d6 0x8619985a70036 0x213405b831504e5 0x25c3b983330042) (w 0x1e142d187770eea 0x863c0803f0b4e 0x18a04bc2c50d59 0x6c3b88063858a)) (q (w 0x279413240b78b46 0x21f4108876d11da 0x1dfc4b58975095e 0x9963c2801b0ee2) (w 0x288c271823b0afd 0xc9c37942738f0a 0xb9415dc2610563 0x9cc1ee83d906c2))) (q (q (w 0x19d430f887d1222 0xc54212867f0ce6 0x994162830d016e 0x1dec01f85a70042) (w 0x863bb801b0ee2 0x220a01fc2b11215 0x238c05bc3cb0656 0x1c5407484230ce6)) (q (w 0x23bc15582c110da 0x6c3b8877b0502 0x2c13b42658726 0x15e2005c37f06fa) (w 0x9ce28c854b09be 0x2c5a13bc3330c6d 0xd9c4cf42b184f6 0x2444432827285cb))))) (q (q (q (q (w 0x19cc33a867710fa 0x99409442738842 0x1dc2132c01b0ee2 0xe3a181c01b13ca) (w 0xc1e1c983a915ce 0x1944240c4e70aa1 0x21941e5832b14ce 0x19cc33b88e310fa)) (q (w 0x27d415583070842 0xa0413283150606 0x1e0c3bb801b0ee2 0xc0e3ba8a5d0042) (w 0xe941d081891585 0x183c2be854d0af2 0x1d443b787790a32 0x1b44360877d08e6))) (q (q (w 0x1c52259c84d10fa 0xe4c1d482b10d4a 0x1e1453b8b0b0846 0x6c3b8877b0966) (w 0x213446188db086e 0x1e0c3bb83030f02 0x9ca181ca5d0042 0x1e0c3c08777060e)) (q (w 0x23bc18a82810042 0x6c3b88303058a 0x137e1a388a48967 0x211c45b804d0d15) (w 0x23bc3bd84df1216 0x139e00d8771058a 0xc0c27384b30f09 0x5244dc813e8967)))) (q (q (q (w 0x134c16284a10956 0x1dc418184b3086e 0xc3421143038036 0x134c19984b50ce6) (w 0x2292186c01b0ee2 0x1dd2259c2c5169e 0x134c3c0830d00c6 0x18e3b9801b0ee2)) (q (w 0x9cc3c2803f0965 0x238c13b87750ef6 0xc5421086731206 0x1dbc3a88487089a) (w 0x1e04031801b0ee2 0x21344f6403f8ee6 0x12cc2c3809680c7 0x1dd426982c50942))) (q (q (w 0x25b401f843700c6 0x1dc452e83030ee6 0x1e0c3c087770036 0xa8c1bd403f8042) (w 0x843bd812900c7 0x10e452f84d70502 0xc0e00d8771007e 0xdea186c08114cd)) (q (w 0x25ac4f644b58542 0x135c33244e78eea 0xcac5c583d68ab7 0x98c13e837d1216) (w 0x196457c87850ab6 0x290443e88c30da2 0x1dc43bf877b12d6 0x1e043b984e70036)))))))) (q (q (q (q (q (q (q (w 0x19cc4b5887c89cf 0x139c18a84210b73 0x1e0c3bb830312da 0x108a181c03f0042) (w 0x18c413a44e790e6 0x146c22b85dd001a 0x183c23983230642 0x6c3b787790cf6)) (q (w 0x180e47889f30efa 0x2da31bc32b0721 0x108205bc30b0556 0x21b458b46038c06) (w 0x1c543bd830b057e 0x146c17a465181d2 0x183c191832105eb 0x1a963a8876f0ef2))) (q (q (w 0x180a362c96d0842 0x18c2301c87d0ce6 0x11cc44446318bba 0xe4c47889f30efa) (w 0x19cc36283730c06 0x1df4265842b10fa 0x1ddc01f877f0606 0x863c080210f06)) (q (w 0x101a01fc84d1391 0x26242a5430384ae 0x9cc27084e50af2 0x13c42a842738a32) (w 0x5a60c1816889cb 0x21c23e827d10c5 0xb143ba83cb0656 0x21f44268b430556)))) (q (q (q (w 0x238c010801b0ee2 0xd2404346038ce6 0x1b1626980b704f6 0x21a423c27b010d) (w 0x1dec13e86538ca6 0x218c23e86529107 0x194e5a182c11106 0x39c4f28a650e65)) (q (w 0x108c444c01b0ee2 0x180e3bb86030de6 0x22de4d488a70795 0x16ec34886bd049d) (w 0x149a127c18f09e6 0x108a348c62b0d76 0x180c4b5888d143a 0x180e3c187770f0a))) (q (q (w 0x6c3b885a7149d 0x147e2d3851e91db 0x147c4c4c4350075 0x1e0c301852d11da) (w 0x22a41bd46038042 0x22d405b83b50cce 0x3a418a87150252 0xa0444684230842)) (q (w 0x150c00d87710ef6 0x218c25a82649153 0xa0426b877b0866 0x2da132c01b0ee2) (w 0x19cc3348421062a 0x1dfc4b588a8816f 0x180c3c2854304ca 0x1dc426b87770042))))) (q (q (q (q (w 0xc5421042658036 0x290433984b58ca2 0xd14560896b10fa 0x1ddc14082650eea) (w 0x135c30185430042 0xea132c01b0ee2 0x108427085790a2e 0x238c4a486750da2)) (q (w 0x2bfc219832b1282 0x19463c287731582 0x22dc128c2ab04a1 0x15e418a85170de6) (w 0x1b4433486950842 0x21f44618ab90ce6 0x19443bf896b095e 0x6c3b884d70f0a))) (q (q (w 0x22a61628b428ca3 0x18e42178a1f1101 0xc8c29185f70bbe 0x1a5421085790642) (w 0x21f455c86730da2 0x22a43bf896b095e 0x113413286510eea 0x6c3b8876f0ef2)) (q (w 0x180c3c2854309ea 0x25d2132c7770042 0x154418a86c5047a 0x19cc36086690842) (w 0x1dc4370887d1186 0x1df4239884d0036 0x95c054840c8ca3 0x21c45283dd04aa)))) (q (q (q (w 0x183a440c345058a 0x220421a850d0a2e 0x1dc43288775068a 0x8430187850036) (w 0x286a328c2650eee 0x108445ac3210646 0x21f419685250ce6 0x1dbc3bc89490c1e)) (q (w 0x193245bc84d0ea2 0xc54190830b04c6 0x148c33986590842 0x2134307887d1186) (w 0x1dc43ba82c509a6 0x22d2326c4f50036 0x183c57585250a46 0x22dc326877f095e))) (q (q (w 0x213423986510ee6 0x1de43c282650efa 0x843bb87510ede 0xd2459f42658c06) (w 0x21f405b88c28c9b 0x1dc414084d70eee 0x268c55240b78036 0x19fc33b845310ca)) (q (w 0x12d421146518ed6 0x299c03380830ca2 0x25ac05b8775068a 0x180c3bb82810c9a) (w 0x6c3b884d70042 0xec03785a4816f 0x121c00d877109ae 0x94424644b58866)))))) (q (q (q (q (q (w 0x1ae4217869f09d6 0x1bcc2fb82530bbe 0x108418a83210646 0xcb433986c10d2a) (w 0x25ac4a4887d1572 0x1dbc3bc84b50efe 0x135c226857109ea 0x9463b9801b0ee2)) (q (w 0x9f443182a10615 0x10cc1628ba3165e 0x25842a8432d89ae 0xcfc4578510896b) (w 0xafc48582610a66 0xc4188830f04fa 0x223421083150de6 0x9443ba832d12d6))) (q (q (w 0x1dc43bd84d7016e 0x99430187770036 0x2a6c33d40b78042 0x213444642518c1e) (w 0x94432c8b5884cb 0xc418882631186 0x99421083150de6 0x1dcc426801b0ee2)) (q (w 0x19c06e4251807e 0x1964336432d81c2 0x213430788c30a2e 0x108c3798031065a) (w 0x9442698435111a 0x2dc426803f0ee6 0x1ddc00d87710c06 0xc84348403f8042)))) (q (q (q (w 0x2de2bc824f031e 0x11f4043832b148d 0xb043ba888310c6 0x1e145a188a90556) (w 0x1a8c36880b6849f 0x1dfc257897510fa 0x1d443b78779049e 0xe541cb844d09ea)) (q (w 0x1e0c3c281290ee6 0x2de00d87710726 0x1dec05b865312d5 0x2de3c1801b0ee2) (w 0xd64127cb6f0a4d 0x1a42128c579031e 0x992196c18f06b2 0x1ddc010803f016e))) (q (q (w 0x180e1a48ad084cb 0x15e2328c52f0a19 0xe22196c57f065a 0x212c3624653908e) (w 0x194c19d86f30ef6 0x22043ba88c30cd2 0x8400d87710ee6 0x1dd2329c03f0726)) (q (w 0xc2c15582c5148e 0x10c422a826306ea 0xcb431584eb0d06 0x1dbc3bc83150642) (w 0xe541cb84d3090e 0x164038809086eb 0x38400880e70e66 0xc9457d40118de6))))) (q (q (q (q (w 0xd0c52382610556 0x1dec00880870656 0x1dc426986f3109a 0x4404340918036) (w 0x109404887750696 0x23c436889f306ea 0x1df41c984f510fa 0xdcc00d8771109a)) (q (w 0xf72008c39b0e2a 0x194a043c34b0166 0x2dc132884d0022 0x1ddc010803f0f0a) (w 0x25d436882508023 0x443bf84af10fa 0x1de43c280b7109a 0x8427a87770ea2))) (q (q (w 0x1e0c4768011807e 0x4428f87828123 0x4429680911312 0x214a008c0210f06) (w 0x25b41d487150692 0xfc00883930a86 0x2d6a008c0210eee 0x141452f40218a2e)) (q (w 0xd241c5403f8d16 0x2de16588ee8123 0x1dac0e884b50369 0xa0453380670106) (w 0x9960bf820884a3 0x9da1bac87f0aa1 0x108c339890311c6 0x814010851084ef)))) (q (q (q (w 0x12d60ae85028043 0x109a282c62b0d75 0x12ca28fc4f30816 0x1dc4008865387be) (w 0x4c4249466d8036 0xfcc5bc87328d07 0x441f2877507be 0x1a9a345c7770f0a)) (q (w 0xd7c12846c589ae 0x19fc229877b05da 0x135c3c1867710ca 0xa042ad42518502) (w 0x1c52176c01b0ee2 0xb043bd825110da 0x94614084d70626 0x25cc1e180eb11a5))) (q (q (w 0x4a414f82510062 0xf9c39982ed0d8a 0x6c3b887730022 0x9463bb868b0eea) (w 0x94421383150cc9 0x1dc43b984d70502 0xdea128c7770036 0xb8415185970b4e)) (q (w 0xc544778129016e 0x49c33984bb084e 0x25ac237846710fa 0x1ccc3bd82510872) (w 0x1a2c3bb877507ce 0xa0426b801107be 0x9463b9801b0ee2 0xbb6028804914cd))))))) (q (q (q (q (q (q (w 0x6c3b8877304a2 0x169c1d7885084a3 0xdc44368a568ab7 0x183c23985170aa2) (w 0xcf402f855b0f06 0xc44160827b04c2 0x1dec2698031061e 0xf9c399868b07be)) (q (w 0x1df400d87710022 0x1bcc21383150d82 0x1ddc426887d0ce6 0x115c006845480bf) (w 0xf1c246883b09d6 0x1a943c181870b4e 0x1a543be85710856 0x23c44f98ab90d62))) (q (q (w 0xc8c31586bb109a 0xf8c1f0876f0ef2 0x1dfa1b8c0110eee 0x19cc213837100be) (w 0x1ddc345884d10fa 0x1dd43c082510ee6 0x9461c9812880bf 0x199620d83a51609)) (q (w 0x98453a82c10dc9 0x1e0c2d3855b0562 0x213443e86a30cca 0x134c128877d086e) (w 0x1dbc3bc877b090e 0xf9c39983e10ae2 0x1dc400887770eea 0x2802158c3930036)))) (q (q (q (w 0xf1c1c5883b0106 0x159c28b84fd0656 0x1e0c23882950b4e 0x1ddc33d845508b6) (w 0x10ac1c9868b0022 0x27cc55c86b10d2a 0x156e3be84cb11e2 0x115c2398b0d030d)) (q (w 0x188435d8275001a 0x98c14685f70c56 0x15c43b787790ab6 0x441f083e30d16) (w 0xe4c00d87730eee 0x27cc55c86b10856 0x9443be84cb11e2 0x1dcc02f82b10efe))) (q (q (w 0x1e04345801b0ee2 0x1564323405f8eea 0x1ada128c5a708fe 0x46427e8a2514a6) (w 0x2f410584bb0a2e 0x11b421484970b2e 0x1dec5ca825108ce 0x169c1f3873307be)) (q (w 0xbac092846c817b 0x98429d847d0552 0x1a7405e88511672 0x1ccc1ef877b0b4e) (w 0x18c233425187ce 0xf4431d86f280c7 0x6c3b888c30cd2 0x19dc2e688f08553))))) (q (q (q (q (w 0x188400582b19202 0x6c3b787790bee 0x19c42044978666 0x21941bf85030aa2) (w 0x19cc33b890312ee 0x11e41bd84270852 0x1dec24b82890646 0x1e0c22683e107c6)) (q (w 0x134c18582c104a2 0x17c199801b0ee2 0x4434587810eea 0xec421342518eee) (w 0x225409f84a68763 0x12dc56e44978d3a 0x134c3bb8313092e 0x2f44af44978b4e))) (q (q (w 0xb4c144849705ba 0x1de43bd85430b4e 0xf8c34585710ede 0x441f3873307c2) (w 0x1dc426984870eee 0x2a05ec44d0036 0x70a169c5f70c42 0xdec4d18429096a)) (q (w 0xa2423c85510392 0x19c05e878305a6 0x240c4bb886506fe 0xc5421386730cee) (w 0x1dbc3bc877b04a2 0x1ddc00883e107c6 0x1dd43c0805f0666 0x113400d877109a6)))) (q (q (q (w 0x98c158837c817b 0x17c1998777017a 0x1bca05ec7750f02 0x109c1be831514f6) (w 0x21f446186730cb2 0x1dc426980bd109a 0x17c19987770036 0xb4a05ec7750f02)) (q (w 0x19cc32c84270646 0x1de44b5887d1186 0x1134128c01b0ede 0x1ddc00883e107c6) (w 0x1dd43c0805f0666 0xdc421342b1817a 0x1df4265887d0ce6 0x1a2c05e877f0562))) (q (q (w 0x2f63ba87810eee 0xac623f81e50add 0x169c34e85eb0c8d 0x1a8c4ef84f285a7) (w 0x441ef896b10fa 0x10e434784710b4e 0x135c15884bb05a6 0xf9c399801b0ee2)) (q (w 0xac62d387770022 0x21f433986a31731 0x169c243869d109a 0xb4e00887770d16) (w 0x10ac55c86b1030d 0x1df4169877f0996 0x18ac38a86bb0562 0xe644b683970736)))))) (q (q (q (q (q (w 0xccc05e83930836 0xf8c1f0805f06e6 0x1ddc3b787790eea 0x1e0434585710022) (w 0x441ef84de80bf 0x47205ec01b0ee2 0x49c1a38a670106 0x2f421c8a5f08de)) (q (w 0x1dc426b805f0502 0x19b402f40bd8036 0x135c13e8b88823b 0x109a169c6e90563) (w 0x22f21b8c3150b72 0x17c00883df0656 0x12fc0a589ce892f 0x95c3608ae50a96))) (q (q (w 0x11c44b5837b10fa 0x1dec169878308ce 0x10e4345801107be 0x135c18582bf023a) (w 0xb4e02f801b0ee2 0xdf4480896b11e1 0x2f43b982d304c6 0x1ddc1b88497023a)) (q (w 0x146c2f042d3823a 0xb54131825108ce 0x1b0432c842706fa 0x25ac43e88c30ce6) (w 0x125c16985a70f06 0x113434580110eee 0x1dcc00d877109ae 0x1e0408e8439017a)))) (q (q (q (w 0x474362896c823b 0x1dc43458777017a 0x1a9444740bd8036 0x16942d38783109a) (w 0x1e0405e868b0eee 0xaac277848c823b 0xf7c19583d505a7 0x14140c343718856)) (q (w 0xc8c1b884fd06ba 0x1ac421382db0d4a 0x21f455c86730d2a 0x130c269877f0856) (w 0x443bb876f0ef2 0x1dc402f868b0ae2 0x1e0405e877d0036 0xb9c130411d823a))) (q (q (w 0x6c329877086e3 0x19ec1318306892f 0x25b424b877f0856 0x1e042d285a70f06) (w 0x2f43be868b00be 0x476008811d0eee 0x168c26989c10efd 0x2f43be811d0986)) (q (w 0x6c3b8878100be 0x17e345801107be 0x145c296860f0f05 0x4760ea85ba817b) (w 0x12b42c885170a9a 0x21f443286a309e6 0x1d44426847311e2 0x18b420d868b07be))))) (q (q (q (q (w 0x1de43b783a50efa 0x443bb83e307c2 0x23a41e481f2892f 0xcac0ae8ab90552) (w 0x1434287820b0eda 0x17c1ef8595146a 0x10d43bb80110d16 0x2f424b87828553)) (q (w 0xaa402f868b0a5a 0x169426184d309ae 0x2f63ba801b0ee2 0x166417382e111dd) (w 0x28dc28585070976 0x1dec12a825b06f6 0xaa614085a70b46 0x2dc186833b0575))) (q (q (w 0x1ccc1ef877b0552 0x1ddc008877507ce 0x6c3b8805f0c9a 0xdea154c68b017a) (w 0xa8401f42bb9642 0xaec12a80b7053e 0x168c3bd82a90a66 0x2f432682810b4e)) (q (w 0x6c3b8868b00be 0x21942728426807f 0x2de46188f111b6 0x1e0c3bb803f1346) (w 0x2f4326896b0b4e 0xa04183868b00be 0x1e0c3bb801b0ee2 0xfe34580bd0b4e)))) (q (q (q (w 0x10cc154c06f0075 0x9c434f42bb890e 0x18ac2ef86bb085e 0x1a5421383230bee) (w 0x2ae41e388db10ca 0x25ac12888c311e2 0x1dcc4b682bb0efe 0x1dbc3bc844d007e)) (q (w 0x13d42b8801b0ee2 0x1dd41f083e300be 0x169c3c187770022 0x1a7a00dc68b017a) (w 0xc8c31586bb10fe 0x153201fc88d084e 0x7541218251831e 0x21f443286150b76))) (q (q (w 0xf8c1d2862d11e2 0x11cc01f847307c2 0x1e0c00d877d109a 0xf8c1f080bd0b4e) (w 0x1d443b787790eea 0x13d42b880110eee 0x22f200dc68b00be 0x441ef803f8696)) (q (w 0xdfa008c01b00be 0x28406b401b8666 0x2f6199837c80bf 0x1bcc3bb88890021) (w 0x35e0bf82048023 0x20e2138c07d01b1 0x1dc06e42bb84f6 0x13fc0d38166860f))))))))) (q (q (q (q (q (q (q (q (w 0x16cc34285f5085a 0x4bc24741678b76 0x87410a8166834f 0x15f457c854f10f2) (w 0x244433989770a32 0x59e33b88650cea 0x1dca10ec09b0799 0xbc3b5430d8736)) (q (w 0x125e07686f48793 0x1e5a25ac4c90f15 0x62c02b44bb898e 0x90c05c808906b6) (w 0x83c33f861f0bb2 0x22618f878a80af 0x2e416c835b0bc5 0xbc37a40b98176))) (q (q (w 0x1e1a0c5c76b0177 0xb661058211040a 0xd1c1c8830907b9 0x137e0eb879c86b7) (w 0x822272c0790e2d 0x169c3cf4507827a 0xea4272450b8f3a 0x12aa272c79d121a)) (q (w 0xf9c3c845338866 0x156609781568a77 0x168c2e2876b03ea 0x1e1c10780850132) (w 0x12406e80ed0e6a 0x142a2adc6f50316 0x109c21283a907e6 0x13bc1f9857e8a17)))) (q (q (q (w 0x83c3c885a70f3e 0x37407687350f0e 0x1b7437a818b0092 0xea43ce45b98ab6) (w 0x19fc28584230b72 0x103c29d80ad0ab6 0x1e4407080af0f1e 0x3b439a80ef0e2e)) (q (w 0x1bd40c5804901ba 0x104403f878c8a17 0x156e45e878e8a77 0x1343c883df07ca) (w 0x16e60c5850b01be 0x1cd41ef83e70ab5 0x1bd433980ed0846 0x10441cd83811206))) (q (q (w 0x13403f87170f1a 0x38406f806700e2 0x98c3c8850b01b6 0x156e0c585a30622) (w 0x8428b89ab0f0d 0xb62010c50b0a22 0x1e644bf82d98a16 0xccc189878f058a)) (q (w 0x1e6c369837f04c6 0x1e3448189110042 0x1fc2dc86730cea 0x168c213804d0096) (w 0x36c07080df00ce 0xc543c8818b0a16 0xe6c3c640218ab6 0x1766038807f0e2e))))) (q (q (q (q (w 0x822f0c0ef0de9 0x62c28580df0bb2 0x14ec06f40218f22 0x14ee3c8818b0a16) (w 0x10e419982c50f1d 0xc4c28884670f36 0x98c23885170f2e 0xdfc2a8854f10ea)) (q (w 0x240c43281d70da6 0x19cc33b87170f1a 0x1c4026804b00fe 0x169c3ce84e5084e) (w 0x156c18a80210f3e 0x38406f80670b46 0x1e440c5850b01b6 0x296404240218a76))) (q (q (w 0x1e6c19988c30f1e 0x145c23385110872 0xdfc2a8854f08e2 0x236c131890310ca) (w 0x1b4c3cb86730cee 0xc7c2648875084e 0x168c2d3879d03ae 0x14ec06d80e100ce)) (q (w 0x12c02680210f16 0x1c438b87910bb2 0x142c06f807f0f1a 0x141c04244e58316) (w 0x19cc025887d10de 0x13943cf85b90846 0x36c07080df0bb2 0x1e4429d818b0a16)))) (q (q (q (w 0x86010878b0992 0xb64010897f0f31 0x108c33a89110096 0x1764272879f0b72) (w 0x142c06d80e101be 0x863c8853b0316 0xb660ea82190485 0x864121818d0af9)) (q (w 0x8340e9824289cb 0x142e16086a883a7 0x14ee10381930411 0x1b9a2a7c7950215) (w 0x10a45d9455b87ce 0xda41af850c8b73 0x178e09e82068bb3 0x17622f5c02114fd))) (q (q (w 0x1c406f45f58866 0xccc4a2460f815e 0x45c234463b817a 0x193601a83108c8f) (w 0x236205dc0bb01bd 0xb7416546659206 0x108c47283ca8cdb 0x9b442e89a68cf7)) (q (w 0xf444a1837c8d17 0x128c17082c68d1f 0xd4536469d8956 0xefc12b83c08d4b) (w 0xf06282869e877f 0x562282c0a7018d 0x174282469f8066 0x1544449845880bb)))))) (q (q (q (q (q (w 0x141626381d708e6 0x5d60ba85310a1d 0x26a2362c5450af1 0x45c0a946dd914e) (w 0x1de613e82608dcb 0x73448a83b70e45 0x55608681549073 0x13fa41dc90b07ad)) (q (w 0x434451484182ca 0x211e233846f08e2 0x26fa428c36707ad 0x203a42ec45b109e) (w 0x2144130487f9352 0x220605780de90a3 0x220e2cf81cd1399 0x26dc4c78a8d11ed))) (q (q (w 0x223608681589113 0x90c30a85f9036a 0x19c070859f039a 0x2c406f80710e46) (w 0x82449c9b70f52 0x2c406f889300fa 0x224e2d287a9136e 0x225603f85fd01bd)) (q (w 0x224e4db88930196 0x37a44ac9b71129 0x32c05888a382c2 0x26dc449820b112a) (w 0x17f406d48938f52 0x29c22fec9b71126 0x224e1ee83d906c2 0x8544974297852e)))) (q (q (q (w 0xff41b687410a22 0x203c0ab812f07ae 0x20142cf82571076 0x124026804b00ce) (w 0x564086807d0f22 0x50a44ac9b70bfa 0x29b409088a781fe 0x8444c048a982b2)) (q (w 0x14442c1880f095e 0x10e42d283d707be 0x98415084670852 0x12c4028311112a) (w 0xafc1558049009a 0x1fc4dd88a91012 0x22242fe81eb00fa 0x15642484895936e))) (q (q (w 0x6dc2ff8697095e 0x28b4407880b02ca 0x9f4232883b04c2 0x56408688a9112a) (w 0xaac4dd82bf1012 0x19c402859b0b3e 0x1f43c8804d00fe 0x22242fe81eb0092)) (q (w 0x12402683dd136e 0xc422acc9b71102 0x3ca2ffca0f0cda 0x2172336c08d0d52) (w 0x2034289880b0856 0x19b41308a9106d2 0x434402859b0602 0xa044f1827b04c6))))) (q (q (q (q (w 0x7242ac80cb1112 0xb8c4ed45138726 0x5c289830f0596 0x4540e1838b011a) (w 0x22a4050804f00a2 0x22242ff8281086a 0x156406585fd03d6 0x20244db80dd01be)) (q (w 0xe3a289c9b702b2 0x20322fec3111162 0x1d41d787230a0a 0xebe1c98263021a) (w 0xebc130850b0e01 0xe2c17689e30a26 0x2014028839104f6 0x32c44489b701be))) (q (q (w 0x1fc4db81590ab2 0x24da065c5590196 0xebe47b898f00fe 0xe441c582990509) (w 0x3442acc3470a27 0xebc47b898f09b2 0x21942a640d189b6 0x19b61a28514875f)) (q (w 0x263c47b80d11519 0x2142065c0cb09b6 0xe441c58a390532 0x1aa651c885081a3) (w 0x104c3e689bd1519 0x21464c780cb0822 0x37a42ec11b0389 0x2144440c03500fa)))) (q (q (q (w 0x225626d81589113 0x82c10882050f49 0x1fac27c8492915f 0x4bc09e82ab0afa) (w 0x269410483dd07be 0x185c3d286931222 0x220c12181650c2a 0x220e2cd859f115e)) (q (w 0x22a41d4827d108d 0xb1410287ef0872 0xf741eb858b0b4e 0x220c3f8883b0b4a) (w 0x38426d859f135e 0x22243c6806701b6 0x1c7c026804b0fce 0x214401a80df00e2))) (q (q (w 0x9f606584110fda 0x1fc44d788af11c1 0xf5c28b858307be 0x1c413e85110b4a) (w 0x167c3c6804b009a 0x37c26d80cb0822 0x214401a80db01c2 0x214401a8a8d1112)) (q (w 0x1a94428427d815e 0x96c0828ba4908f 0xa741e181e901e6 0x70c08a8563011a) (w 0x7444c289ac9107 0x145439089eb0ffa 0xb0424f886d1522 0x4bc441878f1152))))))) (q (q (q (q (q (q (w 0x136c2d28159108e 0x2b43d3809901ba 0x28417689e3009e 0xe4c1c8827b0602) (w 0x37c3fb80510716 0x9f43f08851006a 0xbb60658411081e 0x283c2de82630a09)) (q (w 0x1441c5839305da 0x1f84428803501be 0x32c20787210822 0x27aa441c9eb04fa) (w 0x170454884f308e6 0x128430584ad05ce 0x166c3fe8437135a 0x2b43d380990fee))) (q (q (w 0x15542a0460b862a 0x182c2888a6b06d2 0x22a409084870202 0x27ec05680350f1e) (w 0x1440278a0f0502 0x220a305c4db0b4a 0x182c0e18563011a 0x564423810d025e)) (q (w 0x13c028838b0b4a 0xd406f80dd09b6 0xbb450785bd0fc2 0x32c207827d0822) (w 0x9f43f0807f10a2 0x2360658411081e 0x1dd2065c0e90e41 0x20e43c8427d811a)))) (q (q (q (w 0x9f4207877685db 0x2343bb427d811a 0x12ac33784a08b7b 0x104c04687708c17) (w 0x1fc38f466f8b7a 0x211e03f88f89073 0x9f4057835b11f1 0x1dca13ec8470cde)) (q (w 0xd6e2de8411011a 0xa5e1898297061d 0x27622dec32b0a05 0x2343bb808d015e) (w 0x164c1748406811b 0x143c0fd866f8b2a 0xaac25684a683f7 0x21464b2881e908f))) (q (q (w 0x18c6122863104e9 0x6c2441c6b10a01 0x234545488982ca 0x111c52f8812811b) (w 0x17f453348a9888a 0xe3a2fec28113ee 0x1302457c2a30536 0x14642a648b18296)) (q (w 0xe2c13f86a8916f 0x9fc1c746a98722 0x23613e808c91a7 0x9f619e83670715) (w 0x286a046c08d06b5 0x2bc5c3435b830a 0x238602581c091b3 0x13428848e5838a))))) (q (q (q (q (w 0x57c10981f091db 0x4344fe4237846e 0x23de296803a91df 0x23e625182e10955) (w 0x42497c31f0df5 0x250e4378937811a 0x1d0228fc31f0a3d 0x21bc00849458436)) (q (w 0x257e2d284d51293 0x108a28fc4c90a3d 0xc7c17d496187e6 0x128c458820692d7) (w 0x27842d048b191f2 0x2c4104496d8422 0x25d6057891a92e7 0xeba4c0c13715ad))) (q (q (w 0x21ac29f43af88e6 0x2b406f49858a1e 0x47a4c7c0711313 0x514102499f806a) (w 0x14c1ee49a38412 0x26ae5a28282934f 0x80a4d6c43308d1 0x1442884203832e)) (q (w 0x26d60918152935f 0x2b5a4dcc8850ccd 0x52425f49bb844e 0x270602781c6937f) (w 0x3644e4c0ef0ded 0xbc37b49cd8466 0x27324e8c159139f 0x1b3a4e6c1c702f2)))) (q (q (q (w 0xbaa367c2090276 0x7740ec85811346 0x263a4d1c9cd0372 0x128a4ecc209029a) (w 0x135409c89df8972 0x8cc4e480d493c3 0x6e44d189d9139e 0x3624d1c233139a)) (q (w 0x1c411a89a30bc2 0x80e0c882028bc3 0x8d411980ad0f0d 0xf9c3a749a38bc2) (w 0x2b437b49c987ca 0x276605687a8939b 0x8cc06e80ef1399 0x268e4d180770bc2))) (q (q (w 0x17844d1802f1399 0x2b42c049a38466 0x17862f089a3139b 0x16024d1c7ad0215) (w 0x20c02781c7029a 0x20c07980dc93c7 0x7a41928a9093cb 0x41c0a389e50072)) (q (w 0xa1414e8123020a 0xa6404181c70236 0x76c28287b4828f 0x46c0a3810b0f5e) (w 0x8cc2c087ad0e32 0x43405085e113c6 0xe4c02781c70246 0x1441c882630716)))))) (q (q (q (q (q (w 0x29b414241478106 0xa6402781c70236 0x51c02883910716 0xda0a3c5810106) (w 0x267a01bc5130236 0x46c2c0429d94ce 0x48c0a3829d0a26 0x20c0278051038e)) (q (w 0xc96309850e828f 0xea4388499f8b4a 0xea439049e38e9a 0x273c31949e58ffe) (w 0x51e2c08233028e 0x27a63d483e70e6d 0x10ba4f5c4d90a25 0x27b62dd842f8d0a))) (q (q (w 0x2dea4fac2b305f1 0xd2428949f78142 0x51e0a3808493fb 0x822500c0ad16f5) (w 0x28760bc81c7029a 0xb220ccc1990715 0x1bd250fc3dd1472 0xbc50e8a23846a)) (q (w 0x51c056807f01be 0x28d611a8798944b 0x82234ec4d50d39 0x3b401b4a57815a) (w 0x66406f8123053a 0x2b45008179176a 0x1b3c5d340378106 0x2ed4091886f02f2)))) (q (q (q (w 0x21bc01b8083015a 0xde2f08147144a 0x20020a3c4d108d9 0x6664e4873f07e6) (w 0xa7638785190e15 0x6a367c52d0b25 0x10ac3cb46558caa 0x289611a80209393)) (q (w 0x1e5a34ec13d0d39 0x8d42a74a59846a 0x297e11a873494bb 0x12aa456c4d51159) (w 0x145c4984a6f827a 0x29c611a878e9263 0x36a53ac2350f3d 0x272c50f4a77815a))) (q (q (w 0x2a160178a229397 0x25ba53bc86f14ee 0x26bc06b496f8332 0x15ac1518ab4935f) (w 0x2ad42b74a8b8ad2 0x2a2c29e836904ae 0x62416a86a09537 0x6262bd857909e6)) (q (w 0x1a861be890505f1 0x241604682350bf5 0x1b22550c2b3079d 0xa6443146c9895e) (w 0x11fc23448638546 0x4e42428a0c954b 0x165a506c4d101fe 0xb141874aad87be))))) (q (q (q (q (w 0x10ac4428aec956b 0x2b062f08092910b 0x2b2e3da839f0e31 0x2b361cc839f0e45) (w 0x2b34397839b1019 0x1f8c1d4871e95a3 0x1f44e0827095ab 0xccc521836e9383)) (q (w 0x1fba521c42b0b3e 0x20c2572cad115aa 0xe6c3e64ae78566 0x1a8c2794aeb8e3a) (w 0x1abe357857a95df 0xa6e1c4829b112d 0x2bc6404839b0e55 0x2bde396839b1015))) (q (q (w 0x169257dc4350a29 0x49c0ac4afd89aa 0x954165884895ff 0x2c0603e89668597) (w 0x1e2a581c26d0da5 0x26e41e84b07846a 0x167c2ce82b30856 0x111c1de85669373)) (q (w 0x2c2e12c844b04be 0x1e32583c4db160d 0x13642d24b0d846a 0xf7c1eb896e9633) (w 0x249e26a89269643 0x1b3a566cacd15a9 0x132443846cf8b4e 0x176110805c90e3)))) (q (q (q (w 0x1b9200dc4150035 0x131c54946e589b2 0xdbe20b836e9527 0x74a56ac4c916c5) (w 0x13244b541d38466 0x147e209851e92d7 0x1a42579c95d15e5 0x105c15746918886)) (q (w 0x2a2e4b28a8a855f 0x216a4e5c0af1395 0x1104561485b84aa 0x1a3e20a868e9587) (w 0x25a345c4cf0d15 0x8cc4b64b2b89a6 0x11de21f847692db 0x2212364c4c50d91))) (q (q (w 0x106435048858996 0x1ba62d386e88d43 0x2c12139c59b04e5 0x8cc02b459b898e) (w 0x9de207827680af 0x2f2062c4110189 0x104c4b540bd882a 0x27ae26d89ea92d7)) (q (w 0x26ba564c4131591 0x134c53449af82fe 0x2b162668ac494d3 0x172a2fec4d70bf9) (w 0x105c52245cb8826 0x2c162688b24948b 0x1a2a31dc4150c75 0xd42ff468b8832)))))))) (q (q (q (q (q (q (w 0x2ace20c8ab2964b 0x143a02bc09b00ad 0x56a2a0c86b0a82 0xf7c1eb415b89b2) (w 0x2cce57f810a965f 0xa5a59cc42b08ad 0x340884b3f858a 0x54c0a481428223)) (q (w 0x5be03e816e9683 0x1fc25a1c2b30d15 0x2af639e87e3157a 0x9c20c9c1930385) (w 0x46c5454b4f8142 0x1f40be81c696b3 0xa1e165828696b7 0x2d640e242cb964a))) (q (q (w 0x11a45a28484964b 0x167c1368aa6890b 0x2c0e18f8b02954f 0x20da0b7c16f0215) (w 0x9c25acc82b08e6 0x3625a8c07d16a2 0x4fc2514b5d80ee 0xbce179847a827f)) (q (w 0x130223dc3e71155 0x20ca455c4a311f2 0x42a5afc82708e6 0x26ac2374b63903e) (w 0x1f45a9892a9357 0x1fb428c87f096cb 0x11ee2cf847a96db 0x2522cfc0370385)))) (q (q (q (w 0x16e02d805506be 0xe2273c4e70aa1 0x4540df40398066 0x2dee03d81c296f3) (w 0x13f24c2c17b1309 0x11140854b818666 0x5b60b6810a9707 0x4ca1b1c3630a79)) (q (w 0x3f430840238046 0x4ce28c879c81fb 0x81229ec4730a99 0x2b5a308c0b3134e) (w 0x2ac1ec49a7827a 0x129c5d484a8970b 0x59e0b38422970f 0x27e2100c0a70401))) (q (q (w 0x27e61c583910532 0x169c29c83670ad5 0x2e3e02482089717 0xf725c8c4d50955) (w 0x2040e14b938556 0x2e6608d81c0972f 0x5b25cec32b165d 0x5b60e181c50232)) (q (w 0x1b441e689310af9 0x24c6461887d0cd2 0x6ca5d2c08310b9 0x1abc27f4ba782ca) (w 0x80c4da8b828d5f 0x76c0ef8b828407 0x8440b286ae936b 0x4ac470816c8d5f))))) (q (q (q (q (w 0x8125d4c11908d2 0xdcc41c4bab8446 0x2ebe2d385949073 0x15a25d9c5810021) (w 0x2d0c3d24bb78a5a 0x1ec43d987af0f4e 0x1f4415987f29687 0x2ace2658ab29777)) (q (w 0x1c645dec3a91481 0x1cb25dfc08d0f52 0x2ef6046880b177a 0x22225e0c0e50dd9) (w 0x13344fa48898466 0x2f0e402810a93eb 0x12425e2c8130215 0xd140684bc78556))) (q (q (w 0x2f261198aec81a3 0x277a24ac2330929 0x25a439149df8276 0x26142ab8a869797) (w 0x14fe1b4853e8aaf 0x7c40f9801f0269 0x23b40e141358466 0x12c4764bcd82fa)) (q (w 0x15ec4d9813491db 0x26ce10884c509c6 0x2f3e22584470acd 0xbec13682b31049) (w 0x5ec2884bd185fa 0x184c24e814097a7 0x9b426782fc8283 0x27fe08289fe97ab)))) (q (q (q (w 0x1faa55ac4d31569 0x168c25684890942 0x29a25ebc2ab0852 0xc5418f87cd10b6) (w 0x2f6630f8b0890b7 0x2c225edc3eb0c55 0x10742be4bdd83ae 0x8444d387a497bf)) (q (w 0xbc4634be18416 0x3845f2c6fd17c7 0x2fa60b080d897cf 0x2342d08be714a5) (w 0xc842cd842497d7 0x2fb61d083a50c5a 0x146c19183210c59 0x21945f68879111e))) (q (q (w 0x230c47885c111b6 0x1a1c04687e315da 0x9042dd86850862 0x1f943dd8beb03aa) (w 0x1dcc3f784c70eb2 0x2fb40c785ba97d7 0x236c43285510a9a 0x2bb446188f10b82)) (q (w 0x8ec5f0808d0fc6 0x1f943dd8beb047e 0x11cc26387eb0eb2 0x2b5a5f5c7730fde) (w 0x168c09e84a30b12 0x2d861908b6097db 0x2fbe1d083a50c55 0x4f42518ad91155)))))) (q (q (q (q (w 0x1e943b98ad98b46 0x1dca5f9c23317e3 0x1e945f98bed97da 0x10a43f58beb0466) (w 0x2fce017815697d7 0x55c187812f178d 0x2dc25e3c5a30066 0x15442a683a1031e)) (q (w 0x12c45f74b718486 0x2bb42e084f3111e 0xc7c5e387cc97df 0x2a0c5f7831509de) (w 0x1bf45f38b7103aa 0x1a5c30f88650ee6 0x1eec57685a111e2 0x10ac26587590fca))) (q (q (w 0x15c43f7847317d6 0x2fd62d487e3011a 0x1c7c5fbc0e11239 0x15025fccbdd0486) (w 0x5ec44e8585033e 0x8cc3d28b0d150e 0x2fac21587ed17ea 0x2343754beb8852)) (q (w 0x2dd25fdc4c717eb 0x2eb643e86d1175a 0xa344b681631585 0x2f5c251883d025e) (w 0x168c3ac87bb095a 0x2f2446e87e30852 0x169c3f884c7011a 0x113c5bf4bd797d6)))) (q (q (q (w 0x1f345eb84f31526 0x1f943dd87ed1656 0x2345e488dd0b82 0x1fac3f0885b098e) (w 0x11345f585a70fc6 0x4d2227c5a30852 0x1a142f985bb0306 0x223c22784f50862)) (q (w 0xfbc1f587e110b6 0x16842e28bad07ca 0x11342d187590fca 0x2b643d284c7011a) (w 0x1f8c5f38bfb0486 0x169c3f8877317c2 0x113e21487eb17d6 0xfbc1f5818d0d21))) (q (q (w 0x12bc4bf857b0486 0xfbc1f5862c90b7 0xc841ac869097af 0x2f5c5ba8ac71482) (w 0x2a4c42d82190b76 0x21f430a86a30da2 0x2f1a42dc4af098e 0x93a5e3c7cd062a)) (q (w 0x2f9c42d424f831a 0x1eec227842b0ee6 0x2342a187590fca 0x2fac2d387f10fc6) (w 0x89f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(5,6937391252185562137352696987500616),(8,11677712446),(11,109412682498185),(13,12618090910408166268950),(16,17248469046),(17,3689686616603290329122),(18,56825896802486888877424785),(27,14429921343),(28,7674777876003038527624),(29,16376553698),(31,16309256411),(43,7159938205905548295119050396401693),(45,64382089098023535004270728),(46,990894734506721437),(47,87971467542670),(49,74962182506742967994884294),(55,9482765999298917818474),(58,14430150809),(66,12483739711),(67,133605361270971),(68,927841585306673206),(70,95),(72,133605160050838),(75,9298230999068712853711),(91,299614738546193165875191152672),(92,25942769225122153660684405521167855158816384720922),(93,819751349784854582),(94,12618090910408166268998),(98,12618009843415447429145),(101,981868288160776225),(104,8966144560948835467414),(107,133603280773274),(126,174279304314914),(136,161632974454823),(137,161635054706694),(142,1842038774759366690),(148,127008090284239),(153,9150404784419448447030),(154,11585897409256698110002),(159,71939794188743396533059756),(160,131406874640555),(163,1058473471284658342),(170,1071952929991278631),(173,1040432130981970062),(176,103366643630231),(179,1393961290683434601119610278107118869296709661),(180,513465336927273011),(181,4206308040657842102306),(182,69823878640316744065187990),(183,1026921882392559784),(184,1121529913046130869),(186,1121529913046163637),(195,921139219441970303187357958226),(196,34714767393885933439736153246948746368830727987234),(197,12214984758),(201,851281496925184150),(204,1135026963334570077),(208,33248928441669358700707866),(211,13356212885382383886434),(213,272375221794155386476199108637),(233,1441184319908610073),(253,42540427918935221559256470052949688475),(255,71939757259216007539810446),(256,846779546229620893),(257,71939461931154746920763562),(270,104575551798932480008347677),(283,11585118260682304167978),(284,129207314825423),(295,36272091640017462015500322),(296,13872496536163193389109),(297,14794739153262386675778),(306,133603213525146),(312,12282232986),(313,309521584070639501101639598142),(314,12027664488512367419398),(315,1282437145588709876344517400990511179273355296),(316,55501881161928667857851224503502848072),(318,121510465020054),(323,589330189346772642945501290638),(331,71939498968770178855420046),(333,8597218685024632193230),(334,1135040156668993653),(338,119308287082633),(340,9482765998198265340010),(343,34760417753075723381891134),(344,1121523315976560841),(348,12175256455500821782538),(349,8966104026902922125513),(350,55501962291568291390370549320192196678),(357,589330189346772642945501094030),(361,13356357000570392559697),(364,11806479223652149010464),(365,13355938164155175641165),(370,1058466323519676623),(373,98967724851368),(374,977399328853983289),(376,76473745663674071132086487),(377,36271648864116496652468258),(378,299616854830487293131156373538),(379,15827743316089871466576),(385,995415378108162204),(386,3481959),(387,100616052613262),(390,963865984279191577),(402,1099011915781652655),(404,1062978719843999946),(406,517249969341432039186687935647780430217282),(410,1522266157846528083),(411,120409141239978),(429,247613398103517356857493970978),(433,1135041812513841332),(434,71939646596776410226475208),(439,100949254004974105169363023),(440,1067478470241165512),(442,36574064795464792835342392),(445,74962182506742967994745030),(450,1121523865060548665),(471,1896081971361931320),(472,299616552193190518950048956448),(477,14497276117),(479,136354006220952),(480,511805285337479959051515661745160391819330),(484,100065290084406),(506,2515266406971510306941989988876316),(507,12322888965331752706122),(509,626472924476854018960980017339),(510,1026942225773822109),(516,138553297944732),(517,3023201),(527,1842040973782655010),(534,194620672491619),(535,224308023312483),(536,194621209395299),(538,15705358563),(539,16242229475),(540,16242262243),(551,9482590280838460129342),(553,3547447),(571,299613227610234533880162320418),(573,240187873930720264126225162266),(576,1693419987794591800),(577,128108541313192),(578,9150657044280012767398),(586,4058707067570382848026),(587,100066363940918),(589,10738647067),(594,8670987641972487217325),(601,129207382008015),(602,113261912383542),(605,126456051916854),(606,138554371817676),(607,130307833036972),(608,138554371571884),(622,9334903784443359903912),(623,1116992766971658265),(626,114859759342597480827494432),(627,299612925157463746132197179424),(637,114852565067372739238002739),(642,4464575984982540206105),(643,1058448728716075162),(644,1117027414004367539),(645,1058459725644292241),(649,1035946125889749142),(655,3984965147614729855008),(659,13724918087124272185396),(660,13724936101522781667380),(661,13724936103172250435636),(665,8966189605742276329642),(669,102816485294234),(670,1693419988130259000),(671,1135043461982658745),(672,9298276039463032750258),(679,819754099772031030),(683,77682782163752040904728759),(684,1035948325248549014),(685,29319808829438021958082586),(686,75264598406563314047271062),(704,12483674175),(710,76473524203656097062863002),(717,500916249595990120877827675837286534676546),(719,968374537145204799),(720,237501894344766),(725,1751936541212622854),(726,8781686124661679145102),(727,1769950939722104838),(728,1787965338231586822),(729,213311967100962),(730,963869287847886934),(731,1823994135250550790),(732,1071983718195601507),(733,224856839192610),(734,1666447868322136114),(735,15532437764030356406310),(736,3481969),(737,2810167),(738,3547451),(739,309517352055422027111600873532),(741,436899747296043070),(742,12987007780782785364000),(745,3318043),(746,3350811),(747,3514653),(748,133605831155925),(749,218259769425954),(750,14499591248083033849922),(751,3187043),(752,12416393279),(753,1058449279075868826),(754,3186983),(756,3350823),(757,12214722614),(758,307042076882518961542083969090),(761,3350827),(762,1094503917571219669),(763,14315123807345938333762),(764,3383607),(765,33249039131141550371225625),(766,8523422700980246069390),(767,71939720325195463474405518),(769,133605160050871),(770,3383611),(771,173180464119870),(773,8781708649256550088878),(775,14698094734),(776,120410080772283),(777,16040878255),(783,3547457),(784,3187015),(785,247613398103517356855681695750),(786,63145348290970495287153816260730904605),(787,3318087),(788,3318091),(789,14942313105852063088706),(790,15052993570294320398402),(791,136355885244595),(792,247614002861602096447494873094),(793,118209782169742),(794,113809990828177),(795,118210788769875),(796,3187019),(797,34760011924706101771681818),(798,17181794535),(800,15436210287),(803,8781695141208057569449),(804,3514703),(805,3187027),(806,1071971074416623791),(808,1121529913046376658),(809,129207314800733),(810,2332717293200714834256562932154390),(812,3514711),(816,33248928306544325905694746),(817,73752592536779443454320793),(818,1544801199621603384),(820,3514715),(822,1094498968963571890),(823,77380587606835734288760988),(824,94905288935628472513347613),(828,972895730301067417),(829,240188780772735502628699062304),(830,309521584107528491697550639166),(832,36574064790961193207971896),(833,109411845440759197577207819),(835,17249009789),(836,11806195462790361382941),(837,284757342233196325944452268046),(839,27506309415048039130251290),(840,297140974714950986839901093940),(841,3383659),(842,3416427),(843,3481963),(846,8670987648019868377263),(847,1071970522513064081),(848,272373408220917990300324544582),(850,13892968618),(851,16980582638),(852,69823878784448976383066262),(853,12765709902292852490266),(854,9298230999068712853706),(855,37783212025555599678201911),(856,3416435),(857,3449203),(863,1135011022027186332),(865,1396182408629731366),(866,114852565094403134571905113),(867,18136064257745605194104854),(868,4612167960768430080062),(870,1053945129088696474),(871,1139547611231781052),(873,29319698144468883111936022),(874,247615514018881117783834509318),(875,33249039104112804841963552),(878,109416789780675346681192522),(879,71939794188743398680805580),(880,37782990583552575351013408),(881,1139544311555596466),(882,127005338452137),(883,29319845736440270149648410),(884,76473745623141674552754376),(885,176478999003198),(956,8523422699330979070151),(1052,118207701770264),(1053,9335079442422691332250),(1054,1504255607157899334),(1055,15436726383),(1056,13651113095330338922551),(1057,1612349146718330947),(1058,1612349146718330915),(1059,1071985915339841611),(1060,1071970524325290126),(1061,1026937277300465809),(1062,15436464239),(1063,3383655),(1064,140752857792632),(1065,118761685926041),(1066,136354877743200),(1067,1117019161626460249),(1068,8486186887577254764633),(1070,1040432681274695830),(1071,684626316318482521),(1072,14497276114),(1073,1094503917571219657),(1074,3449209),(1075,133605831188693),(1076,129204092665919),(1077,133605831123122),(1078,1026940026482163865),(1079,12215238719),(1080,1657384043480358991),(1081,3088737),(1082,299612622926008835875686055961),(1083,299616551934922587820161171488),(1084,1693419988130259032),(1085,133605831139506),(1086,227056533880894),(1087,13356577675302262276170),(1088,113811735830682),(1089,1878064824006098994),(1090,34760565381074805980643366),(1091,17181761743),(1092,11437499272096421175334),(1093,36574286183415275114184760),(1094,130853628919847),(1095,33249039131139350811099168),(1096,9445872510601139028172),(1097,8412701700842472407194),(1098,113811198886030),(1099,8486475169637500305608),(1100,1562817797355700284),(1101,101167352135833),(1102,16308994235),(1103,4464634540025644253246),(1104,1855549574715605048),(1105,103366643630222),(1106,1058466873409683663),(1107,128655344099497),(1108,125908511481958),(1109,9298230999068712468650),(1110,1058448728514674830),(1111,128107534688406),(1112,76171108344370893549813914),(1113,14020088512500382261301),(1114,30226724537062932370325538),(1115,13872514559911175979064),(1116,1094478076094898346),(1117,8966158066798841749654),(1118,14765744338),(1119,10738704526),(1120,2629947),(1121,235302871089214),(1122,33248928306542126614069270),(1123,1310862),(1124,7490080713748104462364),(1125,8781695141208057634991),(1126,3121505),(1127,118208238657678),(1128,118208238665881),(1129,1040450275608436886),(1130,963866537121988686),(1131,113811198836890),(1132,14698569870),(1133,3514721),(1134,3481935),(1135,3449143),(1136,101167352037527),(1137,3383643),(1138,12349530278),(1139,2842939),(1140,3416379),(1141,851266649558089786),(1142,16376553623),(1143,100615380688935),(1144,230904824578110),(1145,1139531116141191322),(1146,119861130412127),(1147,139104933011682),(1148,1071985919098724522),(1149,117658146824271),(1150,2629943),(1151,140754468774108),(1152,3449175),(1153,3383639),(1154,4058720595963397201945),(1155,1117010367546572857),(1156,1040432131183337622),(1157,1139536064883155144),(1158,1117010367546597430),(1159,2892119),(1160,3416445),(1161,116010826260658),(1162,136351656443961),(1163,140754468774076),(1164,1135006073687965820),(1165,10738679961),(1166,12550668441),(1167,9445872513350522044600),(1168,133606032556210),(1169,16309330098),(1170,1071985916481233062),(1171,1062978718233223343),(1172,12214599743),(1173,113811198787734),(1174,17181565103),(1175,113259362132049),(1176,40378910950394528386575340148883947546),(1177,1139547611231699122),(1178,1094504467595583658),(1179,1425470),(1180,1071983717189542030),(1181,3911160132179350274058),(1182,3383631),(1183,2892111),(1184,3416411),(1185,1491118),(1186,85770296361021),(1187,1094503917571162290),(1188,12215238750),(1189,1044962120432017583),(1190,8929260079443331440723),(1191,138548934582331),(1192,1035930179346415677),(1193,1089973374874959933),(1194,138550143320125),(1195,13208413752811003101222),(1196,1035945575864721494),(1197,1053905541636317280),(1198,16309330130),(1199,140753260429406),(1200,106390084249006641569333277),(1201,133605831172274),(1202,140754200338616),(1203,102816686727318),(1204,102816686727321),(1205,1504255607157899278),(1206,4612181466067404996650),(1207,138553096110173),(1208,1071985917487980717),(1209,120409074057386),(1210,14698152089),(1211,3383667),(1212,86321998798998),(1213,118208037339289),(1214,103366643867802),(1215,1711436585058926652),(1216,103366643802285),(1217,103366643761203),(1218,76171477315281164759933111),(1219,102816753819802),(1220,12550586510),(1221,1071959527396843662),(1222,284754923200821343185275166746),(1223,12550611086),(1224,12349530290),(1225,247607957310063223078268256262),(1226,13872496542212319518776),(1227,1139547611231781084),(1228,117658549952598),(1229,16308961463),(1230,1135028616293875868),(1231,1153055661334347951),(1232,136349642858551),(1233,837768498281513018),(1234,120960977617083),(1235,129205234262191),(1236,1630371791766306890),(1237,8781690634858846077094),(1238,8966189605742343676070),(1239,134156727582907),(1240,1117005962520502327),(1241,10994822481663438053426),(1242,1121521114201645228),(1243,11745222752),(1244,19109822912278910582534009236425588762),(1245,139100771688618),(1246,113261442883662),(1247,130307833036971),(1248,12282282144),(1249,435603970086660710456275354343698753585184),(1250,13651108582383788974135),(1251,9335079442422691348680),(1252,8486321992267675230262),(1253,128657558978720),(1254,11678212159),(1255,102266326605882),(1256,1071958977640972346),(1257,267427390867306544109615136794),(1258,1071960626908471438),(1259,94904919870141509616984090),(1260,10402660410),(1261,62870083174197565844455560),(1262,109412029921715683303440426),(1263,9335124487216131694765),(1264,1139539913509036205),(1265,9150287705671201398812),(1266,9150566928848098377817),(1267,1695887),(1268,837755298839748666),(1269,1076478522535829654),(1270,4206317070949995151394),(1271,972895730905194646),(1272,1094495120404332698),(1273,3449191),(1274,100949253964441708053258310),(1275,14429716637),(1276,8412710711340798935190),(1277,114363102478511),(1278,1094501167718318230),(1279,136351858401432),(1280,14429937824),(1281,851282596168302748),(1282,12175256455500821782571),(1283,13872496542762007986201),(1284,77380440032889742756085960),(1285,15680227917992938782762),(1286,614089292400864661346956189867),(1287,113813011087535),(1288,126456253759655),(1289,8486326530506415726742),(1290,1035928531555958934),(1291,1094477526070509718),(1292,1094477526070542490),(1293,30226244885683271100694562),(1294,6899906538516784529551),(1295,1053962723422486682),(1296,8043744272225300602907),(1297,12214992959),(1298,17248469055),(1299,289708195769706060924267692066),(1300,1094495120471548054),(1301,133605092802710),(1302,1094498968963555482),(1303,1058466322915647686),(1304,9445854496201354322089),(1305,1153058410180837545),(1306,128655075131455),(1307,74961333870937287085834423),(1308,120410617782426),(1309,1094498968359362743),(1310,133056142303399),(1311,309521584070634995852476137528),(1312,33249039131141550371225632),(1313,2353044272575195520487022754652223),(1314,3948017612972844769342),(1315,37782990583552574948458558),(1316,14056855885013754511392),(1317,1099011915513651410),(1318,1053963273782280396),(1319,17181794511),(1320,11806479191216153165853),(1321,1950092727538876448),(1322,120409141239986),(1323,12550815914),(1324,126456051843135),(1325,2941275),(1326,819754099772031039),(1327,100066027626524),(1328,134702725243050),(1329,141295566651488),(1330,10537279630),(1331,1040449725517127830),(1332,9298217483321558556876),(1333,77682819057231393572929642),(1334,113811198918798),(1335,8781708649256550097071),(1336,119858981978175),(1337,1693419987324829721),(1338,138550679928895),(1339,102816552321087),(1340,1071971074416623761),(1341,1071971074416189511),(1342,84122707042446),(1343,2097263),(1344,13892788369),(1345,222108060123170),(1346,100067303350335),(1347,1099011914909311159),(1348,120960977592525),(1349,9445854496202360815783),(1350,14698602638),(1351,11806443162419402809376),(1352,1121521666105204940),(1353,1657384043413250121),(1354,1666466560019808338),(1355,120407261945998),(1356,120407060521102),(1357,5192920855579188991284658006556839),(1358,8486470663288825380953),(1359,133604756594739),(1360,104576031423286146071388186),(1361,11678261405),(1362,9187550532427431878822),(1363,299612622593935916802236678166),(1364,13208413752811003330630),(1365,1396146674501828630),(1366,1153060608666992733),(1367,106389051217824415813804064),(1368,33249039131139350743990304),(1369,284758853980834210783664201807),(1370,1058466322915647630),(1371,1094495670428696791),(1372,228705801322558),(1373,309518258860476208074383949853),(1374,5111697105609126974668472567947296),(1375,8377170021388453065394537611518026),(1376,7969714099905612644415),(1377,37782953631507185939152930),(1378,13577366647034503503951),(1379,37783212003037601273184318),(1380,1585320401323024416),(1381,9150422813659485626426),(1382,117657945710681),(1383,33248928306543775545901082),(1384,136349643120727),(1385,1026924631305846952),(1386,1657393389329047629),(1387,12617998506),(1388,9482761490200591294639),(1389,118761685926067),(1390,941366135265755279),(1391,10335993889),(1392,120960977658010),(1393,13872496536165005320217),(1394,136353804386393),(1395,9298212923638247186507),(1396,118761685459027),(1397,7896134288640320413774),(1398,233103847833662),(1399,1855543526864781392),(1400,1053925882802675799),(1401,9298276039463033012434),(1402,1139536064882999453),(1403,1089954680358510679),(1404,14020088512500852416604),(1405,1094503367748239538),(1406,17181794479),(1407,1071984816164249742),(1408,12550865079),(1409,31133418919791602167971862),(1410,73450951463264434129682638),(1411,1076460378244366399),(1412,11806353090426855424025),(1413,1153058409174188184),(1414,117659958689855),(1415,10738704534),(1416,118761684885575),(1417,130306826453197),(1418,118761685827735),(1419,14497276102),(1420,17181761711),(1421,118761685459015),(1422,623996742166823858302160109778),(1423,15680227915793647288390),(1424,1135022565288525917),(1425,100949364644907249755070534),(1426,77380440032864450968412310),(1427,1094504467595583690),(1428,1139544311555875029),(1429,1135036313882026191),(1430,67963555881686665011508213253602033687),(1431,120410617364573),(1432,916177787583101432530488442964),(1433,71939683476728467378503822),(1434,120960977207450),(1435,14765744330),(1436,108203104102101054196080678),(1437,120960977617053),(1438,14765744203),(1439,71939757263726204840788110),(1440,8781717660852777509030),(1441,40213893525859272070707472436092682254),(1442,1071983720075436198),(1443,12323339328593695793231),(1444,986391685037965469),(1445,1135043461982617789),(1446,1139544311555645621),(1447,12282232989),(1448,12349530272),(1449,12349530267),(1450,7707625170971151912696707281289250),(1451,1094478076094898330),(1452,1135043460975263849),(1453,16308953254),(1454,100616052621465),(1455,1117025763930816617),(1456,13577366648683770945613),(1457,1116991675178483832),(1458,113811803005103),(1459,127008090284233),(1460,1666447868389384242),(1461,1094477526137757862),(1462,9298249001915302977622),(1463,205065629892642),(1464,4192975679358904340351950755048092708112711712),(1465,139104932946151),(1466,33249039131141549834354720),(1467,33249039131141549767245856),(1468,6789226075725204103318),(1469,968375087236792473),(1470,33249039131141549767245853),(1471,30510073364564858432969282645061969920210143592514),(1472,13651113095330339184727),(1473,124806650757288),(1474,990912328102273181),(1475,1090000867967975594),(1476,9187550532427432140998),(1477,1139547609755197624),(1478,1153058410179797049),(1479,102816283967639),(1480,1058470170803429546),(1481,120410617364555),(1482,1121521666105114777),(1483,118209849516210),(1484,1040432681274720431),(1485,11806479191216354689056),(1486,120406858768467),(1487,1121529911972421813),(1488,123314123368387317909225538),(1489,9335124487216131956941),(1490,1040449723772100783),(1491,93695994050526330485137430),(1492,589329282578656969630783209641),(1493,1139513522210095258),(1494,309518258860476210273407434784),(1495,1139547611298758844),(1496,35063092015411040652771390),(1497,12483674206),(1498,102816619479190),(1499,9445872513350522175672),(1500,1135041812513849533),(1501,981897975645864011),(1502,599208922659894945634360737824),(1503,460559638259914330549531394080),(1504,684626314707345437),(1505,98967590600800),(1506,1035926881885814886),(1507,492771573091752463540210551358051429523534),(1508,233103847833659),(1509,842274297669746712),(1510,134156727550135),(1511,140754200338648),(1512,55500015477353159184325238437018460174),(1513,1099011913835569335),(1514,100949106390486919353589774),(1515,123315045737123898500644930),(1516,15975317251085214089241),(1517,1002769214442806694868157005890),(1518,11806461196059500052505),(1519,114852565071879088047095841),(1521,11745362065),(1522,117659489534038),(1523,117659488927777),(1524,103366643679386),(1525,9482743464248954609750),(1526,77682819021211393116823638),(1527,4516065617647096337769238100625195173423857696),(1528,77682782127723245696892986),(1529,130853629149329),(1530,21542846526),(1531,12550610977),(1532,6490900968027095294366975881871416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac3f685571601 0x1e943b98ad90fd6 0x169c2278233161a 0x22aa227c42917d6) (w 0xf943f0485b825e 0x10a427c8b2b0afa 0x45c2da4ad98ae2 0x14c41308469094a)) (q (w 0x1fb4287886b0aa6 0x4d4158815d15b2 0x1f9c26487cd0ee6 0x1fac3f484290b46) (w 0x113c21686850be6 0x2abe1d28aae8aa7 0x16a256cc3ef17b5 0x181443e89110aa6))) (q (q (w 0x2342b886150c2e 0x1c7a2a9c2110fc6 0x2f6e07080e9123a 0x15c4214855317e1) (w 0x181c09a45538fd6 0x90c0c681831366 0x2342dd877317ce 0x8442f987590fca)) (q (w 0x10b434285530c0f 0x15c42148bf1089e 0x131443e45538fd6 0x154c30a89b3811a) (w 0x146429289ec97c3 0x1b2414a888e97d7 0x6342dd8bd70646 0x2f9c4bf857b0486)))) (q (q (q (w 0x26cc04687e30da2 0x13143ac87e50f76 0x54a5f8c773095e 0x229e2d18485114e) (w 0x2f865f08bf10aa5 0x241a5fdc7a50422 0x2f9c12181c91732 0x121407f8ba89733)) (q (w 0x10925d4c5a30236 0x2f1e2628ac9178e 0xf7c1f28b850fc1 0x4bc24882ab178e) (w 0x1a5c3b986fd15ae 0x2f6c26284af15da 0x26cc04687e30ce6 0x2fec105821b0e7a))) (q (q (w 0x21722a9cbe10aa6 0x121409588e191c2 0x2e162d188cb0236 0x169c22787e90852) (w 0x18140b2813497c3 0x2ff6004811297f7 0x18542fc86c30366 0x16ec106815f0486)) (q (w 0x1f9421686850bd2 0x2f9c3f7844f0eb2 0x169c5f089070f1a 0x10ba2f4c5530fe2) (w 0x83408685bb1112 0x237c30a8243114e 0x121c26288f110fa 0x2f843c689070bd2))))) (q (q (q (q (w 0x10a43ac87e517ce 0x169c046844f0fd2 0x1dcc3d285530fe2 0x10a45f687ea885f) (w 0x17a621785530fe2 0x17a2453c08d10f9 0x17945fe4be19366 0x16cc5f6c6c30366)) (q (w 0x2dc42a6818f09f2 0xe841ad86c297ff 0x1244447810d05a2 0x13b42788469178e) (w 0x1a5c5ff847108f2 0x1eec2d08aed08a6 0x2f6c04687590fca 0x19cc3c685e9098a))) (q (q (w 0x82c56b812f0d82 0x1fbc5f0861517f2 0x113c3f48ba9120e 0x1bf42d387e70852) (w 0x1dcc21785a30fc6 0x12121adc5530fe2 0x1082217c46915fe 0xe8431544858d8a)) (q (w 0x46c2b088e48aa7 0x168c58687731196 0xd6c22787e90852 0x2c345d487728ac3) (w 0x113c3f484290fce 0x15841ad82330f4a 0x113e051863486b7 0x9822b0c0a11235)))) (q (q (q (w 0x127c18745e9867e 0xc5437e803302b6 0x2db442046c58b46 0xcc55a48418fda) (w 0xc5418f87cd0dfa 0xc7c36287cc95ff 0x2ea609c89b48d8b 0x2af20ffc46503fd)) (q (w 0x55c09e87a514ca 0x13a426487cd0066 0x23437e85a309c6 0x2f6e3b98be70b4e) (w 0x142c45285e90fd9 0xaf42b987cd1662 0x223c14a828d09e6 0x18fc3278aff0512))) (q (q (w 0xfac30387e10c5a 0x1ac41ef83e507de 0x2eb42e088dd0c3e 0x8445e485a11572) (w 0xd6c3f387e50f76 0x169c3f8808d0dfa 0x2f6c3b987e317ce 0x4f45f9450b8fd6)) (q (w 0x1dcc2d1850b0f4a 0x1fb2285c7eb0dfa 0x90c30a8bfb0552 0x1cf2154c77317ce) (w 0xcc154820f14ca 0x17bc2d481ff0ee6 0x1e942da81810bb6 0x4f409c878d120e)))))) (q (q (q (q (q (w 0x5640ab811b022e 0x13243f487cd0066 0x168c3ac87e5098e 0x142c3f586fd0ee6) (w 0x25dc27688a083ff 0x1e3448388410d5e 0x2db43f687f106b6 0xbc06d42a98fde)) (q (w 0x3842f4c0990bb7 0x16cc0ae8bec8bdf 0x153428b85250a1e 0x115a303c86511be) (w 0x4462398aa90222 0x562420c50b0b51 0x1a7c3e648a1805e 0x2aa422b8267021a))) (q (q (w 0x1a7e239835b0b46 0x242d985e50225 0x114c1218889041a 0x5942d088c50c3e) (w 0x143c03787cc8227 0x1b0c316815d1646 0x2dd4131810d0742 0x16ec2338469111e)) (q (w 0x83423884f108f2 0x2374432824316e2 0x2bb4478861f08a6 0x1fbc2d187bb0b42) (w 0x241c08987ed0ae2 0x11342858b850f1a 0x2343b987e317ce 0x1f943ac81ff1082)))) (q (q (q (w 0x17b61d085ec80df 0xc7c4388ac9111e 0x4340ac80330f9a 0x1a8c18284570d3e) (w 0x1eec43e8aed0ce6 0x1bf41ad85a30fca 0x2f9c046857103fe 0x11cc3b988410fc6)) (q (w 0x1092452c50b0fde 0x1a7c2a884f30bda 0x213c43285c111b6 0x185430c861b0c3a) (w 0x17b623987e50f76 0x1bc30dc8a50fd1 0x18b4168896a80df 0xcc1d083a50f9a))) (q (q (w 0x5644478b750056 0x83408d86c50b76 0x1eec08982430f1a 0x1bf42d187590fca) (w 0x187c226877317ce 0x1fb457688dd0b42 0x1cc38f46c58866 0x72448381d710ba)) (q (w 0x1b163f787730d8a 0x186a13ac31f04e9 0x2343f1806f0d8a 0x1be3f5850b03fe) (w 0x1fa448385ed17f1 0x1f3408b8115063e 0x89c11180330b6a 0x2b5c0a981570416))))) (q (q (q (q (w 0x2f9c03787a5027a 0x21042b8808d0fc6 0x168c28587ef03fe 0x1be3f586fd0ee6) (w 0x2d1423780330505 0x8a0ffc5a302b2 0x26a424782190422 0x2bb430a869717e2)) (q (w 0x2343f884af1366 0xd6c3ac87e50b4e 0x1a1c011c06f098a 0x189c13a8bee8507) (w 0x44422b800d0bce 0x2f9c1828aa90d3e 0x1eec04687e315da 0x131437e835b0fca))) (q (q (w 0x1fa423981a500de 0x8c3f78773170a 0x11e41688a2684eb 0x26a42bf88b30af6) (w 0x23c434b89110c0e 0x12bc2628bc91572 0x17bc529450b8422 0x4bc24789d30d36)) (q (w 0xaa4285802f02ae 0x1eec2b884af0422 0xd6c2d187590fca 0x1fbc26286fd0ee6) (w 0x8c13a89070f1a 0x13b424742a980de 0x90c3618b7103da 0x114c34b88650226)))) (q (q (q (w 0x2bb44788be70c3e 0xaa404687e30b42 0x1f943f481ff021a 0x1bf43b9835b0eb2) (w 0x241c3c687ef098a 0x44e037802304ea 0x2a0c316832117dd 0x8340f6c51b0b76)) (q (w 0x90c34f8b710a9a 0x2f9c30f830510ca 0x1f8c2d08aed11e2 0x44c2398283011a) (w 0x1dcc3ac87e50f76 0x1fbc03784c50dfa 0x44e0118275120e 0x13bc154c3e716e9))) (q (q (w 0x2cc247873d0fc2 0x2b5c102812f014e 0x2fe4361820b02ba 0x2bb430f84530d2e) (w 0x1bc262835b0b42 0x9d4483878d0fde 0x43408987a50046 0x2f9c04686fd03fe)) (q (w 0x7b2089c7730fc6 0x1a7c5b8854d0a3a 0x23c430f830510ca 0x1f943dd85a115da) (w 0x1bc26286fd0eb2 0x1fa42398275120e 0x23401187ef0226 0x1dcc14187e317ce))))))) (q (q (q (q (q (q (w 0x7b63608b708227 0x2f1c44782db0aa5 0x13b427884791506 0x1eec1218b71041a) (w 0x1bf41ad87590fca 0x10e427a80230fde 0x1f8c5f384870226 0x1a5c2d0861f0ee6)) (q (w 0x236c478886515da 0x1314141808d1186 0x5f45cc41ff80de 0x187c0ff823b120e) (w 0x13143b9808d0b42 0x44c21a84390046 0x2b5a0ffc06f090e 0x2dc410584ed034e))) (q (q (w 0xd6c3ac87e517f2 0x10e427a80230fde 0x7fc3d284870226 0x187c3b987e317ce) (w 0x219457686970b42 0x23403784c511e2 0x46c5b542758506 0x1e9413a81c9120e)) (q (w 0x44c21c843503fe 0x1bc24387730046 0x1be34b848e8047 0x2ed2089c0ad0a0d) (w 0x9d608d81ff80fa 0x2622141c5e11135 0x1f40e3835b829a 0x2c3411987a514ae)))) (q (q (q (w 0x2c340bc80230ee6 0x8e01182330f4a 0x10cc285c1171549 0x131c3f4451b89aa) (w 0x12bc0378bc88aa7 0x17c45fd45e7898a 0x24aa2f6c01f0b6e 0x7cc03385ef8132)) (q (w 0x8cc2fc8605174e 0xc544fd460782ca 0x7c400485ec8c37 0x18145d3888903e6) (w 0x8cc12186150bf2 0x8c2d2400982ca 0x1bf2313c4c30bdb 0x229c368469b805e))) (q (q (w 0x1b16257857b0d3f 0x135419287eb0a2e 0x84411980230b4a 0x17a420c7a50c4e) (w 0x10ac2de489b80e2 0x54a2dec7eb143e 0x26409785bd09aa 0x7cc0f888f5021a)) (q (w 0x25dc43e86071112 0x90c30a85f90c0a 0x1fb40b282110466 0x1f8a2dec7e90f1a) (w 0x15a41c984710a3e 0x10ac35785170ad6 0x13543e687eb095e 0x241c2f6802309b6))))) (q (q (q (q (w 0x1e343f685bd0392 0x125228fc7e90f4a 0x1f3406d809911f6 0x3842f684db0d36) (w 0x1fb40b282110a3e 0x17b228fc7a50f1a 0x210428f856989b2 0x1334004451f8c4e)) (q (w 0x16f658c87e88013 0x1b1a34dc023098e 0x362357c10d00ce 0x125404c86c78096) (w 0x2664046821102ba 0x7343758b089083 0x8cc04688410e3e 0x147c3f182110f1a))) (q (q (w 0x16d228fc69b0f4a 0x2d02375c22b045a 0x2edc5ca8127096e 0x7b2093c1e51466) (w 0x2ddc3e641ed8c2a 0x45c2a9484189b6 0x22ce1f3821c914b 0x16ca295c3550a55)) (q (w 0x132446a45e58bca 0x165437588a502b2 0x10b246ac4c30046 0x16cc2ef84c5098e) (w 0x10ac2de442d89fe 0x145c21645bd8046 0x177e0a58a02885b 0x23d61eb851716d1)))) (q (q (q (w 0x165419281270dd5 0x8c3f3852d132e 0x8cc34d85a0824f 0x241a47dc08d0f4a) (w 0x23ec30f8243024e 0x57428f87f10466 0x1e943c681650fda 0x267e296899e93a7)) (q (w 0x1a6c501c233114d 0x1c7c0e682430c2a 0x1e9411989d314af 0x1b1c09349d38f1a) (w 0x187c04c8243120e 0x23411985a1092a 0x1e944e9869b01d6 0x1f32093c51f0fe2))) (q (q (w 0x90c00486150c0e 0x2611987590f76 0x22943758059018d 0x7c404c812f02a6) (w 0x130c075823303e6 0x1acc21688d480b3 0x240e580590c12 0x274c3f887590fca)) (q (w 0x49c3f687a50a3e 0x26448d40098f1a 0x234004849500b3 0x264e987a501d6) (w 0x8cc093c08d0b41 0x90c30f88fa885b 0x8cc004871f039a 0x265f3878d0f4a)))))) (q (q (q (q (q (w 0x1bf2303c0eb17c9 0x104063460981da 0x82c3048b0f0142 0x8cc4eb40098012) (w 0x26459a8a208083 0x267c2ef8996818f 0x1e344cc8a568bbf 0x2439e820f0466)) (q (w 0xd446346098f4a 0x10b2363c9590d37 0x241c121842d8c3e 0x8c58c86c70bbe) (w 0x83c28f87f10466 0x18243d280090e7a 0x229604684948d8f 0x23ee48d88d58132))) (q (q (w 0x31c0e6898d0929 0x189c0b288fb0e3e 0x1e3430486c70fda 0x1e94004873d041e) (w 0x90c1d78618818f 0x145c29687ef120e 0x8c58c85950fd2 0x83c28f87f10466)) (q (w 0x31c3d280090e7a 0x18265fa8242875f 0x23d45d746198466 0x23c404c8a210d66) (w 0x241c0468233092a 0x1fb40b286270c32 0x1fc43c680c7075e 0x2439e820f0a3e)))) (q (q (q (w 0x14b42ca40c78f4a 0x31c07387e2875f 0x2102004c0090e7a 0x39c063c5ed0986) (w 0x147e119808d0fc6 0x1f8c38f80e9018d 0x1e941198607011a 0x147a063c00907be)) (q (w 0x31c39e800907be 0x8cc15440098f4a 0xaa62188456818f 0x140a004c0090ee5) (w 0x23da28fc4ff0a56 0x10e4235452b8866 0x197c1d54147828e 0x5a40f843ab8bba))) (q (q (w 0x3b45a741698466 0xc7c2578abd08d7 0x13543e687eb0dfa 0x1fc43f1808d09b6) (w 0x1dcc2f680090f4a 0x177608d88e08b2b 0x1bf43b9802f1135 0x39c074873d0e3e)) (q (w 0x16563f1859501c2 0x164e0cd81970b25 0x442303c42b0a05 0x90c215820d0bca) (w 0x23c430a81ed13e6 0x1f943f4847310fa 0x240d282330eb2 0x44626287a50fde))))) (q (q (q (q (w 0x2edc1d782a315e9 0xc845d041ed923e 0xe4c2dd888f1482 0x13fc5d8856f02c6) (w 0x115c28b847108ea 0x1eec472810d1516 0x2401187590fca 0x27cc55c86b10fda)) (q (w 0x1e9411987e911e2 0x15441ac85288c33 0x1af428f45298a9a 0x2ae434a84928c4f) (w 0x13543b9465f8856 0x7545f78a828d8f 0x1f34088831f08e6 0x1dcc26c84db0fd2))) (q (q (w 0x8cc3ac87e50f76 0x15c43f787a50986 0x2343f186c70fd6 0x77c08a88e48223) (w 0x1bae00486eb1083 0x7243f685bd0c31 0xf7c12185df0c33 0x8c43e8b750c2a)) (q (w 0x1e943f584c30466 0x1bac105831f09b2 0x1b1c08884db0f9a 0x1f8c2ca85ed011a) (w 0x90c1d786188bbf 0x21f45ba861507be 0x18663d282330046 0x16ec2568a930c59)))) (q (q (q (w 0xd5c10682db0b2e 0x1864351869507be 0x16f455c8b75111e 0x1f943dd87ed10fa) (w 0x1e9411980230eb2 0xc7c2ef88f70fd2 0x184c26c84db0f9a 0x1f8c36387eb0986)) (q (w 0x16542f68111011a 0x2d3c39e41118ee6 0x1f8c08880e101ce 0x5f44b141118012) (w 0x1d2c28c874e8b2b 0x131426388248bbf 0x18660e782428bdb 0x1ffa363c1cf0e69))) (q (q (w 0x822375c83707ca 0x261c35fc2050d7e 0x914124838291c3 0x4340ac801091eb) (w 0x55c00848fb8056 0x25661f286fe9237 0x1c3a07ec0fd043d 0xe64386421f81de)) (q (w 0xfcc38749638846 0x258e4b1898d8dde 0x1c5a236c47f08d9 0x56223fc9a109be) (w 0x88c5e144df822a 0x257440d4999844e 0x274e40d810a933f 0x275e38681cf0de9)))))))) (q (q (q (q (q (q (q (w 0x102e564840b10e1 0x18b24acc9590e1d 0x90a1f8c3f107da 0x85c2dd4a21842e) (w 0x125252bc2430c5a 0x10fc2a54a8b82ba 0x4741214aa58886 0xb3c1e7411d87e2)) (q (w 0xf8c55c8b751282 0x2bfe20f8bd6957b 0x8b625c822d0d9d 0x1252367c18d0af5) (w 0x16bc2e44b3582ca 0x16c42e7809c8b5f 0x57403388c48b63 0x173e07386ee8b93))) (q (q (w 0x2d060e783990aa1 0x1f625a2c26d08b5 0x1b1c3a64b69895e 0x26c64d8878a8d8f) (w 0x153e2a781cf16c5 0x140a5b6c0e70e75 0x286a5b8c1650666 0x2dde3fa875b0f7a)) (q (w 0x2e6641883e50ff5 0xf6a5d0c0670369 0xcbc31143db8656 0x209429e882e8c47) (w 0x1ebc29e87b4975b 0xe361c9838c976f 0x2f1e38e83a90fb9 0x1ed25edc7f70215)))) (q (q (q (w 0x1c140854be18752 0x2f065e086ee97cb 0x14ce2998149164d 0x2f9e39883a9106d) (w 0x1f7a5f0cbe10e31 0x1fc25f6c73b07e6 0x2f1a5f7c7310736 0x2fc62118425063e)) (q (w 0x15fa5f9c39b0e51 0xf025fac7df16d2 0xf9413b43c186ba 0x20ac3b087c3104e) (w 0x96c1e14bf98ff2 0x177c43c874697f7 0x18c5b3837a8bbf 0x18e22682811152))) (q (q (w 0xc8419183a30c59 0x18de131863686f7 0x2ffe296804d0a19 0xe2c1c882990785) (w 0x27a64f487a69803 0x172c43e857315dd 0x15ce18f8473113e 0x1b0419083230781)) (q (w 0x21f44478a41113e 0x2a6c47243c188e6 0x12bc5634a9b92ca 0x2bbe3a2810a958f) (w 0x1faa356c2c30d59 0xe6c3d24af195e2 0xe6c39e4c038e32 0x146444f4c058e22))))) (q (q (q (q (w 0x30265df87b4980f 0x21ba2cfc0830b3d 0x1e441c4b07960e 0xebe2d383ae9073) (w 0x158248fc5a7123d 0x13442994c0b81d6 0x7ce11981f28a67 0x7da0fac23303e9)) (q (w 0x8cc0f841f78466 0x19c6119867083e3 0x2f52465c4d91195 0x105c4fa44198832) (w 0x22ce20788b293eb 0x80a44dc0eb1135 0x104c55742038c26 0x64e0cb81928827))) (q (q (w 0x2faa179c43f05e5 0x169c0f64aaf81f6 0x2b3e1198ace83db 0x2f42139c59d04e5) (w 0x3e44c94415882a 0x198611986609327 0x1892207c40f0ca9 0x10444b146258466)) (q (w 0x1956265865e8823 0x2aa2326c4db0c99 0x8cc5d3465f898e 0x105e20b8aa092c7) (w 0xb2a550c443155d 0xf9c37742cb89b6 0x5240854aa98dfe 0x156e04d855a8293)))) (q (q (q (w 0x2abe0e180530a25 0x1a2a5d3c4af1011 0x1a2e3e887f31776 0x1d3a565cacb0f49) (w 0xfa439b4bd18136 0x28fc5ac4bd58f4e 0x9b43fc4beb86ea 0x303e1c0801b181b)) (q (w 0x22aa47ac8f50f75 0x13544924c118296 0x13242638bf89827 0x1e941cc87a897f3) (w 0xdd45f58b5e8f4b 0x201c26787d097d7 0x305e26a84a2982b 0x1fc2340c4c70d01))) (q (q (w 0x20aa60cc80f0732 0x139c3d44c1b8782 0x3431844e78f6a 0x5e42cf4c1d88ae) (w 0x30864f18740983f 0x308e0ab812f03e9 0x18a612c13902ad 0x219c579406389ae)) (q (w 0x30a626687d6984f 0x201a615c4c70f5d 0xe645e14c2d898e 0x1ed2617c5b516c6) (w 0xf9c3ff4c318f4a 0x98c08689569867 0x140c477845a986b 0xe2c1c7832b04c6)))))) (q (q (q (q (q (w 0x30de04d841691df 0x59a61cc179172d 0xdc5a8416787e6 0x30f626388289877) (w 0x1eca477c42b11dd 0x30fe3db87af180e 0x1b043968473116d 0x21f41d4885717ce)) (q (w 0x131c42b48b797d6 0x14441b48c009883 0xd24301817d0102 0x300618f841886d3) (w 0x40407f80ed0461 0x6fc08f86f3040a 0x5e403e80ad04e2 0x310e0568270823f))) (q (q (w 0x1cc43948c070e59 0x21342c08beb03ae 0x65c5518230909b 0x27fc056897d04e2) (w 0x47e572884d023e 0xbc497829d10ed 0x2b40e480df1256 0x310a118cb0100fa)) (q (w 0x2b94118429d81c2 0x21e208fc11f053a 0x1cc4394872d0a32 0x11ac39b42318d82) (w 0x1d543d986f702ce 0x2b9411987b70f56 0x75c1184167823e 0x2b94118c8b710fa)))) (q (q (q (w 0x20fc5958bf8909b 0x59c42685ed098a 0x47c088843715ca 0x21de074871882cf) (w 0x3a442684c70e51 0x47c0b388770466 0x1f45088a16823f 0x29820b3c11f1336)) (q (w 0x26142a08b6b029e 0x53e0bd8613064a 0x15060bd8a13142d 0x16a42d2814f02cd) (w 0x24b43d1411f823e 0x75c43a831f02cf 0x8cc2c087af0e32 0x47c5d9484d8b52))) (q (q (w 0x1c741088bdc90f3 0x169426d87a30fbe 0x261643e86151562 0x21e453f811f109a) (w 0x270208fcae50b52 0x2f02508cb511422 0x1f45a780dd005e 0x47e08f80e110f2)) (q (w 0x20450a4879983e 0x42551c17914c3 0x12bc0c44b2b90f2 0x210c42287250e56) (w 0xea41d0885717ce 0x1b444f985490a8e 0x23c445b82310d46 0x2caa0c4c5ed10fa))))) (q (q (q (q (w 0x16a443c818915fa 0x5ec0a78a608313 0x47c2d481890b4a 0x8c657e8bb28313) (w 0x152611988771099 0x2612426c1891765 0x144289487994fe 0x37406c88b7806a)) (q (w 0x213443c80e10106 0x62408f85490b52 0x107416c85ba823f 0x1b445b08b550c5a) (w 0x84443e85c10c2a 0x1c94389871b1792 0x2f845f38c4110b2 0x47c1d483a1074a))) (q (q (w 0x2c0208fc1890a92 0x152608f81898bc2 0x42389c0ef1239 0x7245f547258a92) (w 0x16a457e89690bda 0x21363928549023e 0x21663b187c51585 0x2d843b287c71435)) (q (w 0xe8422185450a32 0x12bc33e4879874a 0x1fa43f584730cfb 0x2d7c33e882c930b) (w 0x16ec5eb8af88cfb 0x5745bd81c9175a 0x140407d824b087a 0xe2c195867d09fa)))) (q (q (q (w 0xb6443c898500f6 0x18541d283990726 0x21f436886c10d46 0x23ba280cab90d62) (w 0x20d460c883100f6 0x16a457e85011056 0x27cc55c86b10726 0x2bf42f6467d91e2)) (q (w 0x21e45fb867c90f3 0x152442687250b52 0x1dc2a04549823e 0x16a42a485a5029e) (w 0x15265d9814f823e 0x1bdc33ec02f14f9 0x2136119872580ee 0x84428c84ef0af5))) (q (q (w 0x227a43cc82b104e 0x11cc4218845144e 0xc841918aa510f2 0x1b0436889f303aa) (w 0x23c45f5888f1482 0x12cc3fc487990fa 0x209c13983df07ca 0x17b441f84c71056)) (q (w 0x39c5a785de84e7 0x21f443c86c101c2 0x15244268c3f04e6 0x1402139c11f029e) (w 0x14c0e344b395fa 0x84428c8bde8a03 0x20ac3d788270966 0x23c436889f312ae))))))) (q (q (q (q (q (q (w 0xe3c13185a910fa 0xe4c1c58501021a 0x12ce1cc811100f6 0x2dec25281d90215) (w 0x204c03a805304c2 0x17b441f84c704f6 0xe3c42684370966 0xe4c1c58501022a)) (q (w 0xe64088811f00f6 0x1d62a4814f04e6 0x9ce11987250b01 0x59e3d7857302cd) (w 0x136c2dd87b917ad 0x2a940b485a501ee 0x171419182d90486 0x290444786150d82))) (q (q (w 0x69443e85a11562 0x59e0b3821109ea 0x19f216cc2410d01 0xb6616c870700ee) (w 0x59c3e588211835 0x16a42a48a7f05b2 0x53c03a827309ea 0x19f4497411f823e)) (q (w 0xe64301811082cf 0x53c03a811f0726 0x47e5098bb480eb 0x1dc4018807d1311) (w 0x75c3798875063e 0x53e3be871501d2 0x53e0a787130de5 0x3ca139c3e7081d)))) (q (q (q (w 0x36411482d9805e 0x1f4056820501be 0x1d40a7818902f2 0x98c4468504829f) (w 0xc7c3d184db0c9a 0x1bdc43a802f062a 0x8cc3d7871903ae 0x8cc0a785810e4a)) (q (w 0x8cc3928be08967 0x2d7405087368a0b 0x12cc070887701ce 0x8cc0a785810a0a) (w 0x9ec4798260829f 0x14160a780108967 0x152611480a317d1 0x15ce16284d30c15))) (q (q (w 0xe4c1cc838b0221 0x227c0ea8a268bbf 0x11cc42188450d02 0x1b0455288f113e6) (w 0x2dbc29446f390fa 0x1c960e985ba8a53 0x290419083230de5 0x136c18946f3911e)) (q (w 0x42c0e48b788efb 0x2eac10582270486 0x1f9c0bc897d00e6 0x72461c48438e3e) (w 0x210c4be820b0486 0x185437983990752 0xc8c08e484390fa 0x21f44478a410c2a))))) (q (q (q (q (w 0x1fa40ee8b7a823b 0x1d1c08e839910ae 0x82c11482270216 0x204c0bc897d1756) (w 0x210c3b087c31022 0xe3c61a85009027 0xe6408880810bbe 0x23c44f986f30726)) (q (w 0xe04033892a8de7 0xcc26d831104c6 0x196418a87070fae 0x444461888f1562) (w 0x2ac449587d69087 0x1c1a421c8430102 0x2f143a3820b004a 0x7240ec88b30486))) (q (q (w 0x2e5c3fc86150cd2 0xd1c43e88c3022a 0x1404195804700a6 0x215c088807b0bbe) (w 0x1bcc3d788430732 0x14140a780751026 0x4f40bc8208804b 0x5f45358a7e9027)) (q (w 0x20fc262832b129a 0x2116440883e9087 0x173433b88650901 0x141442280248903) (w 0x290442186e6804b 0x17363fc87e90732 0x1bca421c0ad0049 0x2843a346f3898e)))) (q (q (q (w 0x2643fc85cd07ce 0x53c42186f3004a 0x19042d6407580ea 0x130c2f6883f058a) (w 0x2a43a38951023a 0x14402485df00ea 0x20443e18761004a 0x1d6421814f0de6)) (q (w 0x724054c481016d 0x210c2ef8075172e 0x53c027804900a2 0xffc1eb4025804a) (w 0x2de070827080eb 0xa94047411d804a 0x4540178bc10126 0x10c5a781bf01ba))) (q (q (w 0x1a040e4804f0092 0x9408e80e10732 0x372021c14f0a0a 0x53e088807d116e) (w 0x10c0738b4f0e8d 0x474070829d029e 0x308a021c505004a 0x10c3c1411d8b8a)) (q (w 0x6fe017870c829f 0x53c021807d01be 0xd440c18a1a829f 0x290455e84950646) (w 0x26c06388b30486 0x21f430a820f07ce 0xa7611988c30cd2 0x55a152c6cf0485)))))) (q (q (q (q (q (w 0x2b40a7435189aa 0xa74050874c8903 0x131c40e87c90ece 0x53c3ff87b51052) (w 0x53c05780430902 0x39c5a7874c829f 0x10e021814f01c2 0x140a0a7c0eb16b9)) (q (w 0x47a240c0f901f6 0xccc303411f82f2 0x21f430a89c28a0b 0x1ebc26787a28b9b) (w 0x190602989128c0f 0x1f62367cc291049 0x1b3e36784cb099e 0x1bce02780510a29))) (q (q (w 0x1012421c0e90dd9 0x20c289484590ce 0x21e60be887a909b 0x28aa2acc0830ab1) (w 0x21f621c887b8102 0x102440c3471349 0x12bc42c488d8132 0x22de03c867c90b3)) (q (w 0x2592048c07f0121 0x79e084810303ce 0x246a477c0530411 0x38c39b4913811a) (w 0x2f44400491b8e32 0x255e4bf87fa929b 0x105a4c2c2331735 0x3a439548999132)))) (q (q (q (w 0x284e10889569387 0x284c18f82f70db5 0x1e458742f7811a 0x1bda509c0e110ee) (w 0x2a2c4984a2781da 0x1012498c08d0466 0x2912515c25504ae 0x210c3804a618656)) (q (w 0x10cc17488449087 0x10a46134845960a 0x29fe1088bf494fb 0x1f622e3c08d0b8d) (w 0x24c2545c4c50992 0x1b2210ac2150136 0xc7c2e58ac70a8a 0x99c15e4aa5811a))) (q (q (w 0x2c1454187f90c52 0x93418e84ad0a4a 0x19245aa857f0afa 0xf7c55c88c31222) (w 0x1fd43de84870466 0x8443e784c90eb6 0x2eca2bec7ff011a 0x1d6e0f586299632)) (q (w 0x123456282630b71 0x24f434985c113ea 0x12bc18f86d10db2 0x2dea2dcc2b312fe) (w 0x2f3c50445c183c2 0x1d6e046875a8db3 0x8c2504c08d157d 0x16a43ad4abf83d6))))) (q (q (q (q (w 0xbde17b87f28eb7 0x1c7453f80e91491 0x2e9a524c08d0fa2 0x2ae4488857f0b96) (w 0x3b42f44a7f811a 0x2b0e38088091132 0x2be630f81cd1611 0x1cac18f84210cfe)) (q (w 0x2e940108ac30b72 0x2ecc26c8b190ac6 0x2a2c52482f70422 0xf7c422875b076e) (w 0x10241c981eb0466 0x2bca17bc08d0122 0x2b0e21a875b8692 0x8441ef849b1261))) (q (q (w 0x126e0758079107e 0x1b82498c2330b95 0x126c1e14b2b8466 0x1024561857d06ce) (w 0xbdc04883671456 0xf7c1088a7e8937 0x292436783930466 0xe4c24d83b705ee)) (q (w 0x5a22bec3df0122 0x23a430f8985039a 0x8441198ab90b42 0x1354253812f011a) (w 0x200c0f58bb309ea 0x23460a83b70e46 0x210c5f18bb282d3 0x7ac0b484a781c2)))) (q (q (q (w 0x2caa0b4c08d076e 0xedc1c981eb094e 0x15f441f8169011a 0xba416f82f70936) (w 0x5a60488367080a 0x5a439085fb0fe5 0xe4c11983df107e 0x24424d83b705ee)) (q (w 0xc7c3e74169811a 0x126e15989a885ef 0xf7c40789310fbd 0x5a60b480910726) (w 0x2343f989e51481 0x15f62fd871c894f 0x1d022d0c9c31011 0x39c3f94931986e))) (q (q (w 0x32c25349c38e7e 0x1f4426688088197 0x252e4a58bb2894f 0x2c1426885870b49) (w 0x292626487d093cb 0x10cc1748b29080d 0x9541814a7f960a 0x8cc0d587408607)) (q (w 0x39c39f41ab811a 0x1e2c482871c9587 0x25745308816920b 0x24c43e84b058faa) (w 0xf7c55c89411012 0x2db2498c08d0466 0x2cae0468a410b96 0x24c41c98a8b0466))))))))) (q (q (q (q (q (q (q (q (w 0x24c604883df1516 0xcac44f8a9f0929 0x6ac403809b041e 0x234119880d0e82) (w 0x24c453f883f1656 0x5a41c9823307be 0x217401241ab8122 0x7240e7878f00f6)) (q (w 0x19fc5d9861f0486 0x1cfc073820f0846 0xf0c0d587ff0fe6 0x7ac11983df0606) (w 0x23404883670726 0x57446287908357 0x27e428880670106 0x2914445832b0a2e))) (q (q (w 0x1f44402823307be 0x1f44264808d1012 0x1256406872303ae 0x12544318681100d) (w 0x2bd4436872303ae 0xe4c1198805101a 0x5a40d584030122 0x172c2be4495811a)) (q (w 0xe4c582886d0afb 0x8cc1ef808d1516 0x5a40d584030122 0x20fc2be489f892a) (w 0x2341c983c310c6 0x21b42e587d48afb 0x125444f83930afa 0x2441b3823307be)))) (q (q (q (w 0x12560b481ab0806 0x1fcc43684c90195 0x100c24a87f70f9e 0x5a411983df0356) (w 0x2ffc59240cb8122 0x1e3c5d985dd086a 0x187c58481c9039a 0x8cc1ef84230cfe)) (q (w 0x19bc105839303d6 0x5a42d3852d06ce 0xedc390873f01ca 0x24406589310fe6) (w 0x2f6433540e5811a 0x724159820b0796 0x205c39389170656 0x1fdc3ea895d12ca))) (q (q (w 0xf7c0728af5100a 0xedc0b485a70466 0x23404880cb0766 0x2342d38abe81cb) (w 0x32e065816901ca 0x291434a85170db9 0x3961598ab9158e 0x3920b4c08d0461)) (q (w 0x23455c40e5811a 0x1ec42668c088357 0x2f1c48243b38f46 0x2040e344958fa2) (w 0x2ba2040c17b0236 0xecc5208a450726 0x1ea43d187b1099a 0x5fc36643b3811a))))) (q (q (q (q (w 0x19ae0538b568afb 0x202236eca130f51 0x1342ae489f948a 0x126c55085788abb) (w 0x199c47186970da2 0x23425782b30796 0x1b442428ac48af3 0x1a6434988db0d46)) (q (w 0x1216046831f095e 0x1ea42428a7d0935 0x1edc3da85790656 0x11341ef87a30f62) (w 0x25242d48b18890b 0x30c500449b811a 0x121424d866b0af3 0x2b22242c0cb0812))) (q (q (w 0x126e34c88db047e 0x86424d89ed1351 0x1edc3d482b30b72 0x1d543d187b10f56) (w 0x126e26c844d1516 0x2442aa817f0a21 0x13d424d8b190692 0x2da4247449b87be)) (q (w 0x16e654587df0fb2 0x11b626c811708d9 0x142a053c0a701ad 0x32c24d450b89b2) (w 0x2345d94485890a 0x126c33589428937 0x1a665d3880e8ccf 0x126c33380bf0af9)))) (q (q (q (w 0x5ec2ae8a3a8ccf 0x102424286668abb 0x1ffc5388aa4890b 0x199c04087748ccf) (w 0x1e9c40083df0fe6 0x10a40d340818ff6 0x45c285869302a6 0x8944ab8bdb0da2)) (q (w 0x1364053820b0442 0x2043ba87fb095e 0x12143e788010f4e 0x2a2c20480cb07be) (w 0x10d4433875a8103 0x21407241a78102 0x1ec454583df10f2 0x39621a87b70f46))) (q (q (w 0x29a242c9410355 0x20406580e50af2 0x11d419640e58812 0x2ae42e586c91222) (w 0x12bc3fa87bd14e2 0xb3443c808d063e 0x13d41ef84050fe6 0x1f3c2a188671516)) (q (w 0x3943fc87fb1002 0x2060408435034e 0x2904072c3930121 0x1ea420483df1426) (w 0x32c04088450c0e 0x10a0d3c085011a 0x1ea40d3832d811a 0x15e60658081108a)))))) (q (q (q (q (q (w 0x2efa303c4290c15 0x2b5a305c7a910ee 0x249a333c2430416 0x225a174c2e905be) (w 0x10143adc36106ce 0x204515884505d2 0x2344a488678af2 0x2044228aa2920b)) (q (w 0xd841b68bd2924f 0x219c493890486c3 0xba44a4436d8af2 0x21143ad8405034e) (w 0x69e0468a2b0102 0x202202c2e90021 0x2fc50c416982d2 0x180c2ae849d1172))) (q (q (w 0xdb40d384090b4a 0x2f32040c1690102 0x2fe30185630aaa 0x206040836d034e) (w 0x2143d480e70765 0x100c436885282d3 0x182c19581690e6e 0x1eb41ef87b5148a)) (q (w 0x2143d187b1099a 0x10d4530850c82d3 0x82c57c41a78f62 0x108c33787190cfe) (w 0xf7c1c98367076e 0x1ea439b80e70b4e 0x169c314436d811a 0x14b40d3808d0767)))) (q (q (q (w 0x2041ef808502d2 0x5a606587a30f4e 0xe841d2861f14ad 0x11cc56484e70cfe) (w 0x1e8c3aa83df059a 0x39c3da87a10f56 0x29fc3d787a90e6e 0x69e04680cb0102)) (q (w 0x69c204c75b080d 0x5a4040830314fe 0x1ed43c381cf010a 0x279404041a78196) (w 0x2edc0c780fc893b 0x19dc30f88650486 0x127436e8ac90cfe 0x1d54040857107be))) (q (q (w 0x1ea40b487ab0f46 0x1ed43c381cf010a 0x63e0d380b50196 0x169c181836d0db1) (w 0x21dc20541a78a5a 0x164c0f18471095a 0x28c45c1891f0ace 0x100c57a822d1522)) (q (w 0x1eb41ef8085034e 0x14b42d387a90f0e 0x5a40c7852b11ee 0x5a604080cb0f46) (w 0x2dd403c81670ee1 0x2a2c3e8849516da 0x162c44e4167811a 0x63e04680111632))))) (q (q (q (q (w 0x2642c685c901b1 0xcac55c8941082e 0x69e04683df148a 0x18da0c7c18f0101) (w 0x63c0b4422d80f2 0x8458c876a831f 0x29041958a9c86db 0x144a205c08d148a)) (q (w 0x69c19589a100f2 0x1d220d3c3df148a 0x2a74340449581ce 0x201c48a889f0656) (w 0x1c22273c08d101a 0x4443a872b116e 0x20bc41281cf063e 0x23436784e70816))) (q (q (w 0xe941d08b768817 0x21941218551042e 0x2b2433f86770c3e 0x1fe43f98473039e) (w 0x102e205873f0ffe 0xf7c0d3849509cd 0x102c4e180e10d9e 0x2ca420382cd0606)) (q (w 0x63c0b38081086a 0x1e420d3c3df02d2 0x59c0d3873516fa 0x2341ef818f0d9e) (w 0xf2c11683c282cf 0x24f44718a0913ea 0xacc18f8ac90ce6 0x16943ad8b07011a)))) (q (q (q (w 0x29dc0708a251632 0x28d44948a7110de 0x5a41ef830302ce 0x63e53f808082cf) (w 0x101a0d3c8d10e4d 0x63c0b4875b080a 0x8b6046830302ce 0x8b443782e90811)) (q (w 0x5a40b3818f0606 0x29e11480a682cf 0x59e040816702d2 0x37a0c7c08d0341) (w 0x1340d0c0d905b2 0x14340fd86d9076e 0x5a458c84351652 0x59c181852d0b4e))) (q (q (w 0x4604680110102 0xedc0fd8bff0341 0x2c6448f8b8b086a 0x5a4008886f006e) (w 0x2040b3852d0b4e 0x442d3895e8023 0x46046808102ce 0x11f421a817f1265)) (q (w 0x8a448b8a910ace 0x25220fdc5a70a5a 0x23dc25c84990406 0x2bd420181ed03f6) (w 0x2342d38229122e 0x44201840107f6 0x46040816902ce 0xd9c131832b146d))))))) (q (q (q (q (q (q (w 0x238c504883d0796 0xf7c5648673127a 0x1ea407387a30566 0x4439b8303011a) (w 0x59e06587b10f4e 0x109413f867910ed 0xc7c50486730086 0x252c3d74169811a)) (q (w 0xa6438c81d710ea 0xc7c0b483b50546 0x59c57a87a90dba 0x1e8c3da87b10566) (w 0x32c1ef87ad0f4e 0x59e04680110102 0x21e443e84610a25 0x16941b4834900e6))) (q (q (w 0xd245e941698022 0x59c0b4858303db 0x10a0b3c0110102 0x59c00887a9093a) (w 0x1502021c08d0196 0x29fc20382e90106 0x10c0b3808106c2 0x8a433541678022)) (q (w 0x204008804302ce 0x23404083b30087 0xcac072867a82cf 0x39c0b384350a1a) (w 0xacc29683df0e6e 0x1ea43d187a70f62 0x23406580810086 0x10d40dd893281cb)))) (q (q (q (w 0x247c2b3847d115e 0x3942018af51522 0x10c29685a70022 0x8c406587ad0102) (w 0x23404080430b4e 0x32c29681ec8197 0x4604080110086 0x109a021c08d06f9)) (q (w 0x2342114081811a 0x39604683ce8197 0xf2a0b3c08d0799 0x2342124169811a) (w 0x7b604684208377 0xe0a0fdc08d0701 0x2341bf4203811a 0x8c604683d0845b))) (q (q (w 0xbf2151c08d05f5 0x23417c42cd811a 0xba604682fe85b3 0x28fa17cc08d1481) (w 0x23443a42fb811a 0xbfe04688c485fb 0x23c2181c08d1115 0x2344614361811a)) (q (w 0xda60468aec86cf 0x9e215ec08d0579 0x2345964279811a 0xdfe0468ace86fb) (w 0x2c8a1c0c08d0c49 0x2345bf4383811a 0x2e046800a8767 0x25b21dac08d111d))))) (q (q (q (q (w 0x23410e43c3811a 0xf2e04686c8843b 0x2ec21e6c08d1109 0x2341d843cf811a) (w 0xf4604685fa8763 0x2f221fdc08d16e9 0x2342f34401811a 0x31e04680c68807)) (q (w 0x23ea202c08d0ca9 0x23455e4409811a 0x108604686608817 0x2cd2211c08d17e1) (w 0x2341e04425811a 0x109e04686808783 0x303a230c08d158d 0x2344b04495811a))) (q (q (w 0xdd604683748933 0x23d224ec08d1575 0x23401244b9811a 0x139e0468ab0804b) (w 0xa72054c08d0151 0x2342e6429d811a 0x236046867a8abb 0x7ea2b1c159126d)) (q (w 0x14c408545798cb2 0x239c10e458d8076 0xacc20a87ea843b 0xe8c1d3862c882b) (w 0x164e4c287b28747 0x17260e485dd126d 0x90a2e6c5dd0f35 0xf8c0dd45c98b92)))) (q (q (q (w 0x6541b145e7862e 0x6562d381c30716 0x120a1b1c3df12fd 0x236c0654483915e) (w 0x5e410045fb8c3a 0x180e017870a8403 0x2f5c2dd841f0549 0x182e49f81ba854b)) (q (w 0x189605180ed01b1 0x6562b781950ad9 0x3840738b0f0e95 0x18a6074872d00e2) (w 0x202a31bc1cf0f35 0x7644e946298c52 0x16642d3850883b3 0x3b438545098b2e))) (q (q (w 0x20449f82cc8cab 0xa645174661863e 0x107c1214299853e 0x19ae18f8080853f) (w 0x287a337c179171d 0x82c1b14677809a 0x806112820086c7 0x11ba33cc1df0385)) (q (w 0x64c35f467b8236 0x281a340c17912fa 0xccc0c746c98a32 0x7940f1810a8dbb) (w 0x6600c85aa83c7 0x80a3adc90b175d 0x1a243a047718666 0x132c40448458f52)))))) (q (q (q (q (q (w 0x21d6359836090cf 0x852134c26908a9 0x8ac0d1421587d2 0x21d4281406180c2) (w 0x8ae0b282fe8347 0xa8a43ac65906cd 0x220c0d54415882a 0xda243ec33310ef)) (q (w 0x1c4c38f48839416 0x1bf408887e301d2 0x222e1f280ca910b 0xda2447c7130011) (w 0x15a43b9489d8d2e 0x227e18283688ad3 0x1de21bdc37b0375 0x212c1878311057e))) (q (q (w 0x6c40c2816a857f 0x49c30f84530486 0x1d643f281c902d7 0x2c340f5878d110a) (w 0x242b487e9098e 0x22be09e86668ef3 0x22143ac87e502d5 0x22e63f484c703d6)) (q (w 0x22141c9866b0fc5 0x11c456287e29187 0x230c48f856f0fe2 0x229c01186730d46) (w 0x136c26a87cd0fd6 0x1de445c89070b4a 0x1fb42b487e9098e 0x243b980230f1a)))) (q (q (q (w 0x4f41a84569961a 0x22e64d987ea8ef3 0x73438f888f0df9 0x260a462c78d1187) (w 0x17e445c81b1027a 0xd840c285be91a3 0x22bc3f580fd098a 0x8a446886150486)) (q (w 0x22143ac87e5016a 0x18aa2dfc57103d6 0x6ec0b383230662 0x6ac4a083e70816) (w 0x26405887e10fc6 0x237c0d8815d040a 0x1fac54184c506c2 0x90c457820b042e))) (q (q (w 0x1d643f286150ce6 0x16fc39e88850f76 0x1dcc5868569118a 0x154a198c0090f1a) (w 0x22e409e88a70dca 0x234411382230b6a 0x243b9878d0662 0x293a198c8c5161a)) (q (w 0x229c26487cd0046 0x102e44288af0c2a 0x1bf40da80670c49 0x49c52884530e7a) (w 0x1fac45c84c50c2a 0x231419887f10816 0x1dcc3c68885161a 0x230c12143318012))))) (q (q (q (q (w 0x18543c688850416 0x16f43f6440b961a 0x15a627781ba8aa7 0x123c256859707be) (w 0x8c4428ad7025e 0x131458683690d2e 0x154e3b985530012 0x242a9852d135d)) (q (w 0xfc419083fa8aa7 0x85c54185bb0c56 0x2a412183a1074a 0x1d643f287ef120e) (w 0x85e58688850f76 0x202190c37b07a1 0x85a1bdc323074e 0x19cc30a84c50aa6))) (q (q (w 0xbc06a42178816 0xbfc03380a301da 0x73412180fd030a 0x85c39e888f0e3e) (w 0x1e3444287590fca 0x2c34004877303d6 0x1bf42b88615098a 0xc841bd82a4830b)) (q (w 0x223c38f81cd053e 0x6143f884af0dfa 0x22143dd87590fca 0x18542628b0d0f1a) (w 0x229c3f186d10ce6 0x1faa0c2cb0d098a 0xcc408681851826 0xd9a004c0090ee6)))) (q (q (q (w 0xacc44141858c92 0x8840854217899a 0x1a7c2bf429f844a 0x8cc53b8786854b) (w 0xe541cb862c8643 0xdbe0c2836e8663 0xc6618e83190c59 0xfea18ec04b0a0d)) (q (w 0x1324210437b87e6 0x102e2bc8366874f 0x1e42273c4c909cd 0x8441524553863e) (w 0x15e626c832c854b 0x124a2cbc4c506cd 0x73c3da4493913a 0x10ac28588068b7b))) (q (q (w 0x23b402e880b0216 0x145c1ef8b210852 0x4bc362897f091e 0x824366820b028a) (w 0x1240258805040a 0xda434b85a7009a 0x2e9c40481ab1222 0x1c8a02ec54314c6)) (q (w 0x18960e685bf80e2 0x145c476880b12c6 0x114c03382110d8a 0x20240d28929024e) (w 0x1c8a366c54314c6 0x2c840e6870101e2 0x82c070897f0486 0x1b343d4820500ba)))))))) (q (q (q (q (q (q (q (w 0x134024804b1012 0x187c2a18a630b4e 0x24a40d58911024e 0x21a449b405d834a) (w 0x12402582090a0e 0x1c042ed893681e3 0x124312824301c2 0x187c2a18a630422)) (q (w 0x3c43d48233024e 0x189603e879081e3 0x17431240f181e2 0x2f2c48a405d81e2) (w 0x3c640681c903ae 0x294a312c07d1251 0x82c02e812701e2 0x18940258049040a))) (q (q (w 0x17602e868681e3 0x23ac3a080e30b7d 0x1ea410280f100ba 0xdfa02ec04b0092) (w 0x131c1b340f182ca 0x258c47e898486ff 0x92c24687c48b7f 0xd742934625848e)) (q (w 0x1b4410882a50af6 0x8342d94687914e 0x1bf602481608d9b 0x79402680470129) (w 0x4e12a8013172a 0x212238fc31f0f45 0x81a39ec2c509a6 0x6ea3acc2290146)))) (q (q (q (w 0xc7c17e478d91b6 0x203c4b587de8fd7 0xf644ce83dc8fe3 0x220e26a8a6e90d3) (w 0x1f643eb85050f99 0x201a3e6c7cf0fb6 0xe6c376488f92b6 0xbe45ce822c913b)) (q (w 0x1dc245cc3611202 0x4ec5c3477184da 0x1c5418687769187 0x23161f383fa861b) (w 0x24da468c92f0e01 0x78458548eb89b6 0x4f460b48f192ca 0x23ee18f8aea91eb))) (q (q (w 0x241609189870215 0x241e08d84d91355 0x1daa493c06b03f5 0x4645da492f80fa) (w 0x1ddc33c832d1263 0x64c10481450216 0x1db4497897d02f2 0x27343b5877b0466)) (q (w 0x844964193846a 0x1db611a878b0326 0x8cc37b492f80fa 0x24bc49580ad127f) (w 0x167c601492f8326 0x1cdc3d3804f08f6 0x8cc4c480af13b2 0x167c2d6447b8132))))) (q (q (q (q (w 0x46c23d804f0556 0x37407080ed02b2 0x24bc03e892b0cfa 0x1db40c9803509b6) (w 0x8cc05687a288f7 0x64a2cfc0df08f6 0x1f42cf847b137a 0xb7418841938eda)) (q (w 0xcc18842dd8626 0xc4e140887a8623 0x23b45e68905038d 0x2d5c50c814502f6) (w 0x1bf223dcbd300a2 0x285a2cfc66f028a 0x2e0c490476d80fa 0x5ec50c8145120a))) (q (q (w 0x155a0cbc1970246 0x155e0bd850f0b0a 0x71c0e180ad032d 0x260449b487b82f6) (w 0x66c5c1887b1243 0x70c091844508f6 0x2d5a0cdc17b038e 0x70c0cd85570de6)) (q (w 0x66e0c9807d02f6 0x1342cf81411475 0x65c5ab41418cde 0x65e0bd81c3038e) (w 0x1bcc30984630a81 0x5ec0a081c7032e 0x118e0c989368283 0x5060cd81410b49)))) (q (q (q (w 0x11ee4df89bb097d 0x12fe12b85390eb5 0x20229cc3990195 0xce441d45418732) (w 0xbc384425784ae 0x52622481488aaf 0x14322cfc2291691 0x13444d6466f8a5a)) (q (w 0x137626e849a8eb7 0x191a25fc25f097d 0x23641a6464789b2 0x1a261198688869b) (w 0x64a12bc25f04ad 0x2a9c0c9483b9486 0x1ab65d186ac90f7 0x1982497cb030325))) (q (q (w 0x136c2ff46618992 0x24ee07b893a8bff 0x4a152c2330549 0x11ec25e40138206) (w 0x12f64dc819288f7 0x188a165c0350595 0x13341b746238492 0x252626a88b086df)) (q (w 0xcb214ec0e70539 0x1314362494b8a86 0x118626284608d8b 0x2522012c5430049) (w 0x168c2b14949827a 0x255e05289788ac7 0x14f24adc6a5126d 0x1b0a4aec807122a)))))) (q (q (q (q (q (w 0xdc418748fd91fa 0x2640fa43719092 0x257e04d87409093 0x10541668c0d0fc1) (w 0x1f862738740882b 0xc7c339893d0829 0x8543a049619592 0x85640787a90fe6)) (q (w 0xed45f7837b1809 0x25b64c682f892cb 0x1b7a4bcc8a70ce5 0x25e421149838982) (w 0x1c640eb87b48847 0x26760c2883c931b 0x14523c6c78d0c19 0x20024d6c34902fe))) (q (q (w 0x1a6410b49af95ce 0x26ce3f987d11012 0x1fc63ef89af0fe1 0x1e1a4aec95d1019) (w 0x75c17e45bd8b7a 0x1f74273880c85fb 0xebc0a589969373 0x26f618a83b48297)) (q (w 0x1eda4e1c3e50fbd 0x27364a787370436 0x20a24e1c9c30f9d 0x10a4e9c7dd099e) (w 0x1cc42e49e584da 0x12840a484aa93db 0x6dc2e182028293 0x140c0ae89088b87)))) (q (q (q (w 0x27e627a8429086e 0x1ca2503c4c71055 0x2794116879700d6 0x173e2e78700845b) (w 0xeca153c2a70129 0xb4616c82d1048e 0x27921d9c5a30955 0x2a5a487c66b121e)) (q (w 0x7c49d4a0981d6 0x2e2505c1f303e2 0x1a7c4bf40b98522 0xd241898afa8d3f) (w 0x239c0204a1382fa 0x285e26287b091cf 0x1f3a20bc485082d 0x14b451944858992))) (q (q (w 0x2896264871c9433 0x1f6a515c4c90f45 0x28640854a2f8992 0x28ce17784629463) (w 0x307422a492d925a 0x26c1078420946f 0x3840df80d4947f 0x290e076870c9483)) (q (w 0x16bc0164a538e9a 0xb3c16b848c805b 0xb5e2698b3e859f 0x247c50c8bcf15a5) (w 0x1bca1d7c5a7075e 0x176456d45af8866 0x2c2219dc33b10d6 0x1c8a2ecc72f1342))))) (q (q (q (q (w 0x1d02397c71101ce 0x247e39780e901c6 0x28663d8842b0f5d 0xed24e4c9c90f31) (w 0xa641304a578732 0x5fc28342e585ca 0x52e0a583ae94c3 0xebe2fa886304c1)) (q (w 0x17d61a083fd1675 0x218e404888f10fd 0x21fe177819311d5 0x1fd440c8b810fc9) (w 0x10a3f2c443087a 0x75c05447f58732 0x144026819691d7 0xcc5194a3b9476))) (q (q (w 0x244e2d1891294c7 0x90c10589211399 0x232426281269243 0x32c39f83df166e) (w 0x187c46d866b1116 0x222e3a789210c3a 0x1cdc0bc80ad0d7d 0x2bbc074888b0466)) (q (w 0x76c0ef8711180a 0x1cda445c1c903c2 0x29be1198a5f1602 0x131c49b811b0e8d) (w 0x29f460282f894fb 0x70c0e08b9700e6 0xa920e0ca6f0e82 0x29f453fc3fb09de)))) (q (q (q (w 0x1d040e0804b038a 0x2c0439b8a6f0e9e 0x169c59080b70b4e 0x37a05bcb530c82) (w 0x18140fa80991742 0x73412186150bf2 0x4bc46380ef0e22 0xbc0ac8157021a)) (q (w 0x29bc2d189370dde 0x1d3c10880b70e6a 0xbc49b41c18b4e 0x7d607085cf118e) (w 0x1cba0e0ca6f0382 0x190607080e9123a 0x17ee1218b210bf5 0x3641058c05009a))) (q (q (w 0x2b42d38be91402 0x17ea53ec7410c82 0x17ee37e804d0416 0x17ec0d0c1a1126d) (w 0x190405685a7180a 0x1cd438881cd0e82 0x68205bca6f016e 0x2b453780b700fe)) (q (w 0x2dc38986ee816f 0xbca05bc1c10e6e 0x21d410141a1852a 0x297c01b888a8383) (w 0x17ee05b87410b4e 0x2b240dd861b0e75 0x169c490861d11b6 0x17ec05b81c90e82))))))) (q (q (q (q (w 0x29f230dc7410c82 0x48c0ac802f01e6 0x7242d18aef03ca 0x261a0f2c5fb016e) (w 0x186c0f286fd815a 0x186e2fd8937016e 0x244446d85690afd 0x1d0412186170c3a)) (q (w 0x17ec05b81c90e9e 0x7d42d3861b139a 0x2cdc0cc45698bf6 0x15a41ef87410b4e) (w 0x1cec01886ee8ad3 0xc6155802b12d6 0x19c0bc81b30e69 0x1afc0ae803101be))) (q (q (w 0x238c355873f0162 0x1d0430a85f9127a 0x2dc0e485a70e9e 0x24da018c5690556) (w 0x169c018892103ca 0x2dc37e80b70392 0x79632087408063 0x37c49b802f0ddd)) (q (w 0x261c2d386bf0096 0x17ec0f280310132 0x131c3044031816e 0x15fc27081ba83cb) (w 0x132426288c907ca 0x187c48888db024e 0x1d0412186170c3a 0x15a405b81c90e9e)))) (q (q (w 0x1cdc11985a7139a 0x1cdc11981f50062 0xe2c01140318062 0xf5c2c18af2816f) (w 0x1bcc1a58a2d0a1a 0x1386262874883eb 0x1436092894b0241 0xe422b4c399084d)) (q (w 0x2da2c1c3491176 0x1bba05bc3930732 0x278c0118733116e 0x1d04018874d0732) (w 0x47 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741068806),(4,14362787926),(5,846849518089030855946956030024),(8,1094496220117393614),(9,1121512319182250137),(11,109412682498185),(12,14351864145614947344390),(13,12618090910408166268950),(16,17248469046),(17,141297713881116),(18,1035928527730122784),(22,297256268110839814),(24,141303955554332),(27,14429921343),(28,7674777876003038527624),(29,16376553698),(31,16309256411),(32,11585073225236054728730),(33,1540279456911474758),(43,7159938205905548295119050396401693),(44,10738671643),(45,64382089098023535004270728),(46,1157508124744876090),(47,87971467542670),(48,76473560930495114746503321),(49,1117019716349255887),(55,15680227917992938979370),(58,1139531116342124698),(64,1585320401054597152),(66,12483739711),(67,133605361270971),(68,927841585306673206),(70,29319845736440270149992480),(72,16309223639),(75,9298230999068712853711),(83,139104529899677),(84,4464548963384239259680),(91,9482572292279950385241),(92,3166841946426044148030950735741811172514701338),(93,819751349784854582),(94,12618090910408166268998),(95,1157562009741090999),(98,12618009843415447429145),(99,33249039117624152472944669),(101,1585320401323098144),(104,8966144560948835467414),(107,133603280773274),(114,1558296054712582170),(120,4243246565351491977242),(126,37480390031619712922959900),(136,14362820694),(137,129205167079599),(142,130875001411670698050936858),(143,1035930730914758806),(147,28991930430),(148,127008090284239),(153,9150404784419448447030),(154,11585897409256698110002),(159,71939794188743396533059756),(160,133603213631566),(163,1089998668676251814),(164,8781708649256550039720),(165,1139547611231650008),(167,100615851294873),(170,1071952929991278631),(173,1040432130981970062),(176,103366643630231),(179,1558296054712647706),(180,1558296054712647754),(181,18943730252598201219980510907230076960),(182,69823878640316744065187990),(183,1026921882392559784),(184,1121529913046130869),(186,1121529913046163637),(194,22482370622),(195,921139219441970303187357958226),(196,102816619372607),(197,12214984758),(199,4058698077415101939738),(201,639039),(202,616567288136468207895427080342),(203,1094477526070411414),(204,1135026963334570077),(205,1157558707447849038),(208,4427691511732232421410),(209,4243246586793780822066),(211,1031442522906509336),(213,27918188606),(221,1585320401323032608),(223,136351187067000),(224,4058675554468357455894),(233,1441184319908610073),(236,73146838206245638688153714),(241,1121521663957368985),(242,463904850506612768),(243,1153058409173926040),(246,1585320401323098192),(248,1414163272303001642),(249,1414163272303001626),(250,1157561459985367259),(251,1414162721943142426),(253,1540279456911376406),(255,12550856870),(256,842273747243450525),(257,1540278906820018198),(266,76171292735228444666609760),(267,3984978655114472964138),(270,11621863147636018077725),(271,138549270880380),(277,34760675876872421122695190),(278,846820506821127387566534443087),(280,1558295504352788506),(283,11585118260682304167978),(284,129207314825423),(295,36272091640017462015500322),(296,13872496536163193389109),(297,14794739153262386675778),(299,1139531116678127770),(306,133603213525146),(308,108202919607636519910301769),(312,12282232986),(313,284755528844466903997535723542),(314,127006143865007),(315,1282437145588709876344517400990511179273355296),(316,6775131977774495552084508932653128),(318,121510465020054),(321,100617260572735),(323,589330189346772642945501290638),(331,71939498968770178855420046),(332,1058466323519627465),(333,8597218685024632193230),(334,272377035367352240360762130461),(335,1026924631440031901),(337,12322920481182758551566),(338,563010433809350715),(339,70427898891316682393043092),(340,886472062269721274555619401766),(343,34760417753075723381891134),(344,1121523315976560841),(348,12175256455500821782538),(349,8966104026902922125513),(350,6775141881294957427093696311558214),(351,589329282578625458178897354894),(357,8634112174271495790767),(358,12322920481182758518798),(359,13355938164155175542861),(360,454635521241498863886101142189060144037958),(361,13356357000570392559697),(363,8670996655768945770638),(364,12322920481182758551622),(365,13355938164155175641165),(366,1071970524526592142),(370,8670996655769617293516),(372,12322920480632667160590),(373,98967724851368),(374,977399328853983289),(376,76473745663674071132086487),(377,4427691511731091570722),(378,299616854830487293131156373538),(379,981897974974726225),(380,4058720595963397259296),(381,37783396492997435614281784),(382,4464575989931013570585),(383,4058562950183015301142),(385,4464634543873532084280),(386,3481959),(387,100616052613262),(390,117659422359641),(392,8781587041620982096017),(393,1094501717474140343),(396,15052993570294656000066),(398,1058448728514576535),(400,100066296062006),(402,1099011915781652655),(404,1062978719843999946),(406,136354878382177),(408,123314123386405015691821122),(410,1522266157846528083),(411,120409141239978),(413,133605831139541),(422,1089988771796639886),(424,129204361707662),(429,842269349062697110),(432,28186624062),(433,1711489367120257131),(434,71939646596776410226475208),(435,28723494974),(436,28455059518),(438,15503638582),(439,32342566113845914806902846),(440,71939831050698651388690574),(442,4464607518977232977976),(445,37782990583546526291984413),(446,8296332505088187711695012122345495),(447,28723437630),(448,940939013525403965817992208413),(449,12322920488329584156742),(450,1121523865060548665),(454,968389381894357081),(465,123314123386405014953541657),(467,355817359870869530),(469,2434136767347830231678982132613144),(471,8966176092744169758924),(472,36574286156395326617550880),(473,1157554312018739370),(474,4058720593763837132832),(477,14497276117),(479,136354006220952),(480,168800160878688797488874328147398182289440),(481,563010430520672298),(484,100065290084406),(485,563008784273375294),(486,4243233078742872473638),(487,4280162599537480450110),(488,4058720595963397259289),(493,990912328102002771),(504,123314123386407213708361757),(506,2515266406971510306941989988876316),(507,12322888965331752706122),(509,4058720595962860388384),(510,1026942225773822109),(512,28455059515),(513,563008783870550058),(514,4243233078743140909098),(516,130846044774415),(517,4058680060816763895830),(519,284755528881373903497283764246),(520,871585959133831136440144814112),(521,12987052816778052313120),(522,6774904233079321851655148395945998),(523,33249408057015274947723290),(524,12322888959833724805134),(527,1842040973782655010),(528,495428948319354906),(529,614080524773564417451665899552),(530,4243246565901516333082),(531,544992185666748472),(534,21542846523),(535,74962182506741865060286606),(536,194621209395299),(538,15705358563),(539,16242229475),(540,16242262243),(551,113812004118673),(553,3547447),(560,563013732277125182),(561,1425486),(565,12282208401),(566,1121523314097250473),(571,299613227610234533880162320418),(573,130307833036987),(575,136351656902713),(576,203417369329699),(577,1049465171444301974),(578,119860592762970),(585,4058765635257266323498),(586,846820508149126327687409426454),(587,100066363940918),(588,12987070831177165439005),(589,1523886),(590,37782990583550924338495517),(594,8670987641972487217325),(595,128656685785184),(601,626466576730762747728709083290),(602,113261912383542),(604,188030850195478),(605,126456051916854),(606,2332742054721546701964535277076506),(607,1139547609620979900),(608,138554371571884),(622,1139514621990125736),(623,1071957328373555342),(624,128653330341916),(626,114859759342597480827494432),(627,436897547668668448),(637,114852565067372739238002739),(640,116010759012502),(642,111829881547431942942285874),(643,1058448728716075162),(644,76473487377727443290259635),(645,1121523315976298665),(646,1035919732711039073),(649,1035946125889749142),(653,9187573052624927580329),(655,921139219441970303187357696050),(659,13724918087124272185396),(660,7626493056676983223133020365422626),(661,1139547611231772903),(665,1094503917571096749),(668,12987052816778924843040),(669,102816485294234),(670,1693419988130259000),(671,1135043461982658745),(672,12987052816778589241376),(676,139100771582109),(679,9150404814659709632569),(681,100060994592822),(683,128654605672554),(684,1035948325248549047),(685,29319808829438023770046493),(686,5192923322690090717264379289993248),(688,10738704537),(689,141298385403966),(692,4464575989931483578424),(697,8670987648569691291822),(700,1117024111509758049),(702,1094503364862263450),(704,12483674175),(705,1094501717473943702),(710,9187573048776301314216),(713,96722994631040267217993760),(714,133605831172279),(715,28723470398),(717,500916249595990120877827675837286534676546),(719,1139531114798792861),(720,128653061865505),(725,1751936541212622854),(726,8781686124661679145102),(727,133606435250331),(728,19949415999091713996046342),(729,213311967100962),(730,963869287847886934),(731,1823994135250550790),(732,109417084888092659004588074),(733,224856839192610),(734,1116994974383554617),(735,37783174879837282938126358),(736,1121514516997619865),(737,215426352397781691466688806934),(738,3547451),(739,37782879880570134554337340),(740,11806956639297510801440),(741,436899747296043070),(742,8929264564356160307254),(743,10470162465),(745,3318043),(746,3350811),(747,3514653),(748,792356584151810166637734625335),(749,96218006110353),(750,127005942538415),(751,7748470262960195641433),(752,12416393279),(753,1058449279075868826),(754,162184676409378),(755,12986944727088460570656),(756,96218006036507),(757,12214722614),(758,15705358447),(759,113811198754843),(761,3350827),(762,1026941125859541149),(763,14315123807345938333762),(764,3383607),(766,8523422700980246069390),(767,8634058125027579388046),(769,133052652183666),(770,3383611),(771,8781708636061336715363),(772,495430047898206240),(773,1508759207657734176),(775,14698094734),(776,120410080772283),(777,16040878255),(780,11806461176817912307744),(783,3547457),(784,3187015),(785,2332724718724998253256490438705158),(786,1630431715351429187),(787,1010270902270517682980094640178),(788,16241279009),(789,14942313105852063088706),(790,15052993570294320398402),(791,136355885244595),(792,247614002861602096447494873094),(793,118209782169742),(794,113809990828177),(795,1089971173502894137),(796,3187019),(797,34760011924706101771681818),(798,17181794535),(803,1044962122311000233),(804,3514703),(805,3187027),(806,114363102445743),(808,1121529913046376658),(809,129207314800733),(810,133051712774258),(812,3514711),(815,1612355193965133894),(816,3579064710502268796942),(817,73752592536779443454320793),(818,1544801199621603384),(819,11806758473767080886304),(820,3514715),(821,1585320401054588960),(822,1094498968963571890),(823,1139547611231699154),(824,11585118278274758623261),(827,1053962723153625239),(828,1121496924475957398),(829,8781690634857772146863),(830,96217536315537),(832,9298001286895716483222),(833,109411845440759197577207819),(835,7545365893840223684320120078295092),(836,1441184320109936669),(837,4422075359652815110169665919967246),(839,27506309415048039130251290),(840,297140974714950986839901093940),(841,3383659),(842,3416427),(843,3481963),(844,138554169466976),(845,13892968608),(846,8670987648019868377263),(847,4612181473216445268028),(848,272373408220917990300324544582),(850,13892968618),(851,16980582638),(852,69823878784448976383066262),(853,12765709902292852490266),(854,1071985919098839245),(855,50478224155869445255217178),(856,3416435),(857,3449203),(863,9298001285247925452954),(865,1396182408629731366),(866,563013732276879420),(867,1116992773615460380),(868,113643639274792352479641625),(870,1747451635095265314),(871,128658297176175),(873,29319698144468883111936022),(874,247615514018881117783834509318),(875,33249039104112804841963552),(876,9445854496202361077960),(878,34760676011998004210286618),(879,71939794188743398680805580),(880,37782990583552575351013408),(881,1139544311555596466),(882,127005338452137),(883,29319845736440270149648410),(884,76473745623141674552754376),(885,9298276025712023183453),(889,16309305499),(894,12550873269),(911,927843784329928762),(914,123624471422195407838773273),(919,85772107784216),(926,1058466322848489614),(940,139100771664029),(941,1094503917638443174),(950,133603213631654),(952,103367400792108542871592982),(956,129205167054990),(958,932356186829086862),(966,1418687215110324256),(978,963872582959571002),(998,7505090787060779112545627602010162),(1008,5755780511199459016732),(1010,1666464917665529957),(1013,36573806509514315025088537),(1016,100954604150796859099545614),(1018,12618117935304398225478),(1033,1058448729051619482),(1052,14429642776),(1053,287236849679589296934451019839),(1054,1504255607157899334),(1055,15436726383),(1056,136901480013993),(1057,10201727009),(1058,96720928460580076518834208),(1059,1071985915339841611),(1060,1414215499172503594),(1061,1026937277300465809),(1062,1035946125889749175),(1063,3383655),(1064,140752857792632),(1065,118761685926041),(1066,136354877743200),(1067,1117019161626460249),(1068,8633639236378512916532),(1069,9298230999068712468523),(1070,1040432681274695830),(1071,684626316318482521),(1072,14497276114),(1073,109417084888105854285119562),(1074,3449209),(1075,128650310377568),(1076,9298145413631751454874),(1077,133605831123122),(1078,1026940026482163865),(1079,12215238719),(1080,1657384043480358991),(1081,3088737),(1082,23019241534),(1083,4280162599536406544434),(1084,133605831139511),(1085,36573806468986316895223830),(1086,35063092015407191892148274),(1087,1958095),(1088,120960977658043),(1089,1058470170803527855),(1090,14362001441),(1091,17181761743),(1092,11437499272096421175334),(1094,11585253399457786454071),(1095,1053968764360220768),(1096,9445872510601139028172),(1097,8412701700842472407194),(1098,113811198886030),(1099,8486475169637500305608),(1100,37782879880570134352855066),(1101,10537345166),(1102,684626314707804247),(1103,24092983358),(1104,130853629116561),(1105,103366643630222),(1106,495428948319420442),(1107,27716862014),(1108,125908511481958),(1109,9298230999068712468650),(1110,1058448728514674830),(1111,96722736381154319212675104),(1112,76171108344370893549813914),(1113,12765583798204147130397),(1114,30226724537062932370325538),(1115,118209245290641),(1116,4442229021980854824086319044755478),(1118,14765744338),(1119,10738704526),(1120,2629947),(1121,8929287110393656205485),(1122,33249039117624152674271261),(1123,1310862),(1125,1044962122311065775),(1126,3121505),(1127,118208238657678),(1128,13825605713),(1129,1040450275608436886),(1130,698118419408969778),(1131,113811198836890),(1132,14698569870),(1133,3514721),(1134,3481935),(1135,3449143),(1136,9298001287996704522394),(1137,3383643),(1138,12349530278),(1139,12802558334100885135386),(1140,3416379),(1141,4464548963384239063065),(1142,16376553623),(1143,116011027480730),(1144,1153058409174188215),(1145,1139531116141191322),(1146,1062978719843836079),(1147,139104933011682),(1148,1071985919098724522),(1149,7896134288640320413777),(1150,1445722004530806822),(1151,140754468774108),(1152,3449175),(1153,3383639),(1154,8412557572458243481754),(1155,8523413693231168676015),(1156,1040432131183337622),(1157,1139536064883155144),(1158,1117010367546597430),(1159,31133418919791602369683488),(1160,3416445),(1161,141298653839422),(1162,136351656443961),(1163,140754468774076),(1164,1135006073687965820),(1165,837755302798901281),(1166,12550668441),(1167,10470228001),(1169,16309330098),(1170,1071985916481233062),(1171,12617969311017995788313),(1172,12214599743),(1173,113811198787734),(1174,2097359),(1175,31133418919791601094230038),(1176,1040434330542088342),(1177,1139547611231699122),(1178,1094504467595583658),(1179,1425470),(1180,1071983717189542030),(1181,477436539572674570),(1183,12483428415),(1184,3416411),(1185,1491118),(1186,85770296361021),(1187,1094503917571162290),(1188,9298217483319410811034),(1189,126456119107681),(1190,9298140883638609731611),(1191,138548934582331),(1192,1035930179346415677),(1193,1089973374874959933),(1194,138550143320125),(1195,120407060586646),(1196,1135026962529263709),(1197,13892927550),(1198,13873068562593222656096),(1199,702614324535320603),(1200,38884584370724167885129642860653838350),(1201,11437499272096421175318),(1202,5111697105610750360210600360394784),(1203,102816686727318),(1204,102816686727321),(1205,1504255607157899278),(1206,623968933219954371606553804832),(1207,138553096110173),(1208,1071985917487980717),(1209,120409074057386),(1210,14698152089),(1211,3383667),(1212,23690330174),(1213,118208037339289),(1214,103366643867802),(1215,1711436585058926652),(1216,103366643802285),(1217,623993719557086377004922142892),(1218,1441220604195176480),(1219,102816753819802),(1220,12550586510),(1221,1071959527396843662),(1222,1116994972370288697),(1223,12550611086),(1224,12349530290),(1225,30225580726326077035724806),(1226,13872496542212319518776),(1227,1139547611231781084),(1228,1139514622124294240),(1229,16308961463),(1230,4058720588815632220222),(1231,15369650290),(1232,136349642858551),(1233,837768498281513018),(1234,120960977617083),(1235,129205234262191),(1236,1630371791766306890),(1237,8781690634858846077094),(1238,133605831139515),(1239,9298212975317508284491),(1240,1117005969499996217),(1241,76170960693846108984033322),(1242,1121521114201645228),(1243,11745222752),(1244,9150512868059779678240),(1245,139100771688618),(1246,7711234472101823365152),(1247,130307833036971),(1248,12282282144),(1249,9298140911124588765262),(1250,13651108582383788974135),(1251,9335079442422691348680),(1252,8634112154473641828406),(1253,128657558978720),(1254,138550948626493),(1255,102266326605882),(1256,1071958977640972346),(1257,1117019165250486383),(1258,1071960626908471438),(1259,136351656837177),(1260,10402660410),(1261,62870083174197565844455560),(1262,109412029921715683303440426),(1263,9335124487216131694765),(1264,1139539913509036205),(1266,12618036865563303231567),(1267,1695887),(1268,981886983817895994),(1269,1076478522535829654),(1270,1040432681274695833),(1271,972895730905194646),(1272,1094495120404332698),(1273,3449191),(1274,12322906976431257542726),(1275,14429716637),(1276,111834013960417611940257874),(1277,114363102478511),(1278,1094501167718318230),(1279,136351858401432),(1280,14429937824),(1281,27716862011),(1282,12175256455500821782571),(1283,138553901154415),(1284,120407060586638),(1285,94904587999884968685109298),(1286,614089292400864661346956189867),(1287,113813011087535),(1288,126456119541920),(1289,1094503366741582007),(1290,1035928531555958934),(1291,128655343607866),(1292,8634112156672665083962),(1293,30226244885683271100694562),(1294,6899906538516784529551),(1295,1053962723422486682),(1296,11806195461140892614685),(1297,12214992959),(1298,113259899117592),(1299,102265387196474),(1300,1094495120471548054),(1301,113262180819002),(1303,133054732320879),(1304,633901773859778374819282059436),(1305,1695918),(1306,128655075131455),(1307,487302628425351566927432817176443403993160),(1308,120410617782426),(1309,133605830910135),(1310,133056142303399),(1311,495445990749585437),(1312,9150373275167190089761),(1313,136350247657592),(1314,3948017612972844769342),(1315,37782990583552574948458558),(1316,13825335392),(1317,1099011915513651410),(1318,1053963273782280396),(1319,17181794511),(1320,11806479191216153165853),(1321,136350247354396),(1322,120409141239986),(1323,36574064763935746616180768),(1324,126456051843135),(1325,2941275),(1326,819754099772031039),(1327,100066027626524),(1328,1094503914618085530),(1329,13892722831),(1330,10537279630),(1331,1040449725517127830),(1332,9298217483321558556876),(1333,77682819057231393572929642),(1334,113811198918798),(1336,119858981978175),(1337,1693419987324829721),(1338,138550679928895),(1339,102816552321087),(1340,1071971074416623761),(1341,1071971074416189511),(1343,37782990583553123361972256),(1344,13892788369),(1345,222108060123170),(1346,100067303350335),(1347,1099011914909311159),(1348,120960977592525),(1349,15705161839),(1350,14698602638),(1351,11806443162419402809376),(1352,1121521666105204940),(1353,1657384043413250121),(1354,1666466560019808338),(1355,120407261945998),(1356,120407060521102),(1357,633901471628318968659725181108),(1364,981870490338205789),(1365,1396146674501828630),(1366,1153060608666992733),(1367,8486470661088325591190),(1369,284758853980834210783664201807),(1370,1058466322915647630),(1371,1094495670428696791),(1376,7969714099905612644415),(1377,981870487184031777),(1378,13577366647034503503951),(1380,1585320401323024416),(1381,9150548933144977547322),(1382,117657945710681),(1384,136349643120727),(1386,1657393389329047629),(1387,12617998506),(1388,122408351372412926619615298),(1390,941366135265755279),(1391,10335993889),(1392,120960977658010),(1393,13872496536165005320217),(1394,136353804386393),(1397,7896134288640320413774),(1400,1053959970750283865),(1403,1089954680358510679),(1406,17181794479),(1407,309515236545922659105995464738),(1408,12550865079),(1412,11806353090426855424025),(1416,118761684885575),(1417,130306826453197),(1418,118761685827735),(1419,14497276102),(1420,17181761711),(1421,118761685459015),(1422,623996742166823858302160109778),(1423,15680227915793647288390),(1424,1135022565288525917),(1427,1094504467595583690),(1428,1139544311555875029),(1431,120410617364573),(1432,916177787583101432530488442964),(1433,71939683476728467378503822),(1435,14765744330),(1436,108203104102101054196080678),(1437,120960977617053),(1438,14765744203),(1440,13872496536165609562167),(1441,40213893525859272070707472436092682254),(1442,108202919603130170765598758),(1443,12323339328593695793231),(1445,1135043461982617789),(1446,1139544311555645621),(1447,12282232989),(1448,12349530272),(1449,12349530267),(1452,1135043460975263849),(1453,16308953254),(1455,1117025763930816617),(1457,1116991675178483832),(1458,113811803005103),(1459,127008090284233),(1460,1053955570891857998),(1462,927827291655487521),(1464,111829881506892948957519927),(1465,139104932946151),(1474,9482743473603058524335),(1476,9187550532427432140998),(1478,1153058410179797049),(1480,1058470170803429546),(1481,120410617364555),(1482,1121521666105114777),(1484,9298212975316300472413),(1487,1121529911972421813),(1489,9335124487216131956941),(1490,1040449723772100783),(1492,75264303263144142135746731),(1493,1139513522210095258),(1498,102816619479190),(1499,113648177664765879021682744),(1500,1135041812513849533),(1501,981897975645864011),(1502,599208922659894945634360737824),(1505,98967590600800),(1506,1035926881885814886),(1507,9150512885652569923662),(1511,140754200338648),(1514,8043618171438351753274),(1515,123315045737123898500644930),(1520,9150422813660022513722),(1521,11745362065),(1522,98967590600848),(1524,103366643679386),(1526,9298086840441269624910),(1527,9298122867041077305433),(1529,8486186877131357364311),(1533,1117012018358452376),(1534,161635054706711),(1536,12322888965331752706062),(1537,7896044216647773003834),(1541,1286297),(1544,76171108353383043224281258),(1546,126457662529632),(1548,1135024762164027481),(1551,118210050842687),(1552,1116978479696125980),(1554,1071985915675910286),(1557,126456320352314),(1558,15435948128),(1559,9150548929847785488473),(1560,1117010367815032890),(1561,9150566911255912357917),(1565,118209782218815),(1566,136354877866095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc05689051769 0x1d1452f807d12ce 0x17ee11987370062 0x17ec2f0896914bd) (w 0x1d1a2fdc2330e6e 0x2d4c48481c9084e 0x8c018874d009e 0x1f8230bc07d0bf6)) (q (w 0x24ac06c873b01c2 0x1f42fd80230c2e 0x2f8c2e746178e66 0x1d04054873301c2) (w 0x1b1c2fd80230e9a 0x128a011c0310c2e 0x23340dd44a39822 0x17ee27184e90afe))) (q (q (w 0x155631e85551495 0x214a0fbc12f03ed 0x2fcc4034617876e 0x187626c867a8c37) (w 0x8d443780211631 0x46c5ad84388c83 0x10cc49287b28cf7 0x8cc26c811b0cf6)) (q (w 0x2b42be467b8c82 0x19ec2c087810866 0x160451d87808afb 0x64c17789068cf7) (w 0x1bbe01b8ba48d8f 0x1c4626c811b1356 0xbbc320857d0cf6 0xbbc388457d8326)))) (q (q (q (w 0xbbc4d5467b8326 0x171c3bf47118326 0x2b447045c789a2 0x160438887138372) (w 0xfa43b983330b8e 0x15f433d89550e66 0x160458081930ae2 0x19ec2c08c1f0cf6)) (q (w 0x1c4638985808b8f 0x1e0c25688c31369 0x5a4364857f0556 0x25dc33486c10da2) (w 0x71c0ae85030d6a 0x7242f087150e22 0xfa44aa84291602 0x1dcc19984390e66))) (q (q (w 0x13d42e38581183e 0x1c4603e857d0ae2 0x1b243da8ba902a5 0xccc4fc89770d82) (w 0x72411981110e32 0x13d421c807d0bc2 0x1bbc472807d176a 0x10e426887110236)) (q (w 0x19042be84f50b8e 0x29dc0768a228afb 0x19062be80850b8f 0x1db4364c4390cf5) (w 0x1c4608d80a31026 0x1b2608d8b5b0d91 0x80a363c4330d8d 0xad42d8826f00d2))))) (q (q (q (q (w 0x1964334816902ce 0xccc03e89f90d6a 0x1c6436387b30cf6 0x44436488e50bc2) (w 0x1bbc38887550f42 0x2d40c982330236 0x1a415a85b082cf 0xccc207808d0dce)) (q (w 0x3843bb830d00d3 0x8cc0cb80d90f02 0x1d443b780b50326 0x1604051814f0e2a) (w 0x160460f807d0ee6 0x236320857d02ce 0xf943bb87110f51 0x8cc2be8641011a))) (q (q (w 0x1f451380d4811b 0x8cc4e780a10466 0x8040854167810a 0x2b9433c81db029a) (w 0x1a2c0bc8b01176a 0x20243f1880b100a 0xe6c03442018056 0x16741f2896080d3)) (q (w 0x38406f802b183e 0x65c21b869d01b2 0xf1404681670146 0x1a74100819305de) (w 0xbbc0cb80df086e 0xf140468c1f0326 0x1f40b380a3029e 0x9be1ad82088403)))) (q (q (q (w 0x209a186c5c702cd 0xf940748069032e 0x64c119880700fa 0x2343b087c30fd2) (w 0x307c100814f0e52 0x2d40b380a3061a 0x2b4340414f811a 0x59e03e8571029e)) (q (w 0x26457e88990f31 0xfa411a80210326 0x53c0b38a5f0436 0x65c54280de832f) (w 0x2b24494419782ce 0x64c4bf86db11b6 0xc743cc821b01c2 0x297c1f48197019a))) (q (q (w 0x53c11a816714ee 0x236c56487a8819b 0x2f540c9897f0db6 0x3344e683c50466) (w 0x59e070814f0ae2 0xbf43da81db02dd 0x3bc26f89a30e32 0xc7c49f802f184a)) (q (w 0x2343d781930f52 0x135407087ad010a 0x8cc06681670f62 0x198401580dc82cf) (w 0x19cc48181fb00ce 0x53c5ea891b0196 0x1ebc088826d078a 0x8cc6018193011a)))))) (q (q (q (q (q (w 0x33404281671876 0x5be11980cd0f52 0x65e04285e11335 0xe4c56080450505) (w 0x1dc61d81110c76 0x352100c2330f66 0x65c1008099139e 0x444136816f00ee)) (q (w 0x2145ea81671876 0xf140a780cd0f5e 0x33604681930466 0x12a206ac02b0599) (w 0x1f44a1414f895a 0x2344a1811f019a 0x105a046c0cd0b02 0x33640487d1094e))) (q (q (w 0x13e408fc6bd0d0d 0x8dc24783c30b76 0x17142008697095e 0x84436284c5024e) (w 0x16ec08f41678466 0x18c088411f8466 0x13dc16c80430fba 0x5be32c86490916)) (q (w 0x16dc166800303f5 0x26a41e382b9066a 0x11d4414816f0a06 0x1d9c316828f052a) (w 0x1964324881d0f92 0x1ac420086970b2e 0x844362835d0356 0x131425782a50466)))) (q (q (q (w 0x193c31f87b50262 0xb6c21582f28263 0x1a5c2788131049a 0x47c2dd82a50802) (w 0x2a0c26287b5095e 0x1f72098c81d0ece 0x4c41e583190d4a 0x4bc27a81650872)) (q (w 0x59c2dd811f126e 0xd7440e87c90ece 0xa9411982110d8a 0x1ed441784c5095e) (w 0x19c04c8a408263 0x1e0c4c281b3114a 0x187c09881cb02be 0x1314119812708a6))) (q (q (w 0x4c63da8211105e 0xbc0ab85791019 0x3bc4d0860882cf 0x1e7438685db01c2) (w 0x1c3409784c502ce 0x7bc04c882f0466 0x269a0b3c7830f6a 0x5be09e84d50946)) (q (w 0x1e6c03e860301bd 0x1eca0cbc781046a 0x65e0cb8233015a 0x7be05580ed17d1) (w 0xed41f0831b0c59 0x236c2f383a305f2 0x175c05c420186ce 0xd9c24e837b0c12))))) (q (q (q (q (w 0x2f8c3c040b987e6 0xd443c042378e16 0xa3e1d480a8849b 0x93215cc65512a5) (w 0xae409e85e3019e 0x33e11b820b0f02 0x8de0cb83a911d5 0x93628085df0151)) (q (w 0x27b40398bb50392 0x20cc31481970236 0x1e04263882716e6 0xe6409487ec80e7) (w 0x73c05442b98726 0x1cb4039879b0572 0x1f6c3148197046e 0x209c5b988330992))) (q (q (w 0x14a2039c80b098e 0x8de40c87650476 0x182215cc4c51059 0x12433b42f3839a) (w 0x7240e785cc8093 0x8443c081970c12 0x182217ec7b3106a 0x65c40c87650d9a)) (q (w 0x26c16b87fc861b 0xdea18cc81b0132 0x249a18dc4c9063e 0x8441d3431d873e) (w 0x2941ec43358fb6 0xf7c1f287fd058a 0x13141f9882d0e96 0xcd410884210bf6)))) (q (q (q (w 0x7840e143359016 0xd6e1e382d886a3 0xb320ecc1dd03b1 0xb36273831f06f2) (w 0x23121d1c1911211 0x27dc3f643a781ce 0xed460580ed15ee 0x65c1fd83e70e96)) (q (w 0x169c57e43c78c52 0x1c2a207c8330803 0x2cf441e43c7878e 0xf7c1b488dd04c6) (w 0x1ff4314819707f6 0x1241c74417878e 0xed41c987ed082e 0x169c2d284db0fb6))) (q (q (w 0x18a43c083c70ffa 0x2cf41fb4417832e 0x136c41387db082e 0x1e042d385a509b2) (w 0xfec1ef836911ba 0xf1c3fe8629032e 0x122458d8454882f 0x11d458d883c88eb)) (q (w 0x27cc4138b5f10e2 0x237445386a306c2 0xe643f6839306d2 0xed441983a90e5a) (w 0x5aa23ac629032e 0x25ac3108409061a 0x237440c876504f2 0xed41d2839906d2))))))) (q (q (q (q (q (q (w 0x2cf40e781970c52 0x136458c8b850f36 0xf7c3c08475089a 0x1ff4416843907f6) (w 0x65c20b8833078e 0x754510416b8c52 0x12c431583f51506 0x1f6c0318b5f09e6)) (q (w 0xe641d287ed02d6 0x1f1c3b284171066 0x229c35186151032 0x65c1da83fb06ae) (w 0x20b421c83c70c52 0x634304416b8ae2 0x9e62dd841f0d8a 0x20d41e5829517ae))) (q (q (w 0x1f1c3b2882d02d6 0x65c1fd83b51032 0x84c3d9416b8c52 0x15ec10589a71506) (w 0x1e0440c876509da 0x15d454786908427 0x1b4430a82130a8a 0x5ac1da8357114e)) (q (w 0xfec3e38ad907de 0x20d440c8629032e 0x4f405988b08427 0x4d42ee87b3086e) (w 0x7240e581830f36 0x6ac47486290c12 0x1e0426a8487032e 0x13cc2bb80b38b76)))) (q (q (q (w 0x2b645eb85f10426 0x1a8c40c87c70eca 0x18a40cb83fb114e 0x20d40b583c70ffa) (w 0x1f6c0948826826b 0x18fc21882bd08aa 0x17cc05942138d0a 0x1fb427985770426)) (q (w 0x4d41cb828d052a 0x20643b2883507de 0x229c351836113e6 0xed41c9836911ba) (w 0x121c314819707f6 0x2ce1e387fd02d6 0x4d63c083a5081d 0x18da109c4010f01))) (q (q (w 0x209c06786090b92 0x1f1c10988330b36 0x1a8c30a86291032 0x15c42438197114e) (w 0xed41fd8357026a 0x5ac0598629032e 0x65c45785928167 0x1fb2067c6290f02)) (q (w 0x65c5de839900f6 0x4d6059841b0c52 0x26020b5c5dd1295 0xa3c3964213844e) (w 0x5ac0e4821303b2 0x20cc3148781032e 0x84e1cc80a883b3 0x9364a5811b0499))))) (q (q (q (q (w 0x1e0412681350151 0x5aa09ac1970c52 0x1e040ec81350392 0x13c411b41359066) (w 0x73c12184f104a2 0x219431481350f36 0x65c453861506c2 0x4d641985710166)) (q (w 0x1f6c38584db0621 0x5ae18a8781063e 0x12444138b731059 0x43409782ab08b2) (w 0xcc0ac8157061e 0x1f6c385826309b6 0x1e0418f84ef02d6 0xda434b836113e6))) (q (q (w 0x13c40598315032e 0x252a09ac0b3026a 0xbf408f41d98236 0x5bc3cd81cb0f66) (w 0x209c416811b019e 0x28f409784590922 0x5640ab82ab021a 0x98c26d8033061e)) (q (w 0x13c40b587db0e16 0x4d441a831f09de 0x18a43c088190eca 0x229c30a836113e6) (w 0xc540cb83690d2e 0x18d438540b38166 0x1cc41a40cf8142 0x33c3a58319066a)))) (q (q (q (w 0x4bc314813d0f66 0x1e0405980350d4a 0x2cc51780b30572 0x2ce0c289f480e7) (w 0x5bc09e8a3d02a5 0x1ce039880a819f 0x4bc1ec8363040d 0x12bc4d4848f0556)) (q (w 0x5ae28c86c4826b 0x61a059c4cd0165 0x175404e41978d76 0x5a415682b50662) (w 0x27619980e7083a 0x8de1f083e30bed 0x176a0f6c35b03d9 0x384421872f0142))) (q (q (w 0x19b4039424d8e2a 0x1c841cf87fe84a3 0xa3e0fd82030666 0x7c2156c51500e5) (w 0x444cb42b59326 0x29b4019870c8023 0xbf6262882e8573 0x14143f782b90a25)) (q (w 0x1cc41480530096 0x274c1b086b304ca 0x1ffa186c15d0572 0x14c417830d143e) (w 0x15fc41b430d8572 0x1fbc44083df0b1e 0x1de401582e904da 0x1a7447a82ab095a)))))) (q (q (q (q (q (w 0x1924368830d1106 0x20a43ee8367114e 0x99421b82b913a6 0x1e7411a8ad70416) (w 0x2d8a15cc20902f2 0xc3629d8207044e 0x1de2188c02f01bd 0x14c4b94319837e)) (q (w 0x9940394335943e 0xd6e4fe807284cb 0x21ac06b85851695 0xd8e0bf86f30a1e) (w 0x13ea05bc0b70195 0x229c452818f0da2 0x11e41208374831f 0xf6643a8042878f))) (q (q (w 0x1eda204c06b0499 0x14dc525440f811a 0x72c5054417963a 0x24d4039441d82ca) (w 0xd161a2807288eb 0x1ca0bbc17700e5 0x14d403944798a62 0x122e28780728913)) (q (w 0x1ca247c51100e5 0x5fc03944338866 0x10e627a843882ff 0x1ca248c52d00e5) (w 0xd0c039433f867e 0xd2e1a580728687 0x1ca1a4c34900e5 0x14bc039417b82f6)))) (q (q (q (w 0x5f60be80728947 0x10da253c9f100e5 0x29ac039443789ea 0x12c658e80728953) (w 0x1ca266cb2900e5 0x2c9c03944f39336 0xbc6178807289ef 0x1ca01dc03b00e5)) (q (w 0xaec0394087810e 0x5d60ba80728577 0x1ca27cc4f51771 0x24cc03940d781ae) (w 0xc96192807289f7 0x1ca287ca8700e5 0x2e7c03945118dc6 0x14b627a8b428a2b))) (q (q (w 0x1ca297ca2900e5 0x2d3403940d181a2 0x14d647680728a63 0x1ca0b8c17100e5) (w 0x146c039452b8a56 0x14ce29980728a37 0x1ca29bc4f51535 0x21e403945779496)) (q (w 0x15f62ca80728af3 0x1ca2c9c6f300e5 0xfc03940918122 0x51e27a8146807f) (w 0x1ca0cac4f50329 0x1634039459591ee 0x16c633780728b1b 0x14221a6c4f50699))))) (q (q (q (q (w 0x1d6c039450989ea 0x5060a080728b6f 0x1ca2e3c4f50f99 0x854039419b8336) (w 0x17364918072842b 0x1ca189c31300e5 0x29c03945d58ca2 0x175e5188072814f)) (q (w 0x1ca2f8cab700e5 0x26b403945f39426 0x16be2d780728c07 0x1ca2c1c58300e5) (w 0x13d43f243af875e 0x52e0a580728c53 0x1ca31aca6100e5 0x2fc039433b8676))) (q (q (w 0x18de51d8072817f 0x1ca0fac1f500e5 0x2d6c03945558aaa 0x33e27a80ce8c77) (w 0x1ca27ac94700e5 0xd8c03940118022 0x1ce20b807286c7 0x25409280ef0029)) (q (w 0x6e402580450126 0x24c02282a68127 0x24e2d381e10ade 0x1f411989890f51) (w 0x71c02780de824b 0x46c61642a780fa 0x135461242a7854e 0x27642168844882f)))) (q (q (q (w 0x37c23580e1015a 0x494380807d01ba 0x37a092c2a70392 0x26dc03e812516a6) (w 0xa9e05085ce824b 0x852216c0350bf9 0x23a43d480b50702 0x13240d589111282)) (q (w 0x85640787f3011a 0xe06538808d14e9 0x19063f9808d101d 0x1e7a327cc331019) (w 0x218a328c78f011a 0x169c06746559776 0x73c18c8afd0722 0x33e11a89eb0c12))) (q (q (w 0x2c6413e858b0819 0x20fc44080c31472 0xe44232815284fb 0x33c13e869d086e) (w 0x82c50080e11256 0x82402989eb15ae 0x2a2a067c07f015a 0x9f603f80ad1256)) (q (w 0x73441786170e55 0x33c13e8609039e 0x2b5c104820b00a6 0x280407080ad046a) (w 0x1fc2ab80de819f 0x33e067813d015a 0x3041c5808b01e5 0x5fc06b834900aa)))))))) (q (q (q (q (q (q (q (w 0x37c0178a01019e 0x192067c0ad00fe 0x22c1b580c1033a 0x1fc202ac38b00aa) (w 0x19624388d10796 0x22e0a888ef13d5 0xed4060c3930ad9 0x169c46889b309f2)) (q (w 0x18240e481cf037e 0x53410584690d9e 0x10e41048205025e 0xd1c1a4833d00a6) (w 0x8120cec487046a 0x201414f405580aa 0x131446880f3076a 0x3ce1c980e1076e))) (q (q (w 0x73c2fc86150ccd 0x2b5c07981bf0d86 0x11a4323810d029a 0x1540ae817f0872) (w 0x16940ce85130716 0x2804070892b046a 0x33c0458487005e 0x156056807f01be)) (q (w 0x73c079ca8b0c11 0x1920cec487046a 0x2a2c2d383670c92 0x82c2d2819d037e) (w 0x8d41a38053040a 0xac50080e11256 0x37c0458487005e 0x19623880ad00fe)))) (q (q (q (w 0x6fc0e78a8b06e9 0x8d41c583930abe 0x11c4243892b01be 0x15403285a5015a) (w 0x1fc06f80cf0116 0x2b405d4055815a 0x1fc06f8a1d00fe 0x1aa202ac0ad00aa)) (q (w 0x19c2032c0af068e 0x47433f408b843a 0x136421740bb8196 0xda4215806e819f) (w 0x1fcc1cc87fe80df 0x24dc0468774823b 0x103c3d3419d8f0a 0x15c0dd421d8466))) (q (q (w 0x20343a683e70ab6 0x15e3da881d0ece 0x9f63a483cd0e8d 0xcf63d883cd0f5d) (w 0x2ce21b5c4c50ff5 0x16ec313440d88e6 0x195c2758b1e881f 0xacc4f2826d0d42)) (q (w 0x3a4126442f9566 0x1e8a2abcbc309f3 0xbea2afc7a909ce 0x39c17c461788fe) (w 0x191e02a886e8c4f 0x1e1c333c0550ed5 0x2724217466d8466 0x2bf426c87990f2e))))) (q (q (q (q (w 0x64c2f583930b4a 0xcd2217c78f0666 0x287c1af834d02a2 0xd360588afd0b4a) (w 0x8cc3c38021085e 0x21bc004819305de 0x10be11987870cce 0x2fea24ec0e70939)) (q (w 0x139c3c5466784aa 0x2cdc4e482d28cdf 0x2a243ca86e90562 0xda434b84390f32) (w 0x7560ea88b485a7 0xb94169879d0152 0x204335878b1512 0x1e543c487530f26))) (q (q (w 0xf7c21785eb0726 0x1cd41f3878f07da 0x39c21785eb12f2 0x17ac31342d38e6a) (w 0x1cd421782d30726 0x12743c842d38f22 0xb4c3cf87350726 0x1e72169c5eb085e)) (q (w 0x21d400d43ed8c2e 0x17ac1c983ec885f 0x45c26c88a087db 0x1cd40738790893b) (w 0x185c07088be8c2f 0x244a1e4c6f50792 0x185e1088421025e 0xfea0b7c43302dd)))) (q (q (q (w 0x59c0f8462787ca 0x1cdc07387a882cf 0x295c327874c8ce3 0x83c212467787f6) (w 0x19ee48a88448cf3 0x6c233fc95f0fe5 0x1bfa0d9c1b317fa 0x1d1a00dc6590036)) (q (w 0x342340c80701ce 0x94612885930096 0x342343c3451179 0x1a1c3ca83d300fe) (w 0x34405784a681a3 0xe4c1e489bc81a3 0x2cea1e9c7910bd6 0xb4c3ca826106be))) (q (q (w 0xe4c3c882f907be 0xbbc0c985eb0792 0x1bc502848c86bf 0x1e640c987971392) (w 0xac42fb8639095e 0x1e2c3c487930512 0xb941af84390f32 0x1a541da82d50f16)) (q (w 0xbe41f587950356 0xe4c3c886e10f1e 0xed418f83c90bd6 0x17ac3c883930792) (w 0x10e415886e886bf 0x1e3c53d80bc891b 0x1bd424684a785ca 0x241ef83d309ae)))))) (q (q (q (q (q (w 0x1e2c3cf87951522 0xd84480835f0aa6 0xe4c3c882f9076a 0x129a246c5eb0792) (w 0x2a4400483d309a6 0x24042a9878b0f2a 0xe4c3c883b506c2 0xf3a253c5eb0792)) (q (w 0x65a197c32f06ba 0xcbc1fa862b0666 0xc8c37a84a71392 0xb4c05a87890f26) (w 0xf241da82f905aa 0xd8435987910726 0x2a4400485430bd6 0x65e246835f0f2a))) (q (q (w 0x11da134c29304d1 0xbec27f854b0306 0xcbc13483f50266 0x1d4c3c987971392) (w 0xb5416980b50f12 0xe4c1e483b505f2 0x1acc4f988650f22 0x60e3ce85eb06c2)) (q (w 0x152c1498aff02d5 0x1e243a987930266 0x9a63ce87910726 0x1e62005c3330015) (w 0x1b843c782e504d2 0xed417c878b0f2a 0x21943c883930792 0x64c0cb85eb06c2)))) (q (q (q (w 0xd74278854a84d3 0x2d43c4879307ea 0xc8c16a836110ca 0x17ac17c82d3076a) (w 0xf240c987910f3a 0x1884005435f8726 0x1e4c004835f046e 0xd8448082f90f12)) (q (w 0xe4c1e483b50646 0x2e3c885eb0326 0x9a4005828114f1 0x11341e981970dea) (w 0x2e3c584d70326 0xc840758647077d 0x8de16982330f0e 0x1a42f189bf1559))) (q (q (w 0x1c5c43780a30eb2 0x8dc5488b950012 0x19443c382290042 0x1e243a982330326) (w 0xb4c05a87950792 0x752034c78f0f22 0xed43c487530f26 0xbe40cb879d07c2)) (q (w 0xf241c9879100d2 0xbd20eac78f0bd6 0x7541ba83030526 0xed43c487530f26) (w 0xbe40cb879d07c6 0xf241c9879100d2 0xfd2034c78f0bd6 0x11fc4ca83750526))))) (q (q (q (q (w 0x2d43c4879307da 0xb541b0886505a6 0xe4c3c882f9076a 0x2d63ce85eb0792) (w 0xbbc00582e50305 0x65c03483c50f2a 0x1e5443680090cde 0x2d41e483930f22)) (q (w 0x2e03483c5032e 0xd3443740b58cda 0x1e1c17780b50042 0x1a400582330326) (w 0x27dc24b82d28017 0x62c44d406985a6 0x9541698069077a 0x6c2005c00b04b6))) (q (q (w 0x3c411e812f02aa 0x23a41b088df0082 0x1d02034c1650356 0x26ca05ac7d1042a) (w 0x23441c085cf07f6 0x19044d9415592de 0x96422383648307 0x1d5c3dc82768317)) (q (w 0x65e26284c90f9e 0xfec0cb84c915d5 0x65c17c41d58012 0x65e00481d511f6) (w 0xf243c584e70f21 0x1ffc0e882fa83ab 0x746035842f1002 0x6ac36e89410139)))) (q (q (q (w 0xc7c26485cb0c4e 0x22b421c409d87ca 0x62e222818a842b 0x1f4211bc8e71165) (w 0x2274380425995d6 0x25bc0cb89b284d3 0x9de19980c4832f 0x1dd2140c6eb1019)) (q (w 0x240c06f80bd0162 0x1b4c339802b00ce 0x3a418f866b0cc2 0xe7c131877708c6) (w 0x4640958783028e 0x1c544a1877303be 0xbaa05ec9370bc2 0x5b205ec0bd0dfa))) (q (q (w 0x250c3bd80bd00fa 0x10e40568812817b 0x13642d285a7170a 0x33c01a89aa8233) (w 0x249421c40cf89b2 0x13642d285a7019e 0x39c0544147817a 0x8c4cc8c2f0a9e)) (q (w 0x1d6456b853b061a 0x2b401082350b4e 0x3840548b628527 0x2b9423f82231332) (w 0x5344c788a301b6 0x8d42d380ad0526 0x16940a381170042 0x2f605e811909b2))))))) (q (q (q (q (q (q (w 0x2b456b814d1145 0x51e26c81588233 0x82c52a4293806a 0x196430a828f0486) (w 0x11fc0da86010bf2 0x5cc4c7806701c2 0x2b45b180df01b6 0xbbc0c980350f3a)) (q (w 0xa418089da851f 0x28e41ee8a550186 0x263c00b869b117a 0x2b406f804d022e) (w 0x9cc4044017806a 0xe4c205836b098a 0xc44c3819f0ada 0x1c1414f40318d7e))) (q (q (w 0x3842d2803101da 0x2b408b84d90232 0x37c033804b002e 0x64c01a80ad0d36) (w 0xa3c22f826305de 0xa4c08b810d04c6 0xc64b2805c802f 0x131441885fb1011)) (q (w 0x3841ef820b0062 0x269452a85f501be 0x1a6c0b9888711b2 0x9842ff80ad131e) (w 0x111c59982a1062a 0x5c233864d05ba 0xd426c81eb0872 0xd43bc82ef0326)))) (q (q (q (w 0x17e430a8618802f 0x8445181b50416 0x1364149810d0b4a 0x263c23f82ef0326) (w 0x19c34d80e10a86 0x5c01a80ad01be 0x26aa00bc2750012 0x54c09e80318872)) (q (w 0x17605e801709b2 0x62c08580ad0a75 0x136402e8117029a 0x11fa02ec0bd002e) (w 0x82c07940c3931e 0x287c07080c30702 0x26240fe804d01b6 0x30e26c877902ae))) (q (q (w 0x8d4079c0210b49 0x30e00b80c2829b 0x30c26c811902b1 0x65a061c0bd00ba) (w 0x4bc110815501de 0x534056853b0232 0x13406d8a1f01c2 0x42c0a38989015a)) (q (w 0x62c22684390a16 0x1de4545801709b2 0x17405e80170186 0x46c10a89068233) (w 0x2f400b805d0232 0x261c49882ea802f 0x250c3bd807d02da 0x2f400b819d0162))))) (q (q (q (q (w 0x1b742ba8876802f 0x1760b28333084a 0x1ba05ec4c50d3d 0xe6c487406f895e) (w 0x64c0c4872709f2 0x201422388cb178a 0x1114225850f0666 0x8cc3d68c1f0b6a)) (q (w 0x1fdc0818109020e 0x1a4c48881348233 0x169c33986751232 0x3a41cd88f10196) (w 0x252c1ef8727103e 0x4640588a4d0312 0xbbc2ce825d100a 0x10ac60f85b50326))) (q (q (w 0x143c22488f5102e 0x2f1411987ad0896 0x41c22284471196 0x297417581090206) (w 0x46608381090206 0x1f520a6c06715bd 0x205a0aac8a90992 0x5b649b88f5017a)) (q (w 0x205a0b9c119126d 0x132426287d514d2 0xca20c5c25d088a 0x65e2248445058a) (w 0x21420cfc3ff045d 0x14c4cf41fd8392 0x72447242158b9a 0x207c0ec85690443)))) (q (q (q (w 0x232c5e285a50b4e 0x41c08184450212 0x7664028119088e 0x23fa109c1cf0425) (w 0x41c0848917033e 0x2f9405285da833f 0x40c07080e70e8a 0x8be40281070212)) (q (w 0x4640ec82130f29 0x169c40f822f100a 0x232c1964273833e 0x9d64028447088a) (w 0x4640f281550c11 0x16641ff874482ab 0x153c0aa820b041e 0x8bc13987e704ea))) (q (q (w 0x1124225819f0b4e 0x1eb408381090206 0xc7c059881683cb 0x97422287d50dbe) (w 0x1fdc40281190892 0xa3e45a83fa84e7 0xf7c13988a9098e 0x83458b859904c6)) (q (w 0x5541c983a10416 0x112421d844b0152 0x201408c87c10ebe 0x40c084854f103e) (w 0x2f920aac107034a 0x4240818557116e 0xedc0f34273820e 0x6940aa85a7179e)))))) (q (q (q (q (q (w 0x1e54353827482ab 0x1eb43f3827302aa 0x1a9c40f415583ca 0x79640281190426) (w 0x1d145f2802f1135 0x1e540f280e70aae 0x41c084810303b2 0x46449b8155100a)) (q (w 0xdbc13987e682ab 0x1f545e2831f07f6 0x135426d84d9102e 0x67c1ef87f702e6) (w 0x55426185a311fe 0x46408381030212 0x25ec2ab4155900a 0xa7453f80990e8a))) (q (q (w 0x1d7c21d83e5031e 0x84440281190f82 0x131c3d681551232 0x4240818107178a) (w 0x38407481a6833f 0xf7c57041a7900a 0x201408c81a714fe 0x42408381031232)) (q (w 0x69e0aa84c70f5a 0x185c0e480d30385 0x5742e087271612 0x26421288a50f2a) (w 0x201408c85a9034e 0x40c0aa89190422 0x280c30a81070212 0x9d20d3c4c70f5a)))) (q (q (q (w 0x261449b81c90a6e 0x18540aa89190232 0x69c26387ad1406 0x41c5e2819f0fee) (w 0x28420e1c1090206 0x1fdc0e180e1045e 0x8bc49b41c3833e 0x18640fe41d98232)) (q (w 0x70c3ca81d9130a 0x4640cf87f7034e 0x18540aa89190422 0x2f1426387ad1406) (w 0x67e0848103020e 0x12bc13c8a9317ad 0x4643e0875f0876 0x1f520d3c4c7100a))) (q (q (w 0x13545348149168e 0x24dc3fb81a7102e 0x9742228a7f07ca 0x192426387ad100a) (w 0x40c0aa891906fe 0x69e08c8109020e 0x1fdc1f285e9031d 0x84408c802f1412)) (q (w 0x1c9c07081551232 0x2f94073874501d2 0x1a8c0cf85b5034e 0x2f1426387ad1406) (w 0x4240838103100a 0xf0a0c7c119126e 0x55448c87ad10b6 0x134408481070206))))) (q (q (q (q (w 0x284495419f888a 0x170c04580670e8a 0xf9445485b50666 0x62c26487f70faa) (w 0x232c3ca8165033e 0x119c086826302e6 0x111c22284d108d2 0x24643d688050232)) (q (w 0x424083810302aa 0x2020b9c18f089a 0x8bc45a81c90182 0x1e5408681650362) (w 0x111426c88cb08d2 0x1d7c223843b0896 0x165c46d818f0f82 0x14841f5816b103e))) (q (q (w 0x131409384530d8a 0x205c05e83e50fee 0x4643d6821102e6 0x40c0aa8919100a) (w 0x46449b8109020e 0x24dc02a80c1842a 0x232c01241558232 0x39c1098795126e)) (q (w 0x8a42d38745103e 0x112c222859911fe 0x201408c8449088e 0x41c0aa85b50182) (w 0xed2012c1030212 0x63445a85bb0662 0x1f043af843b0c12 0xfac0aa85b50232)))) (q (q (q (w 0xf943fb818b07de 0x42408381031232 0x8bc1ef8025100a 0x111447a88170d8a) (w 0x1fdc06081190892 0xf7c012891907ca 0x201408481070206 0x3220b9c119126e)) (q (w 0x7bc4d28027008e 0x82c055825d020e 0xfcc3fb874502e6 0xf7c012891907ca) (w 0x42408380c1100a 0x139445a40278206 0xfec30a86d1072a 0x15c40c588a705f2))) (q (q (w 0x4643e0875f0876 0x41c0aa85b5100a 0x5ce01381030212 0xe4c61785a7179d) (w 0x55408381030212 0x13140cb88168317 0x62c27382f90faa 0x201408c81731046)) (q (w 0x25d43934173804e 0x20140b980e101d2 0x246404e803a82e7 0x11143ea85cb0316) (w 0x4643e0843b0896 0x16d406081eb100a 0x40c084810702aa 0xee0b987f7004e))))))))) (q (q (q (q (q (q (q (q (w 0x9448c821b02d9 0x9742228745080e 0x424081844904be 0x9c0608119020e) (w 0x113c382402582e6 0x96060803b004a 0x20da013c867100d 0x131c3fc403b9832)) (q (w 0x1c044ac81ba813b 0x40e3268a328183 0x41e177819312b5 0xbbc0c98a6d126d) (w 0x64c50789368213 0x146401d411985de 0x2cda01dc54d0aa2 0x9413041558586))) (q (q (w 0x5ce012886c82db 0x12c20c5c0251215 0x94085418f804a 0x65e0128a908217) (w 0xff20cfc02505e1 0x945ca41a7804a 0x70e01285fc8363 0xa5a0ecc0251125)) (q (w 0x944e341e5804a 0x7be01284b283cf 0x16320f1c02503c5 0x9414f41fd804a) (w 0x8be012884a842b 0xdc212ec0251209 0x942eb425f804a 0x9ce01282be84c3)))) (q (q (q (w 0xeba13ac02505ad 0x940394293804a 0xa5e012842c80e7 0x942032c02500c9) (w 0xaac4fd4025804a 0x18241ae824e84a3 0x93e26286c5017a 0xe4c14fc3df0295)) (q (w 0xafe0cb81288543 0xb0e124824b1389 0x7da169c5ef0461 0xb140ec8b910132) (w 0x92412382d283b3 0x92412287f483ef 0xb5639e81e685a7 0xb140f382990575))) (q (q (w 0x1fc0fb4299868a 0x2a343de83670cd2 0x1f0c263876f006a 0x7da15dc2ef0326) (w 0xd9c0e0866900ce 0xbbc0c98249048a 0xaec3dd87bd03ef 0xb5e3b787c3098e)) (q (w 0x91449580670381 0x64c3e184c70492 0x1dbc15d87bb05de 0x6b4070868885bb) (w 0x187c033845b01ba 0xd8409381c113e6 0x29405887390f42 0x91401a82d705ba))))) (q (q (q (q (w 0x1f0c26382490496 0x1eec17781930ede 0xcc37c41ad8576 0xb5e41e87be8577) (w 0x91c122836911ba 0x8cc0d687b905bb 0xb963d087c3098e 0xac27588ad0c49)) (q (w 0x116c17482d9021a 0x27cc46e869708aa 0x91c122836106d2 0x1f0c263876f0496) (w 0x6b617281ad0f72 0x20f418f80e70c15 0xf7c1ff87bf0e72 0x6b2172c247048a))) (q (q (w 0x1b9408541ad846a 0x5bc09e853113be 0x13d20b7c43309b2 0xbae495804d0096) (w 0x13243dc876f0b5e 0xb0c26287c5035a 0xb0e11a83670d6a 0x5bc281815d0225)) (q (w 0x92412586b5035a 0x8d41b384c50f8a 0x44e3b782c30f42 0x26405782310f79) (w 0x91c25c80671256 0x19a432c876f0492 0x1fc0e142c38226 0x1dbc15d81ad0586)))) (q (q (q (w 0x6b416b87b8835b 0x44c3248247048a 0x6b621980248227 0x1c6c3e4806706a1) (w 0x24041cd83990972 0x20f418f86450d42 0x1e241248247048a 0x50415dc7bb0226)) (q (w 0x1efc089878902f6 0x91c122899c8587 0x126a178c7a10466 0xbc43dc85a509b6) (w 0xbd63df84c70586 0x221c3dc84c905e1 0x13243dc42f18f7e 0xbc444382c305f7))) (q (q (w 0xb0a178c2f50f86 0x44c3c4819b0992 0x5f41a8419b85e2 0xb4c1cd87c90e36) (w 0x70448080670086 0x1efc124824506c2 0x15f2161c1130f12 0x13143e282f18866)) (q (w 0xb0e08987890586 0xe6c0e281e10e35 0x116c02187c9021a 0xc1448080670cbe) (w 0x131c1b483610382 0x1e8411982c30f86 0x92412582450336 0x1eec3df81130f12)))))) (q (q (q (q (q (w 0x44c17887888337 0x1e241a2884c8587 0xbd6177819b0226 0x1f2c0cf82e50295) (w 0xbd416187c51352 0x190c34a819b0496 0x91412387bf107a 0x1f2c17288bc8297)) (q (w 0x190c34a87c51352 0x91412387bf107a 0xbc40cd83450496 0x52c3e4865f0f86) (w 0x91441e864513e6 0x44c3c4824b048e 0xd1411c414b8f7e 0x17cc0a587b90336))) (q (q (w 0x1e240cd814b0f72 0x1dc4ab414b8226 0x18dc309876e8337 0x6120cfc1130f12) (w 0x1efc3e5883d011a 0x5042d284c90b4e 0x52c3de8247048a 0x2360cf81130f12)) (q (w 0x61608980830f11 0x6140cfc2bb0f7d 0x44c3c4817b0992 0x44c0a08788830b) (w 0x44c3c48583030a 0x1a3432482d6830b 0x9140c287c30cbe 0x2343e4824b048e)))) (q (q (q (w 0x1e240bd84c9033e 0x44c3c481410226 0x1dbc17587c4811b 0xd9c32f84c50f86) (w 0x195c32c8099060a 0x9141cc82d30d1e 0x8cc124824b048e 0x52c3de808d0f42)) (q (w 0x126a0bdc7b90f7e 0x52c3de808d03ee 0x5241848158830b 0x146c08d861d02e2) (w 0x1f0c3b787c50866 0x1e2426184c7098a 0x1f243dd81850226 0x5263dc87bb02f6))) (q (q (w 0x1dbc2f980bf15f9 0x5243dc81130f12 0x5f41898a1482e3 0x44c3c48083006a) (w 0x197a0bdc1490f72 0x2643e1823114b6 0x91404186330386 0x1e24124824b048e)) (q (w 0x1ee40a587bd0226 0x5ec0b887c90292 0x1e8411982dc8293 0x2360a484c9011a) (w 0x1be20a4c0350edd 0x2d3c3c4414b81da 0xf620a5c14b0226 0x1c6a0b8c249048a))))) (q (q (q (q (w 0x8cc3d0839b0312 0x1eec36b81130f12 0x8cc0c987a1183e 0x44c3c48247048a) (w 0x5c6073817102f7 0x234124824b0345 0x1dc1a8818582ba 0xe641cd87c90e36)) (q (w 0x1e24073817b02e2 0x5ec0c241718226 0x1efc0a5873901ce 0x626484876e830b) (w 0x92c122889f08b5 0x67c0c487c2833f 0x20c0c281c7021a 0x39c0bd81710f76))) (q (q (w 0x44c3c4814b0e72 0x5240e1414b8f7e 0x1dbc03e89088293 0x52a0b8c1130f12) (w 0x5c43e1417b898e 0x21743b7417182f6 0xe6c3e4871b03c2 0x12e402182d300ce)) (q (w 0x1e2412482450f76 0x20c0a440438226 0x10c17d81130f12 0x2ad40ec87a08087) (w 0x8c43de80b10e7a 0x1f401a892b0132 0x133c3e287b90ede 0x10c3e184370996)))) (q (q (q (w 0x1ad42e286590cd2 0x5c40ae85030d6e 0x92412582470296 0x1efc04681130f12) (w 0x23608d81468087 0xbfc21785171719 0x299c403411390ee 0x51e26484c70fa2)) (q (w 0x526134895905f1 0x202403584c505fd 0x8fc147414b8e46 0x3f607e83e70086) (w 0xa4a071c0e30d11 0x1344219852f1746 0x5b414988d282e3 0x6161a4838a82f7))) (q (q (w 0x283409f81170215 0x51c51f413f89a2 0x28320a3c7f30f52 0xf9c05b418984aa) (w 0xec436582f711b6 0x8c0a389b90a96 0x3842d285850192 0x4b40958085011e)) (q (w 0x16dc23881890216 0x5dc0228517027e 0x180c2bc82ad0aee 0x199c1c985930692) (w 0xb8c16f8011030a 0x12dc09784f70582 0x5c40bd825511f2 0x462688433099a))))))) (q (q (q (q (q (q (w 0x10cc1a4833b031d 0x6141a48554808b 0x17a008c011008a 0x1442d8404581da) (w 0x116c08689c080bf 0x1ec421a805f0856 0x16042ce827115fa 0x444136844d0b4e)) (q (w 0x8d411987871876 0x7ec32b83050326 0x1e1c61d811104da 0x2160c982350466) (w 0x214047cc030f51 0x8d411987871876 0x43425e40858bc2 0x14b43d389c106ee))) (q (q (w 0x10d4015805f015e 0x2bf406e80990f62 0x11342d3858104e2 0x1e1c61d811104da) (w 0x19c0c982350466 0x1364353405f810a 0x2d4205bc581010b 0x1e1c05b87af00be)) (q (w 0x9c202fc2350466 0x8d41198787015e 0x1e1c03e80dc8193 0x1ea2095c233046a) (w 0x34c02789091296 0x1e1c2c082710256 0x13e11987b5046a 0x34e2f0819103d1)))) (q (q (q (w 0x32410e805f009d 0xc00e802c80bf 0x1ea4330892f0dae 0x1d540c9859d04da) (w 0x8cc3d7805f01c2 0xdc55740038086 0x1e1c0c982ef0106 0x30c200ec2350466)) (q (w 0xc4437b402d8466 0x8cc2c08037815e 0x17c03b808e80bf 0x1e1c00e81110006) (w 0x71202fc2350466 0x78403b808f8126 0x8743d48c030506 0xc1c9802d00be))) (q (q (w 0x8d43c3801d0222 0x2bf421a40038466 0x46c31d401d8b4e 0x87403e8036805b) (w 0x8cc3c38003016e 0x242201bc581046a 0x46c03e88e501a6 0x8d411987870006)) (q (w 0x21ea001c0370b02 0x20c4c681111596 0x4540e2806700ee 0x160411a87870006) (w 0x1ea202fc2330f6a 0x1c643da81930fd6 0x13c3d780e10466 0x7740e4858109b2))))) (q (q (q (q (w 0xc11a878703be 0xc08a89d10466 0x8d411987870b02 0x8cc2ee87868007) (w 0x17a027c581046a 0xc02787af006e 0x26440bc80038466 0x13e0568002806f)) (q (w 0xa02fc1ff0005 0x6e413740938412 0xc01b805f037a 0x137410240b7809e) (w 0x6e4091804f0006 0x32605b803700be 0x67452a814504b9 0x6e405b80930192))) (q (q (w 0xc01b804f00be 0x19c1cd892e806f 0x241e483111252 0x136452c80b100aa) (w 0x8d401080030b4a 0x3bc38b803710de 0x288c11a80370642 0x8d4486404f806e)) (q (w 0xc01b886f00aa 0x9b436b892880bf 0x28d426c82b314b2 0x64c2ce8afd0b4a) (w 0x15400483c90042 0xc027878f10de 0x17c049c235006e 0x145c2f0856a80bf)))) (q (q (q (w 0xc7c1cd883b0e2e 0x136452c85951252 0x2bf42d28a350c26 0x15400480210326) (w 0x13c328878f10de 0x17c0018235006e 0x15da001c0930726 0x197201bc0730912)) (q (w 0xeb417482310032 0x1d8200cc0430daa 0x13e07a80fb168a 0x139a02fc61b0fd1) (w 0xe6c04040738006 0x89409d8ad68127 0xf340d78202816f 0xc17940c98006))) (q (q (w 0x5541a0816c81a7 0x4208ac1a707ae 0x3b42ed401180fe 0x2fc254853e8247) (w 0x17cc527848f090e 0xd2404884f302fa 0x4ae00181b4817f 0x6da096c0030485)) (q (w 0xc17c413b8006 0x5160018a46827f 0xbfa0a3c00314a1 0xc45341558006) (w 0x49e001812682e3 0x6aa0bdc00306c1 0xc1b3417d8006 0x6260018368830b)))))) (q (q (q (q (q (w 0x20c7c0031489 0x10c2cd40018086 0x64e02182528323 0x17da0cec0430c55) (w 0x10c316419f8086 0x69e02185aa8347 0xaba0d5c04306f9 0xc49b41af8006)) (q (w 0x6de00183b4836b 0xf320dcc0030795 0xc1e741bd8006 0x71600183d08387) (w 0x2b620e3c00307f5 0x10c5eb41d98086 0x77e001840483bb 0xf020f4c04307e1))) (q (q (w 0x109a0fbc0430006 0xc23041ff8006 0x82600183748407 0xa72054c0030151) (w 0xc2ae421d8086 0x8c600185c8844b 0xeaa119c0031089 0xc36242358086)) (q (w 0x90e02183308473 0x85a122c0030925 0xc1bf42178006 0x926001837a848f) (w 0x22e2125c00306dd 0xc4b642538006 0x9a6001887684bb 0x108a137c0031371)))) (q (q (q (w 0xc30442718006 0xa3e02188b48507 0x29fa066c0030199 0xc10042938006) (w 0xc2ec42018086 0xabe0018912853b 0x2e602180030171 0xc6a15dc0030ac5)) (q (w 0xc1d342c38006 0x9e6001827885a7 0xad216bc04315fd 0x10c50d42b58086) (w 0x2ce00180b28087 0x295a166c0030599 0xc0b542dd8006 0xb7e00183c682d7))) (q (q (w 0x19da13ec00304f9 0xc10942e38006 0xb9600186188427 0x1ba174c0030ad1) (w 0xc0e0406f8006 0x8ae001822a8383 0x1a2175c003085d 0xc2af40698006)) (q (w 0xbce001862685e3 0xcf205ec0030179 0xc0d942f58006 0x75600181d48367) (w 0x1720e8c00303a1 0xc197405d8006 0x93e001824e85ef 0x19ea089c0030225))))) (q (q (q (q (w 0xc0a442f98006 0x52e001814a8293 0x21f207ec00301f9 0x5bc54540038006) (w 0x131c03742fb907e 0xbfe262840c80df 0x30a180c9e11291 0x132416640c380aa)) (q (w 0x4d62628134859b 0x6d213cc4c504f1 0x3fc090415b82b6 0x187c4eb812c8243) (w 0x13243ef412d824e 0x4f609e81b48607 0x90a184c7790369 0x6ae1bc81ab0706))) (q (q (w 0x6d2186c4c51061 0x2fc1ad431395fa 0x5640da431b80fa 0xca615b86828643) (w 0x7e0f8801f03e5 0x1bea0d3c1a70b65 0x1bea0f9c02f006a 0x38426481b50d36)) (q (w 0x6d4038867c865f 0x3a4126832f0663 0xcee34d81b4865f 0x1c4022433d81c2) (w 0xd0626c81b4808b 0x56210bc4af042d 0x2e2090c1430242 0x1fc03240b98436)))) (q (q (q (w 0x50e22884fe80cb 0x21720acc4c91385 0x2304172421b8746 0x73409543458082) (w 0x8961ef82248693 0xd3621f844110e1 0x6d21adc9390369 0x43409d435d882e)) (q (w 0x9fe13f816c86bf 0x6d20ecc1d91505 0x273421243618cfa 0xd9e117830e86cb) (w 0x173c1b4c07906c1 0x3844fb436b923e 0xbc0da436b86d6 0x4c60988836805f))) (q (q (w 0x8ae212823d0455 0x6d211ec4d50369 0x1540da436f8a0e 0xdc607689f680ab) (w 0xd2603383491071 0x168407385610e91 0x13406e437581c2 0xa2c0404379806a)) (q (w 0xfbc0ee824303f6 0x7ee1a388608103 0x6f2145c4531555 0x6ea002c005000e) (w 0x4dc0da400789d2 0x6f60e98042826f 0x8c21a3c4c90fb9 0x11b40da42318422)))))))) (q (q (q (q (q (q (q (w 0xdf610880d286f7 0x1e2c3c781af0f2d 0x896112813e86ff 0x6d21c0c5e30369) (w 0x46c0da43198632 0x5be0b781b4873f 0x6d20abc1570369 0x86c0da4117822e)) (q (w 0xbac24a87ce8437 0xdfc0bd806b1202 0xe8e44181b486ff 0xe9e0b283330f4d) (w 0x75211dc23b0839 0x84c3ff43ab921a 0xebe10885fa875b 0x16ec12143b187ca))) (q (q (w 0xed603987d68487 0x1f7441782b307ed 0x6da08ec399023a 0x8ec4c242b38646) (w 0x5f447481710c2a 0xef661882f0876f 0x20a21dfc6230381 0x84412743c18426)) (q (w 0x200c4078809078f 0xc7c12543cb8eba 0x1f743ff8829105e 0x279413681ec879b) (w 0x234438386fb0dfe 0x196432481710ce6 0x27b20f6c83f030a 0x25144bf43cf83c2)))) (q (q (q (w 0x14e43ee43d1901e 0x17940d943d39592 0xf6610783448367 0x102071c1d701c5) (w 0xf763ce88370422 0x2f1c03d85010bbd 0x2aa4380407b8fba 0xe4c0948c3087cf)) (q (w 0xe64094811087db 0xfc605481298726 0x1ed42de80a90f51 0x6d21f6c3ed07eb) (w 0x2c444fa408d811a 0xaee08682ba87f7 0xc5e18b83ef0375 0x1f741cc807b0221))) (q (q (w 0x1ec11080a880f7 0x6ca03dc7dd0236 0x140208dc2e5041a 0x2c640da4221870e) (w 0xff610983aa870f 0x9ca0b5c16b0f3d 0x4c2139c4d70066 0x3343f94405839e)) (q (w 0xe8428e80fc819b 0x16f41fa82e5176e 0xe940c840fd8f0e 0x642203c6a30742) (w 0x1cc56484130742 0x1e9a0c8c34d063e 0x1eac3aa87b501fa 0x3f60b886c10c2a))))) (q (q (q (q (w 0x1e5c0b281cf0235 0x5c430a88110ec2 0x18c208dc17b11be 0x71c1a783a505b6) (w 0xc5411781b705ba 0x22540da434f85de 0x102e4a588368743 0xec033832b0719)) (q (w 0x73c0aa85030152 0x98c205879f02ca 0x20c42158b590cbe 0x5c4360882b106e) (w 0x17b40bd86b313e6 0xe3614681a28077 0x102e20b84df0215 0x4bc157440d836a))) (q (q (w 0xe4c1ef85f08827 0x14e220bc66b1592 0x11042bd441d8ca6 0x131c4a844238886) (w 0x5cc4f7816c884f 0x1cc20381c6885b 0x211c2bf440782e2 0xcc30340e581ca)) (q (w 0xc2c18782630cbe 0xe7416f403389a6 0x6d216fc36b110a 0x2140da430f9196) (w 0x1e9c17987b6810b 0x100620081b4873b 0x8e44c284710709 0x1eda1c2c2110372)))) (q (q (q (w 0xbcc0e38393053e 0x1e9c3d1871f00e6 0x886110846e853f 0x102a00ec01d0b61) (w 0xa6c2b3440b89aa 0x20541db88308537 0x1b641958a94885f 0x2c4c2c8443b912e)) (q (w 0x140c28b832b1122 0x100c3b4443f89fe 0x3de07b80fb0ec6 0xe2c1c7833904fd) (w 0x13402582ac81f7 0x22e1f4808a84ff 0xaca19cc3751011 0xcfc0f342b3874a))) (q (q (w 0x213c019822f064e 0xce162841d0ce6 0x10b20f3c20b0841 0x5b413d8173162a) (w 0x9ee332831c82e7 0xb141bc803505a9 0xc5412886aa806b 0x9463d3839d0f6e)) (q (w 0x23420a2c3330289 0x20fc13881c7116e 0x9b41a682d084e3 0xe5c1ca831f1592) (w 0xb565f082f085a3 0x1ca18ec71f0739 0xf4c4e182810732 0xf841598a36864f)))))) (q (q (q (q (q (w 0x1f74215847307c6 0x27cc3eb87d30f9e 0x6e40c342b382f6 0xa6c2b3832b08e2) (w 0xfec59841878a86 0x1ae40c385170386 0xa240cf81930c96 0xe4c1ab82db0876)) (q (w 0x2864178871f1592 0x61446d86490f56 0x5f434a817b0d66 0xefa0c3c3731516) (w 0x6ac1c182b7000a 0xfdc6008ac9072e 0x1ebc178871f04da 0x61446d86490f56))) (q (q (w 0x160bd89f3009e 0x193c20b82d10221 0x1a8c3248487018e 0x2b2418f87b502e2) (w 0x2b22063c18511b6 0x64e0c288db0332 0x66603982a1038d 0x128453482e713f5)) (q (w 0x67e16284d30ae6 0xa8638c8ae30f69 0x200215bc3150f19 0x91213bc73104ee) (w 0x1acc281832b1726 0x8b438e424582f6 0x50c2a6422d818a 0x50e0b285191112)))) (q (q (q (w 0x6d209cc1390369 0x5440da415382a6 0xb9e25281b482a3 0x6d21bac6130369) (w 0x1a740da437993aa 0xc9619281b4872b 0x6d21cec92b0369 0xe40da43a596ca)) (q (w 0xb2e16581b48073 0x6d21dfcba50369 0x146c0da43e39302 0xfee4c581b487d3) (w 0x6d2201c77d0369 0x176c0da441d8a16 0x11062ff81b4885b 0x6d2180c3010369))) (q (q (w 0x23d40da444591ae 0x11264f081b4888f 0x6d2225c9070369 0xae40da444f8c6a) (w 0x6fe0df81b48573 0x6d2188c3110369 0x1a40da40cf819e 0x2ee05d81b480d3)) (q (w 0x6d214bc2970369 0x4940da4451893a 0x30e06181b4824b 0x6d2016c02d0369) (w 0xbec0da41238246 0xf3e1e781b485f7 0x6d2090c1210369 0xd40da41f383e6))))) (q (q (q (q (w 0x9c613881b4806b 0x6d2205c40b0369 0x740da445b9082 0x1ee03d81b4803b) (w 0x6d2128c2510369 0xdac44241b584e6 0x106401588c684e7 0x44a20cc27301c2)) (q (w 0xe6c0e841138666 0x10a45b8843283a3 0xba4139840688bf 0x161c59b4461898e) (w 0x10dc16284a10626 0x3f43d4446389a6 0x279c19040fd9856 0x114c361810d08cf))) (q (q (w 0x131c234c165024e 0x264213834488db 0x1e4467839d01d6 0x84c054800910ae) (w 0x11a461689e708da 0x73c26981a501fa 0x1ea417487ae80f3 0x26411f804081fb)) (q (w 0x5542e2806715be 0x1060b281cf024e 0x118c2b8833d00f1 0x2224086832080f3) (w 0xcea11fc12708a6 0x8fc4d082e981d6 0x8743a684d313ce 0x1d9c40e87ff187a)))) (q (q (q (w 0x118c03c87b5101a 0x1c7c23087a280f3 0x73c3d587a90f5e 0x1c0420386fa884f) (w 0xbc468853d0886 0x69408d823d047e 0x1b040e78571090e 0x109c020883f1406)) (q (w 0x1e441f8571090e 0x109e0df823e880f 0x121c11e84618476 0x20fc09385c5103a) (w 0x1e603c84070f6a 0x2f84203c3690ded 0x3f40ff800908c7 0x16f43da87af0f52))) (q (q (w 0xcc00440fd834a 0x21cc06540338532 0xda44f48be10542 0xf20ffc7a906e2) (w 0xc5419080ed0a1a 0x236c065854113d2 0x243d28b410d96 0x1e437b803303fe)) (q (w 0x11cc0d287a909a6 0xcf44f387af0f6a 0xe4c04880088067 0x73c0d280a90426) (w 0x14a2065c079007b 0x5c414186c1041a 0x200c42a81ff839e 0x15c406582998eba))))))) (w 0x30b2150c03300f2 0xcf403c82a1007a 0x7b 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363152390),(1,4280162599537010729010),(2,313094008960967793707686327717518572470304),(3,1585328098240069664),(4,14362787926),(5,119309226369078),(8,129208120172658),(9,1121512319182250137),(11,1040449174217523315),(12,17377065107397638718347500604266731861765384265220190749523974),(13,129665337582666690517983254),(14,1139547610359152754),(15,1414163272303001611),(16,17248469046),(17,17248256028),(18,124259512541298),(19,128658296397920),(22,15503646834),(23,1187983),(24,71939720383746107457716339),(25,626472621950224182477509312567),(26,1139539913039536288),(27,9150643533480057020530),(28,936862531678470280),(29,5111781309110353003690352626327584),(30,626472621950224182477509828663),(31,14765744242),(32,4464630040271958499361),(33,3689727158896883564578),(34,86321931624590),(36,128657558978711),(39,13208904645169312817187),(42,1761467),(43,614074480292085329592536662048),(44,10738671643),(45,64382089098023535004270728),(46,309519770497352560928461611034),(47,1035945572240769113),(48,76473560930495114746503321),(49,1117019716349255887),(50,15503941847),(52,589302379809683895539177103386),(55,563013182521401386),(57,53332220174368),(58,1139531116342124698),(60,76473708734158223990218807),(61,614088082552527689695655215136),(64,67797768039999964398932169738355474454),(66,16980582631),(67,120410080764018),(68,927841585306673206),(69,4612095891077415190557),(70,15503646862),(71,626472923480495632556372467862),(72,14497276018),(73,12986944724889504055321),(75,9298230999068712853711),(78,126458467835994),(83,139100771557490),(84,544988887131815968),(89,481935193277063238),(90,9298140911130561970272),(91,129205167038621),(92,309518258971170153626696130586),(93,4827565089960100331811593718595610),(94,68726658138172),(95,118211393020018),(96,12987642854854053462048),(97,9150625494890412605555),(98,12618009843415447429145),(99,2765612300949688025141395100976052771429285917),(100,6936868843000473018281953585455155),(101,5132063719016236408244432603111456),(102,8634058124470977789978),(103,1117019716349247654),(104,986406528108871734),(105,495428948050837529),(106,12323069116463203344454),(107,103366643630194),(113,1441218405171699737),(114,63145348102836856805096877026569584666),(120,4243246565351491977242),(121,15973400630),(123,138554169057315),(125,8523382169133892862102),(126,1117019163907801143),(129,13960339654),(131,1695914),(132,13892927630),(133,12081004712),(136,14362820694),(137,5192913387435067755399599505162262),(138,1058466322378367130),(139,15503532199),(140,13893189830),(141,569507428660697432355890487328),(142,6774938896609347625884830577401943),(143,2535598340524331923416269078298658),(144,71939720379227113056985230),(145,10537353361),(146,1499232),(147,3539054),(148,8523328109439380889689),(149,1396146674501730326),(150,9150404794864338698272),(152,9298276034512545579063),(153,9150404784419448447030),(154,940943845724080294949532033122),(155,12550774955),(156,15772000427),(157,1396146124410372118),(158,15772115115),(159,495449291499438112),(160,102816619053134),(161,62481221061005004897964556338986418231),(162,37783175109543406338760778),(163,1441220603993653277),(164,623987671865459433072874938400),(165,70727768690047611165925426),(166,10335035415),(167,1058470170803388525),(168,16040419471),(169,15973302438),(170,495426749027729430),(171,15973302414),(172,9298140911125528322141),(173,127005875323022),(176,103366643630231),(179,6369290704535133238451958136061979),(180,1558296054712647754),(181,76169041795563252294844470),(182,14228750536),(183,129208119943282),(184,3383406),(185,968390482010407065),(186,1121520564580032626),(187,12148170866),(189,3440750),(190,3407982),(191,12550824050),(193,9298212975323011350570),(194,3506286),(195,23386802958614178857945448954038653022239552127008),(196,3473518),(197,139103053766856),(199,481935743771099215),(200,7464798281412636621283651444400160),(201,76170370118759796890525728),(202,616564265231618840321659682931),(203,136903762043084),(204,626472919717026527861554143264),(205,120408805449881),(206,1824012830304206920),(207,9298217483321558556858),(208,4427691511732232421410),(209,1837523629186318408),(211,450388552321155078),(213,454635521119796978623918527386378704273431),(214,1058472920723677298),(215,4243215057748501389391),(216,136903761952921),(217,767553655654936990042514931746),(218,1040451924674601105),(219,495449291230937120),(220,68726658236496),(221,1585320401323032608),(222,6490618686566638053016127802703897),(223,16644169848),(224,495443793270063126),(225,522480786076352594),(226,495449291499438105),(227,495449291499372576),(232,5111781304270406911034591671672857),(233,1441184319908610073),(234,113261912195126),(236,37782621648672199597785122),(238,15053106169082507141192),(239,517972787932512298),(241,136901614207129),(242,8781636581217151434894),(243,851240806672318490),(244,15052993577442286829597),(246,69521278336078009495912535),(247,76472638732920062094139546),(248,1414163272303001642),(249,1171534),(250,1157561458844459122),(251,2515318406800758801234876038840352),(253,14698610903),(254,1121520563573293170),(255,20605488388511816136609571764663762976),(256,1010192321206695420558835974169),(257,68727262240860),(260,544996035031400504),(265,544988887064698912),(266,103916399558813),(267,563008783400951850),(269,127005875413142),(270,33249149825116239808446493),(271,138549270880380),(272,71939609680764217155051686),(274,633901769136812841172593999904),(277,34760675863359421673586710),(278,56829162284100301369451494536578220087),(279,116562259992721),(280,11806956639301738651680),(281,11806753962473153822752),(282,297135835857889432578000748568),(283,2332717292293651395036583345496090),(284,68727262240828),(285,94904920068321883453857847),(286,1958123),(287,71936325660361803654692919),(289,30226724559584229713149986),(290,542264285094298315371699388458),(291,3506279),(292,4612181467718081576989),(293,3948067152569081397327),(294,10200817688),(295,309521281802273096545536852000),(296,57494222524722157626311591689428664346),(297,542264284909772317393349246998),(299,1139531116678127770),(300,963883580156223566),(302,76168082668451461377753120),(303,8781717648759559110798),(304,77380587629352630766370930),(306,102815746965618),(308,522480786076221490),(311,1117005965339328544),(312,74961887286768091318157344),(313,704545),(314,1058466322848104590),(315,6937208072120736654353789046415415),(316,15089999661078417784864),(317,299612924825390815511258259481),(318,70730646652354481600380956),(319,15167840370),(320,1135043460169924701),(321,60477166518304),(323,589330189346772642945501290638),(325,1950089428668399638),(327,3689785710090689871906),(329,4612181467718887104544),(331,127008023109782),(332,41210733130586935899386274989310664736),(333,633900564749432766060719390926),(334,96723215838844014482128951),(335,5050859795432936773782381208748064),(337,12322920481182758551566),(338,563010433809350715),(339,10403053601),(340,886472062269721274555619401766),(342,124258908258418),(343,17248370830),(344,1121523315976560841),(345,2765605500621005879213583594900307179765088288),(346,777456570030584209828567138310),(347,1418748788097122336),(348,9150620991289979781240),(349,17248141351),(350,6775141881294957427093696311558214),(351,1121523315238363340),(353,563003285037121565),(357,1053968771273375951),(358,100948884998028436179181582),(359,13355938164155175542861),(360,4103816289599759490950189718524559591173906464),(361,495449291432263709),(362,74961001712418477251706912),(363,37782621648672199597858850),(364,12322920481182758551622),(365,13355938164155175641165),(366,4464607515128875319328),(367,66527836053537),(369,614084151698597213928531034144),(370,1441218405239021600),(371,1058470171139219629),(372,13892821145),(373,4243246582945892982806),(374,977399328853983289),(376,927843783725760544),(377,4612181467718820167712),(378,70730646787462470421659686),(379,4243246586794519224405),(380,96723215992000490632904736),(381,113262247952495),(382,136355146301551),(383,13208413755560050876454),(384,1058470169796780186),(385,138552290541679),(386,3481959),(387,100616052613262),(388,15772115086),(390,138554169589871),(391,127558852821175),(392,10335994001),(393,2097387),(395,12987070831176561827872),(396,136355213959288),(397,126458267099250),(398,623987673857896944217855836192),(400,15973269646),(402,134156459065458),(403,871585959134110393701902245920),(404,109411845440759197912752139),(406,136354878382177),(407,7449878561),(408,1253521),(410,8634062628076712706202),(411,120409141239978),(412,15704342561),(413,1695904),(414,1695777),(415,120410819158130),(416,1958119),(417,14295916658),(418,36574249064727902658232346),(419,136353267253359),(420,1396234092118728742),(421,14698569842),(422,202316918300751),(423,33068805254262819496881250363586321400226616967174),(424,1121496924475826326),(429,130857387352206),(430,15772000398),(431,1396207697397170198),(432,10268885137),(433,1157561458844196978),(434,623978000606345864237409558554),(435,8781605056019759767694),(436,14429659281),(437,1761313),(438,15503638582),(439,129205167079578),(440,14429692049),(442,1958115),(444,130854568697998),(445,136904701427881),(446,4612181446825682927641),(447,4665494012963407466278392781529113),(448,129205234262170),(449,12322920488329584156742),(450,792356888744470835226753851424),(451,2097383),(454,15052993573043636371527),(458,1058470171877425339),(462,13892796566),(463,15503646887),(464,13892894862),(465,129207784521915),(466,13893042359),(467,65893319875754501448589363),(469,1117010369157972022),(470,74961444033421793913397280),(471,4612185971318514475040),(472,4612185971318447366176),(473,1157554312018739370),(474,8486430071511235362848),(475,309519770497420122069697749024),(477,14497276117),(478,9150548944142375272480),(479,127008022921399),(480,74961886777801409370185760),(481,563010430520672298),(483,309521281802273096545469743136),(484,12214255649),(485,76170960252442767966822432),(486,614088990132480244039597957207),(487,136904701304985),(488,14020660488894444994652),(489,106394622638942783038742560),(492,36574249060222102464077850),(493,990912328102002771),(494,777502516148259315945191202842),(497,12617998509),(499,119857237590109),(500,1121525515335049330),(502,74961924144216452305993760),(504,69823103872527408248061984),(506,9150422830152092696608),(507,12322888965331752706122),(509,130854434480270),(510,614082944617776279038292844576),(512,16980582635),(513,113813011087502),(514,9298276034512545062967),(515,118209983488058),(516,684594975807381527),(517,129204898660494),(518,1071985916212838542),(519,7504798598752878621158328693571618),(520,871585959133831136440144814112),(521,17248141355),(522,6774904233079321851655148395945998),(523,106393552768328250715398176),(524,1504258905759932449),(526,136904701657257),(527,1842040973782655010),(528,495428948319354906),(529,208915598712892),(530,4243246565901516333082),(531,614090194999552238910400036919),(534,10738679953),(535,623992506203525705546162692128),(536,194621209395299),(537,129208120270962),(538,15705358563),(539,15436898419),(540,15705333875),(541,61481987718474554718138652137135956066),(543,7505125455124424329325344960823346),(544,1053962173465280654),(546,13892845722),(547,129758144512187),(548,139103993348269),(549,1040455773099507895),(551,129205166882930),(552,15503532177),(553,3547447),(557,16711606441),(559,916146661986501892092209881143),(560,52177229461435384343415606954582040631),(561,9150553436740913930298),(563,15973605542),(565,12282208401),(570,1062978720179241074),(572,136905640812658),(573,130307833036987),(575,136351656902713),(576,203417369329699),(577,1049465171444301974),(578,119860592762970),(581,134155586650226),(584,139104933027954),(588,12987070831177165439005),(593,136905641074802),(602,113261912383542),(605,126456051916854),(607,1139547609620979900),(608,138554371571884),(624,128653330341916),(636,10201341985),(637,1139547610090455154),(640,116010759012502),(642,111829881547431942942285874),(644,76473265944736565080514675),(648,1139534962686836850),(649,1035946125889749142),(650,1121511768487010418),(655,921139219441970303187357696050),(659,13724918087124272185396),(661,1139547610694869106),(665,1058472919582482546),(666,16375799922),(668,12987052816778924843040),(676,139100771582109),(684,1035948325248549047),(685,29319808829438023770046493),(688,10738704537),(714,139104932872306),(719,1139531114798792861),(726,8781686124661679145102),(727,129208119681138),(728,1139547610090717298),(732,109417084888092659004588074),(733,224856839192610),(734,1116994974383554617),(735,37783174879837282938126358),(738,3547451),(739,7505070978810781986970028349177906),(743,10470162465),(745,3318043),(746,1121520566325100658),(755,12986944727088460570656),(758,15705358447),(765,4612185971318514483232),(770,3383611),(775,14698094734),(776,120410080772283),(781,1035911484024758359),(783,3547457),(788,1666451723256750181),(791,136355885244595),(793,118209782169742),(795,124257364795506),(798,17181794535),(804,3514703),(810,7342856269032351456755143421026400),(812,3514711),(816,3579064710502268796942),(817,73752592536779443454320793),(820,3514715),(821,1585320401054588960),(824,102265050841121),(828,4243246565351491870746),(831,981870487116668955),(832,126454307012641),(836,1441184320109936669),(842,3416427),(843,3481963),(844,138554169466976),(851,16980582638),(854,1071985919098839245),(855,50478224155869445255217178),(857,3449203),(863,9298001285247925452954),(871,128658297176175),(879,71939794188743398680805580),(911,927843784329928762),(914,123624471422195407838773273),(952,103367400792108542871592982),(1055,15436726383),(1057,10201727009),(1060,1414215499172503594),(1066,136354877743200),(1068,8633639236378512916532),(1071,684626316318482521),(1073,109417084888105854285119562),(1076,9298145413631751454874),(1087,1958095),(1092,11437499272096421175334),(1094,11585253399457786454071),(1095,1053968764360220768),(1106,495428948319420442),(1109,9298230999068712468650),(1118,14765744338),(1119,10738704526),(1123,1310862),(1128,13825605713),(1130,698118419408969778),(1132,14698569870),(1133,3514721),(1137,3383643),(1145,1139531116141191322),(1148,1071985919098724522),(1149,7896134288640320413777),(1150,1445722004530806822),(1152,3449175),(1162,136351656443961),(1166,12550668441),(1167,10470228001),(1174,2097359),(1181,477436539572674570),(1186,85770296361021),(1190,9298140883638609731611),(1191,138548934582331),(1195,120407060586646),(1196,1135026962529263709),(1198,13873068562593222656096),(1201,11437499272096421175318),(1207,138553096110173),(1208,1071985917487980717),(1210,14698152089),(1214,103366643867802),(1217,623993719557086377004922142892),(1218,1441220604195176480),(1232,136349642858551),(1234,120960977617083),(1239,9298212975317508284491),(1240,1117005969499996217),(1245,139100771688618),(1249,9298140911124588765262),(1252,8634112154473641828406),(1253,128657558978720),(1254,138550948626493),(1260,10402660410),(1262,109412029921715683303440426),(1266,12618036865563303231567),(1267,1695887),(1273,3449191),(1275,14429716637),(1281,27716862011),(1283,138553901154415),(1285,94904587999884968685109298),(1291,128655343607866),(1295,1053962723422486682),(1298,113259899117592),(1301,113262180819002),(1311,495445990749585437),(1313,136350247657592),(1316,13825335392),(1321,136350247354396),(1322,120409141239986),(1329,13892722831),(1330,10537279630),(1337,1693419987324829721),(1344,13892788369),(1345,222108060123170),(1349,15705161839),(1353,1657384043413250121),(1355,120407261945998),(1356,120407060521102),(1364,981870490338205789),(1370,1058466322915647630),(1377,981870487184031777),(1378,13577366647034503503951),(1380,1585320401323024416),(1382,117657945710681),(1384,136349643120727),(1386,1657393389329047629),(1387,12617998506),(1390,941366135265755279),(1394,136353804386393),(1397,7896134288640320413774),(1400,1053959970750283865),(1408,12550865079),(1419,14497276102),(1424,1135022565288525917),(1431,120410617364573),(1435,14765744330),(1438,14765744203),(1448,12349530272),(1452,1135043460975263849),(1459,127008090284233),(1460,1053955570891857998),(1462,927827291655487521),(1465,139104932946151),(1476,9187550532427432140998),(1484,9298212975316300472413),(1493,1139513522210095258),(1507,9150512885652569923662),(1526,9298086840441269624910),(1527,9298122867041077305433),(1536,12322888965331752706062),(1537,7896044216647773003834),(1541,1286297),(1546,126457662529632),(1552,1116978479696125980),(1557,126456320352314),(1558,15435948128),(1560,1117010367815032890),(1566,136354877866095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18543448a530675 0x3bc01a42a182e2 0x83c10e812d0ffe 0xa844d082e90e9a) (w 0xcf440e8767034a 0xf461e880d0066 0xd610780228067 0x1f8c3918ae504f5)) (q (w 0x32c14c87a8807b 0x15c403c8033107e 0x61432484188197 0x25d41b081ec84f7) (w 0x3a41cc824d00e2 0xa9a0f6c27301c2 0xf403880d906c2 0x201c3e8885504da))) (q (q (w 0xdac13981cf03da 0x32e01980cb01c2 0x1c3452980a10859 0x1f7413780c70e9a) (w 0xcc41f8829101a 0x2203cc0cb00f2 0x1e2063c41705a2 0x1f74414831f04f6)) (q (w 0xcc41f80cb101a 0x1e609781068067 0x24b2065c2130011 0xa86019827b8b52) (w 0x20aa153c2110505 0x1a8c40787df0322 0xa0c0b882110ce6 0xa840e7883f01fa)))) (q (q (q (w 0xcf4150c033090e 0xc540f682a0862b 0x148c292804283db 0x203c4ae82df15aa) (w 0x1d7440187d110aa 0x5c435186c103da 0x20fc01982a1034a 0x3bc4ba4043862a)) (q (w 0xa4c096828103db 0x20dc108880d034a 0x300401580448503 0x39c3a682e90fba) (w 0xa7414082730e1a 0x61410886150c92 0x20dc4148c3d02e2 0xcc02187b5101a))) (q (q (w 0x25bc1c980ba8067 0x2840578091129e 0x279c03f839d0132 0x279c05282748087) (w 0x42409788488123 0x15842e740bb84ea 0x2ad415b80ba8503 0xa862d3892c8177)) (q (w 0x1c6215bc4010065 0x4ac033806b06c2 0x114c19086f7021a 0x8ec11f42df824e) (w 0x110c21e84fe862b 0xb7c01786f6882f 0x241b886f685bf 0x6940a382df0e6e))))) (q (q (q (q (w 0x1bda0a3c1710c2a 0x3ac39b44199502 0x1e8c18e82c312ea 0x51c0e687190832) (w 0xadc3d487b71856 0xbc3874419847a 0x105c1db823b047e 0x49c0bd85c50d66)) (q (w 0x59411e82b7090e 0xec441544438832 0x22341ce43b1898e 0x16fc30a80670c0a) (w 0x272234c211130a 0x20fc0cf809d8762 0xadc20c8443185a 0xaac0a7419f886e))) (q (q (w 0xec619583d4829f 0x1bdc1eac0a10245 0x26403444198ce2 0x1d3c017804480d3) (w 0x16421240458e1e 0x3a412680450422 0x210a02cc0e101ce 0x110e21680d900e2)) (q (w 0x203c10884250132 0x106419e883f00b2 0x1660cf80e1056e 0x1f7c063c0c700e5) (w 0x19cc243880f1056 0x61432481710d46 0x16ec040419f878a 0x279c05782748103)))) (q (q (q (w 0x1ebc06387a288db 0x1a8c33984870f52 0xf140c2864902e2 0x1c1c0f68728818f) (w 0x1a14218845708df 0x121c08f85bb09da 0x844211817b13e6 0x2e2238c1710da2)) (q (w 0x6a423840b98132 0x108c0e58a0b01f2 0x31c108837d130a 0x150c243846d033e) (w 0x18540d28059056e 0x49c2e281710da2 0x2a0438c40c78066 0x1edc0a386f7039a))) (q (q (w 0x5220cfc23d056e 0x8c19d82e901da 0x2004021821d0012 0x8f43b48821101e) (w 0x9fc24f85ac8293 0x108404c839d0692 0x41c190812f021a 0x279c0cf81490422)) (q (w 0x164189823d056e 0x31c0938453034a 0x67e14f87a88293 0x302c5f7837112b1) (w 0x1f7c564807312de 0xa7e0b88673101e 0x115c40382f30ff1 0x13bc27686850862)))))) (q (q (q (q (q (w 0x5ec4f9811f0b76 0x5c436882110846 0x72c50580f90352 0xa7c10889850846) (w 0x17140638149033e 0x5c409386150da2 0xcc15b8543090e 0xfcc011403380b2)) (q (w 0x2744f380910176 0x30ac41f8a070422 0xadc1898033185a 0x2a5a02cc33d0067) (w 0x25d4421891f005e 0x11427c409181c2 0x20844078801043a 0x302c126409d8ed2))) (q (q (w 0x2ee07380e90046 0x73401782bb0255 0x302c12684091086 0xc4c04880bb016a) (w 0xcc13982b700b2 0x20fa02cc12708a6 0xce0198059067a 0x49c2e289e70629)) (q (w 0x5ec3598165082e 0x734035828a80b3 0x2d613b87310cb6 0x27343a7894d046d) (w 0x200419980b505d2 0x2d63db8165101e 0x1f7a063c3610ded 0x5ec3598417076e)))) (q (q (q (w 0x1ac2df414982ca 0x1c94100419f839a 0x1acc20b81710c2a 0x1742100c16502f6) (w 0x7c036809f0002 0x49c2e28155114a 0x8de4e680d28003 0xc5213bc07f052d)) (q (w 0x5ec2e286b30c52 0xcc2688487024e 0x6c300428b93ce 0x2841ce806712c6) (w 0x11fc572833b01da 0x6e0d2800905d2 0x15a14bc3ad0fe5 0xa5c199812909d2))) (q (q (w 0x1d3202bc1a50012 0xccc02b855b0426 0x15e0d28009052e 0x20343a0867f07b1) (w 0x11b4145801b00ae 0x9dc0d2803307da 0x101c1de401b8066 0x27da02bc7a905aa)) (q (w 0x217c213412981d6 0x6940db812908fe 0xdc4468870106e2 0x23441f381c684ef) (w 0xda423f823e8517 0x9dc17c828b005e 0x1942688a030c2a 0xcc00d81a500ae))))) (q (q (q (q (w 0x29242648bc684ef 0xa2c054826e8517 0x29240d2812908fe 0x83c04d83448517) (w 0xa2c1a3863d0046 0x15c0328277090a 0x118204dc0330036 0x1714268848705ba)) (q (w 0x5ec3598417024e 0xcc00d805702ca 0x6c468870104ef 0x292410983468517) (w 0x294091828b056f 0x73c13742bb8036 0xf4c11f82770836 0x1854339802f05f2))) (q (q (w 0x15c2688a030516 0xadc019801b034a 0x69400482bb04ef 0x1841ee42bb8036) (w 0x7244d081cf0096 0x8fc06e80990216 0x3b4091851706ba 0xc2e28451005e)) (q (w 0x59426881270516 0x15c00482bb052e 0xadc0d280330036 0x9dc0d2801b0012) (w 0x26c0d2801b0012 0x83407a81b28007 0x49c22982831112 0x5940bd86b3082e)))) (q (q (q (w 0x1acc20b823b0037 0x594093817b0b8a 0xbc034842c80c3 0x10607080410e1a) (w 0x104034c32f1491 0x38419d84d10832 0x1442001c0330006 0x45c085803700a6)) (q (w 0x442198449019e 0xc4a001c0030066 0x70a001c0030b52 0x5ec35984ff074e) (w 0xc5b98032806f 0x65c03f80fa8083 0x1e8c18b82428137 0x1eac3d487b705e2))) (q (q (w 0x33e0b886730eaa 0xb641318b890229 0x2644e6812311a2 0x594078814903e2) (w 0x4bc04b8487019e 0x22ac20e810b0302 0x24020803309a2 0x192409385c5034a)) (q (w 0xaac0488003030a 0x1344260809b0942 0x3ee01980030082 0x6ec47d81ed11a1) (w 0xfcc30688db0932 0x4564e6802303e2 0x454605819f1449 0x18f404d8009025e))))))) (q (q (q (q (q (q (w 0x5941818a49034a 0x134400180971456 0x3ec04880410066 0xcc26880411156) (w 0x26e01984d10d5a 0xcac2b6845d0711 0x13fc28181c90a2e 0x114c214816512c6)) (q (w 0x3ee0bd86b3024e 0xb7a032c0650065 0xcc26880cf0396 0xedc40740cf8082) (w 0xcac45e83df1592 0x5940a48503082e 0x121c2368091019e 0x5c433984290082))) (q (q (w 0x2404d817b0d66 0x2bc1ce409b834a 0x4561f985fa819f 0x67c5128c0b0046) (w 0xc0c51582110122 0x18f4020846d1492 0x5260d280090066 0x1e9a04dc0650136)) (q (w 0x5163d487b7028a 0xcc268848700b1 0xc2c56e840280b3 0x145c2b6847d08ba) (w 0x10a40d881e3006e 0xaac06284a10e32 0x1ea43d381450666 0x26c0c2865900b2)))) (q (q (q (w 0xafc00480410982 0x694001803309a2 0xcbc1f28006806f 0xccc0b488e30ce6) (w 0x1ea43db87a707ca 0x29944b740078082 0x138c274857f0182 0x183430288db0da2)) (q (w 0x2d44f3821103e2 0x134402088ab025e 0x2400381650066 0x41a003c09b034a) (w 0xcf41558007093e 0x1662328320800f 0x1284268811913ce 0x134415f8037000e))) (q (q (w 0x10426080330006 0x1ea4515831c800f 0xc0c0ac83ae806f 0x19c1c541459492) (w 0x140c195819701f6 0x5ec35981650852 0xccc1db880081f7 0x10a428180fb0012)) (q (w 0x1040198487034a 0x5940bd86b3082e 0xcc26889830006 0xeec0b640fb8082) (w 0x8a0acc19716ce 0x67c0458a251816 0xc4c0ac80090666 0xc0c2428165034a))))) (q (q (q (q (w 0xcc001803701f6 0x22e00380410136 0xc4c22f80bb0fe5 0x9cc01984d10dbe) (w 0x130404d817b0d66 0x1c04584190082 0x1e003808b00d2 0x97c08c80590941)) (q (w 0xb0412d84d113ce 0x18202cc033000e 0x121c01b844d028a 0x48a045c0410066) (w 0x2b0c10886ff11aa 0x23e205dc8010fe6 0x117c04e83c3025e 0x13440bd86b30176))) (q (q (w 0x1a407dc16504e6 0x1c02c808b0832 0x1e04d80410066 0x1660038139020d) (w 0x1cdc05281230ded 0x1ea43db87a30586 0x68c14682bc80d3 0x524030409b8c7e)) (q (w 0x1134034848700ca 0x22c019804100b2 0x196048806180b2 0x53a034ca6302ad) (w 0xccc2bf816908be 0x19a4359821107ca 0x5ec04e80bb0da2 0x9cc1978171030a)))) (q (q (q (w 0xecc089408b82ca 0x264163845f029a 0x5ec07d805d0d66 0x22c4078a490fe6) (w 0xc09c841902ca 0x9cc00380410066 0x1e02c806500c2 0x5b2020c3430ba9)) (q (w 0xfa402081fd05ce 0x1c00184330562 0xf7c2fd40418066 0x19640d5808080b3) (w 0x71c0e586730c92 0x51c0b8818500e6 0x1ea43d5875509a2 0xc003852b0f6e))) (q (q (w 0x44004405d8066 0x28ac3d1871f00ba 0xcc00380410f52 0x7b43874011834a) (w 0x203c3ef866b17de 0xd2c156405d8ce6 0x26140e58a0b02ba 0x6b402e82110846)) (q (w 0x18542958433090e 0x49c2e281710da2 0x12b409c847480bb 0x282c07c811f03fa) (w 0x84421189850396 0x1b442e2805d053e 0x121c0b881270c2a 0x14ac21983e90a86)))))) (q (q (q (q (q (w 0x292402c803e80bb 0x11d202cc3030422 0x14cc09c82c705c2 0x4402e805903fa) (w 0xc219852b07d2 0xe02080070066 0x1c01985af0885 0x762001c00301c2)) (q (w 0x1e14985211526 0x22008c2a101f9 0x6943d18005030e 0x1ea400187b10bda) (w 0x3f42d38011000b 0x42415780048023 0x1bc37b812f005e 0x1ec407e80110f6e))) (q (q (w 0x41a002c0030f5e 0x69443f89e70242 0x64441240118006 0x19cc404882f0fb2) (w 0xce2f681710d46 0x26405286790045 0x1060b283d7087e 0x16613883d30011)) (q (w 0x1acc281832b0081 0x20a2020c16502f6 0x16417c405d8236 0x10ac02083df07fe) (w 0x18540d2803300ba 0x15c42f681710ce6 0x18600180050022 0xe4c16881fb0011)))) (q (q (q (w 0x20243ec88250cd6 0x19240b886a30ce6 0x1961e285ed030a 0x147c1bb818d12c5) (w 0x67414d86bb0012 0x4fc16782910726 0xd5428b83df038e 0x140c27f80410656)) (q (w 0x1a540938453034a 0x1acc0b2841702fa 0x150c2b885ed02f6 0x73423740818b4e) (w 0x17b4040842b0036 0x8cc0e5840e8103 0x1d74447804107fe 0x1842a180650102))) (q (q (w 0x105c0b88615034a 0x17b40bd86b302ca 0x1400885710006 0x43c10681a68083) (w 0x114c444828301ea 0x1acc0b28417024e 0x99c059406182f6 0x151c0e687ff046a)) (q (w 0x19ac18f832900c2 0x105c0b886730566 0x1acc27f850306aa 0x1a5416d816502f6) (w 0x69402e842b02fa 0x19410983cc80cb 0x5c433980590bda 0x182032c5ed034a))))) (q (q (q (q (w 0x19448a87d10652 0x694019805d0856 0xce2f6817d0d2a 0x8743958c0b0e91) (w 0x1d8c3ec87fb0402 0x1acc0b284171012 0x2342032c5ed02f6 0xe4c39d81b706e2)) (q (w 0x1d5c3e7829b043a 0x5ec35984170b8e 0x67435d40818bda 0x72c004851f072e) (w 0xe4c16d80610536 0x2043358ac90652 0x13fc19583550a2e 0x19cc0d2842b0a06))) (q (q (w 0x105c0be869502e2 0x17b40bd86b302ca 0xf841c640818a86 0x2b242dd85e70166) (w 0x1f5c3fc81cb063e 0x2043b0801b076a 0x59420b81710ce6 0x1942f6817b0d66)) (q (w 0x184176829a8103 0xca4004832b0a2e 0x223c282850309fe 0x20440387d10fe6) (w 0x10401985a700ca 0x1acc0d285710022 0x17b40be869502f6 0x4600281650006)))) (q (q (q (w 0xce04c80a506c9 0xe74190806706bd 0x18643f89e70083 0x140c15583df07b5) (w 0x1740a1813080cb 0x1b040d284050076 0x1acc093845302e2 0xee00185ed02f6)) (q (w 0x5c43398b2f1591 0x1acc21585030656 0x1a02ec16502f6 0x13fc02e87df095e) (w 0x59420b86a30856 0x1e0b8817b0d66 0x20ac0e581a11589 0x1c00d83b50fae))) (q (q (w 0x10bc0b886a301ee 0x18401d85430bda 0x594019812708a6 0x1400185ed0022) (w 0x218c03282a4800f 0x1c34c880f111e 0x1a540bd86b30066 0x59400185ed02fa)) (q (w 0x102003c011000a 0x41c09780f10132 0x49c229887f13ce 0x140b280030bda) (w 0x80460587308077 0x17b43ef88010326 0x26409140418006 0xa4c4ac842512de)))))))) (q (q (q (q (q (q (q (w 0xec07b80410422 0xc2f68011000e 0xec2178655000a 0x1a540028011000e) (w 0x1600185ed02fa 0x1e04c80670455 0x36a008c0e11395 0x1e07080dd000e)) (q (w 0xac01788d10829 0x61432485c7000e 0xdac2f6817b0d66 0x106419d801102ca) (w 0x16001800501c2 0x49c229803300c1 0xb940b384248023 0x49c2e281710c2a))) (q (q (w 0x2ca019c1650006 0x18c02b403b84c6 0x6942de82df0012 0x141a080030872) (w 0x169c1c380048083 0x302c3a640418082 0x73c01989a1041e 0xe3a019c44d0036)) (q (w 0x19ac1c9823b0076 0x1c0201dc673063e 0x214019405786c2 0x2022019c0050082) (w 0x2417e84c50426 0xc545843900c6 0x21401981a5000a 0xa044214033800a)))) (q (q (q (w 0x1c020c02f01c2 0x17601980078832 0x38402e833b1515 0xda019c0030066) (w 0x10b404c80af04a2 0x73437b871901de 0x141a087a9028e 0xcc3db81850cd2)) (q (w 0x1cc41b4870e806f 0xb0c01d809e80bb 0x174c01781f30e02 0x7c0978a8302ae) (w 0x17410883c3084a 0x49c2e2817101ee 0x5ec3598165082e 0x1fc00d81cd0396))) (q (q (w 0x4201dc44d0682 0x104c1e1401182ca 0x279c00880b50b4a 0x7a43a7401182ca) (w 0x2b2460583970b76 0x203c3ef87310cd6 0xb3438040618ce6 0xac01781f30276)) (q (w 0x4bc0a98157021a 0x3dc00880610786 0x1924093845302e2 0x1acc0b28417030a) (w 0x7340e5800302f6 0x69401d80090036 0xcc0028341089a 0x1382008c0370006))))) (q (q (q (q (w 0x202439582e9022a 0x11a40e68211098a 0x285c019830d1516 0x1c008c0030022) (w 0x6e2628338800f 0x37404c86af0641 0x8440b289e7088a 0x1c545830d142e)) (q (w 0xd04019801101c2 0x30c2002c0050006 0x1e3d483f508c6 0x1692008c0050b29) (w 0x462d3801106ea 0x149a019c1a5000e 0xde101813f06b2 0xc8c0db82950371))) (q (q (w 0x107c35e803705ae 0x1c2a1824f0432 0x6943d587550f52 0xcc3db8a17000a) (w 0x1e20c80030f62 0x1c0c378847303fd 0x1d0c0fb40338e0e 0xdc43a387411842)) (q (w 0x73c344803306d2 0x1c3201bc1710c2a 0x8743a6803b86e2 0x20743b3880d0ffe) (w 0x17b40048025006e 0x1c2b881a5086a 0xbe201bc003000a 0x694109803301da)))) (q (q (q (w 0xc2f681710c2a 0xa72019c005000e 0x1d34107812d01de 0xcec019880d1486) (w 0x17b40b88615034a 0xa62019c0070006 0xec40e040638426 0xfdc1ef81ab0556)) (q (w 0x47402c831f04da 0x1d9c406826f0fba 0xcc031881d1052 0x15c400381a5006e) (w 0x19240b88673000a 0xce00185ed030a 0xde0708041118d 0xea405440338066))) (q (q (w 0x4a41b887010dda 0x84c1ea870080b3 0x1a2401180590012 0x5c430a81a5039e) (w 0x4b41b4829c80c7 0x69401d874d041e 0xee40681710c2a 0x1964f38a43117d)) (q (w 0x1941378c0b15c9 0xa740f6829680cb 0x1d34107821d025a 0x203401d800900ca) (w 0x1854031881d0ece 0x202201dc1a502e2 0xbf426281cf07e2 0xc1c3803b1516)))))) (q (q (q (q (q (w 0x4401b8033000e 0x20845ac81fe8023 0x142028131130a 0x17b40b8861501ee) (w 0xce00880070006 0x202440784c5054d 0x1014001813107e2 0xcc0018011000e)) (q (w 0x203c02c80ca8067 0x4c41418985139a 0x2a2c0b88615080a 0x4400381a50066) (w 0x198a019c0370006 0x128c1fc83b9067e 0x9ac22c4037836a 0x21642768825021e))) (q (q (w 0xf1c1f5893b056a 0x171407b8293023e 0x108c0bd89f3024e 0x26140e586d10422) (w 0x10a01dc1710c2a 0x21fc0088007000a 0x24c1a9828e8087 0x2fbc0e281d3018a)) (q (w 0x10c004821f0e62 0x10e00381a50676 0x19640b886730c2a 0x1da400185ed030a) (w 0x1c3a02cc0111042 0x14012819306e2 0x1f7c00185ed086a 0x26ba012c01100b2)))) (q (q (q (w 0x2fbc1fb821f1396 0x1f7c03980250012 0x19240d2882b00b2 0xc00885ed030a) (w 0x20940d482a8804b 0xf1c00f84ed0d0a 0x3dc01d811f0b76 0x5ec4f981270b8a)) (q (w 0x72c36882110846 0x940b88615130a 0x4400380050bda 0x7e01985430006) (w 0x185441087690085 0x61432c81710ce6 0x960088003061a 0xee02e8371046d))) (q (q (w 0x1840d581cb0255 0x43401d80090736 0x2b24387802f0642 0x943ef8073063e) (w 0x61433984530c92 0x1da44108171024e 0xc00881a5061a 0x2da2012c01f0682)) (q (w 0x1c240db80370136 0x13bc5cc87490e56 0xfcc1f583e507de 0xa4c08f85bb078e) (w 0x614324854301ee 0x8440b886d10846 0x141be82830396 0x7c01980030022))))) (q (q (q (q (w 0x7e00380250422 0x1c2201bc2110229 0xdc270833b01da 0x2a2c0128007098a) (w 0x141e58003003e 0x150c0018011000e 0x57c000401f8066 0x2f41f28241023e)) (q (w 0x108c07380f7095e 0x9cc0b886d10422 0x3a4073824d008a 0x15a000c01b0672) (w 0x57c0aa814b00ce 0x1a64407811f0396 0x6c000875d1006 0xcc2a1801f04e6))) (q (q (w 0x1c00280030022 0xe1cc82248003 0xe72002c0210625 0xd414140078142) (w 0x7243d48c2d0142 0xe7418983a5065a 0x46000800500fa 0x1e7c3c783e50525)) (q (w 0x43c387910976 0x98c1a781028037 0x11cc22a86f5001a 0x1e5c3cc89c905fe) (w 0x43c987910f3a 0x5f434a817b13e6 0xe82006c0110bda 0x203440482ff021a)))) (q (q (q (w 0x279c006832d100e 0x442f6817b13e6 0x8c2098a3e801b 0x2bc3f980070023) (w 0xe7419687a9185a 0x279c002807d0626 0x4079401f8002 0x75c56682088047)) (q (w 0xba400387230106 0x7d400887f2804b 0x203442a80250b4a 0x279c011832d0f52) (w 0x3400f84350bda 0x4002400d90fe 0x41b6800c8023 0x3600689e7011a))) (q (q (w 0x9d425f809903cd 0x4bc37a8a6306ce 0x21fc04b82c50956 0x7c200801a803f) (w 0x3400087870976 0x76c205401b886e 0x344f3801b074a 0x4010892c8037)) (q (w 0x8e1178038803f 0x1bc09780690ded 0x21fc3d887af0f6e 0x273403c8420804b) (w 0x20c31980070132 0x33a003c9e70bda 0x1c165403380fa 0xcc00d82a1004a))))))) (q (q (q (q (q (q (w 0x1032003c01f001a 0x21fc4f383a503b6 0x6c05f82ca8037 0x34003801f0066) (w 0x3609c8152800f 0xd6c003800106d9 0x1e003887f13ce 0x1a00dc2870881)) (q (w 0x21fc00d4007867a 0xa240de82348037 0x1c5a00fc2db0876 0x7541d486f506d2) (w 0x1c000879d0756 0x98c330807a804b 0xac1c583910726 0x20c1cf808d0a02))) (q (q (w 0xcb201ac007065a 0xde012800700f6 0x2b9403b83610e19 0xdc18f807305ba) (w 0xd601280350222 0xd441f84c900f5 0x7a012c025000e 0x1e4c3a985431392)) (q (w 0xd5c1b987990016 0x1acc3c38a030c2a 0x12d40be869502f6 0x71c1c380070002) (w 0x44010802503aa 0x400384b50112 0x1cd41b886f48017 0xfdc59e878e803f)))) (q (q (q (w 0xf7c1c387970496 0x4440c281c70c92 0x22400887990016 0x4010878b096a) (w 0x1564060400b800e 0x72414189cd08d6 0x6dc3398393032a 0x46041800702e2)) (q (w 0x94200845b0906 0x42a010c00b0106 0x841cf821b001a 0x20c012823d08b6) (w 0x2e439d400d8016 0x1f7c017846b0c66 0xc7c46887570fa6 0x942008007001a))) (q (q (w 0x7cc1ad400d8016 0x34010c83f0992 0x36005823d000e 0x2bac4e1819b17d9) (w 0x1dc1b0870e806b 0x302c30d40378e62 0xbcc12482d10e8e 0x71c0498035006e)) (q (w 0x5c43518673036e 0x2fb201cc1850c92 0xa4c01789c31532 0xc7c38f88d10fbe) (w 0x8c4601403b800e 0x6dc01c83cf17de 0x1c0b886150076 0x100400680210222))))) (q (q (q (q (w 0x940038487047a 0xe0c37d400d8016 0x16ec13e81a308d6 0xa2421e8163041e) (w 0x70c134828305ea 0x145c0e48263050a 0x12042b3856f071e 0x1acc2d3839306ae)) (q (w 0x440db81c70c92 0x144c195818502f6 0xbc4688083000e 0x140408680510c66) (w 0x9422d85130906 0x20c003800d1516 0x15941c540118016 0xe7c1df830f0442))) (q (q (w 0x2c04180110682 0x460068439004a 0x78403b808f06a1 0xe4c57580350043) (w 0xd600381b7038e 0xa3a021c07706c1 0x1c7409f81d305ee 0xd4468804304b2)) (q (w 0x1d5c3e987d70856 0x2c22587a30fb2 0x4440b886150872 0x1c0068a8b0022) (w 0x2cf43904035804a 0x2bc402f824b07ee 0x192421c844b0042 0x1c5458111030a)))) (q (q (q (w 0x772010c393063e 0x8401c803704f2 0xd34049839707be 0xc7c02780731592) (w 0x19cc35189f3006a 0x444225817102f6 0x3454584390022 0x2e0058025000e)) (q (w 0x3600081250f21 0x10c5688a730e45 0x4640688550e02 0x7a005c00b0019) (w 0x1c04484b505a6 0x400580d10f1e 0x7c016831a803f 0x6643cf401f8016))) (q (q (w 0x1e743c98753078e 0x224002879905ba 0x43c3878b096a 0x7c088800b000e) (w 0x10d4029848a800b 0x762008491003a 0xdc1c280c70e31 0x6dc01c80930726)) (q (w 0x5c401d86150ce6 0x74003883f0222 0x2c00f8005004a 0x300c1c28bee8043) (w 0x18540db80390726 0x20fc08881710076 0x7c012801d000e 0x1401080770016)))))) (q (q (q (q (q (w 0x160058005005a 0xda43a080e30e45 0x44380811108d6 0x49c0b8861f0d82) (w 0x1ea40008791101a 0x16002800c8017 0xe7c1a0802f0641 0x2e196800a801b)) (q (w 0x764218041060d 0x400283c901c2 0x400583c8803f 0x340028007107e) (w 0x7c00080050792 0x2e0f08b50800f 0x384005846b123d 0xf24005c0e1003a))) (q (q (w 0x600280070002 0x1c7439087710e51 0x1e0f58000800b 0x10dc00082c5010d) (w 0x3600082c50746 0x23cc317847b0b31 0x8a42cf83ff00ea 0x2c5a00ec0010156)) (q (w 0x14241ef813f0726 0x11fc141820b040a 0x23cc12b81ef02e6 0x16c011401f8002) (w 0x72423f800f009a 0xa0c096810b07ae 0x82c11181f90b16 0x20ba007c001026e)))) (q (q (q (w 0xaac1ef81df0a72 0x43088053134a 0x8600082050012 0x3c01083c10f2d) (w 0x11ec014801f0012 0x17b40b8867311e6 0x400e8137025e 0x7619a8000801f)) (q (w 0x200fc2230001 0x5fc0004021827a 0x9605880008047 0x2014c0a30001) (w 0x81c0004035815a 0xe609b8000806f 0x201dc2270001 0x9940004041923a))) (q (q (w 0x1160ba80008087 0x2762027c3370001 0xe540004007800e 0x15e0b0800080a3) (w 0x202cc5150001 0xf8c000405b9756 0x1861fd800080bb 0x2031c97d0001)) (q (w 0x1afc00040659602 0x1be56b800080d3 0x2039c3810001 0xc04000407586de) (w 0x1ee10a800080f3 0x203fc4470001 0x50400040818612 0x21e0bc80008107))))) (q (q (q (q (w 0x2044ca550001 0x113c000408b9376 0x23e31b8000811b 0x2048c1350001) (w 0xd8c00040938632 0x26e15c8000812f 0x204ec6110001 0x29c000409f8a92)) (q (w 0x28e06b80008143 0x202ac0550001 0x5c00040a58186 0x29e0b78000802f) (w 0x2054c0b70001 0x9c141400185f6 0x4cc27e40ab922a 0x60a056c9c90f3e))) (q (q (w 0x142057c12f0042 0x2e645644051886e 0xec02e40b18fb2 0x1624260405d8216) (w 0x1e447c807f00e6 0x9411e83130042 0xe64007809a816b 0xe742d2806704a6)) (q (w 0x17b4012800910fe 0x3e21b8055016a 0xeac46c8213037d 0x94004800f143e) (w 0x3e21b8055016a 0x302c116409b84f6 0x6fc05684110732 0x240435986730622)))) (q (q (q (w 0x5c4195804d11b2 0x26c3678a1f02f6 0x2d40128009001e 0x77a007c43700aa) (w 0x27402782ab025e 0x201c40480ab0416 0x3e21b80b5001e 0x13e07084451395)) (q (w 0x10dc01280b5001e 0x840838050801f 0x15400782cb0137 0x241fe83cc813b) (w 0x322056c0550136 0x1f4413685050666 0x201c3f98809016b 0x240435980ad0f22))) (q (q (w 0x2404e86cf02f6 0x27602a800f0136 0x6ba056c0550595 0x1a045b68ac30732) (w 0x27e070809f079a 0xf240e880410499 0x38405686cf0012 0x2404f80550136)) (q (w 0x15404d809d015a 0x2d43f94041801e 0x24043598041100e 0xf2405686cf02f6) (w 0x3c04d809d0672 0xe72007c0550012 0x94046843504fe 0x26c40014041801e))))))))) (q (q (q (q (q (q (w 0xf7c01f40038fba 0x19cc02a800907a6 0x23402086cf02e2 0x28a01fc00f004a) (w 0x3c04680ab0416 0x1c04198803c8137 0x24543e8826d10aa 0xfc3c88807101a)) (q (w 0x13c02a80090082 0xf60078025011a 0xfe00780350119 0x10601f803d0159) (w 0x25c171831f0005 0x3c02a80090142 0x1043678435007a 0x1c04d4003807e))) (q (q (w 0xc9c00440038006 0xf400181710ce6 0x15401f80410d9e 0x2514014809a801f) (w 0xc00780ab101e 0x3842214003807e 0xe01a8003001f 0x1543f186c10021)) (q (w 0xcc196883f02e2 0x2b9417540118006 0x2040338077004e 0x1fcc3f18007073a) (w 0xbbc4f38083065a 0x21c03a403380aa 0x11542a281c2807b 0x10ac1828333035e)))) (q (q (q (w 0x10d44048189011e 0x1f8c403826d0fe6 0xfc003803c807f 0xcb44068c150fa2) (w 0xc02a80110066 0x2bc44ee805e8007 0x240c482530d2e 0x4bc30782ad0bda)) (q (w 0x10d402a81090096 0x7941558067001a 0xe74026887f13ce 0x163c4554007804a) (w 0x14c03c807f07ae 0x23403a8073086e 0x46012823d0042 0xaac15181df0fad))) (q (q (w 0x4c384818b166e 0xc00f805d11a2 0x9402483110d9e 0x236401580530112) (w 0x95416488688027 0x4041c98095002a 0x78c009806904ba 0x3cc06286ed12ae)) (q (w 0x11c46c831102a2 0x287c024832b00a6 0xc00e812f0072 0x196432480250012) (w 0x443678055030a 0xd2c50f4013800e 0x1c00880250026 0x82c0698722800f))))) (q (q (q (q (w 0xe74013805700e2 0x322006c025001a 0x4bc1228a1f0656 0x1e44012801d111e) (w 0x243e8826d1012 0x1540c28659100e 0xe4c4f24013982a 0x16c401d832b04c2)) (q (w 0x203a00ac0450b4e 0x28c1058015049e 0x150c0c286590026 0x201c01280090006) (w 0x1f4460a875d1006 0x340088809086a 0x1e00380550f22 0x1544f380810035))) (q (q (w 0x34028808c801b 0x234455481ba8023 0x37c01780d901d6 0x4436781710ce6) (w 0xdfa009c007001a 0xbc37640158736 0x1b3c00a80df0026 0x24003800d0022)) (q (w 0x1c4002401380aa 0x61432c801300ce 0x3400886cf002a 0x1602a8009000e) (w 0x1c3c28b82390161 0x8c01784fb0916 0x9fc051820b01be 0xc0b88673000a)))) (q (q (q (w 0x3400886cf086a 0x32002c035000e 0xbdc00c400d800e 0x19a4036806b0522) (w 0x704059818f0c92 0x6bc4048185111e 0x200c3c880510666 0x9b460a87f30eba)) (q (w 0xc92009c8070fa2 0x4c35384910046 0x240038005001a 0x56001854300aa) (w 0xdc404820b049d 0x2bc3ae88030022 0x150c02a80090026 0x54407800d0006))) (q (q (w 0x392004c007000a 0x25bc066823d128a 0x1b4400480990052 0x2bc12381710cd2) (w 0x3460a8015101e 0x1c00288070fe6 0xe72002c035001e 0x192003c00500fa)) (q (w 0x18a004c2830392 0x1c36780090416 0x2c01a8005007a 0x16a001c003000a) (w 0x5ac3cc400582ee 0x85c37f40078f3a 0x24438787090df6 0x1a004c70f0e12)))))) (q (q (q (q (w 0x55c10581bf05ca 0x23f41724007806e 0x3646880c08017 0x2941c380a10b51) (w 0x4b2008c0030072 0x161429a839d0002 0x82c00880690b9e 0xe1c22880230146)) (q (w 0xc01c80a50216 0x3fc03d80368023 0x279c1bc80368027 0x54c086800a802b) (w 0x1d4079820b02ba 0x441a0809300de 0x1854003400b8006 0x22c0058a8b02e2))) (q (q (w 0x4402a8017002a 0x173a003c0030682 0x4c00380e1085a 0xc0088055002e) (w 0xe72003c0110086 0x142d4400b809a 0x1c08280a5070e 0x1f42002c0350006)) (q (w 0x6140e386490546 0xc0c2fd8a48800f 0xbc4688b21000e 0x82c02982ab0056) (w 0x1d405489710102 0xe400a808500de 0x1e1a08055002e 0x61446d81230019)))) (q (q (q (w 0x182006c01d1516 0xf444044011805e 0x34468896f038e 0x2a2c0b886d1003a) (w 0x140428015000e 0x5c01c80350022 0x3c001834100aa 0xd042334007806a)) (q (w 0xc82006c003022e 0x192434b85b901aa 0x234409781850312 0x10a4131800d0002) (w 0x10741bd8451022e 0x29c00280850216 0xe40018341000e 0xbc29a80de801b))) (q (q (w 0x5c43688008801f 0x400781890d2e 0x16423c84290016 0x214097800d008a) (w 0xc00380a7000a 0x601a80070086 0x56c01e89e70061 0xd0400b8039006a)) (w 0xc000839f00aa 0x18001005a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h24 h32 h56 h59 h61 h73 h79 h95 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4132,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R Z1494 u95 95),Z2374,Z3578⟩,⟨(R u73 Z554 73),Z1789,Z2693,Z3765⟩,⟨(R u82 Z907 82),Z1985,(R (R Z2935 u59 59) u61 61),(R (R Z3909 u8 8) u112 112)⟩,⟨Z1288,(R Z2195 u59 59),Z3214,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4151,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1532,(R Z2456 u64 64),Z3620⟩,⟨(R u79 (R u73 Z645 73) 79),(R u98 Z1837 98),(R Z2747 u125 125),Z3823⟩,⟨(R (R Z967 u67 67) u81 81),(R u56 Z2025 56),Z2972,Z3930⟩,⟨(R u82 Z1334 82),Z2235,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),Z4051⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2560 18) 34),Z3680⟩,⟨Z709,Z1881,(R Z2805 u120 120),Z3858⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2097 73),Z3017,(R Z3952 u112 112)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2274 u112 112),Z3335,Z4088⟩⟩,⟨⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2632,Z3733⟩,⟨Z777,(R u98 Z1937 98),(R u56 Z2862 56),Z3881⟩,⟨Z1239,(R u98 Z2148 98),Z3115,Z4005⟩,⟨Z1430,Z2330,Z3495,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4136 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1499 u95 95) u125 125),(R Z2378 u112 112),Z3593⟩,⟨Z581,Z1799,Z2706,Z3787⟩,⟨(R u82 Z914 82),Z1997,Z2948,(R Z3913 u8 8)⟩,⟨(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3218,Z4036⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4156,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1536,Z2488,Z3637⟩,⟨(R u73 Z651 73),Z1850,(R Z2751 u125 125),Z3829⟩,⟨(R u82 Z1010 82),(R (R Z2063 u112 112) u120 120),Z2990,Z3934⟩,⟨Z1343,Z2242,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z4056 u112 112)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3686⟩,⟨Z722,(R (R Z1901 u69 69) u97 97),(R u63 (R u56 Z2814 56) 63),Z3862⟩,⟨(R u82 Z1109 82),(R u73 Z2106 73),Z3091,Z3956⟩,⟨Z1394,Z2285,Z3384,Z4099⟩⟩,⟨⟨Z521,Z1754,(R Z2642 u123 123),Z3739⟩,⟨(R u32 Z796 32),(R u98 Z1948 98),(R u56 (R u24 Z2869 24) 56),Z3885⟩,⟨(R Z1259 u9 9),(R u98 Z2157 98),(R Z3119 u123 123),Z4015⟩,⟨(R Z1446 u96 96),Z2339,Z3506,Z4118⟩⟩⟩,⟨⟨⟨⟨Z185,Z4141,Z185,Z185⟩,(R u32 Z1504 32),(R u63 Z2388 63),Z3602⟩,⟨Z613,(R u34 Z1810 34),(R Z2724 u61 61),Z3800⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2009 u111 111),(R (R Z2961 u123 123) u125 125),Z3918⟩,⟨(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),(R Z3224 u125 125),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4161,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1552 u96 96),Z2513,Z3644⟩,⟨(R u79 Z660 79),Z1860,(R u56 Z2756 56),Z3835⟩,⟨Z1043,Z2070,Z2995,Z3939⟩,⟨(R Z1363 u59 59),Z2253,Z3321,Z4060⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u34 Z1723 34),Z2598,Z3716⟩,⟨(R u79 Z755 79),(R u34 Z1910 34),(R u127 Z2843 127),Z3873⟩,⟨Z1171,(R u34 Z2119 34),(R (R Z3096 u59 59) u64 64),(R Z3981 u23 23)⟩,⟨Z1404,(R Z2302 u61 61),Z3446,(R Z4105 u112 112)⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),Z1765,Z2647,Z3756⟩,⟨Z814,Z1959,(R u56 (R u24 Z2878 24) 56),(R Z3898 u8 8)⟩,⟨Z1265,Z2166,Z3177,(R Z4022 u23 23)⟩,⟨(R Z1469 u61 61),Z2344,Z3524,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1513 32),(R u63 Z2399 63),Z3616⟩,⟨Z618,(R u98 Z1827 98),Z2733,Z3808⟩,⟨Z952,(R u56 Z2014 56),Z2966,Z3924⟩,⟨(R u82 Z1328 82),Z2229,(R Z3228 u125 125),Z4045⟩⟩,⟨⟨(R Z402 u88 88),(R u32 Z1612 32),(R (R Z2539 u81 81) u97 97),Z3661⟩,⟨Z694,Z1874,Z2788,Z3847⟩,⟨Z1053,Z2091,Z3003,Z3947⟩,⟨Z1369,Z2265,Z3327,Z4079⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1737 98),(R Z2619 u59 59),Z3722⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1918 34),(R u127 Z2850 127),Z3877⟩,⟨(R (R Z1180 u88 88) u95 95),(R u34 Z2131 34),Z3111,Z3995⟩,⟨Z1423,(R (R Z2326 u111 111) u125 125),Z3458,Z4109⟩⟩,⟨⟨(R u79 Z545 79),Z1770,(R u56 Z2664 56),Z3761⟩,⟨(R u18 (R u1 Z838 1) 18),Z1979,Z2921,(R Z3904 u8 8)⟩,⟨(R u73 Z1273 73),Z2179,(R (R Z3198 u61 61) u64 64),(R Z4026 u23 23)⟩,⟨Z1478,Z2362,Z3572,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4133 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1495 u95 95) u125 125),Z2375,Z3579⟩,⟨(R u79 Z557 79),(R (R Z1794 u67 67) u97 97),(R Z2696 u120 120),Z3773⟩,⟨(R u82 Z909 82),Z1988,(R (R Z2938 u59 59) u61 61),(R Z3910 u8 8)⟩,⟨(R u18 Z1290 18),(R Z2196 u59 59),Z3215,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4152,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1533,(R Z2458 u64 64),Z3632⟩,⟨(R u79 Z647 79),(R u98 Z1839 98),(R Z2748 u125 125),Z3826⟩,⟨(R u82 Z998 82),(R u56 Z2028 56),Z2977,(R Z3931 u112 112)⟩,⟨Z1337,Z2236,(R u127 Z3250 127),Z4053⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3682⟩,⟨Z713,Z1886,Z2806,Z3859⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2100 73),Z3071,Z3953⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2275 u112 112),Z3337,Z4091⟩⟩,⟨⟨Z498,Z1746,Z2633,Z3735⟩,⟨(R u32 Z789 32),(R u98 Z1938 98),(R u56 (R u24 Z2863 24) 56),Z3882⟩,⟨Z1242,(R u98 Z2151 98),Z3116,Z4007⟩,⟨Z1436,Z2331,Z3496,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4138 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1500,(R Z2379 u112 112),Z3594⟩,⟨Z604,(R u34 Z1800 34),Z2719,Z3789⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2005 u111 111),Z2958,(R Z3915 u8 8)⟩,⟨(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3219,Z4038⟩⟩,⟨⟨⟨Z300,Z4157,Z300,Z300⟩,Z1545,Z2499,Z3639⟩,⟨Z654,Z1852,(R Z2752 u125 125),Z3830⟩,⟨(R u82 Z1011 82),Z2064,Z2991,Z3935⟩,⟨Z1346,Z2247,Z3317,Z4057⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3697⟩,⟨Z723,(R (R Z1903 u69 69) u97 97),(R u63 Z2817 63),Z3863⟩,⟨(R u82 Z1120 82),(R u73 Z2109 73),(R (R Z3092 u59 59) u64 64),Z3958⟩,⟨(R u32 Z1395 32),(R Z2297 u61 61),Z3417,Z4101⟩⟩,⟨⟨Z522,Z1756,(R Z2644 u123 123),Z3741⟩,⟨(R u79 Z804 79),(R u98 Z1950 98),(R u56 Z2871 56),Z3886⟩,⟨(R Z1260 u9 9),(R u98 Z2158 98),(R Z3120 u123 123),(R Z4017 u23 23)⟩,⟨Z1447,Z2341,Z3517,Z4119⟩⟩⟩,⟨⟨⟨⟨Z187,Z4142,Z187,Z187⟩,Z1507,(R u63 Z2390 63),Z3613⟩,⟨Z614,(R u34 Z1811 34),(R Z2726 u61 61),Z3801⟩,⟨(R (R Z940 u20 20) u23 23),(R Z2010 u111 111),(R Z2962 u123 123),Z3920⟩,⟨(R u82 Z1319 82),Z2223,(R Z3225 u125 125),Z4042⟩⟩,⟨⟨⟨Z336,Z4165,Z336,Z336⟩,(R u63 (R u32 Z1557 32) 63),Z2525,Z3647⟩,⟨(R u73 Z663 73),Z1866,(R u56 Z2767 56),Z3837⟩,⟨(R (R Z1044 u22 22) u23 23),Z2076,Z2997,(R Z3943 u23 23)⟩,⟨(R Z1364 u59 59),Z2257,Z3323,Z4062⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u34 (R Z1729 u2 2) 34),Z2604,Z3718⟩,⟨(R u79 Z761 79),(R u34 Z1911 34),(R u127 Z2846 127),Z3874⟩,⟨(R (R Z1177 u88 88) u95 95),(R u34 Z2122 34),Z3108,Z3983⟩,⟨(R u32 Z1406 32),Z2311,Z3447,Z4106⟩⟩,⟨⟨(R u73 Z541 73),Z1766,(R u56 Z2652 56),Z3758⟩,⟨(R (R Z829 u96 96) u112 112),Z1961,(R (R u56 Z2880 56) u64 64),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u73 Z1267 73),Z2170,Z3194,(R Z4023 u23 23)⟩,⟨(R Z1470 u61 61),Z2345,Z3525,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1516 32),Z2446,Z3617⟩,⟨Z628,(R u98 Z1828 98),Z2738,Z3809⟩,⟨Z961,Z2016,Z2968,Z3926⟩,⟨(R u82 Z1329 82),Z2230,(R u63 Z3244 63),Z4047⟩⟩,⟨⟨(R Z403 u88 88),(R u32 (R u24 Z1617 24) 32),Z2541,Z3665⟩,⟨Z695,Z1875,Z2789,Z3848⟩,⟨Z1058,Z2093,Z3004,Z3949⟩,⟨Z1370,Z2269,Z3328,Z4081⟩⟩,⟨⟨(R u73 Z489 73),(R u98 Z1739 98),(R Z2620 u59 59),Z3724⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1922 34),(R u127 Z2852 127),Z3878⟩,⟨(R Z1181 u95 95),(R u34 Z2132 34),Z3112,Z3997⟩,⟨Z1424,(R Z2327 u125 125),Z3488,Z4111⟩⟩,⟨⟨Z548,Z1777,(R Z2671 u20 20),Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),Z1982,Z2922,(R Z3906 u8 8)⟩,⟨Z1274,Z2185,(R (R Z3199 u61 61) u64 64),(R Z4027 u23 23)⟩,⟨Z1479,Z2363,Z3574,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R Z4134 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1496 u95 95) u125 125),(R Z2376 u112 112),Z3589⟩,⟨Z565,(R (R Z1795 u67 67) u97 97),(R Z2699 u120 120),Z3774⟩,⟨(R u82 Z910 82),Z1991,Z2946,(R Z3911 u8 8)⟩,⟨(R u18 Z1293 18),Z2198,Z3216,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,Z1534,(R Z2459 u64 64),Z3633⟩,⟨(R u79 Z648 79),(R u98 Z1840 98),Z2749,Z3827⟩,⟨(R u82 Z999 82),Z2041,Z2978,Z3932⟩,⟨Z1341,Z2240,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4054⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3683⟩,⟨Z718,Z1892,(R u63 (R u56 Z2808 56) 63),Z3860⟩,⟨(R u82 Z1107 82),Z2102,Z3085,Z3954⟩,⟨(R (R Z1392 u95 95) u123 123),Z2276,Z3339,Z4093⟩⟩,⟨⟨(R Z511 u66 66),Z1751,Z2636,Z3737⟩,⟨Z790,(R u98 Z1942 98),(R u56 Z2865 56),Z3883⟩,⟨Z1248,(R u98 Z2152 98),Z3117,Z4011⟩,⟨Z1440,Z2332,Z3498,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4139 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1501 32),(R Z2381 u112 112),Z3595⟩,⟨Z610,(R u34 Z1801 34),(R Z2721 u61 61),Z3791⟩,⟨Z917,(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125),(R Z3916 u8 8)⟩,⟨(R u18 Z1303 18),(R Z2220 u123 123),Z3222,Z4039⟩⟩,⟨⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z4159,(R (R (R Z321 u8 8) u15 15) u23 23),(R (R (R Z321 u8 8) u15 15) u23 23)⟩,Z1546,Z2511,Z3641⟩,⟨(R u79 (R u73 Z656 73) 79),Z1854,Z2753,Z3831⟩,⟨(R u82 Z1012 82),Z2065,Z2992,Z3937⟩,⟨Z1349,Z2249,Z3318,Z4058⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1719 34),Z2594,Z3703⟩,⟨(R u79 Z751 79),Z1905,(R u63 Z2820 63),Z3866⟩,⟨Z1167,(R Z2111 u97 97),(R (R Z3093 u59 59) u64 64),Z3959⟩,⟨(R u32 Z1400 32),(R Z2299 u61 61),Z3427,Z4103⟩⟩,⟨⟨Z532,Z1763,(R Z2645 u123 123),Z3745⟩,⟨(R u79 Z805 79),Z1955,(R u56 (R u24 Z2872 24) 56),(R Z3895 u8 8)⟩,⟨Z1262,(R u98 Z2160 98),(R Z3121 u123 123),(R Z4018 u23 23)⟩,⟨Z1452,Z2342,Z3519,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4143,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1510,(R u63 Z2394 63),Z3614⟩,⟨Z615,(R u34 Z1813 34),Z2727,Z3803⟩,⟨Z948,Z2011,(R (R Z2964 u123 123) u125 125),(R Z3922 u23 23)⟩,⟨(R u82 Z1323 82),Z2224,(R Z3226 u125 125),Z4043⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4166,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2537 u81 81) u97 97),Z3649⟩,⟨Z671,Z1867,(R Z2778 u22 22),Z3840⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2086 u9 9),Z2998,Z3944⟩,⟨(R Z1366 u59 59),Z2258,Z3324,Z4063⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1735 98),(R Z2615 u59 59),Z3719⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1916 34),(R u127 Z2847 127),Z3875⟩,⟨(R Z1178 u88 88),(R u34 Z2125 34),Z3109,Z3985⟩,⟨(R u32 Z1407 32),(R (R Z2323 u111 111) u125 125),Z3449,Z4107⟩⟩,⟨⟨(R u73 Z542 73),Z1768,(R u56 Z2653 56),Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),Z1964,Z2912,(R Z3901 u8 8)⟩,⟨Z1268,Z2172,Z3196,(R Z4024 u23 23)⟩,⟨(R Z1471 u61 61),Z2354,Z3553,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4149,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1519,Z2448,Z3618⟩,⟨(R (R Z639 u9 9) u15 15),(R u98 Z1829 98),Z2739,Z3810⟩,⟨(R (R Z964 u67 67) u81 81),(R u56 Z2017 56),Z2969,Z3928⟩,⟨(R u82 Z1331 82),Z2231,(R u63 Z3245 63),Z4048⟩⟩,⟨⟨(R Z404 u88 88),(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3668⟩,⟨Z703,Z1877,(R Z2800 u120 120),Z3849⟩,⟨Z1064,(R u73 Z2094 73),Z3015,Z3950⟩,⟨Z1375,(R Z2271 u112 112),Z3331,Z4083⟩⟩,⟨⟨(R u73 Z491 73),(R u98 Z1740 98),Z2623,Z3725⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1932 98),(R Z2855 u120 120),Z3879⟩,⟨Z1235,(R u34 Z2134 34),Z3113,(R Z3999 u112 112)⟩,⟨Z1428,(R (R Z2328 u111 111) u125 125),Z3491,Z4112⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),Z1778,Z2681,Z3763⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1983,(R (R Z2933 u59 59) u61 61),(R Z3907 u8 8)⟩,⟨(R u73 Z1277 73),(R Z2191 u59 59),(R (R Z3200 u61 61) u64 64),(R Z4028 u23 23)⟩,⟨Z1481,Z2364,Z3575,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),(R Z4135 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1497 u95 95) u125 125),(R Z2377 u112 112),Z3591⟩,⟨Z571,(R (R Z1796 u67 67) u97 97),Z2700,Z3784⟩,⟨(R u82 Z912 82),Z1996,Z2947,(R Z3912 u8 8)⟩,⟨(R u18 Z1297 18),Z2211,Z3217,Z4034⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4155,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1535,(R Z2460 u64 64),Z3635⟩,⟨(R u73 Z650 73),(R u98 Z1841 98),(R Z2750 u125 125),Z3828⟩,⟨(R u82 Z1000 82),Z2044,Z2989,Z3933⟩,⟨Z1342,Z2241,(R u127 Z3291 127),Z4055⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3684⟩,⟨Z720,(R (R Z1900 u69 69) u97 97),(R u63 (R u56 Z2811 56) 63),Z3861⟩,⟨(R u82 Z1108 82),(R u73 Z2103 73),Z3087,Z3955⟩,⟨(R (R Z1393 u95 95) u123 123),Z2281,Z3341,Z4097⟩⟩,⟨⟨Z512,Z1752,(R Z2641 u123 123),Z3738⟩,⟨(R u32 Z793 32),(R u98 Z1943 98),(R u56 (R u24 Z2866 24) 56),Z3884⟩,⟨(R Z1256 u9 9),(R u98 Z2154 98),(R Z3118 u123 123),Z4013⟩,⟨(R Z1441 u96 96),Z2333,Z3505,Z4117⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4140 u112 112),Z184,Z184⟩,(R u32 Z1503 32),(R u63 Z2385 63),Z3596⟩,⟨Z612,(R u34 Z1802 34),(R Z2722 u61 61),Z3799⟩,⟨Z937,(R Z2008 u111 111),(R (R Z2960 u123 123) u125 125),(R Z3917 u8 8)⟩,⟨(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3223,Z4040⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1547 u96 96),Z2512,Z3642⟩,⟨(R u79 (R u73 Z657 73) 79),Z1855,(R u56 Z2755 56),Z3833⟩,⟨Z1023,Z2067,Z2994,Z3938⟩,⟨Z1355,Z2252,Z3319,Z4059⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u34 Z1720 34),Z2597,Z3706⟩,⟨(R u79 Z752 79),(R u34 Z1906 34),(R u63 Z2823 63),Z3868⟩,⟨Z1168,Z2117,(R (R Z3094 u59 59) u64 64),Z3960⟩,⟨(R u32 Z1401 32),(R Z2300 u61 61),Z3445,Z4104⟩⟩,⟨⟨(R (R Z533 u9 9) u15 15),Z1764,(R Z2646 u123 123),Z3749⟩,⟨(R u79 Z808 79),Z1958,(R u56 (R u24 Z2875 24) 56),(R Z3896 u8 8)⟩,⟨(R u73 Z1264 73),(R u98 Z2163 98),(R Z3122 u123 123),(R Z4020 u23 23)⟩,⟨Z1455,Z2343,Z3521,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4144,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3615⟩,⟨Z616,(R u98 Z1826 98),Z2732,Z3806⟩,⟨Z950,Z2013,Z2965,Z3923⟩,⟨(R u82 Z1325 82),Z2228,(R Z3227 u125 125),Z4044⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4167,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u63 Z1566 63),(R (R Z2538 u81 81) u97 97),Z3651⟩,⟨Z674,Z1868,Z2787,Z3841⟩,⟨Z1051,(R Z2089 u9 9),Z3001,Z3945⟩,⟨(R Z1367 u59 59),Z2259,Z3325,Z4064⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R u98 Z1736 98),(R Z2616 u59 59),Z3721⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1917 34),(R u127 Z2849 127),Z3876⟩,⟨(R (R Z1179 u88 88) u95 95),(R u34 Z2128 34),Z3110,Z3993⟩,⟨(R u32 Z1413 32),(R (R Z2325 u111 111) u125 125),Z3456,Z4108⟩⟩,⟨⟨(R u79 Z544 79),Z1769,Z2655,Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),Z1970,Z2920,(R Z3902 u8 8)⟩,⟨(R u73 Z1271 73),Z2174,Z3197,(R (R Z4025 u23 23) u112 112)⟩,⟨(R Z1473 u61 61),Z2361,Z3559,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4150,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1525 u22 22),Z2453,Z3619⟩,⟨(R (R Z640 u9 9) u15 15),(R u98 Z1836 98),Z2745,Z3813⟩,⟨(R (R Z966 u67 67) u81 81),(R u56 Z2019 56),Z2971,Z3929⟩,⟨(R u82 Z1332 82),Z2233,(R u63 Z3246 63),Z4049⟩⟩,⟨⟨(R Z405 u88 88),(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨Z707,Z1880,(R Z2802 u120 120),Z3854⟩,⟨(R (R Z1070 u69 69) u81 81),Z2096,Z3016,Z3951⟩,⟨(R Z1388 u95 95),(R Z2272 u112 112),Z3333,(R Z4085 u112 112)⟩⟩,⟨⟨(R u73 Z492 73),(R u98 Z1742 98),Z2630,Z3726⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1936 98),(R u56 Z2860 56),Z3880⟩,⟨Z1236,(R u98 Z2145 98),Z3114,Z4002⟩,⟨Z1429,Z2329,Z3493,Z4113⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),Z1780,Z2682,Z3764⟩,⟨(R u82 Z906 82),Z1984,(R (R Z2934 u59 59) u61 61),(R Z3908 u8 8)⟩,⟨(R u73 Z1280 73),(R Z2193 u59 59),(R (R Z3201 u61 61) u64 64),(R Z4029 u23 23)⟩,⟨Z1490,Z2365,Z3577,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
