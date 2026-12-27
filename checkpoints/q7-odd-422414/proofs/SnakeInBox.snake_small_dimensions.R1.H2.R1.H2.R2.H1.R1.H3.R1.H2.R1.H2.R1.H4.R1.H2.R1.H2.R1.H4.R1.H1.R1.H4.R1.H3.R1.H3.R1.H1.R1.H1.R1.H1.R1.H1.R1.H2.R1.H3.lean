import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126456320278586) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 128657491845258) (lf 778303)) (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (lf 8855301943827363070096) (lf 14698569931) (lf 3293509)) (node (lf 3825410071) (lf 66524279136297) (lf 1925227) (lf 3473791)) (node (lf 1946361873) (lf 139101174472861) (lf 66528306159701) (lf 119857371365406))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1974479) (lf 3514795)) (node (lf 11879456905) (lf 6863008549520194945170) (lf 133606435250403) (lf 3539291)) (node (lf 32437673615379) (lf 106115288604825) (lf 62129722712109) (lf 128652524994576)) (node (lf 1482915) (lf 35738222010417) (lf 8121147447) (lf 1335363))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 120410953375891) (lf 3162411)) (node (lf 14161436819) (lf 16443187381) (lf 108203214782563847118569510) (lf 3506539)) (node (lf 6862900449933387776138) (lf 103916399648923) (lf 7449960495) (lf 126454038577176)) (node (lf 127005875314855) (lf 56630151028807) (lf 136905574121656) (lf 102266258800686))) (node (node (node (lf 43431850270727) (lf 138553095848026) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446929) (lf 14430126230) (lf 3522871)) (node (lf 100615985504407) (lf 101717107957927) (lf 66527500754985) (lf 3408249)) (node (lf 2080563215) (lf 68723570860061) (lf 64329148424243) (lf 119857237147676)) (node (lf 11879653543) (lf 1646791) (lf 1711438235534524524) (lf 113261912113206)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 52232104501263) (lf 8658067521)) (node (lf 113810124955783) (lf 63225878454323) (lf 2072789) (lf 3408207)) (node (lf 828746454143238280) (lf 66524816023577) (lf 13355938164705535475754) (lf 85771570872336)) (node (lf 1297071879068254224) (lf 4362592315) (lf 68727597867061) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 827459) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 16174882961) (lf 3440927)) (node (lf 3422740499) (lf 1482805) (lf 827491) (lf 3260771)) (node (lf 50031738707979) (lf 9150449853405433594008) (lf 68727060930605) (lf 138548129792016)) (node (lf 98967590600866) (lf 106115490054320) (lf 2039929) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 1753189) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 1744981) (lf 3440943)) (node (lf 99516339658901) (lf 1499191) (lf 128108608413863) (lf 3408241)) (node (lf 8043618172539877081226) (lf 12685107355) (lf 1974385) (lf 136349643374616)) (node (lf 127005875298439) (lf 127008023060679) (lf 2072763) (lf 14362722350))) (node (node (node (lf 25840603750411) (lf 16643981413) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783081) (lf 66526426865689) (lf 3473723)) (node (lf 118209782161559) (lf 828762948696850582) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 87421510402190) (lf 95509714830349899516968988) (lf 13651122103080490516530) (lf 131951865233436)) (node (lf 11879653513) (lf 1646729) (lf 2072821) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 14362869824) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 100949364644899552838074382) (lf 3162371)) (node (lf 7600842263877932630150) (lf 92487031301390908245950482) (lf 6376087631) (lf 3162451)) (node (lf 101165338624136) (lf 106115288719529) (lf 130307900334251) (lf 100065222246416)) (node (lf 811043) (lf 4228341815) (lf 136905641320629) (lf 11677319203))) (node (node (node (lf 7305658333200028598407) (lf 16241279043) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 34637770743847) (lf 63228026200147) (lf 3178785)) (node (lf 10134659219) (lf 7852204085) (lf 1892455) (lf 3408231)) (node (lf 120407194837147) (lf 1531963) (lf 138554371817644) (lf 95667712540696)) (node (lf 30239321546759) (lf 581699) (lf 113643749955258445950943288) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 16242098290) (lf 13624500363) (lf 13624500363)) (lf 1450033) (lf 1745107) (lf 3162419)) (node (lf 1237015) (lf 30239992635415) (lf 1044962122311188646) (lf 3539313)) (node (lf 12684861595) (lf 12550758555) (lf 13577380161132323242032) (lf 10940022812)) (node (lf 8486322021408760414342) (lf 127007486173319) (lf 1925339) (lf 128654538260526))) (node (node (node (lf 87420906365067) (lf 136354877866086) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607919) (lf 1558297154224275530) (lf 3326269)) (node (lf 100615985488007) (lf 100617260679318) (lf 136904835915977) (lf 3416479)) (node (lf 10671538318) (lf 139101174472891) (lf 134706483716307) (lf 10940039198)) (node (lf 15637749897) (lf 58829979623499) (lf 1056879) (lf 136351656640566)))) (node (node (node (node (lf 2617368583) (lf 128655746220096) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 113813078204559) (lf 3350935)) (node (lf 9731956877) (lf 102816485367955) (lf 63229100089443) (lf 3391835)) (node (lf 32437539397651) (lf 136901614297257) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 1859747) (lf 4228309023) (lf 1135041812513849524) (lf 12482723875))) (node (node (node (lf 900812294652502150) (lf 119860592590926) (lf 900812294652502150) (lf 900812294652502150)) (lf 91277957943850287122169870) (lf 120410953392339) (lf 3326245)) (node (lf 12013723795) (lf 12148170901) (lf 57731273252903) (lf 3342697)) (node (lf 120407194820755) (lf 11584834534455804051498) (lf 7584211023) (lf 10201096216)) (node (lf 56628540137479) (lf 11953940565911115726914) (lf 16712106216) (lf 16241680498))) (node (node (node (lf 94567664820362) (lf 128657491050586) (lf 94567664820362) (lf 94567664820362)) (lf 62126769446959) (lf 1745045) (lf 3408183)) (node (lf 87421443301523) (lf 93696104730989123407855654) (lf 1908841) (lf 3506547)) (node (lf 1302559) (lf 35738222026781) (lf 16175145137) (lf 105563585773596)) (node (lf 3825541159) (lf 1035945575462789254) (lf 2072701) (lf 138550143057966))) (node (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 1794259) (lf 3473729)) (node (lf 6715326495144419672198) (lf 35737953558569) (lf 136904835670185) (lf 3359103)) (node (lf 4362330141) (lf 106115557138589) (lf 133605898215603) (lf 105563719991326)) (node (lf 32438747488267) (lf 129207314800843) (lf 974943) (lf 113262180548666))))) (node (node (node (node (node (lf 548875) (lf 128655343566906) (lf 548875) (lf 548875)) (lf 129204361732267) (lf 7315497035) (lf 14093888997944969642046)) (node (node (lf 113810124955787) (lf 136355683172466) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 1794261) (lf 3342661)) (node (lf 5972893719) (lf 66524279136281) (lf 59930565173291) (lf 3506559)) (node (lf 4362313753) (lf 9298023808194401697948) (lf 66528306159669) (lf 10604027934))) (node (node (node (lf 13355786375) (lf 13825065027) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 1695889) (lf 3547567)) (node (lf 792713258540826760) (lf 8929061901273753084066) (lf 128658297348258) (lf 3318163)) (node (lf 32437673615371) (lf 136902151184553) (lf 68726792478797) (lf 131951059927056)) (node (lf 1417385) (lf 96718788228421268288241712) (lf 7986896999) (lf 13825761358))) (node (node (node (lf 5033517067) (lf 136353267253326) (lf 5033517067) (lf 5033517067)) (lf 97318524477583) (lf 133605092909203) (lf 3309867)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 108203214782563297027211302) (lf 3539307)) (node (lf 8043618172539944263826) (lf 12685107379) (lf 7449927759) (lf 128653061865496)) (node (lf 100617059360903) (lf 56630151012359) (lf 2072819) (lf 105564793733166))) (node (node (node (lf 25840603766799) (lf 15435874405) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783085) (lf 118211594469526) (lf 3359035)) (node (lf 118208171548823) (lf 101717107957911) (lf 57731273269289) (lf 3424633)) (node (lf 17044242358287) (lf 68723839311901) (lf 65428660183123) (lf 10469810204)) (node (lf 12416524455) (lf 15638012103) (lf 14020102025498824900668) (lf 14362787894)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 12322920488879339946054) (lf 8658034801)) (node (lf 113811198697607) (lf 32439284424723) (lf 1745053) (lf 3457359)) (node (lf 84122707067016) (lf 106115288719541) (lf 13355938164705535279146) (lf 86871082516496)) (node (lf 319523) (lf 4362592311) (lf 112434528969722038816768052) (lf 133051511095326))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 1974417) (lf 3473695)) (node (lf 5570224147) (lf 4094074931) (lf 860261) (lf 3309923)) (node (lf 87421711769747) (lf 9150418326558640242840) (lf 139104396091627) (lf 85772107743256)) (node (lf 1368103) (lf 12953551032) (lf 66528440393833) (lf 1335397))) (node (node (node (lf 13624270987) (lf 15436791910) (lf 13624270987) (lf 13624270987)) (lf 96768768688270) (lf 5973385299) (lf 3457327)) (node (lf 117108525703317) (lf 31339772796967) (lf 127008828350631) (lf 3441009)) (node (lf 1286173) (lf 102816351084699) (lf 70926084186161) (lf 138548666662936)) (node (lf 6715398561535624495238) (lf 118210990497927) (lf 1990891) (lf 119858445107246))) (node (node (node (lf 25840603750407) (lf 128658296356966) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 66526426767385) (lf 3506491)) (node (lf 100615985488019) (lf 101167352135846) (lf 108807751488355205353373736) (lf 3219847)) (node (lf 87421510402190) (lf 106115557187765) (lf 13651122102529593851954) (lf 133051376877596)) (node (lf 15637815465) (lf 15638012041) (lf 2072765) (lf 128655075131446)))) (node (node (node (node (lf 89070240874630) (lf 119859653066816) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 13893198023) (lf 3187075)) (node (lf 7600842271574581174410) (lf 102816619602099) (lf 6376087583) (lf 3293523)) (node (lf 1269787) (lf 106115288719513) (lf 15772442827) (lf 102264245534736)) (node (lf 1368227) (lf 4228341807) (lf 139104933028053) (lf 11678277678))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 63228026183699) (lf 3178789)) (node (lf 10403094675) (lf 7852236853) (lf 65427989127267) (lf 3424615)) (node (lf 102814874558611) (lf 33539064487979) (lf 138554573168812) (lf 100065759117336)) (node (lf 56628540153895) (lf 614467) (lf 113643749955258445950812216) (lf 16107044899))) (node (node (node (lf 7453250302387237781643) (lf 16644751480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688749) (lf 16443416787) (lf 3277107)) (node (lf 30238650343447) (lf 65424633258023) (lf 1044962122311188646) (lf 3359091)) (node (lf 10537312397) (lf 846779546229620890) (lf 13577380161132323209264) (lf 95667980976156)) (node (lf 8486322024707295297670) (lf 127008023044231) (lf 1925307) (lf 131953073193006))) (node (node (node (lf 96216999387275) (lf 138553901154406) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 1558297154224275482) (lf 3350935)) (node (lf 118208171532423) (lf 1515577) (lf 136904835915945) (lf 3441021)) (node (lf 87421510402190) (lf 103916399665309) (lf 16309313747) (lf 95668115193886)) (node (lf 1400875) (lf 58829979639883) (lf 1056863) (lf 138550679928886)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 113813011087502) (lf 3416479)) (node (lf 97316511015049) (lf 102816619585683) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 50029725442067) (lf 136901614297241) (lf 1941613) (lf 14362476560)) (node (lf 10773348927599370633250) (lf 4228243487) (lf 1135043461982617780) (lf 12483584058))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 91277957943850287122137102) (lf 133605092925651) (lf 3162407)) (node (lf 14161207443) (lf 16443154611) (lf 65427854647335) (lf 3359083)) (node (lf 102815008776331) (lf 11584834534455804051482) (lf 7584210991) (lf 113259898847256)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 136905574121656) (lf 16644333688))) (node (node (node (lf 1171471) (lf 131956025983066) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 118211661586583) (lf 3424567)) (node (lf 100615582834835) (lf 93696104730989123407855638) (lf 66528037642343) (lf 3539315)) (node (lf 2080595991) (lf 68723839311931) (lf 132506990739632) (lf 10469531676)) (node (lf 3825606697) (lf 1646665) (lf 70926889558125) (lf 102266795671606))) (node (node (node (lf 96217938927759) (lf 138554169589866) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 14698569883) (lf 3522881)) (node (lf 7895918115861830975622) (lf 35737953558553) (lf 1080992019110232232) (lf 3383707)) (node (lf 2080579601) (lf 139101174472885) (lf 1099011914909499570) (lf 10603749406)) (node (lf 58827831894059) (lf 120410416439435) (lf 974911) (lf 14362820666))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204227498123) (lf 1695823) (lf 8658067577)) (node (node (lf 113811198697611) (lf 138554706460786) (lf 113811198697611) (lf 113811198697611)) (lf 32439284441139) (lf 2072795) (lf 3342663)) (node (lf 101715094462613) (lf 66524816023605) (lf 59930564976683) (lf 3539327)) (node (lf 4362313745) (lf 9298023808194401632412) (lf 68727329415221) (lf 126454441230366))) (node (node (node (lf 10134610055) (lf 1753155) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 1974473) (lf 3383707)) (node (lf 1204243) (lf 8929043885775664726162) (lf 133056343859362) (lf 3514795)) (node (lf 50031738740763) (lf 136902151184537) (lf 68726792478765) (lf 133050571571216)) (node (lf 1482921) (lf 106115557171377) (lf 7986896951) (lf 1753123))) (node (node (node (lf 9597722763) (lf 138552290541646) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 981902380739747986) (lf 3359023)) (node (lf 86321931657363) (lf 16443220149) (lf 128108608643271) (lf 3285391)) (node (lf 8043618172539944263818) (lf 103916399583387) (lf 7449927727) (lf 131951596797976)) (node (lf 127005875364007) (lf 12027628456416746422278) (lf 2072811) (lf 11677491246))) (node (node (node (lf 43432789811215) (lf 15704342629) (lf 43432789811215) (lf 43432789811215)) (lf 97318524526737) (lf 14430027926) (lf 3391803)) (node (lf 100615582834823) (lf 101717107859607) (lf 66528037642313) (lf 3449251)) (node (lf 86441664369572064459407374) (lf 68723570810909) (lf 13651122103080490647634) (lf 126454307012636)) (node (lf 15637749927) (lf 13490512009) (lf 1711438235534524476) (lf 119858981978166)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 12322920488879339945998) (lf 8658034753)) (node (lf 113811198828687) (lf 63225878470707) (lf 2072733) (lf 3490127)) (node (lf 101165338640532) (lf 101717107974297) (lf 13355938164155175485482) (lf 10939924496)) (node (lf 352291) (lf 4362592303) (lf 139104933028083) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 26941189349415) (lf 131955221397648) (lf 3490079)) (node (lf 5570256915) (lf 7852171315) (lf 893029) (lf 3342691)) (node (lf 87421711769739) (lf 9150449853405433495704) (lf 132507057873069) (lf 86871619387416)) (node (lf 30239724216359) (lf 12953551024) (lf 66528306077753) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 15705227370) (lf 11476885643) (lf 11476885643)) (lf 96768768655502) (lf 7852433491) (lf 3506479)) (node (lf 954862087250813074) (lf 65424767508531) (lf 127558852821190) (lf 3457393)) (node (lf 4093878299) (lf 12550824107) (lf 13577380161132323242088) (lf 86871887822876)) (node (lf 8486322024707362447522) (lf 127008023109831) (lf 1990875) (lf 11677769774))) (node (node (node (lf 43433863536647) (lf 131956831289446) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849705) (lf 1794139) (lf 3522875)) (node (lf 118208171532435) (lf 101167352135830) (lf 136905372803303) (lf 3375485)) (node (lf 10671571094) (lf 106115557187757) (lf 16443662547) (lf 136349911810076)) (node (lf 12416524425) (lf 1663051) (lf 16980549821) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 12885729344) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 13893197967) (lf 3293443)) (node (lf 7600842271574581174406) (lf 100617462112403) (lf 6375989279) (lf 3342675)) (node (lf 32437673631771) (lf 136902151184567) (lf 15772442795) (lf 105562780467216)) (node (lf 1400995) (lf 4228341791) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 92919001325703) (lf 16912449603) (lf 92919001325703) (lf 92919001325703)) (lf 91276186993368266130636814) (lf 12470404363979179180050) (lf 3195173)) (node (lf 12013707411) (lf 12416622771) (lf 57731273482279) (lf 3457383)) (node (lf 102814874558603) (lf 33539064487963) (lf 7584211051) (lf 102264782405656)) (node (lf 30239724199943) (lf 680003) (lf 113643749955258445145505848) (lf 16107462768))) (node (node (node (lf 95117487743115) (lf 16913186940) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688745) (lf 14295916693) (lf 3326259)) (node (lf 30238650327059) (lf 65424633258007) (lf 127558852591782) (lf 3391859)) (node (lf 12684861589) (lf 1548349) (lf 16175177961) (lf 100066027552796)) (node (lf 1384489) (lf 963883583378350214) (lf 1794235) (lf 133052584837166))) (node (node (node (lf 113809185431691) (lf 131957099724906) (lf 113809185431691) (lf 113809185431691)) (lf 106114751766673) (lf 1558297154224209946) (lf 3375425)) (node (lf 118209782210711) (lf 35737953558581) (lf 136905372803273) (lf 3473789)) (node (lf 2080612377) (lf 103916399599773) (lf 16309313715) (lf 100066161770526)) (node (lf 32438747504683) (lf 50033081278475) (lf 1056831) (lf 105565599039546)))) (node (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 1695945) (lf 3449251)) (node (lf 9731956873) (lf 133603213631667) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 50029725442059) (lf 106115288703129) (lf 68727060930667) (lf 119856431841296)) (node (lf 1384611) (lf 1581121) (lf 8121147507) (lf 12885426211))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 91277957943849737030778894) (lf 118211795902611) (lf 3211559)) (node (lf 12013756563) (lf 12685090997) (lf 108203214782563847118798918) (lf 3391851)) (node (lf 120407194820747) (lf 11584834534455803985946) (lf 7449960551) (lf 14362542104)) (node (lf 100617059377319) (lf 1736904) (lf 16712106168) (lf 16912769148))) (node (node (node (lf 25839664226315) (lf 133055537627226) (lf 25839664226315) (lf 25839664226315)) (lf 62126769446953) (lf 14430126278) (lf 3473719)) (node (lf 118207768879251) (lf 93696104730989123407757334) (lf 62129454243881) (lf 3178869)) (node (lf 2080595983) (lf 68723570860085) (lf 1990771) (lf 113260167282716)) (node (lf 7046832169) (lf 7047028807) (lf 70926889558077) (lf 105565330604086))) (node (node (node (lf 113810124972175) (lf 133057014022256) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 14698504347) (lf 3547567)) (node (lf 7896026202252887867526) (lf 66524816023607) (lf 1117020816129196200) (lf 3408255)) (node (lf 4362330137) (lf 106115557073053) (lf 2007157) (lf 113260301500446)) (node (lf 90067113590792198824411146) (lf 129206509461643) (lf 909407) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 61028197556239) (lf 8658067569)) (node (node (lf 96217938911367) (lf 138555109113976) (lf 96217938911367) (lf 96217938911367)) (lf 63225610018867) (lf 1794205) (lf 3359055)) (node (lf 101715094462601) (lf 66524816023593) (lf 13355938164705535475786) (lf 83572547584016)) (node (lf 4362280977) (lf 9298010295745849426076) (lf 68727597867093) (lf 128653464518686))) (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 1646737) (lf 3408159)) (node (lf 1812127763) (lf 8929061900174174208146) (lf 133056612294818) (lf 3162467)) (node (lf 50031738707987) (lf 7084382990303170461848) (lf 68727060930637) (lf 136349106503696)) (node (lf 1482925) (lf 106115490054320) (lf 7986798647) (lf 1753251))) (node (node (node (lf 10403045515) (lf 14631485530) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 1089990970819895442) (lf 3408175)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 128108608643239) (lf 3375473)) (node (lf 8043618171440365453450) (lf 12685107371) (lf 7449731119) (lf 133051108442136)) (node (lf 127005338427527) (lf 118211393167559) (lf 2072795) (lf 113261375242286))) (node (node (node (lf 43433863553039) (lf 16241279077) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 118211594469526) (lf 3440955)) (node (lf 118207768879239) (lf 100617327796375) (lf 66528037642281) (lf 3473785)) (node (lf 87421577519247) (lf 95507501207548606221221916) (lf 13651122103080490647602) (lf 128653330300956)) (node (lf 12416589993) (lf 1908937) (lf 1711438235534458940) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 113262583201856) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 12322920488879339913230) (lf 8657969217)) (node (lf 7600770206283894702214) (lf 92484965266054652776169490) (lf 138553096568988) (lf 3539279)) (node (lf 101165338640520) (lf 136901614297269) (lf 15906726115) (lf 95667175669776)) (node (lf 417827) (lf 4362592287) (lf 136905641320661) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 1728595) (lf 3522847)) (node (lf 5570453523) (lf 4094107701) (lf 958565) (lf 3359079)) (node (lf 102815008792731) (lf 9150449853405299277976) (lf 139104396091565) (lf 10939990040)) (node (lf 56628003282983) (lf 12953518256) (lf 113643749955258445950943320) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 16107880560) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 7852466261) (lf 3522863)) (node (lf 954862087519248530) (lf 65424767508519) (lf 127558852821158) (lf 3482023)) (node (lf 10537361557) (lf 12550824091) (lf 111225898279995991999184944) (lf 10469269532)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 1990843) (lf 126455514972206))) (node (node (node (lf 43433863667727) (lf 133056342933606) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 50033349713947) (lf 3309885)) (node (lf 118209782145171) (lf 101167352037526) (lf 132506789404841) (lf 3391869)) (node (lf 10671571086) (lf 106115557187741) (lf 16443662515) (lf 138548935098396)) (node (lf 15637881001) (lf 50033081294923) (lf 1056887) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 13893165199) (lf 3326211)) (node (lf 1187857) (lf 133602945179827) (lf 1859683) (lf 3359067)) (node (lf 50029859676187) (lf 101717107875993) (lf 129207851638955) (lf 9664225296)) (node (lf 1466531) (lf 4228309039) (lf 136905641074869) (lf 12215148598))) (node (node (node (lf 900812294115631238) (lf 14362984526) (lf 900812294115631238) (lf 900812294115631238)) (lf 91277957943850287122169894) (lf 12470512450370236071954) (lf 3309861)) (node (lf 10403111059) (lf 12685058227) (lf 65427989127239) (lf 3309929)) (node (lf 102815008776339) (lf 33539064422427) (lf 7584211047) (lf 105563317338136)) (node (lf 56628540203047) (lf 811075) (lf 136905641238713) (lf 16241279011))) (node (node (node (lf 85771571798154) (lf 126458467762266) (lf 85771571798154) (lf 85771571798154)) (lf 35737416622097) (lf 2007253) (lf 3359031)) (node (lf 30238650327047) (lf 65424633159703) (lf 127008761233574) (lf 3424627)) (node (lf 846763051944411276) (lf 35738222026805) (lf 16175177905) (lf 102265050841116)) (node (lf 3288670247) (lf 1035941177416278150) (lf 1135040162709586106) (lf 136351119769646))) (node (node (node (lf 87420906365063) (lf 133056611369066) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607917) (lf 12765570287405265141786) (lf 3408193)) (node (lf 118209782145159) (lf 66524279136309) (lf 136905372803241) (lf 3539325)) (node (lf 2080612369) (lf 139100906021021) (lf 16309182643) (lf 102265185058846)) (node (lf 58827831877675) (lf 58829979607051) (lf 974959) (lf 12482797626)))) (node (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 16174932169) (lf 3482023)) (node (lf 11879456911) (lf 133602945163411) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 50031738724379) (lf 136902151184565) (lf 62129722712141) (lf 126453501706256)) (node (lf 1417379) (lf 35738356228145) (lf 8121147495) (lf 12886237248))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 133605361377491) (lf 3326247)) (node (lf 14161240211) (lf 12416622741) (lf 108203214782563847118798886) (lf 3457387)) (node (lf 120409073901723) (lf 11584834533905444192282) (lf 7449960527) (lf 119856968712216)) (node (lf 127005338443943) (lf 1630279) (lf 16712007864) (lf 100067235512366))) (node (node (node (lf 25839664226311) (lf 136354072559706) (lf 25839664226311) (lf 25839664226311)) (lf 62125695639569) (lf 118211594469526) (lf 3506487)) (node (lf 87421443301511) (lf 93696104730988573316399126) (lf 66527500755017) (lf 3375481)) (node (lf 6375596059) (lf 68723570860077) (lf 64329148555347) (lf 14362574876)) (node (lf 7046897705) (lf 7047159881) (lf 68727329366077) (lf 12214362166))) (node (node (node (lf 113811198713999) (lf 136355548954736) (lf 113811198713999) (lf 113811198713999)) (lf 8855234388183685070992) (lf 1794203) (lf 3178821)) (node (lf 1253401) (lf 31339772715033) (lf 1117024664621220008) (lf 3441023)) (node (lf 4362330129) (lf 139101174472877) (lf 68727597867123) (lf 14362591262)) (node (lf 102816082665643) (lf 119860593516682) (lf 909375) (lf 12483076154))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a444c43f08b9 0x1c52445c25b04c2 0x222e445870f04b2 0x223629b85391075) (w 0x223e1d883b70979 0x22460c58191097d 0x154a449c59f0979 0x14ec3e748959116)) (q (w 0x15143e9489790da 0x1aba44bc8970a6e 0x1b9432448998df6 0x19d244ec6b31137) (w 0x187c373489f8df6 0x19ea450c6b50b62 0x1b94371467b8c46 0x1b8c37286ca9147))) (q (q (w 0x1332371c5b10aa6 0x1bec32248a58942 0xe341c587be914f 0x136c2cf85ae9153) (w 0x189437c86029157 0x22be37d86de915b 0x198a458c6fb0df1 0x38c0b846638df6)) (q (w 0x22d630f86b49167 0x22c436f48b78986 0x22ac29b86031163 0x227c32248ab8b3e) (w 0x227e45786568c8b 0x13fa450c8a1097d 0xf1c1de48af83ca 0x22ee37d86c69173)))) (q (q (q (w 0x188c31746f98df2 0x22fe104824e917b 0x1b1a460c1b7046d 0x1c0c30148c3914e) (w 0x180c31187048e07 0x8243bb462f8c5e 0x6ac17848c58ee6 0x232606f8170918f)) (q (w 0x1de2465c3930f85 0x1f6a466c7dd0732 0x212a467c3890716 0x14f443648d18b3e) (w 0x234442948d38a6a 0x214c2d087e291a3 0x167c2d087e891ab 0x1fc42d3887091af))) (q (q (w 0x136c44a48d791ae 0x23660fd8238912b 0x1f0246dc7730eee 0x1c7a46ec38d0712) (w 0x194246fc71b079a 0xa4431986518dd2 0x3d40b948e18336 0xf8c26484fc91c7)) (q (w 0x239e1ad83a291cb 0x239a2cdc2c10b35 0xe4c12c82370c8a 0x16241ae85e291d3) (w 0x139c2a748eb8c0a 0xf8423248ed84aa 0x23c645d86ae91df 0x19d2479c2b50541))))) (q (q (q (q (w 0x121441048f58cc6 0x71426748f79026 0x205c47dc4ed11f3 0x207c40d87c30fba) (w 0x23fe18e81a891fb 0x1f24480c0e302d9 0x38c3f149038ee6 0x20da482c16d01c2)) (q (w 0x5b40b780e3011a 0x2426046816e920f 0x1f82485c7a70025 0x4a486c7bf011a) (w 0x1efc3cb890f8102 0x1ef448787d89223 0x244e31286ec921f 0x1e3a48ac0e30215))) (q (q (w 0x1a2a48bc7790702 0x2466380868b8d9e 0x1a3248dc27b075d 0x2476326868d8d4a) (w 0x19da48fc61d0cb5 0x1dda490c6ef0de2 0x1bec34b49238722 0x249e310866a924b)) (q (w 0x189c494c6f10cc9 0x249e493869e9257 0x1bb23d4c7a90025 0x1ef4009492d924a) (w 0x24c63cf8012925f 0xe1a499c79b0025 0x24d61d583af043e 0x18e41dc86190d05)))) (q (q (q (w 0x24e620e83bc926f 0x1bfc301493b8912 0x24f624483bc8dff 0x23fa49fc2230759) (w 0x71412448ff8642 0x250e24888469283 0x8ec4a2c61f0c95 0x229c37646798cf2)) (q (w 0x252617982dc928f 0x50e0a2800d0285 0x51641b84950efd 0x252e09c813d0025) (w 0x242a4a6c6fb0cad 0x188c368494f81c6 0xe543bc49518aa6 0x1e5c00949538712))) (q (q (w 0x192c367870092ab 0x255e11d864b8c06 0x92a4acc6230c9d 0x98c1d6495b8402) (w 0x214a4afc37f12bb 0x258640887e305fa 0x1bba4b1c1c505e1 0x188431649658de2)) (q (w 0x25a6046817292cf 0x25ae1b582690351 0x1efa4b6c4830779 0x87c3ed879712d6) (w 0x25be041816e92d7 0x98c0d449718276 0x25d63de87d912e7 0x1f6c3cb836d11fd)))))) (q (q (q (q (q (w 0x25de046824a8f2f 0x23fc1cb82630f81 0x19323cdc79b0fb6 0x1886316823b0c42) (w 0x18b64ba82690fb1 0x6a23d3c7a70351 0x14ec44047bd8f7a 0xdfc1d648ff8c5a)) (q (w 0x1fcc1cb862c92eb 0x1dd42d0878c92f3 0x1e2429c877c92f7 0x14ec2a284e892fb) (w 0x66c30c863889d3 0x81c042824e8c33 0x25fe023824e8c73 0x5ba4c0c38b0ee9))) (q (q (w 0x4ec3e189838102 0x1fd43ee8931072e 0x261e06c816c930b 0x1fd44c28989826e) (w 0x25ce1348972930b 0x11824c5c3710755 0x20c498498d8882 0x20c04087c6931f)) (q (w 0x64c0cb82f09323 0x4ec09b87a89327 0x8241244995827e 0x263e4c7880e932f) (w 0x2344ccc3970f85 0x24324cdc80f0fba 0x266e4cd838d0716 0x4dc498838b12a9)))) (q (q (q (w 0x168440f499d8276 0x9c41d4499f8fba 0x268e49486589343 0x269e16f89a58676) (w 0x5b24d4c9130d0d 0x1bec34349ab8272 0x26be212893c935b 0x215234cc6f10d31)) (q (w 0x1e3a4d8c8530c0a 0x26bc3c449b38c0a 0x181440f49b58f1e 0xc9408849b78c12) (w 0x211421088809373 0x1fcc4d787ec9377 0x16362c685b8937b 0x26fe42784ed1095))) (q (q (w 0x8ec44dc89b0cb5 0xb140f581a89383 0x270e10f85bd0b7e 0xdfc4e2c2770759) (w 0x64c0cb82ea938f 0xeac1d789c31393 0x55406749c38626 0xbaa4e5c2c308b2)) (q (w 0x2c44e549cd856e 0x1f02058c111021e 0x1dda4e7c773072a 0x273e4e7839b0726) (w 0x27240e289cd12e5 0x2c605883aa92e7 0x124c42349c98626 0x14d43c349d18efe))))) (q (q (q (q (w 0x71426a49d38f12 0x275e0e2824e93ab 0x27663c285430ef9 0x276e3be853f0f0d) (w 0x27761ad83590edd 0x18e63bb86390025 0x277e3a983630fb1 0x27863bc838d0ee5)) (q (w 0x27841c7839b0f85 0x1e34249885e93c3 0x279626d84c093c7 0x210a4f3c7850f12) (w 0x154a4f4c78d092a 0x14dc26d89e711e2 0x4a4f3c7850f12 0x264c00947938f26))) (q (q (w 0x11640a780ce9327 0x150c42549eb8166 0x1e8c00949ed906e 0x1e2c24c87868f47) (w 0xae615c80ce93df 0x279e3c6859f13cd 0x2144f8c2070495 0x27d621e846093e7)) (q (w 0x13f20e7c193039d 0x21d24fbc55b07ce 0x21424fcc53d0a6e 0x187c36649fb8b46) (w 0x21d42a087d28d9b 0x14ec29a87d093fb 0x1bec35d49fd93fa 0xd840fd833c93ff)))) (q (q (q (w 0xcb40d283289403 0x68c0d3832a8653 0x280e3328338865b 0x1aea36bc6e50dad) (w 0x1bec36946bb9176 0x2816298855a8df7 0x1aec2844a0783de 0x2826076816c8d77)) (q (w 0x282e3f281b710ad 0x1962506c6fb0d8d 0x1b4a507c6d50de2 0x159c2f286d39226) (w 0x244e2f9828d06c2 0x16d2508c2bd070d 0x3b40094a138dbe 0x25943704a1581e6))) (q (q (w 0x26ae07689aa942f 0x184250cc89b05b1 0x143198a1b8dd2 0x15fc3c64a1d8336) (w 0x288637886d4943f 0x288e2b386fb0dbd 0x18042b38a0f05b5 0x2896068816c941f)) (q (w 0x4e4513c0eb02d9 0x1ac2515c90b1453 0x1e3a516c6d50de2 0x18440024a1f943e) (w 0xf841ec46118c26 0x28be098816e8c27 0x15a2518c9650d91 0x184c20d4a338afe))))))) (q (q (q (q (q (q (w 0x83a51ac3fb0c27 0x1bc43234a378432 0x1d2251dc6651473 0x73251ec2fb05fa) (w 0xe1c1d441cd8326 0x28fe0d181a504f6 0x290640481fb0fad 0xef2521c1b705b9)) (q (w 0xa3419f441f883e 0x6dc11e4a458c02 0x188e311866c948f 0x1292336c0f302e1) (w 0x198c37644a58332 0x292e04481709493 0xb62343c8bb0d0d 0xbf43bc48bb9346))) (q (q (w 0x293e146856a949b 0x291e30085fd148d 0x1afa36aca390da9 0x294e3348a518d9e) (w 0x295610d821f0495 0x74452bc1e10495 0x296e146833a94b3 0xcf252ec1fb0a15)) (q (w 0x1af2529c50b14a6 0x298632c8a5f8de2 0x8e2531c6230671 0x28e435e48c39186) (w 0x17f428682390d7b 0x1ba43484a398c02 0x299624189388d23 0x299e044808d0f25)))) (q (q (q (w 0x1c8a534c0891191 0x964535c7d304ae 0x222c5354a6d8456 0x29be28e85e694d7) (w 0x4a538c303103d 0x252c0b6498d931a 0x12443bc881301ea 0xf1c2324a73892a)) (q (w 0x29de017846494eb 0x154253cc02b1022 0x1e7c5394a7b8a3a 0x1aca539ca791022) (w 0x3d40b646b38dca 0xbb253ec8110dcb 0x2f453fc1cf03c6 0x3d4407898f011a))) (q (q (w 0x119c1e68a7d02e2 0x3d4539880f14f2 0x263c0b84a7d9022 0x29cc53c8a7d017e) (w 0x106a540c81101ea 0x10f41de4a83879a 0x2a040b9898f150b 0x204407a8a7514fa)) (q (w 0x29e6539880f14f2 0x120c53ec939101d 0x29e43bc84931026 0xd843ac4a7394e6) (w 0x2a06026816e94f3 0x74c0e881e10496 0x28544c7845d079a 0x2a1e202879f01da))))) (q (q (q (q (w 0x295a544c4611021 0x2a1c5444a8b809a 0x124c3bc881114e6 0x101453e84831026) (w 0xac017845e950f 0x22da543c811150e 0xb7c40b865d0932 0x117406883bf0792)) (q (w 0x18042fe85f908c2 0x29cc3ee88110356 0x20643fa828d12da 0x173440e85d10baa) (w 0x2a1c40784911026 0x280a543ca730fba 0x186e32c81f30c36 0x29f2501c479150d))) (q (q (w 0x280e50188130922 0x263e4078089131d 0x74c0e88a8b02e5 0xbc1e6845b1262) (w 0x203c3bc898f0836 0x10f440984910926 0x20443cf8a030872 0x104c22dca8714e6)) (q (w 0xbc4a5816a9407 0x29640e9416b8f3e 0x15fc2dc881e83a7 0xf244b6494b8afa) (w 0x285402881d314b3 0x12443bc881302d6 0x1e7c501880f092a 0xbc22d8a731022)))) (q (q (q (w 0xbc025898c82d7 0x12443bc8813142a 0x1064025880f092a 0x116c408879f02d6) (w 0x2636220845c82d7 0x119a501c16b1022 0x1de450a8a87950a 0x5ac50188130926)) (q (w 0x1e7c22d804b0026 0x285453a4a8b9022 0x11b424983ff0ef2 0x2a3622d88110f3e) (w 0x2a2c546898d1025 0x12c009816b1022 0x5ca4c6c79f08b6 0x10f422f4a8b8272))) (q (q (w 0x2a2c409849114fa 0x26340b58811142a 0x204a21ec79f0026 0x10f43bc84931406) (w 0x117221ec79f0026 0x5ac24888130902 0x203a240c81108b6 0xa02501c481083a)) (q (w 0x16f41258327034e 0x13340f284ff0396 0x38c21d8453094e 0x1de40e9817308ba) (w 0x108421188130926 0x10141fe83fb14fa 0x5ac53988110f3e 0x280c0278051131a)))))) (q (q (q (q (q (w 0x1204407845b087a 0xc9e232881083a7 0x5ae0e9802b02d6 0x8dc25f85030a9d) (w 0x10f6233881083a7 0x116e16e889b046d 0xef2240c1a3065d 0xb042cc450388a2)) (q (w 0x5b244dc5b90b7e 0x5c24c6c2f1017a 0x203c3bc8a03882e 0x120c40984910926) (w 0xc9e19383e1077a 0xb6a539c13d02dd 0x126448949a39346 0x17442ea88190fea))) (q (q (w 0x23dc40e894b0bf2 0x1734243875908da 0x11741f183c9102e 0x1de407a87dd08f2) (w 0xef4532880f092a 0x1a2247bc3270906 0x16e2332c6650de2 0x153c2f084d90afa)) (q (w 0x17f42f986c70dda 0xbcc26c85be9227 0x195c35782dd0982 0x17f42fc89130c4a) (w 0x1ad40e946af8c02 0x187430f86c70c92 0x195c32d865d0c4a 0x17cc18184db05ba)))) (q (q (q (w 0x6dc30085fd0bf2 0x16f40f784fa83a7 0x13c0b7461d8b72 0x285432bc41b0c3f) (w 0x1de4076898f0f3e 0x124440783270926 0x130232dc8f71026 0x17e42f9855311e2)) (q (w 0x147435746b58bfa 0x13642dc85931042 0x1abe19380d10d6a 0x79c489c1eb0b7d) (w 0x93412782010502 0x222c0db86ae9297 0x206c0b5894b0f86 0x74e12d81d28d5f))) (q (q (w 0x74c3e18a81049d 0x3440b586af103e 0x124c3bc898f064e 0x108c38a8a7d0e6e) (w 0x124440784211036 0x252e105824e8d5f 0x207c540c4570b71 0x6dc35a84d909b6)) (q (w 0x20644a587c31116 0xefc1e688170d5e 0x108c210881b0cb6 0x38c4c787dd14fa) (w 0x1de407a8a1501da 0x204c2488493101e 0xc9c0b5879f11ee 0x89c49f416b9022))))) (q (q (q (q (w 0x23420d43278a66 0x193e4a8864e8cb7 0x2f4357ca7f05e1 0x4a35ac0eb02da) (w 0x9441d7472f8e5e 0x23de20e85028f3f 0x17e4522828d1345 0xaf41d6493f8c02)) (q (w 0x9fc4d1c3af12a3 0x179a50ac1a5034e 0x18963128a458dda 0xee40028a1b0cfd) (w 0xa8415b83aa8cff 0xa2c50e4a1b91e6 0x124442f4a7d850a 0xdbc2474a7f9086))) (q (q (w 0x11442304a8b86e2 0x6760ce8012951b 0x2a3e3d484910f45 0x79c1954a91817e) (w 0xef2549c3ad0756 0x1c40b74a95884a 0x1f9424887e0952f 0x1cec248873e9533)) (q (w 0x2a7614e82f09537 0x5c254fc943106d 0x2a8e0b78aa1816e 0xeaa552c4270779) (w 0x24dc0cd4aa78622 0xebc10f83aa926f 0x2aa40f5827e9553 0x1d7a555c3af0b76)))) (q (q (q (w 0x29ba556c847023e 0x20c0b84aaf8be6 0x2ace26584a49563 0x16ca55ac29505d9) (w 0x15fc458c6031162 0x1a6437e4ab78b3a 0x19fa55cc60308e2 0x13521f7c3ef07ea)) (q (w 0x1a5a1fac3e707c2 0x156a312c4710c4a 0x1474283467f84f6 0xf9401c46978a6a) (w 0x11d2011c1ed0046 0x1a721f2c3f3022e 0x1caa35fc6bf0d9e 0x119a367c70702ee))) (q (q (w 0x295c1274abb879a 0x159435286d894af 0x4bc0b74abd8d3e 0x5a60388168957f) (w 0xeaa560c279075d 0x1bf43014ac38702 0x2b1e1b783aa958b 0x1bbe37786f10df9)) (q (w 0x1bf62f086f18c06 0x1efa341c6830771 0x3d40b84ac98732 0x2b3607487309597) (w 0x1c12490c9210bcd 0x180c19f8acf8c46 0x2b4e52485e695a3 0x1c14330c67d0cc1)))))))) (q (q (q (q (q (q (q (w 0x118233ec60305b6 0x178a56ac45d005a 0xcea377c6030dde 0xbcc1d74ad786c2) (w 0x2b6e33082de95b3 0x2b7656a83d708b9 0x1f2256fc3bf08b9 0xac0e74ae188c2)) (q (w 0x1efa571c2eb05da 0x2b964e78399053a 0x180a573c43b0f91 0x136c44946f98df2) (w 0x2ba60f382ee9127 0x16fa575c31105d5 0x2bb627984cf03c6 0x1782577c1c1099d))) (q (q (w 0x2bce2a68af19462 0x22be26688af09ad 0x11ca57ac4ed0b71 0x49419f4af7815e) (w 0x2bee0f284fa95f3 0x11d257ec0650ee5 0x1a041dc4aff824a 0x1a060c187c28773)) (q (w 0x180a34fc6a50d3d 0x2b743e446a5959e 0x2b965728772959f 0xcea580c3910f81) (w 0x2b243b94b038d4a 0x2c161aa83a89593 0x1172583c2510aa5 0x2c2e3e48b09879a)))) (q (q (q (w 0x5c2586c1ab097d 0x2c460b68b0f808e 0x102c48cc9190c05 0x2c5618a85bc9627) (w 0x128a15cc0b50571 0x65c15344a38332 0x72e0c981ca854f 0xa92253c199094d)) (q (w 0x65410642a5832e 0x83e0ca820e841b 0xa8a0e8c19303a1 0x65c15042a3832e) (w 0x23ce0cb88f28543 0x299a535c39d14d5 0x65451b4a678106 0x13ae25584ea946f))) (q (q (w 0xa422c5c4af0b15 0x63c1474291831e 0x10d61da8434851f 0x7f221bc3b5086d) (w 0x62c0dd41fd831a 0xf161d883c48377 0x126a24ec1910939 0x64424f449b8322)) (q (w 0x1e5e1898796893f 0x27d2274c4ab09d1 0x2044a54b1781ba 0x23b630588ec9633) (w 0x1e6a473c38911cd 0x65c50d479b8626 0x23860c788e09437 0x283a4b9c3a512e5))))) (q (q (q (q (w 0x273c46d4a0f8b4a 0x225629b889491b7 0x2332474c60f11d1 0x1dc431c4985930a) (w 0x269e1c889a68c73 0x1e121f7c3b307dd 0x185400249e793ce 0x1630b80048c2b)) (q (w 0x66a30bc6330335 0x18dc0cd46338c6a 0x18d638286028337 0x1a9a301c7010c05) (w 0x1ba431d46378dd2 0x190637486408c77 0x1aa2319c6eb0c65 0x1a8c34946a78d8a))) (q (q (w 0x185635186148d27 0x18fa1dcc6a30771 0x19cc32a463f8ce6 0x19c633986708cab) (w 0x4a002c6730009 0x68400941938326 0x6660cc80128343 0x4a0cac1950025)) (q (w 0x67c0094197832e 0x19ce3d08012833f 0x4a351c7ab0025 0x1ebc00946a98ee2) (w 0x1ba63dc80128d8b 0x4a375c7b50025 0x1eec00947018ea2 0x1d463d880128e0b)))) (q (q (q (w 0x6a2009c70d0025 0x3c0d4400b8016 0x4600881a8801f 0x126a0d4c3b70939) (w 0xedc24f449b876e 0x6a625481a8893b 0x127224dc4a90935 0x794472449d8952)) (q (w 0x1c3629d88ec893f 0x28023b8c60911cd 0x182c44a47a18726 0x1ebe29d88e88f57) (w 0x1a223d8c02702e1 0xc543df47b58d32 0x2b5a3dcc3910f86 0x3d43df47bb823e))) (q (q (w 0x2b94472c391112b 0x23a621087d291cf 0x198c56286ed155e 0x47c1b0833b1252) (w 0x167c29e848b0ea6 0x172c3e887cf0fae 0xb8c47948ed8506 0x239c47685bd1403)) (q (w 0x1f242308add0172 0x1f642bd87cb077a 0x128c2e787c10b86 0x2e457048e78b96) (w 0x1f0c2de831511e6 0x239c30286090fae 0x15ec2e185cf0fb2 0xef422b85cb0946)))))) (q (q (q (q (q (w 0x239e2e683bd15ce 0x23b6007800b032d 0x137e26f84e1126d 0x2abe00480bb0d5d) (w 0x154256bc8ad0ce9 0x198416d4ae18df2 0x2c6e089816e95cb 0x2c6c3b94b1d80b6)) (q (w 0x10341f2847500b6 0x180c381868b0d3e 0x1f1a58fc3f30a7e 0xefc2054b219612) (w 0x1a7434587c908ba 0x11443a9811f08ea 0xfcc29f87c10916 0x2c9649684749647))) (q (q (w 0x2c9e1b0811f0bce 0x2bd2594c3bf115d 0x22543b94b2b8b1e 0x2cb61be83ac912b) (w 0x172c3e88b230f8d 0x17343e585cf077a 0x2c8c2288b0a9647 0x2c82585c3bd11ce)) (q (w 0x2b9c590c7c90922 0x239c2e687cb1616 0x1a6456248e7877a 0x6a400286ac95cf) (w 0x2c8e51885e29617 0x5f43b94b2f8aa2 0x4400587929663 0x240a34b33801e)))) (q (q (q (w 0x2cde0c08730966b 0x2c1259cc17b0ee5 0x14745704b3b85e6 0x2cf61aa83ac95c3) (w 0x25942f24b3f84a2 0x1841e1840e9683 0x10cc1f740618a86 0x2d164b286b09687)) (q (w 0x102a496c92d08e5 0x14741f985e11352 0x2c843e549a98a72 0x2d1e17983aa9643) (w 0x2d2618f83231665 0x1f0c56cc25115b1 0x228c46e85530b62 0x1bd437988ad0d9a))) (q (q (w 0x1f041b085e50dda 0x2bcc28e87d10ba6 0x16743e7889709b6 0x26a25a5c7d30afe) (w 0x15fc3e884a71652 0x2ca63e987d50fae 0xd8408f892d0bc9 0x239647289ce969b)) (q (w 0xd842f286ed115a 0x14e459485d30f82 0x1f2458484610f8e 0x1f5c2bf859d1696) (w 0x2ca63e988e70faa 0x14743e885d30f81 0x2d2e2f285e106c2 0x1cc43df83030b61))))) (q (q (q (q (w 0x1f3c07180f509b6 0x124c59084610ee6 0x1bcc4518b290f92 0x1d4c22887d31696) (w 0x167424187cb0916 0x239c3ea87d70afe 0x2ca61de84890fb2 0x1f245a5c42115b9)) (q (w 0x2ca41de8451169f 0x239647287c096a3 0x101c14681651129 0x11d447288ad0f76) (w 0x1bb445e8623124a 0xd8408f85e50dee 0x3442bf859d0f82 0x11d40a685e4880f))) (q (q (w 0x102c344869912ca 0x174c3e8853f07e6 0x11843e383bf080e 0x2d443e48b0908ba) (w 0x1f2c245875308a2 0x1f543eb857f0906 0xef424487d911ce 0x101c5908b4e880f)) (q (w 0xef424184511652 0x1f0446e87b8880f 0x1eec2b084728f73 0x24a434c88958bca) (w 0xd844568ac50dda 0x1a0439848e5823e 0x16943df831b062a 0x1a063e087b911ca)))) (q (q (q (w 0x14e42a686870815 0x174c3e8851d07e6 0x2c243e385390d02 0x239c3ea87d30c3a) (w 0x16e426c85bd0ea6 0x2d2a340c45d077e 0x11443e4868115ea 0x1f2c24584890fb2)) (q (w 0xef422b84070906 0x2b3c210861c8d03 0x115c20386811642 0x101e1de848308a2) (w 0x1a0607880eb0f25 0x1ada472c0270325 0x1dc0b846b78772 0x2ca607881709643))) (q (q (w 0x24da589c3f31625 0xeba5a5c5290a4e 0x16b617985ad160e 0xebc1d5821f04fd) (w 0x1b7c2d685b4960f 0x16b636f85af0d8e 0xeaa512c1131449 0x2d462f18b4f86aa)) (q (w 0x9dc5a9c36d0759 0x2d5e37c854c96ab 0x22525acc42f08c1 0x45c2394895823e) (w 0x111c0608aae96b7 0x2d7636b869a955f 0xeaa55ecabd08e1 0x9441d64b5f8626))))))) (q (q (q (q (q (q (w 0x2d8e1df846696c3 0xebc10f81e904fd 0x2d964e483130756 0xefc5b3c42f08b9) (w 0x14fc1f98ab896d3 0x2dae07184609573 0x139c2a981db0b61 0x2db628e85e083b7)) (q (w 0x111a5b7c3810759 0x2dc6232845d0176 0x9f41d64b738792 0x2dde24d856696eb) (w 0x156a5bcc3c90999 0x38c2324b7b87ce 0x6c0568b0a96fb 0x11d42388507007a))) (q (q (w 0xf2422e401b881a 0x2db62bf8b6c9617 0x2dfe26b83e3099d 0xef25c0c3d308c9) (w 0x2f41764b838796 0x229428e87d0970b 0x1eac44587cf0aa2 0x239c21383e707c2)) (q (w 0xc1c12e83a2970f 0x17942c485871696 0x2a543e9425d8bce 0x179437688ad0a72) (w 0x1f0c241848713be 0x1f643ea857f0b3a 0xf845b849df8fae 0x10942034b898776)))) (q (q (q (w 0x2dce1dd8b729717 0x277c5c6cb89080d 0x2b343df49df8f92 0x1c3c45685a1030e) (w 0x2e1c21388ef0d8e 0x1f4c29c88e70f86 0x277c47387d7084a 0x15924efc7d90f92)) (q (w 0x136c22586ad0936 0x154c55b8b4b0c32 0xeac12882f303b6 0x228c36b857f075a) (w 0x167430186cd0dfe 0x121c3a983650a52 0x277c3c887c50f9a 0x2db42f0840707b6))) (q (q (w 0x2b144b285e506aa 0x16745c587d30a72 0x1f643ea87d70afe 0xd963e484071712) (w 0xfbc2d684690e61 0x1f3409281271206 0xfbe08985390f22 0xfbc3e08a8b0759)) (q (w 0x11c4030855304a2 0x1a6434686cd08e6 0x2b143818603115a 0x1f2c29c859f09b6) (w 0x3d457e840c80c3 0x168434e87bf0d16 0x1f441f98ab908e2 0x1f2c03087cf114a))))) (q (q (q (q (w 0x1c3c22e842f087e 0x109c1f088ef0a72 0x1f5c21287d307ce 0x239c1ed83bb13be) (w 0x1f221b2c7c906ca 0xd9449e84851712 0x1f245b3806087df 0x1f4445287cf0f56)) (q (w 0x109c1f08b1f0e1e 0xf6c1dd87d707ce 0x12143e5848d0ea6 0x1b341b283ef11ce) (w 0x2e2c3e985390c06 0xd9614e82ea80c3 0x3d43878b390e61 0xf24232842701d2))) (q (q (w 0x16843e487cf0f7e 0x239c3eb80610b3e 0x9f41d7406187de 0x16b60798b8087df) (w 0xea23d5c3e31135 0xbc0e54903862a 0xa9a4efc4cf099a 0x2a2e17882ef056a)) (q (w 0x2de2566c0f10392 0x3dc5c04afd89e2 0x2ce619283ae963f 0x2bd45b3c4571135) (w 0x13d444d4b7989da 0xc941d54b878776 0x2e3e19285be9717 0x2e461dd83e71135)))) (q (q (q (w 0x7f25c9c061080e 0x2e4a320c6170c82 0x15925c9c7cb090a 0xbc25cac6ff0dae) (w 0xb142cc4b978536 0x2e6e1dd84069733 0x2e7627d81a50b31 0x1f245c9846d1719)) (q (w 0x2d0e2188b42971b 0xeba5c9c5cb1719 0x2bb44ef4b9f862a 0x2e862e18b8c95db) (w 0x1f425d1c42f15b9 0xf9c4734b939726 0xdb41d44ba5971a 0x2bf62508afc974f))) (q (q (w 0x1cc423280f51661 0x1efc18a87c30636 0x239c57e87cf0b4e 0x1845c688e707c2) (w 0x2bf603085bf0f92 0x26b449289ff0035 0x2bcc2f084b70dda 0x1f4428e83f31352)) (q (w 0x15743c887c515fa 0x16e42be85390fb2 0x1f2c0308b8d174a 0x178428e8b928037) (w 0x14e400d88ad0dda 0x1845d285b90afa 0xf84444401b8fb2 0x2e343e488e700c3)))))) (q (q (q (q (q (w 0x10943e9401b8036 0x2e845c688e70036 0x12de1b088948037 0x13323c8c57d0b75) (w 0x165c2de4895879a 0x2bce22983bc9353 0xf1e1dd83c716e1 0x12fa57ec57f0bc9)) (q (w 0x1182270c4e10366 0x15ea598c44301de 0x110c2304b8d85c6 0xa8615b82a09727) (w 0xeb25d0c2c50755 0xfb420d4ba5844e 0x2eae277867e9753 0x106a5d6c4ed1129))) (q (q (w 0x2ec5844baf87a2 0x2aea5d8c3cd08ca 0x72a5d9c0bf016e 0x10045d74bb583c2) (w 0x249e493833c975f 0x1a0a5dbc28305d5 0x2e6c49c46558caa 0x16f200dc01b0f8e)) (q (w 0x115c1de4bb98b2a 0x13b42288ace9777 0x109430287d7152a 0x6c3ec86070fa6) (w 0x181454087d6959f 0x1f4c54a8acf0036 0x2a0600d87d90c0e 0x182c3eb85e90b71)))) (q (q (q (w 0x1f4c49e83e70036 0x1a343604acf9502 0x2a044d78ace977b 0x2b3e311833c9503) (w 0x2a043ec860711d1 0x6e540893b0036 0x23a613b8ba50ab5 0x16f41d584571731)) (q (w 0x17fc2fa8b2e9503 0x2efe0708170965f 0x2f062c485871695 0x64a5e1c11f08e5) (w 0x11925e2c02b0176 0x4ac4aa4bc7879e 0x1fc25e5c0471793 0x940b64bcd8612))) (q (q (w 0x2f460268194979f 0x93256bcad70ee1 0xd842f34bd384de 0x13942738b4a97ab) (w 0x29ee29a8a7a97af 0xef25e4c12d1791 0x168c4564bd98916 0x44007895497b7)) (q (w 0x2f7e2bf856497bb 0x2ed601382431769 0x2f725f0c4431575 0x2f8e1908bdd8016) (w 0x9325f2c17f0ee9 0xde41d64be780f2 0xebc4a8832a97d3 0x2fae139824a92a3))))) (q (q (q (q (w 0x5ca5f6c2670495 0x106a5f7c13901b2 0x7441274bf1810a 0x28dc1274bf394ae) (w 0x6fc2674a37849a 0x1c445f287dc97eb 0x4ec09b895497cb 0x2fe619083ae97ef)) (q (w 0xde45fdc31d0755 0x2ffe13a8b2c97fb 0x2f72600c3790755 0x1192601c37d06f2) (w 0x6043884c058052 0x30260df8248980f 0x302e1b6836b17b9 0x2f8a606c11f0f41))) (q (q (w 0x29245374be3863a 0x16e2607c3610f42 0xa342b34b6796ce 0x226c5ce861c9823) (w 0x2e7651685649137 0x2f142324c138986 0x940cb4bc588ba 0x99c4fb4c158172)) (q (w 0x159a60cc1a3182f 0x15f42de4a2d945a 0x30760d5824e9837 0x230a327c64f0475) (w 0x65a461ca7b03f6 0x68c1074c1f8172 0x13451b8bf303a2 0x228c2d84c2197e6)))) (q (q (q (w 0x30960e282ee9847 0x309e0ca8193049d 0x195a614c0f3178d 0x3b43d446578106) (w 0x7940e54c2b81e6 0xeb2616c4cd09ae 0xc9c29685571422 0x30c651d833c985f)) (q (w 0x17e42fe860108b5 0x2ca60448b2888b7 0xce245dc8bb0675 0x30ce11c8a3b9476) (w 0xbc4177830b054d 0x1af635e850a986b 0x30de39e80ed0e5d 0xef261cc3cd09ad))) (q (q (w 0x6ac1fa4c3b8792 0x78c15382ec987b 0x30fe54581cf034a 0x17cc606836115a5) (w 0x310e24c85649883 0x153a622c25b0e25 0x16f426c857d1646 0x28842b44c478b7e)) (q (w 0x312e4ac82369893 0x1192626c28d05b1 0x191411b4c4f879a 0xedc2548a1c98a3) (w 0x31561f1846498a7 0x315e33a894d05b1 0x1ac262cc1b70935 0x316e261850d14be))))))))) (q (q (q (q (q (q (q (q (w 0x2a2a62ec2f30b79 0x135a61fcc3f004e 0x30ca62fc0270052 0x15aa619c5fd0c02) (w 0x3ac4854c619442 0x3407e4c6381e2 0x318c0b94c65800e 0xce40d58bb698cf)) (q (w 0x31a64ac8623046e 0xbbc17580f1183d 0x285e50b85e298d7 0xce2636c4ed099d) (w 0x31be1c8828506ba 0x1002638c48b1271 0x318c4e845138a26 0x310e2fc8c4298e7))) (q (q (w 0x16f263ac51d0bc5 0xf6263bc93908ae 0x195c0268c6513ae 0xf660b78171000e) (w 0x1c2a63cc4990acd 0x1c6263dc06700de 0x31ee63d877d00c6 0x266645489990fb9)) (q (w 0x31f61cd83970ee9 0x18d263fc60f1101 0x32061ad8a6394c6 0x1a2c2a984b90815) (w 0x18042ff85f50d9a 0x7f430a86429907 0x1c94137881c83fb 0x3c00586e88c87)))) (q (q (q (w 0x9a4131800a990b 0x9a413188ec990f 0x92410d820e9913 0x1e5c4ae8be29917) (w 0x32361898399072a 0x3c00581950491 0x323e007800b0326 0x24ca648c321063a)) (q (w 0x922649c00f0016 0x32445994c958326 0xc4c5ee8011072e 0x1ea2648c31d0642) (w 0xe444994c978baa 0x37c04089111933 0x326e115816d02de 0x37c64ec08702e1))) (q (q (w 0x326664c8954993f 0x32863fe83910fc9 0x326c64f813d1931 0x248e49187749937) (w 0x326c651c139130d 0x326e1898c8d1246 0x1efa580c3971601 0xc4c58087970726)) (q (w 0x11d43da840c994b 0x32a630085ff194f 0x146455984670fc5 0xfb41f987eb0b96) (w 0x92c02d82271952 0x2fc124811f0436 0x244448680d902da 0x8ac1be87970eaa))))) (q (q (q (q (w 0xc4c10d8c9f0496 0x24361d6836d194a 0x1fea655c3f31951 0x172c28c8ab308ce) (w 0x32a41f683f31006 0x5b408980bf0492 0x32641c880d90ff2 0x16c0468081121a)) (q (w 0x248c6508c9f0496 0x89c6528c8d1936 0xeb4189836d0436 0x24360088c8e88cf) (w 0x2392233c4671921 0x23961258249008e 0x302c1b683971665 0xe641ca87da9567))) (q (q (w 0x323e0088c92991b 0xe4c5f182630f7d 0xd4a648c3130722 0x5bc1208081032e) (w 0x1e8a64dc989193e 0x1d4402d808d1956 0x44c4ca85d3184e 0x262464d8c9f0276)) (q (w 0x3c00886a89937 0x2f741cc8c9b190e 0xc8418e831304c6 0x119c648879b074a) (w 0x2b2663e8ac89937 0xa961a985cf0549 0x16c5338cab0f8d 0x37c2e981710fa2)))) (q (q (q (w 0x4fc09d87cb0f26 0x262456482a50226 0x31f65648b330432 0x136c24c8c83097d) (w 0x1bd43f483f31132 0x2db462f87e10dda 0x1fac3f784a70112 0x174c2e7817112f2)) (q (w 0x17fc2fd85f50b92 0x2fdc3f280df04a2 0x1fb44c482a5027e 0x2f8c3f8821916aa) (w 0x326c5648c7d072e 0x119c1d28c910f36 0xc84192831d0626 0x1e6e646892288cf))) (q (q (w 0x2336466838f1301 0x111a4c0c4610efd 0x320e23d8c7d88a2 0x3246005800f0d51) (w 0x317c3c284db0dc5 0x1b8e2ff85fb0bea 0xfcc53d86870819 0x1b8c31c877d1937)) (q (w 0x1e24170824f00b6 0x324410c826706a6 0xbcc30085ff0bea 0x174c253878704a2) (w 0x1e3c2bf85d50f02 0x1ddc2e7878b0b92 0xa6c10c83528c73 0x18e63bb86390022)))))) (q (q (q (q (q (w 0x93a648c0111921 0x4d435481c30dc6 0x1e2c2bf81850e9a 0x174c2e7878f094e) (w 0x6143a646e38b92 0x1c2c3c486e30266 0x87c13282670c72 0x1ddc17982510432)) (q (w 0x260231ccc910f1a 0x7fc1a986e3817e 0x287c45049819922 0x174c2e7878b13de) (w 0x1e342ff85fb0bea 0xfcc5928a6e9143 0x2282592c6010bea 0x1e140d5878d09b6))) (q (q (w 0x32440ff8249038a 0xd4c37188e4994b 0x32943c489f7044e 0x71417282e10b92) (w 0x7fc17986390492 0x16c231cc7771922 0x27bc50f86e39446 0x17d4141829d0f16)) (q (w 0x16c2511c78d0bf6 0x285e2fd85f5142e 0x27844a986390ef1 0x233418b831b061a) (w 0x44498463988ce 0x7fc103800b194b 0x2c0078ca49957 0x32b613388e4994b)))) (q (q (q (w 0x254c657c5c90fe9 0x32c62338639071e 0x32ce0e180e505e1 0x205c37984db1845) (w 0x11c12781c50bc2 0x17d41a78cb31262 0x173c40e857f0bf6 0x1bce2e988190a3a)) (q (w 0x18042ff85f51935 0x22c04289309847 0x94402d8c23101e 0xd4c1708249049e) (w 0xc6c40f82f30de6 0xc3418b89e11956 0x20646588821119a 0x1fd42ea88130ba6))) (q (q (w 0x18e41c7846712a6 0x92417083528de7 0x1bcc40d8267195a 0x27844a987f51956) (w 0xc5c31c838f194a 0x1bce23388cd061a 0x226426183bf0879 0x10f61c785ff0bf6)) (q (w 0x178440d851b182d 0x126421e86ed16da 0x6ac0e2857f102e 0x2fc1788819103a) (w 0xa6c1a985d30b9e 0x207c2fa86f301b6 0x254c3fa8cab0636 0xc3418b8ca513c2))))) (q (q (q (q (w 0x119c6588821119a 0x285a21ec639071e 0x206c379c51d09b6 0x7142bf881713ee) (w 0x173c1248819103a 0x87c113881f0ba6 0x32c4410843d06aa 0xe3c3fa8cab194a)) (q (w 0xc3418d83170c72 0xbcc4a989e1119a 0x21c498443d88ce 0x305e1a382488c73) (w 0x308c64dc5d51025 0x99c02d899b1036 0x32ac124824f04a2 0xe443fa8999194a))) (q (q (w 0x26240ca499b8fba 0x9241268207010e 0xe443fa8999087a 0x32c623381e70fba) (w 0x32d606c813702e5 0x81c0d088c90879 0x10f4658899b049e 0x26643ee83910fea)) (q (w 0x21c0d048c988ce 0x26644648cb78102 0x119c21e8cb11336 0x1f741c887f51312) (w 0x5b2464c467087a 0x232421e899b81c2 0x32c405e82f09963 0x32c6464843d01c2)))) (q (q (q (w 0xbc231cc0810c71 0x2d7423a4cb981c2 0x15fc24c83f30ace 0x2a7409f881d1026) (w 0x18e43e183930fea 0x44c30085fb131e 0x263c5df843c931f 0x38418d881f1336)) (q (w 0x32e41418467087a 0x205c21e88c91962 0x2fc31c48c988ce 0x1f0c4c7c16d02e2) (w 0x15ec2e787f50726 0x15f421e80e105c2 0x2d76233857f103a 0xe44658c5cf0fe9))) (q (q (w 0x15fc40e8b5d0fba 0x232428084a308ce 0x266464f81d096bb 0x78c233843d1973) (w 0x17ec55e4cbb9192 0x10bc5b54cbd8c02 0x205c24c8811197a 0xdc0854cbd87e6)) (q (w 0x15ec059859b0776 0x5c44c7863900f6 0xe4c3e181c302da 0x32f440e85cf0fea) (w 0x10f407085a903c6 0x2d744648cbb05c2 0x176423385010946 0x292c04681ce8b37))))))) (q (q (q (q (q (q (w 0x3842cd880f02e2 0x232465d81e3087a 0x70c3e1459b88ce 0x4f43fa89310726) (w 0x3845f78173027e 0x73c651863896bb 0x166c4098b5d004e 0x78c233843d1976)) (q (w 0xc6c65c459b9192 0x23240f1859b103e 0x24c22cdc467087a 0x2612464c1370276) (w 0x26643ee81c70722 0x23241c987f496bb 0x2fbe0e281c90f86 0x71c1c888c90fe9))) (q (q (w 0x2fbe5f789990fba 0x266c2338b5d0b35 0x166c21e846717de 0x232e46587f496bb) (w 0x5b25f7cb7f07a9 0x129c26b80291192 0x166c5ae8501153a 0x26122cdc467087a)) (q (w 0x1fd42cd8999010e 0x18e22cdc467087a 0xe4c3ee87c3131a 0x10f45ae859b0722) (w 0x18e44cc459b88ce 0x119c2cd80e101b2 0x81c3fa459b887a 0x1f74498824f0722)))) (q (q (q (w 0x38406f80d91332 0x119c5ae859b02e2 0x174c40c459b887a 0xe4c3fa859b130b) (w 0x10f254ec4670f86 0x5c421e4b5d82da 0x18e405f8a889973 0x10f454e8b5d1972)) (q (w 0x174c3fa4a9d88ce 0x2a7407087dd0722 0x10f4233859b1032 0x79c0f182488b37) (w 0x32e61df84d6953b 0x204265dc8b70d39 0x10f4070898f16d6 0x1fd423383930f86))) (q (q (w 0x119c2cd88210b92 0x32fe2288444997b 0x32f43ee8391195d 0x119e233859b1042) (w 0x5ba297c52f1831 0x38406f80d91222 0xe2c1c6843d16ba 0x78c123459b88ce)) (q (w 0x327c5fb4b5d83ce 0xe2421e88a90fb6 0x22a62cd84670716 0x1fea65ec43d177e) (w 0x10f445480e108c2 0x4dc05f84670712 0x2040cf843d0b36 0x32f621e8cbd010e))))) (q (q (q (q (w 0x1e4c03b81850e1d 0x4bc3a981370276 0xe342cd843d11ba 0x3840b88cbd08ce) (w 0x264a65ec43d1152 0x3845df8cc1810e 0xc5c0088c930276 0xe2465e8b33061a)) (q (w 0xc342cd8467071a 0xc5e21e88a9062e 0xd2c0ca87b105e1 0x119e21f81468697) (w 0x264c2cdc0bf08c1 0x23744654bbf81ea 0x3d45878bbe9197 0x2efe62a84fc961f))) (q (q (w 0x2c3e07a8b0f02d9 0xcbc0e182b505e1 0x93262ac3171196 0x79c0f188cb010e) (w 0x15dc2304cbd8622 0x315400482f1186a 0x1ec407a8b0f197a 0x232a2bbcb0f01ea)) (q (w 0x2c3c2bb8315193a 0xe443ee457781ea 0x32623d8c8cf0fea 0x5c4587c0870102) (w 0xe445ee4c358aee 0x3cc61a4c559926 0x98c12382011932 0xc7c1918b0f18aa)))) (q (q (q (w 0xeb261ac5770f62 0x1ec41318c938436 0x4413182490aee 0x1ec418f8323186a) (w 0x6043aa4c358aee 0x2f2e388816d1796 0x24076824b00f6 0x2c3c1254cbd8722)) (q (w 0x98c18b8733197a 0xc7c191839117ba 0x98c64985770f62 0xc7c191839117ba) (w 0x1d5a65ec5770f62 0x33161be8cc38302 0x2c3c1d687130022 0x2ed63d88bb500f6))) (q (q (w 0x315464c826312b5 0x2ed40b880ed0056 0xc5c61a8cbd0e6a 0x15dc3d8831f0646) (w 0x1ee41c987da976b 0x1ee62bb8bb51602 0x92c1378c070ea9 0x3cc5e48c99009a)) (q (w 0x1ec40b8816f01da 0xe4c3df83170e66 0x156a5dac3910aee 0x3b45e5452b8a56) (w 0x2ed4043891100f6 0xe4c3df83170e66 0x7425dac3910aee 0x92c124808703c6)))))) (q (q (q (q (q (w 0x186435681a89793 0x301e1f9840a9797 0x2c3c61ac12b1411 0x78c1d6824d070e) (w 0x1ee4196832b04d2 0x2ed43ed8b01062e 0x10b265ec5770f62 0x7441dd84511612)) (q (w 0x4f4096824f091e 0x3b40798933009a 0x1d5a663c17102de 0xc5c39a8181091a) (w 0x4ac0ab4cc9976a 0x204587805980b2 0xaf41d68271198e 0x332465e81a5057e))) (q (q (w 0xcb43d881810eae 0x2c0418b87350f72 0x25c2bb8bb50fb6 0x24cc026824a8f73) (w 0x5c40b780ed01e6 0x1ee4389826f00f6 0x1ec45da87db1602 0xd141d647b98aee)) (q (w 0xe2c464826f0496 0x3cc09d8bf70026 0x1ee40b8816f01da 0x282609b8a08868b) (w 0x21c03d80810025 0x5c407a8344976b 0xd163dc8a09176a 0xbc265ec0f51325)))) (q (q (q (w 0xc8c0054cc78386 0xe2c4884cc9863e 0x244611580870c72 0x5c40b780f31339) (w 0x5c24ceca091222 0xeb2660c0f51982 0x2674665c241068e 0x33361038a091982)) (q (w 0x4bc667c1810e01 0x5bc0798c3719a3 0x81c5048ccd02e2 0x33361a287b9062e) (w 0x4ec0978ccf0e5d 0xc5c0b8816f01e6 0x334e3dc8a09068a 0xc5c3978cd10689))) (q (q (w 0x28246698081010e 0x308c37543458f72 0x30ac64a825104e2 0x174c2ea892f0ea2) (w 0x1e8c02d8ccd0b92 0x334c0408087011a 0xd140b687b91412 0x330409d816c868b)) (q (w 0x28241a2899d01ea 0xad415243458f72 0xd240b64c9586a6 0x4ec53b89929983) (w 0x3d45048cc106a6 0x1ee41a2899905c2 0x1c403b899294ef 0x30144c94cc181ea))))) (q (q (q (q (w 0x2e5c0b68ccd8276 0xd144cc80f514ee 0x266407a81710f72 0x28243dc4a77868a) (w 0xd14372899899a3 0x334c09d834a99a7 0x266407a8a7719a2 0x2d221a5c3450f72)) (q (w 0xc7c18a8bdd072e 0xa40b94a778646 0x30140b84b4988ca 0xe5c3c94cd181e6) (w 0xa9409d8cd117ee 0xc5450483ad0432 0xd1453b836d063e 0x1f9253bc34b0f72))) (q (q (w 0x2552669c7cb072e 0x21da3c9c793072e 0x15fc3924cd58afe 0x32f43c94cd78e52) (w 0x336e2e487b899b3 0x19fa66ecb9b091d 0x15fc37987ed0a62 0x1fcc3f787eb0fd2)) (q (w 0xe5c66e4cdf8fe2 0x7bc0f184cf19be 0xd5415e836f0656 0x336c1a582f30bea) (w 0x129c18b8a77065a 0x3d42ea85cf0ba6 0x334466c813b02da 0xd2e1a287b91412)))) (q (q (q (w 0x325253bc2b506a5 0x5bc07a80490696 0x334466c813b02da 0xd163dc83451412) (w 0xd2e3f683970fa5 0x32563f183970f91 0x30560b78c1506a5 0x33661a980b90549)) (q (w 0x325266dc4990fd1 0x2aca66ecac9068a 0x3252559c99906d6 0x337e56487931412) (w 0x3252670c16d1591 0x2b246708c9581e6 0x24140c0873299c3 0xdbc3888ac90eaa))) (q (q (w 0x33741d78ab304f2 0x174c3e84ce39332 0x338c1cb87c71846 0xd2c0b7805b0106) (w 0xebc128897904f6 0x17546698cdd1592 0xdac1b88ce119be 0x26641d58ab31332)) (q (w 0x172c3f74cdf99ba 0x1f843f387951686 0x2aae55587f099c3 0x15442f2857d1782) (w 0x1a7449286cd0dda 0x17fc2fa8ce108e6 0x1f9c3ca87df0c02 0xebc1288c230fd6)))))))) (q (q (q (q (q (q (q (w 0x1f841a58ca91332 0x1f9e564817100b6 0xf061e084d50fd1 0x154c2be84e51555) (w 0x26b44b286c70bca 0x1f9c1e0840f0d12 0x18042ff85f50fc2 0xd2c4cc83af04a2)) (q (w 0xd2e564817100b6 0x2e6c0678109166d 0xd2c1cb87530e1e 0x17d40b88a4b0052) (w 0x25e400a8cd31592 0x7ac64a8999075e 0x7840f4827b04f2 0x4bc0898cdd075e))) (q (q (w 0x4fc09d81370f26 0xdac1b883551592 0x2acc0ea8cdf1332 0x37c01a810e802b) (w 0x337400a83aa806b 0x3cc39e40159332 0x4260438c9f02e2 0x521a5c36b0755)) (q (w 0xd4412741098212 0xeac4b583ae86a3 0xcc41e0c733087a 0x42446680150456) (w 0xebc1a58c868f27 0x1e4c1cc872d087a 0x42600a8109119a 0x23323c9c4d9099d)))) (q (q (q (w 0x32423f3c43d075e 0x1f9c13482630696 0x233400a872d087a 0x10f41cc83c0887b) (w 0x541158331119a 0x10f609d816e8783 0x32d43f3c015184e 0x1d4461187a892d7)) (q (w 0xdc448785d30baa 0x9c437583ab00b6 0x2343d1822b04a2 0x253c0b649798102) (w 0x262c487494f8102 0x1bac2e987511846 0x26541d7825104e2 0x8ac48887a3129e))) (q (q (w 0x234040805b1152 0x22a64b58989002a 0xd4a487ca090e79 0x9a4008836b0532) (w 0x2a72120c24104c6 0x243c3974299868e 0xf0445480150102 0x4dc0b7490f8212)) (q (w 0x22a421e872e929f 0x253c48781090782 0x2f72084c3c1121e 0x2afa1e0cc910732) (w 0xe9a454c0151222 0x5b2487c08712f2 0x21c487834501fa 0x4bc454836f02de))))) (q (q (q (q (w 0x22a608480ff002a 0x21c0408ccf1769 0x5bc4548109002a 0x544ce87e2921f) (w 0x24441c588109223 0x10b2488c015133a 0xd424b5c48f0776 0x21c48781710056)) (q (w 0x6045da4979802a 0x4ec4bc87010fce 0x42400a88a9121e 0xebc0f180108fcf) (w 0x253c3f348a986d6 0x253e1dd848e921f 0xdb412088a90491 0x54487800d182a))) (q (q (w 0x1f9c09b816d1222 0x5448789111996 0x1fb41cc87888483 0x9041d688cc8fcf) (w 0x1d540ba81089153 0x2334454836f0732 0xc8c1d748a98482 0x24462e98786921f)) (q (w 0x1c424bcc51d0f0d 0x54137898b82f6 0x90446683990212 0x904466836b075a) (w 0x9241048a048213 0x98c13483c0933b 0x233400a81091152 0x1b342a841098482)))) (q (q (q (w 0x2db43c548a98dea 0x1e1c28e88a90b9e 0xc7c3c685c90f1e 0x9a41e0836b0756) (w 0x233413887e704c6 0x17d42ff8251002a 0x3e21e0c2410212 0xf0207cc46115aa)) (q (w 0x71c12643c18ba6 0xa6464847e798be 0xeb41d7836d06d6 0x90446681090782) (w 0x129c2674015802a 0xe8a120c5d30b9e 0xac12643c198ae 0x99c64848a9804a))) (q (q (w 0x172c2524aab84da 0x2bec2df4ab38a32 0x2cde2de85990776 0x1e1260ac6070bc1) (w 0x14ec2a94c57897e 0x934024820e992b 0x79c0f181a3153a 0x332e26d854e996b)) (q (w 0x156a667c3bb1529 0x6143854cd389da 0xfcc23a4cdd8e9a 0x3386276878499bf) (w 0xbbc042808b183d 0x123a671c24d05d6 0x16dc63b4ce588ae 0x168c5ce84bc8b6f)))))) (q (q (q (q (q (w 0x2dc400483d6973b 0x2b742298c77888e 0x16dc1f3846d0efe 0x181c28e8b568b6f) (w 0x8e401e833c96af 0x7ec2a088a70cc6 0x339e0fd8508807b 0xe0e1c181a70709)) (q (w 0xe1624c88b70c05 0x13fa45bc3170219 0x2c3c0b74ce987ce 0x253c22e80ed08f6) (w 0x33ae3cd83e111de 0x5bc5f980ed17a1 0x30a404684611612 0x33ac1de842d08a2))) (q (q (w 0x9bc6018bdd06f6 0xebc1348271043e 0x1e6c3f187b90756 0xe2419887dd0f7e) (w 0xeba3dcc3910726 0x15dc0b882ef0486 0x30bc559457781ea 0xbc442681c5048a)) (q (w 0x9c405e83f3075e 0x20dc2168a271952 0x1ec4858c6307fe 0x16c0438081011a) (w 0x91a5e8c577108e 0x10b2617c3af05ca 0x134617827104de 0x5c40b78c6307b2)))) (q (q (q (w 0x120c2458aad17a2 0xcc42bb83bd127a 0x2f4611389f687b3 0x27321ecc3d90f71) (w 0x25cc4f38c910356 0xebc1288271043e 0x80461749cd8756 0xb9410d824893cf)) (q (w 0x324413183ad08c2 0x11741df89cd0616 0x115c2288b150efe 0xe542fa83d9077a) (w 0x11e422e43d98f72 0x30be3bf894f139b 0xc2c648837d06fe 0x30ba654c3af075a))) (q (q (w 0xc2c1d5837906f6 0x30be65482631922 0x253c23f824302dd 0xadc1bc837b05d6) (w 0x16fa23fc30b0756 0x11fc3d34ca9862a 0x11fe1d583af043e 0x21c07881c30061)) (q (w 0x98c4ba894e99d7 0x289c008812b0272 0x5c413189e692eb 0x25d44858081001e) (w 0x15dc23f830b19d6 0xf641f083e9185e 0xf663dc83950662 0x9a423fc311075d))))) (q (q (q (q (w 0xf663dc83d90aef 0x2eea4bac0eb1319 0x263c230498d87ce 0x254c40880f5131f) (w 0xf663dc838907b2 0x178a4a9c3f310f5 0xf8c56e46d38da6 0x2d1425f49e788ba)) (q (w 0x98c1bf83a8968b 0x30be02482489777 0xbbc17580b9054d 0x1f2407a88ee99d7) (w 0xf644e78b9b077a 0xe4c2fa83310f72 0x1ee61f4803687b3 0xebc058826904de))) (q (q (w 0x5b4059863899db 0x1ec40708171116e 0x2ce18b8c9f19da 0x2e6c4e483e90779) (w 0xcc405988cb0f7e 0xe441c983890bea 0x3943dc40b387b2 0x324416188b70222)) (q (w 0xebc134826304de 0x248c1ec83170756 0x273c1c483950ef2 0xe9a059c3310166) (w 0x3242072c27506fa 0x9321c8c37d06f2 0x9dc6484395985e 0x169c67043d984f6)))) (q (q (q (w 0x31ea45bc77512f6 0x3242465c4210856 0xbaa491c323063e 0x309a5cdcceb0686) (w 0x4dc4c94c2f81da 0x338607a88e30276 0x1d42676c4f71409 0xc7c664800f0022)) (q (w 0xf8c2df4cc98646 0x17ec62d43e388ba 0x32ec23b4c5b8bfe 0x17fc2fd83f30932) (w 0xc945634cbb8c02 0x9ec13b8bdc958f 0x9d413c8bdc99df 0x2a54552827e99e3))) (q (q (w 0x23662a088d899e7 0x33d606c80df12a9 0x320a084c1091919 0x3d46314c83817e) (w 0x2f8e1898be298c7 0x2bfa646c0e119e9 0x181c53d4aff8926 0x23b600888ec94f7)) (q (w 0x29ba57ec60515f9 0x37c5904a6f8c0e 0x2c3e587879a99eb 0x3152663c0f7198d) (w 0x12441f24c558022 0x2d6e2498b5a87cb 0x319a270c5a109c1 0x6446294c6791c6))))))) (q (q (q (q (q (q (w 0x314e29c85528323 0x303a566c0091599 0x6340fe4c0f8c0e 0x33de012846083fb) (w 0x22aa676c1a319d9 0x181455b48ab8c16 0x76e30581da956f 0x2f5a5a5c4ad1695)) (q (w 0x12b45e04bd78956 0xe261c48c809783 0x2d5a255c4ab09bd 0x14f41c244df8a6a) (w 0x230e2a088c2870b 0x31a25abc607188d 0x1c04a43938726 0x150467340938126))) (q (q (w 0x2db63058b6c812b 0xe2255cc4911571 0x168c1c243898c12 0x230e30388c2870b) (w 0x1006027847d0801 0x50600380090281 0x162623c21b0495 0x1660068379018e)) (q (w 0x2cd2063c499097d 0x8741074b35800e 0xea2634c249072a 0xc2c4864c818616) (w 0xfcc5934ce78622 0x33ee356849c99f3 0x33f6188830b1665 0x33fe1538009039d)))) (q (q (q (w 0x1192680c2b705d9 0x2e944fb4d0387ae 0x3062682c31119ce 0x2506113821b1282) (w 0x289a683c02505dd 0xa7c1784d098256 0x67a685c63901d6 0xa5c14f8ca50402)) (q (w 0x343e00781929a1b 0x129a688c04d11c9 0x2dfc27f4d138a2a 0x3bc3bf4d15899e) (w 0x346608f84749a2f 0x346e1df84650efd 0x347643984db110d 0x347e0758b85144d))) (q (q (w 0x204690c12d02dd 0x349607a84649a47 0x1332693ccfd0755 0x7845cd4d29894e) (w 0x34b60f08cea9a57 0x34be63581c30325 0x34c607580f1184d 0x1aa2699c07b02e1)) (q (w 0x2bf269ac08b010a 0x25cc1d54d3786c2 0xdec1d549738616 0x21bc26d88829a73) (w 0x3c0088c269a77 0x34f61318269190e 0x34fe13182690f4d 0x321c00780110d89))))) (q (q (q (q (w 0xc2c643c26904c6 0x443824d41902e 0xc546a1c00b001e 0x35160f382630616) (w 0x2e125f7cbef09ad 0xff43094b8581d6 0x2e842dd4d47800e 0x35262e584a29743)) (q (w 0x352e2f28bc10bcd 0x3536428857f10a9 0xbb26a7c3f30a19 0xc2c1d54d51868a) (w 0xebc5aa8ce69aa7 0x2cc3bb8271002a 0x339c18a89409aab 0x9c41d783ad0212))) (q (q (w 0xdac4864d559aaa 0xe6c5994d5786da 0xdac6a94d5987b2 0x355456489cf1ab7) (w 0x357e07482ec9abb 0x355413b827b1ab1 0xe6c6484d599aba 0xebc5aa831119fa)) (q (w 0x35746aa8ac9139e 0x1afc2864d559ab2 0x7841b28b9a8d7f 0xeac10f836b1666) (w 0x33f26acc317075e 0xdbc1d583ad04ea 0x5ec0ba870f0ea6 0x2b244e78d590e62)))) (q (q (q (w 0x2d142f1470f8ee6 0x17ec2fa851d0932 0x15fc64247738bfe 0x3c0088705125e) (w 0x98c5a94ac98016 0x34f25a9c70f168b 0x33f61858ce70486 0x3ec1a98c8308b9)) (q (w 0x34f41788195082e 0x23b40078011074a 0xc5c67e8ce70016 0x2d4c188830b0b9e) (w 0x23c69e40fb8e1e 0x339c005800f04de 0x1c3c07d83110616 0x440cc40fb96a6))) (q (q (w 0x3452387c00b001e 0xa4c4764b53838a 0x33f6008819299cf 0x98c5d34d59801e) (w 0x22042bf887c974f 0x358613483ae9abb 0x136c2b38a0d0a9d 0x17fc2fd85f50932)) (q (w 0x84e1098640941b 0x358e19182690751 0x1e6a6b2c4db0b61 0x357c3bf4d67802a) (w 0x28c65188a7a9ad3 0xa4c1a94d6b94de 0x8641d64d6d86e6 0xc2c1888c909adf)))))) (q (q (q (q (q (w 0xd1c1d683ab0432 0x174c3bb4d719ace 0xbaa6bac0b31ae7 0x35de6488ce7061e) (w 0xa6c5cb80b706a5 0x924127821f1a6a 0x61c3964d7983fe 0x1e3c61187809af7)) (q (w 0x174c2e485d50f0e 0x35e43be824f00b6 0xc541d54d7983fe 0x35fe02386a89afb) (w 0x36064548d170d51 0xbc25cbcd17172d 0x7fc1038ce71b02 0x27840598777119a))) (q (q (w 0x1ddc5cb88cc9b03 0x61c3854b978166 0x1aa40e1824d00f2 0x2cc3bb82070ef2) (w 0x233418b872d13c2 0xfcc2ea878080f3 0x287a6c1c0b30eee 0x17d42d98d858b92)) (q (w 0xbcc05987770bf6 0x160432a4d878f1a 0x17ec2b58565051e 0x106c3be428f8166) (w 0x14341df83ed1b06 0x1b7c44c89ff0986 0x2e5c0d582451b0e 0x7cc2ff85fb00f2)))) (q (q (q (w 0x2cc3bb82090f0e 0x23e43c2424593c2 0x157425388cd048a 0x278405987770412) (w 0x71444c8c56848b 0x16d46c086df0356 0x17ec2fa84d903de 0xbcc4f088cd0bfe)) (q (w 0x173c3bb45b58f1a 0x91262bc0b30cab 0x6f4648830f0b6a 0x7143c289ef03fe) (w 0x2cc3bb8209119a 0xa3a122c55d13c2 0x1e0435883f11442 0x10bc22084c318b6))) (q (q (w 0x11ac2328461077e 0xc3c4f7878d048a 0x32443c280a50552 0x6f40e282e50d52) (w 0x1e0c3bd81ab0386 0x1de41c585ff0bf6 0x1e1c10381ff03e6 0x278405987770412)) (q (w 0x23342ae83170e5a 0x9145cb8078848b 0x543bb40798efe 0x2a744f042458166) (w 0x17d4371428f8622 0x94453d43f18bf6 0x1e2437386cd075a 0x320c23044419aaa))))) (q (q (q (q (w 0xb8417283530b6b 0x136c3bf87851a2a 0x1e3c50f84410b62 0x174c2e48787094e) (w 0x17ec2fa85cf0f16 0x1e346aa878905e6 0xc2c648836d062a 0x35ba220c0b30eee)) (q (w 0x1104059877706da 0x1d32220c30b1922 0x32441ba86e38306 0x1cb40598777057a) (w 0x1e0e2208779062e 0xd4c354813300ad 0x70c17080450132 0x2aac124824b0452))) (q (q (w 0x2cc3bb81ff034e 0x11c4c086a880af 0x1aa204cc0b30eee 0x6143a68133026a) (w 0x26412582650e16 0x70c17082e506a6 0x7fc0d387830ef2 0x2cc3bb844113c2)) (q (w 0x9241288d788133 0x7fc02b87890132 0x1ddc3c1844113c2 0x4cc37140578166) (w 0xb841a980470d52 0x88c124824b0386 0x1de418b872d00ae 0x1e0c22089e103fe)))) (w 0x2bc0b30eee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,12550848575),(13,95663820357678),(17,109413823348873),(26,828755250840281223),(30,1022570813503065311953541259275),(43,55919571444722682141597726),(44,58337349292467098156687504),(48,133605361377481),(60,475424894398767318511773016094),(73,927837191354318991),(74,13355929156955920621615),(88,106115221364872),(89,516155),(99,886400735683257500131486654502),(114,869295894763380881),(124,7933045807683017572498),(125,58337570711955972033077294),(132,12214329375),(160,837756402579759239),(161,981886983952629915),(162,117661569892447),(180,716157013214765195),(181,12885680192),(200,29922832695026112912244742),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(221,10847144912192706764806),(229,819750800968704134),(230,1035927981531660455),(231,1035923583082487942),(232,1035927981128999046),(233,20106865613482366968483541180318138385),(237,931042135182654066981214208041),(254,163425616307353245215308726278),(262,837765199746654346),(263,1053944578930204810),(265,2028392006581302911773276692037642),(288,127558852501670),(290,100066161844254),(302,34714232180086052712446159812230002470453405777954),(327,6826119559474173952063),(328,11289920813158069854226),(332,851283146326794409),(336,851282596369686674),(337,1089973376620331187),(338,56826413423925238221193362),(339,1089973376486105234),(348,116560246309013),(395,12416393279),(403,138554573168833),(404,1116998273120780440),(406,1116994424628682904),(418,118209916428351),(421,106115422945461),(424,842269348727054478),(434,1094477526137757862),(449,1135012671898730652),(450,316947410622438425180156444710),(452,309520677191730770604596805674),(456,7121294485151041167390),(457,8782738975628045114824239985582122),(458,96768768655499),(476,14942313105852063088706),(480,21270041417842830534735921893435899942),(482,1468216364308684806),(483,1089990971021189321),(492,8892199937224012447774),(497,1121514518809747640),(498,12765628834200219279389),(503,132504104665233),(504,299616552599050415966396022834),(506,15503794342),(512,15705137307),(515,109962840768558),(527,16174973135),(538,1522266157712302098),(539,1522279351851835410),(542,102815008669835),(544,58337496915964231602921502),(557,235225534455054903770786086934),(563,601703846640862854327546560650),(575,106115154444457),(576,9150449853405299318936),(589,194620672491619),(590,194621209395299),(591,136355079839911),(593,15705358563),(594,16242229475),(595,16242262243),(597,2454431560583041301546289728946210),(603,517286693199637728055689100903967705489437),(623,37783285803524145908793406),(624,108203325463027739284398121),(628,13282155690358707970088),(629,13282196226605859799080),(641,1728712),(649,124809201148042),(661,1139543212648366256),(663,9335169526511208620205),(699,106115154436265),(709,13724918087124272185396),(710,139104933011688),(717,118207903088787),(726,127008022716551),(730,133055336636566),(731,616568195199844369779756064798),(769,15643415500136571977790),(776,14351864145614343323654),(777,8486466158039661658246),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,11474644963472508936242),(782,1121530463741853896),(783,111611101692043),(784,86744486120295427716988942),(785,3547451),(786,316950432973840415855403941948),(790,9298028306845622304814),(791,10589007623940154835006),(793,14499591230488700059682),(794,15938563405315924803646),(795,3187043),(796,7084337941660231131200),(797,3186983),(799,3350823),(800,2028384577127457100133599765872650),(801,8929021365024385925136),(802,2629935),(805,11179303434298860486718),(807,2596428236965589551626577588305934),(808,3186995),(810,133601266450462),(811,113812742332555),(813,932356186829086879),(816,3547447),(817,3383611),(818,2744635),(822,118208171458695),(824,3350845),(825,80273610948675),(828,97020355587019775701991438),(829,3547457),(830,2596440616365613470552250971996182),(831,1085497268139204777),(832,6752292044734167334958),(833,15052993570294320398402),(835,3023183),(837,3481935),(838,3514703),(840,3187027),(841,3318099),(843,13356005721448725102666),(844,3416411),(847,3514715),(849,80273610948709),(850,11622025292067889725502),(851,3285347),(852,711649014735487006),(855,8486326530506415587462),(857,3449191),(858,8486326528306385674374),(859,13318999627365622546498),(861,13614192581737469198378),(862,11179222364007808188458),(863,12802535841943888937002),(866,1035908187906162790),(870,3481969),(871,702645114417438744),(873,13688060632172052971580),(874,3039535),(875,3449203),(881,711654507393826841),(882,118209782210714),(884,1089951383434608754),(885,1080944184179867760),(887,2596457949944826978045973162868796),(888,14056995509797550538814),(889,2535600817008984079946625629782072),(892,13614273652028521300030),(893,3383667),(894,316950433342874386968502583358),(895,15495841547546895564862),(896,702641815480746012),(897,15790989452726248390718),(898,1116972981198831736),(902,13577348635934796931113),(903,124806650757288),(919,684627416971264024),(936,1053922586415644778),(952,11806479192865622130736),(953,20771540478413699246004402463181340710),(961,57128571096349602428215326),(968,136904768422005),(969,127008760971369),(971,7121294494496553648182),(973,102266796490815),(975,12953518129),(976,94905289007684416478355482),(977,927821796849270862),(979,117659825176744),(980,981864992377716826),(981,9298280542511964954823),(983,309519164374091654748703113254),(984,105565600006207),(986,2842959),(988,92368641532038),(989,94905288935628472513347613),(990,1135006073687965820),(1011,1040455770549117063),(1092,133605361377478),(1093,864786795631353905),(1094,126457662546031),(1095,13208400242012188368963),(1096,13208400242012188368931),(1097,108203325476542386793103430),(1098,1044962122311327951),(1099,131956831797359),(1100,3383655),(1101,76171514204273412018962632),(1102,2941231),(1103,3088695),(1104,41875712367843886710728734713403719710),(1105,3449209),(1106,1094503917638443206),(1107,3383599),(1108,96768768532615),(1109,36574286196931022201487422),(1110,15237587130514961842238),(1111,9150666051479267770566),(1112,2596448046424512694996076985827384),(1113,118208171548814),(1114,3481959),(1115,8892380082307343507486),(1116,118211728761031),(1117,2393477855931832759431817549103130),(1118,3547423),(1119,1058448728514674830),(1120,747749032988717620942231429162),(1121,309519165923631669388522151950),(1122,8670739917045080899614),(1123,100617260548135),(1124,7084391984856363483200),(1125,132501754732559),(1126,105565331374143),(1127,102266795728959),(1128,136354878636151),(1129,131956831281259),(1130,136353804632183),(1131,136354878374007),(1132,91277847263391892245962766),(1133,6125748266591521449312779784929294),(1134,102266258858047),(1135,932354533937168400),(1136,282280554095039643588122443794),(1137,968374535870169230),(1138,792729753094414482),(1139,133604085973038),(1140,132506721984685),(1141,14020088512500382261301),(1142,98968060395688),(1143,14430052502),(1144,3023207),(1145,837771247731761298),(1146,2629947),(1147,1728719),(1148,1044962122311065775),(1149,9187564043226314105007),(1150,559606930624056423382736355374),(1151,76171181942170714599555183),(1152,118208171557017),(1153,1121502422705299632),(1154,87421510426678),(1155,788217356300263502),(1156,113811198828698),(1157,117657543196806),(1158,810744701695393960),(1159,136902151110825),(1160,102814941265950),(1161,136901547139241),(1162,968361341327933576),(1163,6973580914923319853086),(1164,12359895055016271790142),(1165,132504104665257),(1166,2744623),(1167,3449143),(1168,1445725857519599676),(1169,9187347845151808798750),(1170,3383643),(1171,12802319643320634392602),(1172,3416379),(1173,2580767),(1174,1715923141182242842),(1175,1134987379708313724),(1176,864771402066083904),(1177,837749804301860922),(1178,9298028310144627409052),(1179,2028448957264014187371642338213922),(1180,1736911),(1181,2072783),(1182,2072776),(1183,284754923200821343185946230806),(1184,74962292998031483535220909),(1185,119861129502799),(1186,3481903),(1187,3121455),(1188,93698576846899878155304982),(1189,1058442130840731787),(1190,3383607),(1191,138553096478876),(1192,9150454355355390771352),(1193,9298212923638247186507),(1194,819735405792378934),(1195,2596440616365613470547852388515854),(1196,3547439),(1197,792729753295634571),(1198,106115489980589),(1199,139101174358189),(1200,1117010368218447929),(1201,1040432131183337622),(1202,3416445),(1203,3514655),(1204,932341340804694166),(1205,9298239996920776065168),(1206,1794248),(1207,113810125045899),(1208,113812004135051),(1209,8523265057399357448367),(1210,100616455315603),(1211,932341891634380959),(1212,8633787863964255625246),(1213,1116992773750186014),(1214,1080977170870689822),(1215,788223404419539083),(1217,96217939001483),(1218,105565666492480),(1219,87421510426771),(1220,102815008759955),(1221,819734300642762777),(1222,2007273),(1223,7932964739041501298752),(1224,716150965162065966),(1225,824241204979908742),(1226,842260551895662682),(1227,1058448728581857446),(1228,105565331505215),(1229,100615985512601),(1230,623994626140594960057253593254),(1231,1116998272918937664),(1232,1085473625686343855),(1233,12953493680),(1234,11474154070013546741786),(1235,292171985335607490481387421718),(1236,136903493353653),(1237,120410952949907),(1238,3383631),(1239,2072817),(1240,138555109851265),(1241,1134993976173994014),(1242,86869741010974),(1243,136352327803005),(1244,1121502420356202632),(1245,138546787516494),(1246,100063880544310),(1247,1121524414682103910),(1248,93998041037983202765225998),(1249,136902151168153),(1250,132504104698029),(1251,139104395731117),(1252,106115154256008),(1253,12684796050),(1254,14698602694),(1255,102266259619903),(1256,119861130018911),(1257,1080992564033478686),(1258,1044962120432017583),(1259,1040432130981970062),(1260,1035941174596984862),(1261,1053955573106466846),(1262,1134992872366907451),(1263,8560329705972183711912),(1264,105564794503231),(1265,1117012564959494239),(1266,886401642488316187993707167782),(1267,1049465171444646094),(1268,1117005967889727583),(1269,12080865429),(1270,126458200178799),(1271,8929278060856559296542),(1272,842269899086741643),(1273,932347939015483531),(1274,118211795402899),(1275,9150670557827942449320),(1276,131957099716711),(1277,133055269232743),(1278,131957100232815),(1279,3383659),(1280,837771247530205330),(1281,113812809441430),(1282,9298244509318241452204),(1283,76171219020309195453202601),(1284,118210050646163),(1285,8486484158686758821927),(1286,20106926480521241346459497879342301232),(1287,287236849347511855567058911254),(1288,9298010295746184970396),(1289,124524082331790107717861432),(1290,1080970025589129360),(1291,309521584107519482296520900664),(1292,91580484546663522352119846),(1293,869296994879168658),(1294,2028404384168011861222355525255174),(1295,9298275992726473170974),(1296,3416435),(1297,2810231494006556227234087953286394064199417886),(1298,10670530583),(1299,100615985512595),(1300,120408805466259),(1301,8080637775221026275462),(1302,13245293733458880512050),(1303,120407194837134),(1304,1715940185089073200),(1305,111830250545372059864285234),(1306,69521315265629591570571398),(1307,8633913992245169733770),(1308,264948790594866604011866636302),(1309,11179006164834193915946),(1310,1116976274834137143),(1311,76171218835662161023672476),(1312,9150422825756194070571),(1313,767558491468922935149192405014),(1314,1855553423610314812),(1315,91277699838055891182370830),(1316,3121467),(1317,113810125013127),(1318,7084261359569871495198),(1319,111829992263922432835280951),(1320,3481963),(1321,2231332483791665460843981494894618),(1322,103915594293390),(1323,96218677321870),(1324,127008291610823),(1325,94904919870141509616984090),(1326,109411845445267745006903343),(1327,3416427),(1328,2974007),(1329,2596440616365613470554450263687210),(1330,1794255),(1331,932332543839166510),(1332,113810125037703),(1333,1080959577744744497),(1334,1080943079768596527),(1335,1711436585461702716),(1336,9150449786876590481433),(1337,120407194714251),(1338,118211393167510),(1339,6936818046562083356826),(1340,7084252354570109820987),(1341,1657393389933256752),(1342,16616688732438838669006218255830958086),(1343,1117012568180719711),(1344,1135044011536949432),(1345,1040449725315760270),(1346,118211661594771),(1347,968383884336218259),(1348,115461607047232),(1349,8929061901822569136274),(1350,14430150806),(1351,8043708237934213775455),(1352,65894242622823140103864415),(1353,9150454358654328406168),(1354,1974484),(1355,87421510361227),(1356,981897980679020598),(1357,981897978665754648),(1358,101716571013289),(1359,119861130412127),(1360,87421577486478),(1361,10671513742),(1362,1736849),(1363,106115490046121),(1364,12953518253),(1365,8892141388779454971934),(1366,981902376980406299),(1367,73148498570860252624249006),(1368,113810125013131),(1369,1062978720112394410),(1370,828762948898046099),(1371,309521584070634995852476137528),(1372,38689980141204722456059966),(1373,1040449725517127830),(1374,292188912363311110522093060170),(1375,102815008792718),(1376,106115221495953),(1377,139101174431901),(1378,15348267594957219151934),(1379,1121502422637977753),(1380,76171477310752275358351477),(1381,118209782210702),(1382,8929264565456209174663),(1383,15975159623998677270554),(1384,2596440616365613470553899903827994),(1385,1418704259755376700),(1386,14430126215),(1387,21270183525946208624933707471389130800),(1388,12952477745),(1389,130870573684138420438614038),(1390,1035946125889749192),(1391,14430126151),(1392,2596457949944716297580981149745200),(1393,8486331036855090659496),(1394,130870573684138970530070550),(1395,12802616912785301028926),(1396,824256049930616982),(1397,869295345343209638),(1398,9187523510829667762350),(1399,1044962122311065769),(1400,1661898639633449068),(1401,16443400392),(1402,136905574195431),(1403,12765570287403184373779),(1404,94904034426425421198606367),(1405,1080992019110232231),(1406,1711436585998639164),(1407,1558295503815794719),(1408,102266258841655),(1409,2596440616365613470554450263687194),(1410,106115221553213),(1411,8855306451275415355536),(1412,127008023134415),(1413,127008023134409),(1414,108205022599515166275854434),(1415,6863008546769201127487),(1416,10671538315),(1417,2596440616366093230032598560456766),(1418,136905573802167),(1419,118211795427475),(1420,1058442130840871051),(1421,10671472667),(1422,10670530575),(1423,127008022913159),(1424,87421241925767),(1425,13614273655877214765116),(1426,309519165923762284773838913562),(1427,316950432973840415854866948125),(1428,113811735699591),(1429,1121529914053157077),(1430,106114684657821),(1431,37783212016548398074658864),(1432,133605092679827),(1433,810743601982406702),(1434,981886983818403975),(1435,623997044361407791257462669479),(1436,136902151110809),(1437,106114683740217),(1438,12953452605),(1439,12952510513),(1440,1878071421747232828),(1441,2332724719933924086383570313297926),(1442,106115422871725),(1443,12953550905),(1444,968361341395058823),(1445,2535581007851665260734022372622370),(1446,316950433268988321034756644893),(1447,12953518141),(1448,114855074135334932053917804),(1449,74962256293718160435437736),(1450,132504104689837),(1451,616549754764016635507468894256),(1452,14429634643),(1453,1558295504352436253),(1454,833262149740863630),(1455,106115490046105),(1456,12953550897),(1457,118211594076231),(1458,8855306450725659418768),(1459,138555177189608),(1460,14429085767),(1461,118211594150041),(1462,14020088512500852465771),(1463,139101174366365),(1464,1089990971021230278),(1465,1089998118048161993),(1466,132504104698001),(1467,916182623360171380288575553586),(1468,1135044011537342695),(1469,132506990485680),(1470,118210788843673),(1471,127008761258150),(1472,127008022642823),(1473,118211728695431),(1474,828762947421692051),(1475,1135044011537342665),(1476,133055538454729),(1477,136902151209113),(1478,73753441132041179422449815),(1479,136904768495769),(1480,138555177189577),(1481,133605092409491),(1482,2596440618179777179421165010698302),(1484,1135041812513849533),(1485,8929075413172348158118),(1486,287236849790274271574143680582),(1487,136902151168176),(1488,1121523863517593781),(1489,1035946125621264467),(1490,130305081344173),(1491,869297544769167533),(1492,113812742193227),(1493,1085497268072095913),(1494,9187564043226314367183),(1495,70730683825116388283990151),(1496,127008023109779),(1497,1040449725315375251),(1498,788217355763310608),(1499,101167352037427),(1500,139104932528309),(1501,1139516820946280621),(1502,2974031),(1503,9150634525731381903510),(1504,2535600817311215543840439949131810),(1505,12765570287405265018909),(1506,118210788909194),(1507,118211392749703),(1508,69520060742900351029821599),(1509,282281160255261575416230772770),(1510,9150404751430072582169),(1511,87421510344839),(1512,74962293182682366792278184),(1513,869290946491195534),(1514,14020102025498287628317),(1515,2535600816102142132265419658395682),(1516,1638557),(1517,124826313759667769133744190),(1518,819754099772031030),(1519,111830250545372059864416338),(1520,8966158069548157419667),(1521,869296444452053046),(1522,864791194617643062),(1523,792729752825897095),(1524,106115020226717),(1525,1085463728873414798),(1526,1085463729074946190),(1527,8523413693231168536710),(1528,932356186829086859),(1529,8486322025257252274310),(1530,1044962122311000233),(1531,6899902026121131114550),(1532,106114684625049),(1533,106115490029721),(1534,106115020071065),(1535,106114483200145),(1536,106115221594269),(1537,7121294492848293650486),(1538,118207567487111),(1539,100949364703454595472023622),(1540,1040428282691272873),(1541,7121294495598012334134),(1542,94905289007702009469853725),(1543,37783101309035418944249882),(1544,111829992268435379385229367),(1545,2393611570080687379791000315150374),(1546,1711436585663078508),(1547,851283145722814630),(1548,9150670557827942441133),(1549,16711614581),(1550,96218677100583),(1551,98416425255046),(1552,579425458483194356600140841094),(1553,309519165923762284773838815246),(1554,1040432681274695830),(1555,788210208669253766),(1556,118211392823431),(1557,8043748777478558138458),(1558,8523413684433464967302),(1559,64986219880867479893917830),(1560,11179006164834193850394),(1561,235226743528457478738983337998),(1562,118208171581587),(1563,5866749245605387747352),(1564,1040455773166624934),(1565,127008023150791),(1566,15503794215),(1567,599232499111764944048062873743),(1568,309517654766505787482681237533),(1569,111829918476951087208980562),(1570,6862837375892594237487),(1571,851277098341736590),(1572,15385116046009188368434),(1573,130870278536229392593797158),(1574,767558491911644794567556259878),(1575,127008023109782),(1576,97020355587019775702024230),(1577,13577380161131920351280),(1578,6863008549519725232191),(1579,133601266491422),(1580,13060772240176380764199),(1582,16712106041),(1583,127008760782983),(1584,15385116045458291703858),(1585,100615985488010),(1586,963870386017198219),(1587,824246153319137418),(1588,8744810635517526139046),(1589,828762947891486858),(1590,1121528813870399654),(1591,11585118260682304167978),(1592,1695901),(1593,8043744287073070301279),(1594,114852675792886373922201660),(1595,599232500292500700848365093064),(1596,111829992268435379989569586),(1597,927828394320977935),(1598,133055538421906),(1599,1135039056150757441),(1600,869298094457921712),(1601,16242073755),(1602,8929034874177625145458),(1603,8486371567602402451558),(1604,7121253958802984001682),(1605,70729134154481968390389898),(1606,716156463526002742),(1607,837768498281513018),(1608,810742502202261534),(1609,106114684657835),(1610,13577380161131920097327),(1611,842253403929231450),(1612,6863008530825745580095),(1613,105565666361408),(1614,96217938968711),(1615,96217938993287),(1616,981886985562701887),(1617,120407194804371),(1618,864790096045736000),(1619,33248928437159161466404878),(1620,136904768495799),(1621,58035339234529919429312576),(1622,8892118868581959295122),(1623,139101106339898),(1624,133603548201018),(1625,824256600088977543),(1626,1053944579802652841),(1627,815247750492995727),(1628,127008760971335),(1629,19109822912278910582534009236425588762),(1630,7932924197847889428614),(1631,119861130453138),(1632,7932924197847889485967),(1633,837755296490397713),(1634,58337644503430362229317649),(1635,968374537145409671),(1636,9187532497135450030186),(1637,911162559004888583535338512432),(1638,532370740927004990661207408783),(1639,1974473),(1640,14429708423),(1641,1121528814205984944),(1642,8929278042715825545322),(1643,9298248963432396005392),(1644,56826413423925238221193367),(1645,8486321992267675230262),(1646,711654512695713822),(1647,12765628835850292420634),(1648,7932942225441410891910),(1649,7637780809464317075622),(1650,138554908557468),(1651,842273747646120104),(1652,136355549880488),(1653,8929061902373466046630),(1654,9298280541963685331113),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,954860439459954856),(1658,87421443252359),(1659,118211594018951),(1660,2596457946922180315549132560752669),(1661,224308023345251),(1662,6641602578041531351174),(1663,599232499111751435999570624679),(1664,851281496925184150),(1665,8486470661089399062662),(1666,614091105752551968109325844655),(1667,828762947891355783),(1668,100615985537171),(1669,601696894284332867983982583872),(1670,4929100957977402469016370397888576),(1671,6641602578041531416710),(1672,792729752087707787),(1673,16242204843),(1674,9150666051479267508390),(1675,824245603362037790),(1676,12765570287404728147997),(1677,86871485505566),(1678,9298276032309361516649),(1679,101167351980179),(1680,87421711663243),(1681,96217939026059),(1682,118210789040287),(1683,7121289989798824869934),(1684,1089999768255258822),(1685,73146985784707876111392937),(1686,73146875104243433854083241),(1687,6789226074074862731402),(1688,6752296548333794738314),(1689,96217938968721),(1690,7637740263321761865758),(1691,14020088512500852023325),(1692,139101174431925),(1693,9150675058121249792105),(1694,869293696008708238),(1695,963876435210412207),(1696,69520060747404500412448832),(1697,1116991675178483832),(1698,7121276479000144109688),(1699,8671005660219421343883),(1700,16309338339),(1701,63140926257734355373421967988236812322),(1702,1135040161366614133),(1703,109411845440759198718222378),(1704,7932924208294122405951),(1705,106115490046133),(1706,132504104452159),(1707,7121294495597609738408),(1708,810742502202335366),(1709,106115422937269),(1710,9298249016208954138736),(1711,968375087236792473),(1712,106115221545129),(1713,1121502422705234089),(1714,930969599633477189230731780152),(1715,12215107647),(1716,6789226075724063121438),(1717,563012083009421360),(1718,6899906541816393212058),(1720,7121285479601053098014),(1721,129203219939358),(1722,129203219980318),(1723,616550663598469403297403093022),(1725,711652308370571281),(1726,136902151209143),(1727,5829869265508407230494),(1730,9150427320559527157790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c1a9804713ad 0xb43bf80ef0d52 0x1ddc0e282f109ae 0x25fc1a940998166) (w 0xb9407786a9040e 0x8a666380b30eee 0xefc0d5842f1825 0x8a423282f108c2)) (q (w 0x2643c289ef0efe 0x173c3c584a7143e 0x339c648830f0ba6 0x17ec2ec878300ae) (w 0x278405987770bfe 0x1e43c540578882 0x17243c7407998ae 0x15e059877700ae))) (q (q (w 0x79c0f180790491 0x5402b831113c2 0x278202bc0b30eee 0x3dc3bf40798756) (w 0x9c683409985de 0x11061f385be8453 0x1e0e05985c90eed 0xa7614e82930b31)) (q (w 0x9224bfc1c3049d 0x4d46b649819556 0x17542db8780972f 0x13b405987770b9e) (w 0x16de02b85bd0b7e 0x91402b822912fd 0x1df41288c229827 0x71402d8d35072a)))) (q (q (q (w 0x1e041dd84fb13ae 0x1ddc2e785d50b32 0x1e243c1878f0166 0x69c2db8c130d52) (w 0x16fc1228d750f0e 0x304e02b85bd00ae 0x1dfa62bc0570b79 0x175444d844707c6)) (q (w 0x71462b85970b22 0x16dc6098c911aee 0x91402b80b30eee 0x244c12443e38f06) (w 0xf8c12281bd00ae 0xd945cd890287c7 0x1ddc0d281e503d6 0x278465480570166))) (q (q (w 0xa721b2c24507c6 0x1ddc175829d88ae 0x2c543c180570166 0x165e12283e313c2) (w 0x1324173845f0efd 0x166459b835308a6 0x2cc3bb81a706da 0x2c546aa878300ae)) (q (w 0x9141f189e11952 0x339c1b583528b33 0x2cc3bb85991922 0xd941f189e1048a) (w 0x944578854e86cb 0x14741b283490752 0x17d42e985cf0f0e 0x15c05987770bfe))))) (q (q (q (q (w 0x35543c487830f1e 0x32a426c8b150afa 0x165c12283e313c2 0xf8e68b82ec86cb) (w 0x2cc3bb83650536 0xf8a1b2c24500ae 0x1ddc122829b00ae 0x24b457e43e38166)) (q (w 0x946bf45978c02 0x16de64483ae8b33 0x1e143b9c4db0ee5 0xdac3c48c910382) (w 0x2cc3bb8d5506da 0x15fc0d58355048a 0x1dce2bf87728f07 0x22841848d690e59))) (q (q (w 0x15c12282eb0356 0x2cc3bb878d0b92 0x240e4b28afc9143 0x240c3588adf0985) (w 0x17fc2fd842f0efe 0x15c12282eb0356 0x27bc3c585c90f1e 0x2cc3bb85d30b9e)) (q (w 0x24b63768afc8d63 0x27bc35885650df6 0x1e0c4f081c50f0a 0x1e1c3c7878b0afe) (w 0x17242e7834305d6 0x1ddc2fd83550ba6 0x1e3412280570166 0x94174434386ca)))) (q (q (q (w 0x70c4c0824f0526 0x91402b80b30eee 0x1e023c1cd5513c2 0x175408983630b2e) (w 0xa4c5cb83530e9a 0x173c3c583650f1a 0x2cc3bb82450686 0x1e0c3548d550ef2)) (q (w 0xb9c68d4adf87c6 0x23940d583530986 0x17fc2fd8aab1302 0xd0c12280b30eee) (w 0x2bc61f18d5513c2 0x1e3c56f83630d61 0xa4c5cb874d0b92 0x1de412280b30eee))) (q (q (w 0x1e243c186a91aaa 0xf8c1b2878d09b6 0x2bc41418a2c8d63 0x23942e989ef06a6) (w 0x278435887839556 0x17ec26d87891aaa 0x1e2c1f183650f1a 0x2cc3bb83430b9e)) (q (w 0xf8c2fd87828d63 0x1ddc1a185cf0f16 0x1e0e6aa89e10166 0x1de43c182931141) (w 0x91405987771aaa 0x153a3c1c6b106ca 0xea444c82510d8e 0x1de40d5851d097e)))))) (q (q (q (q (q (w 0xbac3c389ef0f1e 0x17d42e985c91142 0xd9402b85ff0bf6 0x1ddc12283430b9e) (w 0xea43bc48a18166 0x14745068251073e 0x17243c38a230f1e 0xd943c680570ba6)) (q (w 0x9141a185cf0f16 0x228414180b30eee 0xe7e35887830f12 0x1e2358c25b0e15) (w 0x345203cc34300ae 0x71447c824903d6 0x1e141b2854900f2 0x9142e784a7073e))) (q (q (w 0xbaa03cc0b30eee 0x27840e289810526 0x15c05987771aaa 0x174c03c4343848a) (w 0xe7c3c283430f12 0x1e2c6c280b30eee 0x2cc3bb83650b9e 0x1aa40e1809880f3)) (q (w 0x81c122805707c6 0x1e4059877713c2 0x26607782ec80af 0x1e2122c1c505d5) (w 0x15c05987771ae2 0x18143788afc80af 0x172c3c340798b3a 0xc8c27985be8687)))) (q (q (q (w 0xebc0f480b086cb 0xf8e19185ba873f 0xb6a279c0f51849 0x1b4c2b346a9851a) (w 0xf8c18f870e8da7 0x2c2439e43e38b76 0x1caa378c93908a2 0x172c3a34783830a)) (q (w 0x22866b58afd0e86 0x16c42bf85cf0e8d 0xd841d5873505e6 0x259445188a106aa) (w 0x17cc2a986c90d96 0x64a450c5f90bfa 0x5bc551802b009a 0x234125824d02e2))) (q (q (w 0x2284128825b0e62 0x1cb426d81850e6e 0x187439584930e92 0x122c383873f0e96) (w 0x299449e874508ae 0x107421089390846 0x1cf2378c6f10e82 0xef41f0847908ba)) (q (w 0x1bc63788a9b0906 0xe8a450c0f3186d 0x4439746798cf2 0x1d424c0c00b001e) (w 0x288e008800f0016 0x191611c86450745 0x28b6008800b0329 0x44007800b0f45))))) (q (q (q (q (w 0x15142a0886a9557 0x6c05987c095bf 0x304e08a876095e3 0x15040fd86bd11b1) (w 0x13b44ef46bd8166 0x159c36a8236986f 0x159c26c87908dab 0x6dc45a86d7097e)) (q (w 0x1b1433486670932 0x15040fd8c370672 0x169416480b30456 0x9c41244791851a) (w 0x171451187911666 0x6541b88c8f06aa 0x64c38785c3190a 0xdfc008800f0016))) (q (q (w 0x2f723c8c3ab06f6 0x2c0c9879105d6 0xdfc00788ed0022 0x294a3c8c3ab06f6) (w 0x294e05981fb0a82 0x315e05983970fb5 0x243a609c1251825 0x1e463c88c5b84f6)) (q (w 0x6dc04a8a6105b1 0xa341cb85a50932 0x100c22686b694c3 0x159c1ee81dd09d6) (w 0x12fc261850d0ad6 0x12640fd8a61046e 0x294445a89450a8a 0xb6432c8a210cba)))) (q (q (q (w 0xe5c2d381b7051a 0x7742e28cc883bb 0x170c64285c9191e 0x152435186730d8a) (w 0xc545ee82f30b52 0x2c3c8831f0646 0x3c3c88323063e 0x443c8831f0646)) (q (w 0x30dc3c88323063e 0xc8c38783150456 0x24320eec791063e 0xc7c0ee8b3304e2) (w 0x2b520eec7910646 0x271c0ee43dd8a06 0x100e033884083bb 0x1cf2226c5a710dd))) (q (q (w 0x2cc62644eb81a6 0x47c092874c8d6f 0x1244249877c8f23 0x301e29f8c0694c3) (w 0x4a275c4eb0fc5 0x2c3624c4d801e 0x3212683c00f0022 0x24742064c858022)) (q (w 0x312c31a491d8472 0x2cc30386029897 0x2c0e0598b029a2f 0xb7a68dcc510745) (w 0x34d605980a70516 0x12bc0ec82b10335 0x35a618a82ea8563 0x15a1c7c38f00ad))))))) (q (q (q (q (q (q (w 0x12d435b4d6d8736 0x18d436f86610b62 0x2d026b7c0b3115a 0x171c4234d718be2) (w 0x35de2d288509aeb 0x35e62de898d0b7d 0x2761f4809d006d 0x222e536888b1035)) (q (w 0x23643f581b710d5 0x17a46724a6d8476 0x1dc430489208bd3 0x151c2a0883c9243) (w 0x2b5e3048ad699cb 0x35fe307860d10fd 0xeb26c0c51d0129 0x543fc4d8384de))) (q (q (w 0x9d41d64d858166 0x12060d384809b0f 0x11d26c4c60715c1 0x2f045a04927924e) (w 0xef429c83db158a 0x19fc41b848b109e 0x5bc632820d011a 0x2cc3d2882502da)) (q (w 0x18140ea851b0662 0x836031877e83ab 0x242a33fc08d02e1 0x22b25a0cc9f025a) (w 0x28ec11b4d8b93f6 0x363635581a89477 0x8dc11c80190375 0xc0417b86189b1f)))) (q (q (q (w 0x4ce099890a9b23 0x261a6c9c3ed15fd 0x18ec6c749878256 0x1744423463b8c2e) (w 0x21446a68c109b2b 0x366603d816e9b2f 0x27c26cdc20b0495 0x294428449f180e6)) (q (w 0x2b8629a8ae09b3b 0x18426cfc12d152d 0x10844274da18246 0x14746ce8d169b47) (w 0x2b3c31a4d9d8a6a 0x36961288770959f 0x1d7c6d3c48b1549 0x5e46d5c71b1b53))) (q (q (w 0x20443bf8dad82fe 0x27440928b029b5f 0x25a26d8c77f108e 0x44c48349698226) (w 0x36d61308c529b67 0x61439e89870ebd 0x20438d890b030e 0x242a4c3c07b010e)) (q (w 0x327c39e4db7809a 0x3440d582de9b73 0x92c4548db69b77 0x141423a4db7816e) (w 0x2d043af45058bce 0x2dc0c381850e7a 0x2d064c3817102de 0x1474490c35b1241))))) (q (q (q (q (w 0xbcc5ab89609b7b 0x213c29a851d1b7a 0x9445a0871b04e6 0x261c0b8816f1b6e) (w 0x20441ad85cb109a 0x242a5abcdaf0ff6 0x1aa402682fb1b72 0x199c0d5891f049e)) (q (w 0x44c05b833b134e 0x261c0b8816f01a2 0x2d5c4288d77051a 0x2cc408835b1b5e) (w 0x1e9a5abc7fb0fc6 0xc843d34daf86fa 0x2ff41d683af06fa 0x36fe0f187a69b73))) (q (q (w 0x36ba6e0c1ab0491 0x370e1d689a3121e 0x36e41d78a551421 0x2ff469f4dc5875a) (w 0xde46d74d3f9b72 0xeb41d78cb51b5f 0xb6410d8dc09b8f 0xeb41d782f31422)) (q (w 0x172c29f884c9b83 0x24ac0b24dc9906e 0x372e059833d1257 0x14d46e6cda3106d) (w 0x373e2e5884d0a7e 0x5dc39e8bfd0ebd 0x98c38d87a702f6 0x26926e8c26904de)))) (q (q (q (w 0x2cc3af8dc1022a 0xeb41aa87fb0bb2 0x2a7430d86a8934b 0x269469f8daf09d6) (w 0x17dc6e78851051a 0xd543fd87e30166 0x37441d782f3075a 0xf9230dcb570efe)) (q (w 0x1fc38188370d3e 0x371442389d1109a 0x181438d85cd0b96 0x1d7c42988d502ee) (w 0x17640598db91672 0x2d5c3bf8dd10ff6 0x172c6e34dcf8c36 0x373c39e81750ebe))) (q (q (w 0x371e5ab877f1ba2 0x26963bf8db91349 0xcec302815f0cf9 0x19646e1892910a6) (w 0x13ac0ba86a90ebe 0x35dc14689a50e7a 0xbcc30d8dc710a2 0x37441d683af06aa)) (q (w 0x1fec3f180b30efe 0x172c426415f96ae 0x345a4d2c5350c37 0xc7c2de4dc78d9a) (w 0xac51b4dcf8b22 0x5c409680fd1ba7 0x375602c8cb702de 0x51c4d381ab1631)))))) (q (q (q (q (q (w 0x1d7c06880d906c2 0x2ff44838db302e2 0x241e41b808d0ff6 0x2a7a6d9c0d1134d) (w 0x344245867d1272 0xbcc65b8171145e 0x1e9c3f18c0100b2 0x37140468dc89baf)) (q (w 0xcac29e89be9b93 0x8744d0884d0ab6 0x213c3d3821b0406 0x89c6698bc8843b) (w 0x213c3d3821d0656 0x19646a68d709793 0x36e459c8dc110a6 0xa342fb85d90166))) (q (q (w 0xeb41aa87fb10a2 0x13441f083d49ae3 0x2a740f78bab0a22 0x21344278bc903c6) (w 0x20dc4f6853f0a72 0x36fa1eac08d010e 0x35c41ea824d14aa 0xf561d683af1346)) (q (w 0x83c26480510cb5 0x6fc10e81a7140a 0x212c046824b049a 0x213429f853d106e) (w 0x26946e485cb109e 0x22b40ea8a44843b 0x329a0eac487153e 0x23441b8a9f07e6)))) (q (q (q (w 0x1e9c5568a5500b6 0x211c4268cb51b5e 0x14463fd85cd0b96 0x269410e8271109d) (w 0x135418f8ce8843b 0x51c016802b1802 0x5c405b8c6501fa 0x1744046890702de)) (q (w 0x14e4426884b106e 0x213c3d385350a6e 0x17dc138826904c6 0x57c10e8851051a) (w 0x1fec3f185d916ae 0x17643f1821d07aa 0x2c0a10ec15f16ae 0x328c4a183d5955a))) (q (q (w 0x241e0468cb7106e 0x242c4d3804d1839 0x5c4551811301a2 0xd8464f890702de) (w 0x1d7a483cbfd0ebe 0x1c6c39e81811bae 0x242c09581d4934b 0x235404680870c0a)) (q (w 0x7bc1ca824d10a6 0xdf40f18323153a 0xd541d780b31b5e 0x1ec38d41d5875a) (w 0x1d7c1c3818114aa 0x250a0eac73d03aa 0x20dc48586351946 0x21c04086610c0a))))) (q (q (q (q (w 0x37146e08853011a 0x17640598db91672 0x35aa0eac1d50ff6 0x2ff43af89ed86c2) (w 0x9a413187a704a2 0x29164268271109e 0x1cf40c08dd50ebd 0x57c3fd85cb148a)) (q (w 0x98c3d3826f0e36 0x2692522cb5704d2 0x21446bb828d120e 0x213c3d38607148a) (w 0x9c4134826f04c6 0x2d5c3fd87e30166 0x752483c21d02be 0x14444288d77051a))) (q (q (w 0x241c1d683af1346 0x1fec5ab815f043a 0x18420afc5d90fc6 0x9cc6db41d581ae) (w 0x2d040b781710e36 0x1734423421d930e 0x8840ab4511824a 0x261e161810c920f)) (q (w 0x92a4d2c5c51099 0x12144e84a4580b6 0x34cc6db816e96af 0x2f265a0871b00f6) (w 0x296a60ec12915a1 0x171c5564a5b8166 0x32d6213893c994f 0x2f6a6b8c15f10aa)))) (q (q (q (w 0x123442a4db78a7a 0x61438d4dbf82be 0x20446df875f1ae2 0x36fe6e8877e9ae3) (w 0x11d404683f3106d 0x1c0c068869f02e2 0x213414685350cfa 0x2cc2e185c510a2)) (q (w 0x37062e38847109e 0x2ab46e0841d153d 0x2d1c2e3848d127a 0x1e9c305837b1b7e) (w 0x9c41348263109e 0x57c42a87e30ff6 0x36fe46a88531ae2 0xeb40af85eb10a9))) (q (q (w 0xeaa6dfcd711b7e 0x1e9c1bd8dc1863e 0x1e9a6e2c26904c6 0xeb41bd837f121e) (w 0x21546b88dbf1b8a 0xdfc3d3415f82be 0xc8c27c85c09ae3 0xdec1bf85ed0f4e)) (q (w 0x37043d344f9927a 0x8dc16983388b83 0x36fe4df85be8bdb 0x37326e2c421106d) (w 0x1f246e4c53b0a8e 0x17b605985ec9b9b 0x212c4278b2b1529 0xa2c69a8b029ba3)))))))) (q (q (q (q (q (q (q (w 0x34d605986350cc2 0x7e40fa806d1439 0x8dc11d82f905ea 0x2cc31a895915ae) (w 0xd6c2d381b71a6a 0xb2c11b4dd58c12 0x182431a895915ae 0x17b21c4c3890166)) (q (w 0x28ea2f6c8a70cc6 0x19d43b882cd059e 0xb361ad80b30bda 0x185c355849d09c1) (w 0x7d400b86110c2a 0x226411b82dd03f2 0xa1414588a7129a 0xf0433c8675051a))) (q (q (w 0xd6c30480b30ee2 0x10ac38d42cf836e 0x96412b884f0bdb 0x1ab40fc80049477) (w 0x126c19c81b5014e 0xa3435b86a914b6 0x1e9441288511b2e 0x1bec2e58dd78166)) (q (w 0x1dc433a894d0cc6 0x1e946e68a3b059e 0x258428088251092 0x20441ad885311aa) (w 0x1f8c0af87c910aa 0x31443b842cf8ff6 0x148c2554c518166 0x17b612b85ec9bb3)))) (q (q (q (w 0x6dc3d7884f18a2 0x1ebe42681fb10aa 0x376e29281a90129 0x184430a86170d56) (w 0xce4637828d0516 0x6b433189ff007a 0x1dc46288675036a 0xf60fd835b0166)) (q (w 0xb3c42687af1476 0x1e94424882512c2 0x20446e687c90fc6 0xb3e3fd815f10aa) (w 0x130c27184090789 0x1aac342849d097e 0x184430a80050c2e 0x253444c82dd002e))) (q (q (w 0x7d414682850516 0xf0433c867503f2 0x2cc56b877118a2 0x6dc2d3835b0c12) (w 0x185402f871a878b 0x20dc11d819b0846 0x37544ac81f903ea 0x209431a8d350712)) (q (w 0x182405987a51092 0x17e0db85a706b6 0x191c4b28c1b0bc9 0x1d7a1c4c0b3046e) (w 0x31c438d8409830a 0x11041de449d8846 0x17c24e8a9f0906 0xf1417982f905ea))))) (q (q (q (q (w 0x21543d28849104a 0x304202fca3b0a02 0x16e442884970afa 0x1f8c27685cb15da) (w 0x138e2e58850878b 0x1f8c0598339051a 0x1dc433a866306b6 0x126c2c285668cf3)) (q (w 0x1430a86ad0336 0x1aa40da81ad014e 0x35dc14680b30d6e 0x7d42e5885114b6) (w 0x198c37d867903f2 0x20943b88675129a 0xd6c3f187a51092 0xbcc6bc46798a02))) (q (q (w 0x28ec02f86790d0b 0xe2202fc8550fc6 0xd6c3048c5105e6 0x6dc342803c8713) (w 0x21340fd8a3b0712 0x20446e682cf00be 0x1f8c3d28849104a 0x1fec42a815f0f92)) (q (w 0x17e2a0861a807b 0x8da11aca190469 0x6b416c42cf96c2 0x2cc16743898602) (w 0x2b42167c35503f6 0x19e605981210516 0xb7a167c1ad059d 0x6420b1c23d02c6)))) (q (q (q (w 0xd7c0b181b5035a 0x19e456883390246 0x188c330895918de 0x36c233cc0b30c6a) (w 0x35c0c846858ba2 0x35bc16f830101aa 0x2cc31a8661036e 0x6b435b47af851a)) (q (w 0x126c3568d910c32 0x1404342835d0f5e 0x18d433087a51092 0x19e40fa81f90166) (w 0x213233cc77f051a 0xb440b247af83f6 0x4846d042d1847a 0x2864495833e9433))) (q (q (w 0xb5c16981ad0c2e 0x592495c0b3036a 0xb56059833505aa 0x185a576c1fb0c35) (w 0xd7c0da81ad1432 0x2b4419c8c6f02c6 0x18d4311866112b2 0xac45bb41638166)) (q (w 0x2d862a38dc49433 0x27425bbc51d1b45 0x24a45628c118b9a 0x57c6e680b3067a) (w 0x23543fd877f0a22 0x314642a88530c0a 0x1a403582cf14f9 0x25642e5884d05a2)))))) (q (q (q (q (q (w 0x1c0c31a8ad112ce 0x2cc3d28849104a 0x57c6e687c90fc6 0x181446a877f0a22) (w 0x2154628835f10a6 0x2742167c03d0ff6 0xd843af82cf090e 0xb3e42a87fb18a2)) (q (w 0xb3a0eac0d503a9 0x1fec0af87c915da 0x8f40db8dd0859f 0x181c42788cb18a3) (w 0x19a44948945158a 0x259c4ac82d098df 0x1e9a168c7030c6a 0x16440f58d3584ee))) (q (q (w 0xc942de8b8f074e 0x19344b3816509d6 0xb44303884f18a2 0x108c38d42d18fc6) (w 0x1bc0318837171f 0xcf41aa82d11adf 0x1f8c0598c6f067e 0x8f2168c77f0a22)) (q (w 0x372c33482d7128a 0xcfa637c0b3067a 0x1934494896705aa 0xd74495823d0c8e) (w 0x35bc0598c6f06be 0x1e94424882505a2 0xb463bf85110fc6 0xb5611c825b18a1)))) (q (q (q (w 0x1d7c16a83611861 0x108c38d848700c6 0x2cc168814513a2 0xb463bf85110fc6) (w 0x7e40da81ad14f9 0x2e2c27542d583ea 0xb3c57682d08a23 0xf46e688550f92)) (q (w 0x2132167c7fb02be 0x1bb42f185d116ee 0xa3405983390cc6 0x121c3af42d18c0a) (w 0x274416883610c9b 0x18146a68163028a 0x21543d28849104a 0x21441468d770efe))) (q (q (w 0xc9427586a885a3 0x8f40db8dbf05e6 0x19a43338945123e 0x211a495c7e30166) (w 0x193609281150c9a 0x193419f88cb1255 0xa343bf80b3109e 0x96c619492b8fc6)) (q (w 0x1d7c38d836100c6 0x5144e884870846 0x214c495860702c6 0x1e94424882505a2) (w 0xa346bb877f10aa 0x365a168c7e310a2 0x2cc37f86790dae 0x21543028d7710a2))))) (q (q (q (q (w 0x17444e846799a9a 0x59233cc6791257 0x1a141aa83370a22 0x1dfc059870312ce) (w 0x1f8c428828d1aee 0x43422c8a948d0b 0x59406884eb064a 0x36865a386a898df)) (q (w 0xd543f180b30a22 0x18a4494891f0676 0x213c3268c6f0c4e 0x215405986850c0e) (w 0x35bc428828d1aee 0x21343f1867910a6 0x1dfc6e682d103f6 0x7ec426892b0f92))) (q (q (w 0x1fec6e682cf05a2 0xb3e01e815f0f92 0x9ec13b8daf0b81 0x29bc42782d19b86) (w 0x29f402e871a8a23 0x1e9c0da81ad04ea 0xc7c19182370472 0x1d7c6e183ab04a2)) (q (w 0xcf41aa836106be 0x1e94424882515a2 0x18d44ac8ac51252 0xf8c4ef405d8166) (w 0x26fc669827b04ee 0x29bc2be851b109e 0xf8e42585e50bce 0x2cc2a081fb14c5)))) (q (q (q (w 0x29f43568dda8b83 0x6dc0da81ad000a 0x21340fd85c1047a 0x18d452f89590b96) (w 0x1e944248825158a 0x4a402f855d0166 0x31c454f464d824e 0x211c556864d0cf3)) (q (w 0x5bc02d88530c0a 0xb72326c5cd0226 0x16c068823b15b2 0xcf2342c16f02da) (w 0x1934562892915da 0x235442a88530c0a 0x57c3e482cf00be 0x24ae3fd80b30fc6))) (q (q (w 0x8ea531c2f305b5 0x31be0b88aed80b6 0x22ea6dfc2551781 0x33ec27048bb8166) (w 0x13861458a7d000a 0x5c41d780d11291 0x252611b805b04a2 0x8f2523c1b7148e)) (q (w 0x2b4c19e49499292 0x2a7c5bb80b303f6 0x1734569c855109a 0x1f8c326892b0b96) (w 0x57c3e482cf0ff6 0x2154429860511aa 0x5bc02d82348c9b 0x2cc0898337066a))))))) (q (q (q (q (q (q (w 0x2a7c525890a846b 0x5c402381310256 0xb74068833582da 0x19244a2891f0c06) (w 0x29f401f850c9257 0x34431b82db0352 0x6d40d681710c2e 0x236411b805b036e)) (q (w 0x18d452f89590cc2 0x2dde0fd80b3158a 0x33a267dc92b046d 0x242c01684d50842) (w 0x5c40b78aa3025a 0xfdc05286109b8b 0x20c0448a391216 0x2a7c0d48dc500b6))) (q (q (w 0x185c2e68637108e 0x6dc0da81ad1096 0x7ec5bb8cfb0356 0x9440f385cb109a) (w 0x2d1c1d683ab0ebe 0xd541b0835f06ba 0x214c46a86050c9a 0x2cc3d28849104a)) (q (w 0x15743fd88550fc6 0x1f24167803d00be 0x173455643f782be 0x345c19e884f05a2) (w 0x2cc32389451252 0x24a4089833c8c9b 0x252402d865902de 0x25260fd80b3047a)))) (q (q (q (w 0xcf42e685111559 0x2524323892912ca 0x6dc2e5884d03f6 0x29f2288c05f0166) (w 0x1704528850b0082 0x181c68b851d04a6 0x5bc02d823918a2 0x1e9442488250226)) (q (w 0x25240d681b50166 0x172c42681fb0c9a 0x181c6e8404180be 0x7ec02f804100ba) (w 0x10628885cb109a 0x2a7c5698c711559 0x172c02085f30b9a 0x2ddc30d404190aa))) (q (q (w 0x15743d28849104a 0x19e202ec60700be 0xb44427805d0b9a 0xeac3af825105e6) (w 0xd841af835d075a 0x10642a804106aa 0x89438d80210145 0x2a8c508825b01fa)) (q (w 0x2ce41d78dd102e2 0x94402d8dc3075a 0x17c0598237047a 0x169c2e5884d03f6) (w 0xf43f183f70082 0x57c3e487fb059e 0x198c37683e280bb 0x191c4b283e280bf))))) (q (q (q (q (w 0x17c19c82d300ba 0x7ec2f788550166 0x1042d385cb109a 0xb3c01e87e307ee) (w 0xf8e0af87c90ff6 0x17408982d3067d 0x16c4ac862302de 0x213c53d88c30da2)) (q (w 0xeb43af825105a2 0x7ec1f1835506c2 0xfdc02085cb109a 0x57c3e487e30166) (w 0xb3c01e87fb10aa 0x247c5238ac48083 0x19a43338929128a 0x1762a280b30672))) (q (q (w 0x2c0c33081130d09 0x151405982d38c6a 0x2c6c6d943e3836e 0x96c6d143f782e2) (w 0x16c03e823b0e36 0xf8c2e88a9f07ee 0x21340db85450166 0xb7a02ec05d03f6)) (q (w 0x24a448f8a5b144a 0x1741f1c6470c92 0xa346bb80b3036e 0xb4a288c7e310a2) (w 0xa346bb80b31b92 0xb4e42a860510a2 0x44c34289030cb1 0x944576461b8bfa)))) (q (q (q (w 0xbcc06883af02e2 0x186c326c8bb134e 0x215405982d30bfa 0xb4e428828d1aee) (w 0x7d417b80ad0321 0x375c6cb856903f2 0x24a451086610672 0x372456286351606)) (q (w 0xa346bb80b30b82 0x353442a860510a2 0xeba0c8c1ad036a 0x199c128891f14c6) (w 0x186e05983391866 0x283a342c1271b29 0x185c35582f70936 0x7d434286110c2a))) (q (q (w 0x16c068861b03f2 0x2094089816f02da 0x213414687a51092 0x1846331892c85ef) (w 0x21446bb82f714b6 0x7ec308833885ef 0xb4a308c28d0166 0xa346bb80b307c6)) (q (w 0xbdc0c842d390a2 0x184416981b5035a 0x18143f188510a22 0x6464298d4d10aa) (w 0x16c454f84db1b45 0x16c36f8635145e 0x1adc11d894d0cc2 0x2cc2a281b71256)))))) (q (q (q (q (q (w 0x139c54a884e85a7 0x126c35686190916 0xcfc6cb85b103f6 0x25344948a210dbe) (w 0x212435b82350cb2 0xd7c14680b30f4a 0xeb412882d306ba 0xd545a383610ebe)) (q (w 0x21446bb86051a9a 0xf7c274423590aa 0x1b7c56285b30b62 0x2b4217bc6fb1442) (w 0x15040fd867d144a 0x2cc17b8d970936 0x1814428828d1aee 0x24fa17bcd4d10aa))) (q (q (w 0x25140fd88d9163a 0xb6c507865d0936 0x1ae417b833501a2 0x8d40d686190d5a) (w 0xeb43af825105a6 0xd841af835d168e 0x18146a6819106aa 0x2cc3d2884910a6)) (q (w 0x21441468d7710aa 0x2cc1f141918fc6 0x17445564235851a 0x213c32682d10ff6) (w 0x2524426805d0c0e 0x215405981b7046a 0x1f8c428828d1aee 0x1f2402081911b9a)))) (q (q (q (w 0x57c01e82cf0ff6 0x2ab417988ba80bb 0x8ec1288dc3075e 0x21342e883f700b6) (w 0xa3405982351292 0x7d450c867c85a7 0x185419c80d10d56 0x4a431186d702da)) (q (w 0x18d437f81130d0a 0x2cc3d288251606 0xbde42681b5051a 0x1f4619825b0e35) (w 0x2a8c0a343df80b6 0x7e41ef83e382de 0x15ac21986150076 0x18640cd86ad0936))) (q (q (w 0x179442785850a52 0x1b5c37683c50bce 0x1d7c3dd86670cc6 0x211c17b8a9f18e2) (w 0x2124412884d0ba2 0x6d414680b30f4a 0x17442582d3035a 0x21446bb81911b9a)) (q (w 0x215401e82cf0082 0x57c3e487e30ff6 0x7ec02f833885a7 0xa3442a80b305a6) (w 0x64402e87e310a2 0x1f2401e82cf0082 0x2d9a02fc7fb02be 0x17402f8607137e))))) (q (q (q (q (w 0x1f24020819110aa 0x57c01e82cf0ff6 0x19c638883680bb 0x17e059892b0476) (w 0x1b1c2b385df0aa1 0x181c37f88ad0dae 0x213424d85d10cf2 0x16c51785d685a7)) (q (w 0x18dc16985011186 0x17c0db81ad0c2e 0x213c13a86070e36 0xc7c19182d10f4e) (w 0xeac3af825105e6 0xd841af835d075a 0x6446e6805d06aa 0x1044288d77051a))) (q (q (w 0x212442a803d059e 0x1f8c3fd80b30f4a 0x213a01ec15f0f92 0x170c01e40418a56) (w 0x17e2a089a480bb 0x10d430a81f91839 0x159c2b585810156 0x1a4c0598ac51442)) (q (w 0xdfc5fc87a68323 0x136c02042cf86f6 0x8ec260825109b2 0x5e2a28017003a) (w 0x159a00ec37b1ae1 0x1aac0cd849b0b06 0xb3e16783ac8083 0x1a603580690c29)))) (q (q (q (w 0x2d3a035c5c310a1 0x160c30c42d185e6 0x2ac24d85690d5a 0x2b1451080410322) (w 0xa3403540ab8166 0x646561875e80d7 0xb72169ca3b0745 0x253444c84e1002e)) (q (w 0x19d40fc81f5114e 0x213451d83a31a36 0x2cc3d28849104a 0x5e0db85450c1a) (w 0x5c0fd8a3b1a35 0x6dc2a2860d0166 0x2cc51d83c0802f 0xd74146801686bb))) (q (q (w 0x1d7a00bc1b70c1a 0x5c1e0c359091a 0x1f8c035803c802f 0x104271406b8ff6) (w 0x29c0fc81f50c2a 0x1bec16d833b0672 0xe8c33a894d0cc6 0x2124412884d1476)) (q (w 0x6d400b80b30f4a 0x5e306835d035a 0xce4331867505a5 0x2cc035801703f6) (w 0x235440889610c1a 0x57c3e4803d10a6 0x1dfa00bc7fb0fc6 0xf0400b40a789d6))))))))) (q (q (q (q (q (q (q (q (w 0x5e01e87fb1022 0x372a169c17b0e35 0x9dc427435d80de 0x5143178164878b) (w 0x170442643df8efe 0x10d62e38db087ef 0x102270c1251ae9 0xe2416c8615036e)) (q (w 0x3540fd81f903ea 0x2b44510866101ae 0x2cc56286350cfa 0x13a60ea861689c7) (w 0x1e9c0fc81f50552 0x94413d82770472 0x24ec41b806f059e 0x2692167c2db09d6))) (q (q (w 0x24a419f851183f6 0xe24167452b8166 0x213c29586470cb2 0x13845ab84e30c16) (w 0x2124412877f00be 0x214c3f180b30f4a 0x8da167c85111aa 0xe260598339167e)) (q (w 0x9441d68381194d 0x44c0b7805b0476 0xe22271c05f0166 0x19644a289290a22) (w 0x1f8c05982d90cba 0xe263e4805f11aa 0xbde0db85c105ed 0x7d405586150081)))) (q (q (q (w 0x94456888d903f2 0x5b41d6805b0226 0x2564068835502e2 0x18d433e82f71442) (w 0x171c4238943158a 0x2124412893b106e 0x214442980b30f4a 0x6b40da81b700be)) (q (w 0xb3c46a87e30712 0x8d4271405f8f92 0x213a055c7e31176 0x214c02f860b135e) (w 0x7e40fa84e880bf 0x21244128ad107be 0x5142a380b30f4a 0x8d641b877f00de))) (q (q (w 0x2c0c13d860b109d 0x2ab41aa801d153e 0x2b0c5a383af0b8e 0xbcc49d88370a8e) (w 0x5c035805d00be 0x1f243fd885311aa 0xf5200bc03d02be 0x12142a3860f153e)) (q (w 0x26bc41b884f091a 0x35dc14683c11276 0x1fec408805d10a2 0xf40af87c90fc6) (w 0x1ae19285bc80bf 0x2e2c2758b570cf9 0x14ec059843506aa 0x1f8c14681dd109e))))) (q (q (q (q (w 0x14ec21a42cf8efe 0x1f8c14681dd109e 0x8d40bd8b8e85ef 0xabc5c5873d05fe) (w 0xa3416782f706aa 0x8d63bf84e10fc6 0x212c5c583650039 0x22ec35481b709d6)) (q (w 0x199c48f828d0166 0xb3e3f184e114b6 0x64217bc4f91715 0xbcc17b873d02ea) (w 0x5920c8c77f059e 0x2cc32f89671ade 0xd545c584eb1b42 0x138411a85f30322))) (q (q (w 0x6463f180b30efe 0x9e411ac1810e35 0x212c1fa893c859f 0xa3405581ab036e) (w 0x21443f18d770322 0x2cc4e086b68157 0x6dc26a884a8323 0x20dc03381910356)) (q (w 0x10741f383e10e36 0xc8c3d3893d04ea 0xeb41d58251063e 0x213c29d80ab06aa) (w 0x21443f18d7703ba 0x1d7c167801c8157 0xbcc1d78ac30756 0x17417b873d0156)))) (q (q (q (w 0x1f243fd801700be 0x307a00bc03d02be 0x309417583951152 0x12646ce403d838a) (w 0x16f415d8b3680bb 0xe54107824880bf 0x57e2ce88508157 0x32520c8c1ef15dd)) (q (w 0x5c2167c4db0df2 0x256405988d900b6 0xadc15e82ea85ef 0xe2634a843685ff) (w 0x29721e0c0b31b6d 0x33aa1eac54707e6 0x12cc2a743df837a 0x36b410e877e886b))) (q (q (w 0x1cf41848644843b 0x44c58d890500b6 0x21340fd83f3124e 0x2cc03c88510b96) (w 0x1fec1ad86090592 0x20446d6877f108e 0x306a270c547002e 0x1bb456b85e505e6)) (q (w 0x2cc4258d8b13f6 0x2de43fd835b0c12 0x1f242a388550b96 0x108441b8811043a) (w 0x13a62458a9489c7 0x7ec1f98927155a 0x138442984e3109a 0xd6c059821d0f92)))))) (q (q (q (q (q (w 0x20dc40887fb10aa 0x2362271c8470842 0x2a52275c1fb1862 0x17b43e444f98906) (w 0x204427c84e3043a 0x24e441b421d935e 0x1d7c3e4848b09c2 0x36b43bf81851682)) (q (w 0x138441b44e39022 0x34cc0b887c900fa 0x20446d6877f01c2 0x2bf442844e1802e) (w 0x19dc42689650b96 0x1cf418487711b7a 0x213c271871b09c2 0x20443fd835b043a))) (q (q (w 0x138e18d8d7889c3 0x1cf40c381831b55 0x2a9438d44e389c6 0x121c241875f030a) (w 0x9645e487c88a23 0x214c28884e104a2 0x5c6d6877f09c6 0x215410e884f1022)) (q (w 0x614213871a843b 0x874246893d0ebe 0x3424204421d9022 0x11c03e890b0e36) (w 0x38448281711496 0x2a7c6d6877f0592 0x61c5c744e18a22 0x144454f84e10e7a)))) (q (q (q (w 0x8764088017043a 0x36bc270cd870f4d 0x5c10e830b0622 0xebc13c8dae89c7) (w 0x138e10e84e30756 0xc54276827115c5 0x1e9c00e8d868a23 0x5c10e830b0622)) (q (w 0xebc13c801c8a57 0x14ae10e852b0756 0x15a63b5857f0edd 0x160646989f910d5) (w 0x6a2efc3bf09a9 0x16c0d5822f049a 0x172c4e9422f84a2 0x18462e589da8bdb))) (q (q (w 0x186e113821f19a5 0x18be29f8535107d 0x19162a385451075 0x193651e8bcd0e65) (w 0x197651e8a710e6d 0x1cc22efc1ab0bbd 0x28b232fc737071a 0x6dc4ab4677801e)) (q (w 0x18d233cc5a70a8a 0x14ec41f46858b3a 0x64c17546938a8e 0x1da41b188808d2b) (w 0x1be61418b028d73 0x1e9641c811f0eb9 0x1db2424c1c119d5 0x16fa469c7550b42))))) (q (q (q (q (w 0x4d4099490389da 0x2c0088c4c8267 0x1c00481489257 0x24b601b81108293) (w 0x21e234ac1970d29 0xa5c6af493f9482 0x2f5c64a4943861a 0x16941468b029293)) (q (w 0x57e0af8852929b 0x258623a8b4308e5 0x32424d2c4590215 0x20fa4dfc37506e6) (w 0x1c024e0c83d0a3a 0x27e6007800b0022 0x1e124fdc9fb1095 0x5a2507c78d0b3e))) (q (q (w 0x443754169825a 0x281250cc00f0016 0x1852516c55b044e 0x22ea093c1270252) (w 0x6ac65c41298506 0x28e60fd8af8945f 0x15040fd86bf15fd 0x28ee10c86768d7f)) (q (w 0x3c00885a50dd1 0x1dd251ecbdd0016 0x1fa2520c78b0b4a 0x1fba523c5a50b46) (w 0x31a226ca47089a 0x1bc41e40c7836e 0x1434237856a948f 0x21d46b2887888df)))) (q (q (q (w 0x35944044a5d90d6 0x1e22531c801100a 0x303442f46b18d62 0x202443c88870eda) (w 0x1e3408a87a094e3 0x2b0e40488870eda 0x2b4e40281fb10e9 0x2b5e3f985a1110d)) (q (w 0x2fea576c25b0e51 0x69c13f4aef86f6 0x1bc3bb4af9834a 0x31144024aff8ff2) (w 0x20fc12d87189687 0x5462b8af096af 0x2e3e1b587a696ef 0x1e9a5e4c0670e35))) (q (q (w 0x361a5e6c36b06da 0x9d43d34c1b86da 0x1fb42d0887e983b 0x1ccc2d387409863) (w 0x31161858d429867 0x44007800b0f51 0x31461bf8d86989b 0x329e13a827d1431)) (q (w 0x32a265cc279121d 0xc4448d4cd383d6 0x1d7c606884c9237 0x20e4033871c981b) (w 0x215460687fa99f7 0xbfc6754c0d908e 0x20e467d840c9a37 0x2cc3fd4d6f88ea))))))) (q (q (q (q (q (q (w 0x21144e085e69ae3 0x214c6a685e49aeb 0x11640664d4d90aa 0x9d41d340cd82ae) (w 0xdf41bc8c4c9af3 0x241e1be89069b0f 0x3941d583791a1d 0x23bc2b988ae81cb)) (q (w 0x2022457cabb079a 0x1192687c8010b3e 0x3dc0cc40238046 0x1d45414d8b81de) (w 0x16742cf886e9b2b 0x2b0e56188789b2f 0x1726cec5a31105 0x12c28c405d8b46))) (q (q (w 0x14b42ad84c70146 0x9f40078055040a 0x156c24f8a86840b 0x8140c980110a5a) (w 0xc2c0e484290046 0x2adc43e402384fa 0x7ec43d42059102 0x33a444a44299016)) (q (w 0x24fc02e887e893f 0x221c441887110f2 0x7244c9405d9012 0x6944244a879516) (w 0x365c6ce88709093 0x816102887e9b2f 0xea40d281c11735 0x314a6cec31104f6)))) (q (q (q (w 0x23441fb4da18d9a 0x2c67e43f78ff6 0x22b45094cfd801e 0x9ec2778a049427) (w 0x64c6b444ef8346 0x3c476800b0022 0x36ae111827e9b47 0x312a6d6c2c51af9)) (q (w 0x6ac6d8c1fb0b3a 0x2ad606d8ab49b67 0x1bba4a4c9490aa1 0x1db26dbc51d0b3a) (w 0x1a926dec72702ee 0x35b443c8ac30a82 0x252629d89488d4b 0x118408684550571))) (q (q (w 0x103a15cc0e91abe 0x26b4456823b0976 0x314c36886c712b2 0x33aa22ac25b0a8a) (w 0xadc57144bb966e 0xb3e2cf82ce9587 0x33fe5718cff19d5 0x1c84391851d1995)) (q (w 0x371614b88ec9b87 0x31e26e4c4db09bd 0x31e643e88751aba 0x31d266ac51d19a9) (w 0x21cc437886b0afe 0xdf44e24c7590da 0x373628e86fc938b 0x7046e8c1eb099d))))) (q (q (q (q (w 0x35e61b68d789bab 0x18d26ebc3fd0d29 0x15d46ea4ddb8726 0x377e537885a9bbb) (w 0x29ca6f0c6231819 0x7246354de380e2 0x1c430f46958d2a 0x31ae0788b208c3f)) (q (w 0x1d726f2ccc11595 0xf563b0876707aa 0x11c0488bb31325 0x240e789749767) (w 0x37a602381469bcf 0x37ae05183e90071 0x1db444184b710bd 0x5c26f6c809110e))) (q (q (w 0x37be07a816d1766 0x379c6f8cc3f02e1 0x3ac0cf4df381ea 0x1c9c03388429beb) (w 0x100e20187249bef 0x317c178834f02e5 0x7c04e4df98392 0x354607a8d50813b)) (q (w 0x1662445c22b1115 0x38c450459982ce 0xac60c582b09143 0xcea653c279194d) (w 0x2cc19e433b8166 0xcfe059833e867b 0x1eea19cc0b30671 0x2cc46c47bb8166)))) (q (q (q (w 0x1ade2d286b691b3 0x36d2603c491180d 0x2cc5ed4db58c1e 0x1660d3805897b7) (w 0xe7a354c5a50d51 0x13dc288439f8642 0x14463058cca89ef 0x3ea275c0b309d5)) (q (w 0xaf468040fb9ada 0x19060c686409997 0x230a109c18d0425 0x2cc49348c38166) (w 0xb362fb82cc924f 0x19e216ac18f05a9 0x3c46fa4679872e 0x2b460598ad09a03))) (q (q (w 0x29b248ec5471239 0x63c53e4a6d8166 0x2b3e0598ace94fb 0x362225bc0b3096d) (w 0x167c63c4d898a7e 0x2526302894898f3 0x972020c59d0081 0x2dc2cc425d8c1e)) (q (w 0x2dde3008b768b33 0x1aa2449c5371125 0x14dc28846a98166 0x337e2488cde8a23) (w 0x29b251cc0b31471 0x181c5704a6d95be 0x2586248896095c3 0x264a6fac30b0f4d)))))) (q (q (q (q (q (w 0x28240b68df90276 0x31e44364df981ea 0xdac6954c7990fe 0x34ae1d583af160e) (w 0x3341d6822104fd 0xc44097836f1a12 0xba26fdc3130616 0x2f2441b42e98356)) (q (w 0x11fe13c847e9793 0x1e9a69cc30b1a71 0x2dba6fec9c71236 0x167c38f4b6f84a2) (w 0x47c3b34dff8e4e 0x380e2e08b031c03 0x37cc61f83111a3d 0x264a61fc0f502e2))) (q (q (w 0x5c40238d1f0452 0x1e2702c0f502da 0x38260598e0786c2 0x12642848231097d) (w 0x382e2e289fc8463 0x22644ff82311159 0x14ec28e85110d8e 0x1a5668f86948463)) (q (w 0x213268fc4db0461 0x136c1188e0d8ba6 0x1c6c425884f04b6 0x57c42a885310a2) (w 0x13341728a028463 0x253c27f842d099e 0x129c69583111bf6 0x8ac2ea82310ba6)))) (q (q (q (w 0x213c68f884c8463 0x34b268fc8551096 0x8c41d78b0715f2 0x28c45b64d2b8456) (w 0x34b653d88029463 0xeb4059835500f1 0x347c5a1c2511686 0x8ac02e889702be)) (q (w 0x5ba6fdc8550462 0xff420a8de7028e 0x9fc10c8e0f8a32 0x284410d8e0e9c23) (w 0x10b41938e11075a 0x67a707c311129e 0x4b428c83ff1652 0x36ac1108219019a))) (q (q (w 0x34246d783ad04fe 0x8c45b28dfb1c1e 0xc2c188822b094a 0x2d0c5764d2b9a56) (w 0x213c0af805d1a3e 0x1e2576c22b112e 0x17445764b439ae2 0x2bb642882311a56)) (q (w 0x345268fc849160d 0x34ae188816d05ca 0x28a4695813d1215 0x175c1158d1f159a) (w 0x20c2164d2b894e 0x5b40668d01129e 0xeb4110830b02de 0x188c37684b69b57))))) (q (q (q (q (w 0x18d4456875f0d3e 0x14ec059812d0e06 0x213c3fd88471216 0x2d940af8dab10aa) (w 0x9fc69585d1159a 0x2bb468f8311075a 0x255a5b2c22b0462 0x94440588ff0166)) (q (w 0x1d7c29d8e0891ff 0x23fc429884f0ff6 0x342455181ab00b6 0x57c1d68b6512ea) (w 0x2bb41158d1f0616 0x2cc03c48ff8462 0x214c42787fb0a76 0x23fc4abc35510aa))) (q (q (w 0xeaa118c8510462 0x37d46bc88ff971e 0x8c4576cc1b08fe 0x5c404d83ae96cb) (w 0x26e07083131392 0x33fa5c7c11f0edd 0x31ac11581cf05fe 0x8c41d58b6508fe)) (q (w 0xe1c6cf8694839f 0x1b3441689489a57 0x36ae0598d1715c2 0x21f468b86cd1291) (w 0x1edc4418807110a 0xef422489571062 0x30044a784230d26 0x57c0e78d2b0552)))) (q (q (q (w 0x87c128823116ca 0x28aa0e7c3ab075e 0x8c463581cf1bc6 0xc2c4ab84e0839f) (w 0x8c45b2847f039e 0x37d447f41cf90a2 0x7c04d80368463 0x38421289c902e2)) (q (w 0x2d54118409b9236 0xc2c69a42319236 0x246c270c3ab075a 0x242515c1cf11ff) (w 0x2d845a14b65808e 0x21441aa885510a6 0x73e51581cf0462 0x8c65098ab71a39))) (q (q (w 0x1d24515c17b0f19 0x5ec3904b438e4e 0x215457087870e86 0x9446b6815f0ba6) (w 0x30740e7884f075a 0xeac1858311075a 0x30762e989fc96c3 0x1e0438e817b0e7d)) (q (w 0x34d60bd87089a57 0x21545a1807910a1 0x11fc3d34b439ada 0xdb41b58b431bf7) (w 0x8ac60e8b6106aa 0x5dc3b74b43839e 0x38263c78b618e52 0x1daa707cd6d00f2)))))))) (q (q (q (q (q (q (w 0x38463c5872502ee 0x30747088e0f10a5 0x2d7c1aa836f0456 0xdb46fd81cf1686) (w 0x2d0e5a18b5f06d6 0x9d439e82d30efd 0xeb4188830b0f4e 0x1e9a169c1cf0756)) (q (w 0x255c4284dfb8622 0x13aa169cb4305a6 0x255c1d54e0f824a 0x21445a182d30626) (w 0x1b3e367872c85a7 0x255e3c781750edd 0x2d0e3c481750ed1 0xeb418582751a85))) (q (q (w 0x350a709c47f0756 0x321270ac36d06d6 0x1d2a70bc36d06d6 0xde46a14e1992ae) (w 0x2a9270ecbff1c37 0x5d44c04e1f8906 0xe440c0874c9c43 0x246c0e7872d0e16)) (q (w 0x5d469a4e2385a6 0x34d60e786cf8d9e 0x9f448d8e231b5e 0x389616988ff05a6) (w 0x27142158d351c45 0x38944d183af1bf6 0x1d7a47fc2d311fe 0xfbc3bf871b02ee)))) (q (q (q (w 0x73c16988ff0626 0x23fc18983ab1b5e 0x368a0e7c2d31236 0xb4e10f836b19a6) (w 0x33ac005801101c9 0xb1458a43ef870e 0xb4c58383ef11ff 0xebc6698d7d043e)) (q (w 0xfbe0e7822b062a 0xadc16284f70b75 0x13b467f44f7862a 0x334c1f784f71952) (w 0xc546be83af05a6 0x5b20e7c22b039e 0x1c021f7c17116ca 0x35c22ddc01302ee))) (q (q (w 0xb946374b658b92 0x24ec41b4c6f8356 0x211c556884d19be 0x1fec5628699091a) (w 0x172424285c516ca 0x8ac705815f039e 0x73c69c8dfd039e 0x33ac0f08cfc96cb)) (q (w 0x35f41d7837106fe 0x73c69c8b65062a 0x2d9628e8510839f 0x1c3447584a91795) (w 0x1b425e5c51d1b02 0x24e453d848b1bc2 0x172c42688550b9a 0x334c5e488c299a7))))) (q (q (q (q (w 0x172c42a87fb109a 0x2a9c3d38275109e 0xeb42e782510616 0x27f2669c1cf0756) (w 0x13846694d358b96 0xa0c1fb44e1954e 0x73c2e781e115d6 0x2bac6ee84e106aa)) (q (w 0x202a1fbc1cf03c2 0x9441aa88031ad6 0x2a9e0e784e10b9e 0xaa42f285871b55) (w 0x24fc21481fb1446 0x18d43768393031a 0xd5455380b3115a 0xe942e783f704a2))) (q (q (w 0x73c270821f0456 0x2b4c0598dda87ef 0x9441aa83f7100a 0x73c27083a50b9e) (w 0x7846ee8aea87ef 0x8da575c8d1154f 0x303433489450f5e 0xde417f81ab0b9a)) (q (w 0x1fec57587af8f4e 0x87c12883f70bf6 0xfde0e784e10b9e 0xfde1fb85cb039d) (w 0x2bae0e785cf0ff5 0x17343af8aad181d 0x2ab642a87fb109a 0x213a669c11f181d)))) (q (q (q (w 0x268c3d3837d155a 0xfdc1d785cf0622 0x73c2e581cf09c2 0xfde0e7822b1a6a) (w 0xebc128821f0f5d 0x246c2e785cb09c2 0x2bac05981cf07ee 0x14c629889f689c3)) (q (w 0xfcc42647af97a2 0x20dc5e4868b081a 0x211c60684210cd2 0x1e9c21589c50b9a) (w 0x173c2e584e10616 0x13860e783f71236 0x172c270842119c9 0x21621fbc1cf07ee))) (q (q (w 0xfda270c5c11c06 0x1b4a0e7c1cf0b86 0x147424c81ab176e 0x1f643e787730afe) (w 0x1f4c00d87d70fa2 0x6f44cb43f78faa 0x21b42a1883e8da7 0x1aec288488d911a)) (q (w 0x214442584990a3a 0x2d9464346bb90aa 0x284c1188d3a932f 0x21cc1b08c748463) (w 0x1d1c69b874a9427 0x1b1c2a94aad8e56 0x2cca575c4db115a 0x2cce578836b06da)))))) (q (q (q (q (q (w 0x2ede13182691be9 0x9a45a989730e1d 0x73c3e4497384c6 0x9a46fa83aa9793) (w 0x2f241348bcd04c6 0x147459185109793 0x94464385d31446 0xdac1348a1906aa)) (q (w 0xc445e64b23843e 0x2f265e483ad075e 0x1bb44568537109d 0x57c6b8884b1a9a) (w 0x2edc1d58bcd86aa 0x73c5e48af112e6 0x30360428d46976f 0x81269ac7b90221))) (q (q (w 0x2f245e642058462 0x922118cbb7075a 0x8c45a981c51a26 0x2bc45db83af0622) (w 0x349a118c1cf1792 0x268c4864bb79666 0x2ede48d8bb704e2 0x2d541d6894115e1)) (q (w 0x73c1188bb704ee 0x25060bd87888463 0x21525e4c5cb0b01 0x2f3626d884d09be) (w 0x344e11885cf1ae1 0x3504693cb2d0f4d 0x1db428e8bd49a8f 0x288a6b8c80910f2)))) (q (q (q (w 0x9a41318379132e 0x265e1d783ab04a2 0xc44185839d1a8d 0x136c26f884c9a8f) (w 0x73c57889971a8e 0x137e46888ad0d8e 0xeac13482631c35 0x35146934d47875e)) (q (w 0x349e6a3830b0622 0x286226fc4df10a9 0xeac134826306f2 0xdf44ae4dab875e) (w 0xc2c18887a712bb 0x2ec65f4dab9b56 0xa5c176857b0b9a 0xeac1318387058a))) (q (q (w 0x2bc42e584a3075e 0x2ee11881cf0b9e 0x172c6b88bcd1095 0x344c46888ad0dda) (w 0x21ca425c2310b9e 0x172c4258887179a 0x212e689823111a2 0x89403d8c6b1bd5)) (q (w 0x2d0c0c083ad0e46 0x28643a2876904c6 0x2ec18583111096 0x73c11885cf15e2) (w 0x349c68984de8177 0x173c57885cb0176 0x2ec6d581cf0462 0x8c40e785cf15e2))))) (q (q (w 0xeb41ca8c8a8177 0x212e4b984df838a 0x173422283bb1259 0xb0c55a8cb30af6) (w 0x9a41d582c5052e 0x111618983af04de 0x323c68b86cd132d 0x18b450c8d43070e)) (q (w 0xeac1348263088a 0x128c05d8313075e 0x172c42588d11792 0x8c40e785cf15e2) (w 0x177 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,12550848575),(11,14362820790),(13,95663820357678),(14,1139528366422466728),(17,22655962938329228897502080622401189485860074209425),(26,828755250840281223),(30,1040432681274704047),(32,549957784193497929607120731413282958934050),(43,10603716638),(44,7121258451406152687760),(46,41875712504042078808148148795432960094),(47,623997044361407791257462661287),(48,133605361377481),(52,122406174417886809864421391),(53,136905573802137),(60,37783396492997436016934972),(73,927837191354318991),(74,13355929156955920621615),(76,968375087236792467),(77,1085473625350594713),(78,11275460745),(83,963870386419859479),(85,8633913992795529773222),(88,106115221364872),(89,516155),(93,623996742056048797373986504798),(99,7261394826717245441077138673819695),(102,56826155056903920744022156),(114,477900471950717255278740512902),(124,7933045807683017572498),(125,7121285487299312992319),(132,12214329375),(147,122407096840672632358789126),(148,443218199589719801987718234138),(153,963873135131844742),(160,837756402579759239),(161,981886983952629915),(162,117661569892447),(164,981886983952621703),(175,136355683942519),(177,95792390601553408898453790999291722044790856873164831),(180,716158662482206859),(181,12885680192),(200,1040455771153162409),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(221,10847144912192706764806),(229,819750800968704134),(230,1035927981531660455),(231,74961296891865898507026479),(232,1035927981128999046),(233,20106865613482366968483541180318138385),(234,117570471175457090184601610),(237,931042135182654066981214208041),(238,139104932995265),(254,163425616307353245215308726278),(258,23021416409799551443590724717382225411979642126392),(262,963857184830136335),(263,1053944578930204810),(265,247606446115881703097323814922),(270,14362869946),(276,101167351849095),(279,423372453121941519),(280,623996742129835773668824711262),(282,117657408086041),(288,127558852501670),(290,1040432681274720431),(302,4237577169922119083631046638158712068173692962),(327,6826119559474173952063),(328,11289920813158069854226),(332,851283146326794409),(334,1135041808822624435),(336,851282596369686674),(337,1089973376620331187),(338,56826413423925238221193362),(339,1089973376486105234),(344,1819518574713471015),(348,968375087236612249),(358,309520977762821076142776508458),(359,2596448044913134028023706866286639),(360,12952510521),(361,9187347847351838892209),(362,247607957310063223079140941863),(372,828762948696719399),(379,130872086713497819736834095),(383,103916131229862),(395,12416393279),(403,138554573168833),(404,1116998273120780440),(406,1116994424628682904),(410,963857741969014879),(412,1414163272303001642),(413,1414163272303001626),(414,1414163272302936090),(415,1414162721943142426),(417,133601266843678),(418,118209916428351),(421,106115422945461),(424,842269348727054478),(430,1906742115405528331646885341380630),(434,136904701386921),(449,1135012671898730652),(450,316947410622438425180156444710),(452,1837531325767770130),(455,10603733055),(456,7121294485151041167390),(457,8782738975628045114824239985582122),(458,96768768655499),(463,12953395353),(476,14942313105852063088706),(480,124826313759666119866302523),(482,963876435009052784),(483,1089990971021189321),(490,7342811698354348181614135569932316),(492,8892199937224012447774),(494,14430044295),(495,73146875104243433854066857),(497,8043618173089699971210),(498,12765628834200219279389),(503,7600842272124739649670),(504,299616552599050415966396022834),(506,15503794342),(507,188591443229077926092578176556917953273116056424513582),(512,15705137307),(513,8929151952371149299727),(515,109962840768558),(516,117658213687313),(527,16174973135),(532,9298212957725321977899),(538,7464243682763584366514178506907696),(539,1522279351851835410),(542,102815008669835),(544,16711753912),(550,133056343490679),(554,21269940102366528084776697200120045582),(557,235225534455054903770786086934),(563,601703846640862854327546560650),(567,503678053003407286058384147794367854493723),(575,106115154387089),(576,1116998273120706712),(589,194620672491619),(590,14362992705),(591,74962256293718162583183528),(593,15705358563),(594,16242229475),(595,16242262243),(597,2454431560583041301546289728946210),(603,63145348290971402350547985950191345693),(605,5111783787408652625982233968566452),(623,70730683712514855479410863),(624,318540520065256387246343290483804098412591),(625,117660227707025),(628,1974429),(629,32340979549718945017839630),(631,9298244509318174482601),(633,8523364137141049614495),(635,75264524470952838343073969),(636,1974491),(641,1728712),(642,63145347830456800377844448818769518618),(648,13577348635934797389872),(649,124809201148042),(661,139102583734417),(663,9335169526511208620205),(664,623996742093032377854448730280),(692,9298248970029465772060),(699,106115154436265),(704,131957100691567),(709,13724918087124272185396),(710,139104933011688),(715,309521584070549420860808593434),(716,85222285762590),(717,118207903088787),(726,127008022716551),(730,133055336636566),(731,7121271973751383515282),(733,5756041755717075517471),(736,316948317316762585062955171887),(751,127558851551271),(756,16443457692),(758,1094506661450473502),(769,15643415500136571977790),(776,1094487969752801310),(777,8486466158039661658246),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,1121528813870096557),(782,1121530463741853896),(783,111611101716619),(784,86744486120295427716988942),(785,3547451),(786,316950432973840415855403941948),(790,9298028306845622304814),(791,131955220668523),(793,14499591230488700059682),(794,15938563405315924803646),(795,3187043),(796,7084337941660231131200),(797,27587070084458534076700648891946116545352124661794),(799,3350823),(800,247605539200129040543652315146),(801,8929021365024385925136),(802,126457662529583),(805,11179303434298860486718),(806,1116992773347090489),(807,2596428236965589551626577588305934),(808,3186995),(810,133601266450462),(811,113812742332555),(813,932356186829086879),(814,1116998270905163831),(815,864786796167815192),(816,3547447),(817,3383611),(818,2744635),(822,118208171458695),(824,3350845),(825,80273610948675),(827,98967590625448),(828,38689426680315922522431502),(829,3547457),(830,2596440616365613470552250971996182),(831,113811198828694),(832,6752292044734167334958),(833,15052993570294320398402),(834,130568711429861604726652990),(835,3023183),(837,3481935),(838,3514703),(840,3187027),(841,131955220668463),(842,1040432681274564746),(843,13356005721448725102666),(844,3416411),(847,3514715),(849,80273610948709),(850,343045836670719712270572498431591024672815),(851,3285347),(852,11437499272096421175318),(855,8486326530506415587462),(856,8855148803289835233310),(857,3449191),(858,8486326528306385674374),(859,11437499272096421175334),(860,9298239962829606625341),(861,41875590779866033767957859824010919978),(862,32644945066125572801159182),(863,32342381646398029476257823),(866,1035908187906162790),(870,3481969),(871,711654513233231903),(873,8670811988390934077609),(874,160632553325371316884425004354507932778534),(875,3449203),(881,711654507393826841),(882,118209782210714),(884,1089951383434608754),(885,1080944184179867760),(887,2596457949944826978045973162868796),(888,10201325592),(889,2535600817008984079946625629782072),(892,443221224044320855583015526426),(893,3383667),(894,316950433342874386968502583358),(895,15495841547546895564862),(896,702641815480746012),(897,15790989452726248390718),(898,1116972981198831736),(902,13577348635934796931113),(903,124806650757288),(919,684627416971264024),(936,1053922586415644778),(952,11806479192865622130736),(953,2535600816706752625042968336105510),(961,702645109115781137),(968,711654509138894875),(969,127008760971369),(971,7121294494496553648182),(973,102266796490815),(975,12953518129),(976,94905289007684416478355482),(977,927821796849270862),(978,8043708243427744768027),(979,117659825176744),(980,981864992377716826),(981,9298280542511964954823),(983,623996742093032377855321178280),(984,105565600006207),(986,2842959),(988,92368641532038),(989,11585118278274758623261),(990,1135006073687965820),(1011,1040455770549117063),(1060,8929264565456276480169),(1061,614090803668842158225796554927),(1092,133605361377478),(1093,1080969473349263407),(1094,131956832059503),(1095,13208400242012188368963),(1096,13208400242012188368931),(1097,13208413754460270772294),(1098,1044962122311327951),(1099,131956831797359),(1100,3383655),(1101,76171514204273412018962632),(1102,2941231),(1103,3088695),(1104,968361341193633816),(1105,3449209),(1106,1094503917638443206),(1107,3383599),(1108,96768768532615),(1109,36574286196931022201487422),(1110,15237587130514961842238),(1111,74962367014717750265897110),(1112,2596448046424512694996076985827384),(1113,118208171548814),(1114,3481959),(1115,8892380082307343507486),(1116,118211728761031),(1117,292171985335611996830599266330),(1118,3547423),(1119,1058448728514674830),(1120,747749032988717620942231429162),(1121,37783101309035419011506190),(1122,8670739917045080899614),(1123,100617260548135),(1124,7084391984856363483200),(1125,132501754732559),(1126,105565331374143),(1127,102266795728959),(1129,1116992773615968284),(1130,136353804632183),(1131,136354878374007),(1132,11142315338119512449038),(1133,6125748266591521449312779784929294),(1134,102266258858047),(1135,932354533937168400),(1136,282280554095039643588122443794),(1137,968374535870169230),(1138,792729753094414482),(1139,133604085973038),(1140,132506721984685),(1141,14020088512500382261301),(1142,98968060395688),(1143,14430052502),(1144,3023207),(1145,837771247731761298),(1146,2629947),(1147,1728719),(1148,1044962122311065775),(1149,9187564043226314105007),(1150,559606930624056423382736355374),(1151,1121502422772408501),(1152,118208171557017),(1153,136905372786872),(1154,87421510426678),(1155,7121240444704224657556),(1156,113811198828698),(1157,117657543196806),(1158,810744701695393960),(1159,136902151110825),(1160,102814941265950),(1161,136901547139241),(1162,968361341327933576),(1163,6973580914923319853086),(1164,12359895055016271790142),(1165,132504104657065),(1166,232756606400986253084579938318),(1167,3449143),(1168,4612172442925231702064),(1169,9187347845151808798750),(1170,3383643),(1171,28413114401664562478006298),(1172,3416379),(1173,810742502202146832),(1175,1134987379708313724),(1176,864771402066083904),(1177,837749804301860922),(1178,9298028310144627409052),(1179,2028448957264014187371642338213922),(1180,1736911),(1181,2072783),(1182,2072776),(1183,9150639005139001606187),(1184,1080950779503910929),(1185,1094492919233421465),(1186,3481903),(1187,3121455),(1188,61147023406922231373194528528215171106),(1189,1058442130840731787),(1190,316947410733078338533331492890),(1191,138553096478876),(1192,9150454355355390771352),(1193,9298212923638247186507),(1194,819735405792378934),(1195,1134993977985957913),(1196,3547439),(1197,792729753295634571),(1198,106114617548957),(1199,139101174358189),(1200,7017998479299016757760075512365062),(1201,1040432131183337622),(1202,3416445),(1203,3514655),(1204,932341340804661275),(1205,9298239996920776065168),(1206,1794248),(1207,113810125045899),(1208,113812004135051),(1209,74962256293700018493595823),(1210,100616455315603),(1211,932341891634380959),(1212,8633787863964255625246),(1213,1116992773750186014),(1214,1080977170870689822),(1215,824254950485901447),(1216,810742502202212376),(1217,96217939001483),(1218,105565666492480),(1219,851281496790737046),(1220,102815008759955),(1221,819734300642762777),(1222,2007273),(1223,7932964739041501298752),(1224,716150965162065966),(1225,824241204979908742),(1226,842260551895662682),(1227,61149234459464140175715696120930705521),(1228,105565331505215),(1229,100615985512601),(1230,623994626140594960057253593254),(1231,1116998272918937664),(1232,1085473625686343855),(1233,12953493680),(1234,117108257243272),(1235,292171985335607490481387421718),(1236,136903493353653),(1237,120410952949907),(1238,3383631),(1239,2072817),(1240,138555109851265),(1241,1134993976173994014),(1242,86869741010974),(1243,136352327803005),(1244,1121502420356202632),(1245,138546787516494),(1246,100063880544310),(1247,6973711525362110013470),(1248,8855491110951476633678),(1249,136902151168153),(1250,132504104575133),(1251,139104395731117),(1252,106115154256008),(1253,12684796050),(1254,14698602694),(1255,102266259619903),(1256,119861130018911),(1257,1080992564033478686),(1258,1044962120432017583),(1259,1040432130981970062),(1260,1035941174596984862),(1261,1053955573106466846),(1262,1134992872366907451),(1263,8560329705972183711912),(1264,105564794503231),(1265,1117012564959494239),(1266,886401642488316187993707167782),(1267,1049465171444646094),(1268,1117005967889727583),(1269,12080865429),(1270,4612194984013112672285),(1271,8929278060856559296542),(1272,842269899086766219),(1273,932347939015483531),(1274,118211795402899),(1275,9150670557827942449320),(1276,810742502202245148),(1277,133056343752823),(1278,131957100232815),(1279,3383659),(1280,837771247530205330),(1281,113812809441430),(1282,9298244509318241452204),(1283,76171219020309195453202601),(1284,118210050646163),(1285,8486484158686758821927),(1286,20106926480521241346459497879342301232),(1287,1117019162029252638),(1288,9298010295746184970396),(1289,517271073310631095347533624602865619656733),(1290,1080970025589129360),(1291,309521584107519482296520900664),(1292,1080962878159519856),(1293,869296994879168658),(1294,2028404384168011861222355525255174),(1295,9298275992726473170974),(1296,3416435),(1297,1053941280395296874),(1298,10670530583),(1299,100615985512595),(1300,120408805466259),(1301,1116979577059745809),(1302,9298244509318241558704),(1303,127008760193063),(1304,4612231017211802509360),(1305,111830250545372059864285234),(1306,69521315265629591570571398),(1307,8633913992245169733770),(1308,94904624852840169098043423),(1309,98967926169768),(1310,8929043885775195013239),(1311,76171218835662161023672476),(1312,1089971175985963038),(1313,767558491468922935149192405014),(1314,96768768688143),(1315,8634004026296579121167),(1316,3121467),(1317,113810125013127),(1318,7084261359569871495198),(1319,111829992263922432835280951),(1320,3481963),(1321,32644945066126123295170586),(1322,103915594293390),(1323,96218677321870),(1324,127008291610823),(1325,11585073225236054728730),(1326,62478746433754701144252858047463768120),(1327,3416427),(1328,113260301639771),(1329,62478746433753490595119764931848126520),(1330,1794255),(1331,932332543839166510),(1332,113810125037703),(1333,1080959577744744497),(1334,747786514375139103323181146126),(1335,1711436585461702716),(1336,6369300612288459218998474782474287),(1337,120407194714251),(1338,118211393167510),(1339,6936818046562083356826),(1340,7084252354570109820987),(1341,1657393389933256752),(1342,2028404386284037923462673126735878),(1343,1117012568180719711),(1344,1135044011536949432),(1345,1040449725315760270),(1346,118211661594771),(1347,73148535320217264954949770),(1348,115461607047232),(1349,8929061901822569136274),(1350,14430150806),(1351,8043708237934213775455),(1352,65894242622823140103864415),(1353,9150454358654328406168),(1354,1974484),(1355,87421510361227),(1356,981897980679020598),(1357,981897978665754648),(1358,101716571013289),(1359,119861130412127),(1360,87421577486478),(1361,10671513742),(1362,1736849),(1363,8966158057451919122601),(1364,12953518253),(1365,927840490828922958),(1366,940910601112451507349638045720),(1367,73148498570860252624249006),(1368,113810125013131),(1369,1062978720112394410),(1371,309521584070634995852476137528),(1372,38689980141204722456059966),(1373,1040449725517127830),(1374,292188912363311110522093060170),(1375,102815008792718),(1376,106115221495953),(1377,69520208325863988654358696),(1378,15348267594957219151934),(1379,1121502422637977753),(1380,76171477310752275358351477),(1381,118209782210702),(1382,8929264565456209174663),(1383,316948317427443049505212416026),(1384,316948317427443048954852622362),(1385,8855491099955487432747),(1386,14430126215),(1387,1135043457754038391),(1388,12952477745),(1389,130870573684138420438614038),(1390,1035946125889749192),(1391,128658296397871),(1392,37783285803524145237442608),(1393,8486331036855090659496),(1394,130870573684138970530070550),(1395,12802616912785301028926),(1396,824256049930616982),(1397,2596448046424402014536582933495856),(1398,963876435680223377),(1399,139101174407321),(1400,102266259095598),(1401,16443400392),(1402,136905574195431),(1403,12765570287403184373779),(1404,1080963428250927248),(1405,1080992019110232231),(1406,1711436585998639164),(1407,7600896314764337471503),(1408,102266258841655),(1409,316948317427443049505212481562),(1410,106115221553213),(1411,8855306451275415355536),(1412,127008023134415),(1413,127008023134409),(1414,108205022599515166275854434),(1415,6863008546769201127487),(1416,10671538315),(1417,2596440616366093230032598560456766),(1418,136905573802167),(1419,118211795427475),(1420,1058442130840871051),(1421,10671472667),(1422,10670530575),(1423,127008022913159),(1424,87421241925767),(1425,326709291463952792619620875739530932461684),(1426,309519165923762284773838913562),(1427,316950432973840415854866948125),(1428,113811735699591),(1429,1121529914053157077),(1430,106114684657821),(1431,37783212016548398074658864),(1432,133605092679827),(1433,7121294488450246623278),(1434,981886983818403975),(1435,623997044361407791257462669479),(1436,136902151110809),(1437,106114683740217),(1438,12953452605),(1439,12952510513),(1440,963866538195558417),(1441,1080950782457413657),(1442,106115422871725),(1443,12953550905),(1444,968361341395058823),(1445,2535581007851665260734022372622370),(1446,316950433268988321034756644893),(1447,12953518141),(1448,114855074135334932053917804),(1449,74962256293718160435437736),(1450,132504104689837),(1451,8855364976073895190575),(1452,14429634643),(1453,1558295504352436253),(1454,833262149740863630),(1455,106115490046105),(1456,1134992877669023775),(1457,118211594076231),(1458,111225787635561995961163824),(1459,138555177189608),(1460,14429085767),(1461,118211594150041),(1462,14020088512500852465771),(1463,139101174210609),(1464,1089990971021230278),(1465,1089998118048161993),(1466,132504104698001),(1467,12215238719),(1468,1135044011537342695),(1469,132506990485680),(1470,118210788843673),(1471,127008761258150),(1472,127008022642823),(1473,118211728695431),(1474,828762947421692051),(1475,1135044011537342665),(1476,133055538454729),(1477,136902151209113),(1478,73753441132041179422449815),(1479,9297861642867312123931),(1480,138555177189577),(1481,133605092409491),(1482,2596440618179777179421165010698302),(1483,6899906541816393212043),(1484,1135041812513849533),(1485,8929075413172348158118),(1486,287236849790274271574143680582),(1487,136902151168176),(1488,1121523863517593781),(1489,1035946125621264467),(1490,130305081344173),(1491,869297544769167533),(1492,113812742193227),(1493,1085497268072095913),(1494,9187564043226314367183),(1495,70730683825116388283990151),(1496,127008023109779),(1497,4685768987975204993897372616614022),(1498,788217355763310608),(1499,8892199938872943820846),(1500,139104932528309),(1501,1139516820946280621),(1502,2974031),(1503,9150634525731381903510),(1504,2535600817311215543840439949131810),(1505,12765570287405265018909),(1506,118210788909194),(1507,118211392749703),(1509,34714767716475112885402438281566097306805923577890),(1511,87421510344839),(1512,74962293182682366792278184),(1513,869290946491195534),(1514,14020102025498287628317),(1515,2535600816102142132265419658395682),(1516,1638557),(1517,124826313759667769133744187),(1518,819754099772031030),(1519,111830250545372059864416338),(1520,8966158069548157419667),(1521,869296444452053046),(1522,864791194617643062),(1523,792729752825897095),(1524,106115020226717),(1525,1085463728873414798),(1526,1085463729074946190),(1527,8523413693231168536710),(1528,932356186829086859),(1529,8486322025257252274310),(1530,1044962122311000233),(1531,6899902026121131114550),(1532,106114684625049),(1533,106115490029721),(1534,106115020071065),(1535,106114483200145),(1536,106115221594269),(1537,7121294492848293650486),(1538,118207567487111),(1539,1504261105521385542),(1540,1040428282691272873),(1541,7121294495598012334134),(1542,8671005660219421614219),(1543,37783101309035418944249882),(1544,133605025366111),(1545,981870484633411611),(1546,1711436585663078508),(1547,851283145722814630),(1548,9150670557827942441133),(1549,106115422855313),(1550,131953946116207),(1551,98416425255046),(1552,579425458483194356600140841094),(1553,309519165923762284773838815246),(1554,1040432681274695830),(1555,788210208669253766),(1556,118211392823431),(1557,8043748777478558138458),(1558,8523413684433464967302),(1559,64986219880867479893917830),(1560,1117024661198004336),(1561,1035927980054863896),(1562,118208171581587),(1563,75264524642109965081100456),(1564,1040455773166624934),(1565,127008023150791),(1566,15503794215),(1567,599232500181721142918775160991),(1568,309517654766505787482681237533),(1569,111829918476951087208980562),(1570,74960522092586008640290936),(1571,851277098341736590),(1572,15385116046009188368434),(1573,2596440616365613470547852388548646),(1574,981883686357368922),(1575,127008023109782),(1576,139101174341777),(1577,13577380161131920351280),(1578,6863008549519725232191),(1579,102266795712559),(1580,13060772240176380764199),(1581,136905372475561),(1582,16712106041),(1583,127008760782983),(1584,15385116045458291703858),(1585,100615985488010),(1586,963870386017198219),(1587,824246153319137418),(1588,8744810635517526139046),(1590,1121528813870399654),(1591,6125745793431858234756504349966383),(1592,1695901),(1593,8043744287073070301279),(1594,63143441566239147381290725659529494588),(1595,599232500292500700848365093064),(1596,7505115550093248009750285254524978),(1597,927828394320977935),(1598,133055538421906),(1599,1135039056150757441),(1600,869298094457921712),(1601,16242073755),(1602,1089970077414260850),(1603,8486371567602402451558),(1604,7121253958802984001682),(1606,716156463526002742),(1607,837768498281513018),(1608,810742502202261534),(1609,106114684657835),(1610,13577380161131920097327),(1611,842253403929231450),(1612,6863008530825745580095),(1613,105565666361408),(1614,96217938968711),(1615,96217938993287),(1616,981886985562701887),(1617,120407194804371),(1618,864790096045736000),(1619,869293696008462448),(1620,136904768495799),(1621,58035339234529919429312576),(1622,8892118868581959295122),(1623,139101106339898),(1624,133603548201018),(1626,2072721),(1627,815247750492995727),(1628,136902151053457),(1629,19109822912278910582534009236425588762),(1630,7932924197847889428614),(1631,119861130453138),(1632,7932924197847889485967),(1633,837755296490397713),(1634,58337644503430362229317649),(1635,968374537145409671),(1636,9187532497135450030186),(1637,103916131229846),(1638,532370740927004990661207408783),(1639,1974473),(1640,14429708423),(1641,37783101309053011935748125),(1642,73148645725928042867335277),(1643,9298248963432396005392),(1644,56826413423925238221193367),(1645,8486321992267675230262),(1646,711654512695713822),(1647,1558304301049831450),(1648,7932942225441410891910),(1649,7637780809464317075622),(1650,128656685785135),(1651,842273747646120104),(1652,136355549880488),(1653,8929061902373466046630),(1654,9298280541963685331113),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,954860439459954856),(1658,87421443252359),(1659,118211594018951),(1660,2596457946922180315549132560752669),(1661,8043708236831480209423),(1662,98967590600871),(1663,599232499111769452597506064552),(1664,824253850236149898),(1665,8486470661089399062662),(1666,614091105752551968109325844655),(1667,1035926881885814886),(1668,100615985537171),(1669,601696894284332867983982583872),(1670,4929100957977402469016370397888576),(1671,1117019163908300858),(1672,792729752087707787),(1674,9150666051479267508390),(1675,128150749096656005726191675),(1676,12765570287404728147997),(1677,8929075414271926919334),(1678,9298276032309361516649),(1679,4908937405125148588855171160064144),(1680,87421711663243),(1681,96217939026059),(1682,118210789040287),(1684,1089999768255258822),(1685,981871590387089498),(1686,111229809318510637894549552),(1687,6789226074074862731402),(1688,6752296548333794738314),(1689,96217938968721),(1690,6789158507985086054534),(1691,14020088512500852023325),(1692,139101174423733),(1693,9150675058121249792105),(1694,869293696008708238),(1695,963876434874704025),(1696,69520060747404500412448832),(1697,1116991675178483832),(1698,7121276479000144109688),(1699,9150454356454835200120),(1700,16309338339),(1701,63140926257734355373421967988236812322),(1702,114857251139428684068290620),(1703,109411845440759198718222378),(1704,968374537145278527),(1705,106115490046133),(1706,132504104452159),(1707,7121294495597609738408),(1708,810742502202335366),(1709,106115422937269),(1710,9298249016208954138736),(1711,968375087236792473),(1712,106115221545129),(1713,1121502422705234089),(1714,930969599633477189230731780152),(1715,12215107647),(1716,1121502422369714342),(1717,563012083009421360),(1718,10603716655),(1719,57495885682309353282304947866944528410),(1721,129203219939358),(1722,940910601039015841513018605628),(1723,133055269232695),(1724,869297544769151121),(1725,711652308370571281),(1726,136902151209143),(1727,136355549028417),(1728,109412398870107956040917039),(1729,106115489980561),(1730,113261912113215),(1731,8043649714780571410522),(1732,309520677302469797786270810160),(1733,1022435325195247754),(1734,222109000056931),(1735,50184320141681686332046676450519367720),(1736,123617129618052973334986786),(1737,1558357077607800863),(1738,8523364149786708156555),(1739,136355684073591),(1740,96217939001489),(1741,1058442681200525451),(1742,8929309626192165789865),(1743,87421711687819),(1744,15680308985534809235504),(1745,9187347844052834156712),(1746,11806713413031996907576),(1747,1286289),(1748,14362484764),(1750,1121531010343166133),(1751,963876435814318237),(1752,174244678769706223716644293334067300392998),(1753,227329891205575773747796523444759796514863),(1754,13577312602188029632529),(1755,174245343505413431495515024047812530126908),(1756,963876434941812889),(1757,93697912912762799110152242),(1758,1116978479159509023),(1759,20771641895413477735140884063891873826),(1760,136902151209141),(1761,500935525693935378370318063756794908770320),(1762,1094475326778867880),(1763,111528019076954854573981755),(1764,309521584181328978241448034366),(1765,232750863449850680044907839502),(1766,2596457949944826991557872429285438),(1767,136905506693301),(1768,1040455770616176806),(1769,70729023424464184121835655),(1770,1040455771018895529),(1771,71032029768737871476441222),(1772,170161290244953076288807293888605725229090),(1775,114856808282398597606752316),(1777,120407194738827),(1778,968374535870103697),(1779,8486326528306989752467),(1780,8043618171440365453455),(1781,53198934853679317580349574),(1782,34714522342964818670343745994216316356666774503486),(1783,69823399006950929938382982),(1784,599232499111764944048666886290),(1785,599232500181689616071512096927),(1787,9150512881256066572303),(1788,8523413693779649421471),(1791,1117019161089728528),(1792,8633778846318163615771),(1794,118209849516191),(1795,309521584070634995850731282461),(1796,1134993977986121852),(1797,139104328466543),(1798,14362828906),(1799,264946673683342639256731639822),(1800,1089957981712416882),(1801,9150454358654395228280),(1802,9150454359204419666040),(1803,8929093430319905046642),(1804,1134993977986187388),(1806,74960522110592159805743224),(1807,1794193),(1808,6641602578040523841565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c44d08a3f0f5d 0x1ebe1388d05088b 0x281429881e50155 0x14c44e287ae8a63) (w 0x73c2e78af104e2 0x1ebe11880bb0b96 0x173c578827109bd 0x2ec2e581cf0f5e)) (q (w 0xdf429840bb8462 0x2bc413889a1088a 0xbaa118c5cb0b9e 0x1b1c1418899161a) (w 0x137e26d8c94888b 0x137c3d7cb430e89 0xd541288c7509bf 0x22b437686c70756))) (q (q (w 0x1e32468cc1d1ada 0x23443a4876d02ea 0x234605d8d971c0a 0x4ec4a783dd033d) (w 0x37940b6827f027e 0x12aa496cde701ea 0x20bc63c886d0556 0x178457085230f66)) (q (w 0x15fc03c85b114ba 0x9fc7048e110422 0x11242288add0846 0x28842ea894f091e) (w 0x22b456286df0dda 0x30746cb892d01f6 0xc4417982510176 0x17860c0872684ff)))) (q (q (q (w 0x9fc3a4876d1c26 0x84a13fc8d1074a 0x16c40ec8043055e 0x12fc28385090bc6) (w 0x22644ff89651146 0x153c36386c90d96 0x136c28e84990afe 0x1f643e787d50fa2)) (q (w 0x365c3e987cd0fae 0x121c5c483bc8427 0x84c13f86c98916 0x307419880bb04a2) (w 0x9fe1a28d6c8427 0x14742f186ed115a 0x28643de8a231592 0xebc1aa836d0622))) (q (q (w 0x307405d89a3075a 0xfda2f1c2131b2e 0x3ea1fbcd97160a 0x6c1fb86cb868a) (w 0x84e05d82130bc6 0x31f21fbc17b0e4d 0x5b45048461027e 0x84a2f1c0bb01ea)) (q (w 0x96c38f42138ba6 0x173c10947cd90da 0x70c0408ce08427 0xd1414d82ef1a5e) (w 0x130a3e7c0f51aa2 0x106c1df8a7b11e2 0x38545648b228fa3 0xebc1b582690c5a))))) (q (q (q (q (w 0x84c1158ba70756 0x286207dc5e301f6 0x9446438a2316ca 0x1b1c1a587d384d2) (w 0xebc5d38581115a 0xa4c2db47d99b2e 0x12fc0d582eb0536 0x21ec4398d1d0932)) (q (w 0x1bfc35988851102 0xfda2dbcd970b02 0x6f45cd43f784de 0xfdc1d4836b1c2a) (w 0x16dc3ec87490f1a 0xfde07d85e30426 0x341a2dbc2630fa5 0x286456485b109b6))) (q (q (w 0x84c5a285e39b2e 0x160407d88ad0dbe 0xc4418582f31b2e 0x38541d640fb87ee) (w 0xfdc18880fb1a8a 0x3ee2e985cf0426 0x7846738d79160d 0x357c07482ef075e)) (q (w 0x84e05d80fb0626 0x84c5d381bd19cd 0xc4c6af80e905de 0x33fa07dc0bb01f6) (w 0x2b0a109cceb03c2 0xebc1d58213034a 0x28646e385b687ef 0x8ac2c08c8f0c5a)))) (q (q (q (w 0x14422dbc26304d2 0x136c28e8a0d088a 0x200c400857f0932 0x2cc4058807100a) (w 0x284c3b244458b02 0x136c2a9462d9002 0xde463a87af0fa7 0x1bb470283ab06aa)) (q (w 0x16dc22288ad0d8e 0xfdc1288d970b02 0x2b823ecc0bb01f6 0x21fc40488790166) (w 0x365c12887d9110e 0x2d8c26047d981f6 0xa9c0d582e70182 0x31e2468c2b719d6))) (q (q (w 0x1bb4510862d0fa6 0x2ff44568ac50d8e 0x365c2c085b7088a 0x1f646af828304a2) (w 0x3ec05d83af07ee 0x350c15b8bfa888b 0x98c3ec8d5f088a 0x2ec1fb83af04d2)) (q (w 0x137c31643f781f6 0x22b436386ed0d92 0x16dc5788df3139e 0x365c07d85810176) (w 0x94418883130616 0x351402e444587ee 0x1761fb80fb088a 0x1532222c345139d)))))) (q (q (q (q (q (w 0x6bc49b44df99aa 0x11ac28484bf0a3e 0x1d2c21485830932 0x113c26f888510f6) (w 0x223c44885b1095e 0x376404a41af89b6 0x16c424c84690512 0x21d43a28c79100a)) (q (w 0x1ecc41788811aba 0x1b2431681af10fa 0x288435985e30422 0x1b1c36f86ed14be) (w 0x22b456286ff040a 0x160405d8af1088a 0xc2c1798d9701f6 0x6be1fb83110626))) (q (q (w 0x14440eb80430c81 0x1b3425f85070a12 0x1b9c155889913fe 0x84453183f10dbe) (w 0x136c28e84990de6 0x200c4008c8f0afe 0x202c40388050ffe 0x10e6cb85810166)) (q (w 0x1b7c2d886c709bd 0xfc66cb8581115a 0x119407a8175143d 0x224c36483bf0ad2) (w 0x221443d874b0932 0x2ec26d85b107e2 0x1acc45686df0626 0x6bc11580430dfe)))) (q (q (q (w 0x3ec2c0830b0622 0xfc66cb83f705e6 0x22b437686c90c59 0x1bf2227cd970b02) (w 0x11a414484ab0a46 0x1d1463c88050b62 0x20bc4408d5d10ea 0x113c1f8887d0f66)) (q (w 0x1b7c51085e30422 0x10c4568ac5040a 0x160405d81af0456 0xc2c1798d9701f6) (w 0x10e1fb83110626 0x14745ea8b2d0ed9 0x21e46a18bdb0dda 0x221c43f88711012))) (q (q (w 0xc4402e80431106 0x3ec2c083f70616 0x17670289ce8087 0x3ec02e85b7075d) (w 0x2ea43fc41af8176 0x1d5c08b83e508ea 0x13041df8c010ffa 0x144436389251132)) (q (w 0x147426d82510486 0x24945ad42898356 0x179c2bd86ed085e 0xd541bc82c50eae) (w 0x1ff402b82890752 0xa5c2e682eb1aa2 0x10c2518581035e 0x2cc40588030a3a))))) (q (q (q (q (w 0x6be05d80fb00ba 0xa2628e879f0a21 0x136c1d782511929 0xea62c088ad0d8e) (w 0x1d2c07a817b0f1d 0xa5c4a1872905da 0xfc61d785b704de 0x1d0c07a817b0f0d)) (q (w 0xa5c4a18dc305da 0x160412885b704de 0x6c1f88289075e 0x6bc45686c70752) (w 0x10c07d85810176 0x2f2c1af8392835f 0x5ec3c2428983f6 0x1c7c176874101ea))) (q (q (w 0x321c13782971286 0x157412882890036 0x1bb41d780b30f5a 0x18d445686cd14a2) (w 0x200443580b31a2e 0x160405d81af10e6 0x2d420d7c04301f6 0x7ec1c942898b56)) (q (w 0x321c1d4caf10727 0x1d941d5835506f2 0xa242a786d117aa 0x94428e859f1002) (w 0x1c7c0c087408513 0x6c643826f1286 0xfc612883610726 0xeac4cb83550751)))) (q (q (q (w 0x1bd436683f10eca 0x17ec12882890dee 0xebc2cf886b1002 0x2ec0d7859f10e6) (w 0x6be02180fb0b02 0xbb43a280f51281 0x9bc14b89430e46 0xa26436859f0b6e)) (q (w 0xa245788b4f0725 0x2cc31a887504a2 0x1604436859f100a 0x3ec05d81af075e) (w 0x29ec43541af8086 0x22b43638aeb10e6 0x160405d85b7088a 0x6bc128830b01f6))) (q (q (w 0x49c57b833e8513 0x20ac3d685cd10ae 0x6a401f86ab0c2a 0x24944ff80950a16) (w 0x6431d870d0d8e 0x256431188d9046e 0x218c41587ad0aba 0xd7c28e88eb03f6)) (q (w 0x1b0c3688bca8033 0x1eb42ae835f0032 0x662cf85fb14de 0x6a46c7863f0d59) (w 0x27fc36680950e1a 0x1bdc37686f512b2 0x147457881fb0032 0x21cc400886b190e))))))) (q (q (q (q (q (q (w 0x94414485fb0b3e 0x157407d85810592 0x660d7830b0086 0x179a01fcb8d08c1) (w 0x147400c83ad06aa 0x1bd4366854c824f 0x147426d8581024e 0xa26141857a824f)) (q (w 0x123c3b3843b0f76 0x173442c83ad06fa 0x188c36f85b10afa 0x288c0598635115a) (w 0x160405d81271006 0xbcc02180fb0946 0x640d783110616 0x10ec01f412789b6))) (q (q (w 0x17341d6837d091e 0x22b436f85b10afa 0x49c40587bd0166 0x128c2c080bb09b6) (w 0xc2c179804301f6 0xfe00c81af0622 0x1d941d6837d1a0d 0x147445686ed17aa)) (q (w 0x21cc400886b0166 0xc2c07d8581007e 0xfe00c81af0622 0xa0c21785e90af5) (w 0x215c093c7bb1786 0x1bb431189250b9a 0xdf43b28bd50dee 0x21ac28e83ad1a0e)))) (q (q (q (w 0xfc2cf88731002 0x10c07d84a30032 0x660d783110616 0x216c08f8505159d) (w 0x21d444083610b9a 0x2b1434c88ad0dda 0x2b2c3c4403f8166 0x2bc446c805b00c6)) (q (w 0x1c8c1d6825104c6 0xfc3b4837d17fe 0x167c059863512b2 0x21d443688051432) (w 0x6bc18583110032 0x10c07d85810176 0xfe5ea876c8033 0x351c1aa82510751))) (q (q (w 0x2cc31a83ab075e 0x12d462541af9012 0x153c578893f1b02 0xdf41d6825104c6) (w 0x6bc18583111a86 0x1b3452886ed007e 0x20240598d17115a 0x221c43f88790a3a)) (q (w 0x2bc42598d80835f 0x14741288d450a9e 0x1734093885e8753 0x1bdc3768623124a) (w 0x1474404876d007e 0xfe443887f10f2 0x1b0c36884351b01 0xd541288af10726))))) (q (q (q (q (w 0x20241d583af1a8e 0x49e443887f0a3a 0x16c0318acb0f19 0x297c36383a887e3) (w 0xfc446c8647114e 0xeb41288d4515e2 0x350c1be8bff0e4e 0xfc093830b0622)) (q (w 0x21c44048879035e 0x10c00c888710fe 0x3ec05d85810946 0xfe0ba87348033) (w 0x87c1c382b71abe 0x38141d583af0eee 0x10e07d80bb0eae 0x146c28c8dd712d5))) (q (q (w 0x2cc45686ed0bce 0xc9c55941278ba2 0x8fc093888d1bae 0x2645718cc704de) (w 0x87c0f08387056e 0xeac1d783551a36 0x365c25280190176 0x642e5804301f6)) (q (w 0x49e0ba874a8087 0xeac3c788d11abe 0x1dbc37f86b31c0a 0x220443985370b3e) (w 0x34742e5880b0166 0x3ec05d80431102 0xb9423040438032 0x80c5a68249085e)))) (q (q (q (w 0x341c42b857f035f 0xea643788010eca 0x98c1d6835515f9 0x1b844568965088a) (w 0x323c2bf8a630dbe 0xfde6cb82f3100e 0x16c464a8dbf0a99 0x10d626d888f1122)) (q (w 0x10d44378e070ec9 0x8141898aad08d6 0x22b437686df05e6 0x345c45a86cd0166) (w 0x10c185831107ee 0x113e6cb80bb01f6 0x106420889e51075 0x146423283ed077e))) (q (q (w 0x89c02d81ab05ca 0x80c1d6824b0492 0x22d42278af104c6 0x178c2528d170d16) (w 0xfdc05988ad0dbe 0x365c07d80bb0032 0x10c17983110616 0x21f470387688833)) (q (w 0x2ec1fb80b30832 0x3ec02183110616 0xe746a083a887ef 0x6ba1d4c3110616) (w 0x1da450c885b04c6 0xea429b8d5d100a 0x2ec1fb88970ba2 0xc44185801901f6)))))) (q (q (q (q (q (w 0xfb468c41af8086 0x86c2e8851910c2 0xc9c2a98251075a 0x2f6c56286c70d32) (w 0x1ef444285370166 0x21cc68e880b0ede 0x12946cb81af1102 0xc44185801901f6)) (q (w 0x10ec56e40438086 0xea6030894e835f 0x10a1fbc2830f75 0xf7a021c0190b96) (w 0x2d2c60a43df834a 0x2ec36480428833 0x113e1bc82128087 0x10e00c85cb0085))) (q (q (w 0x64234c5d11bd9 0x22b437686350c46 0x14dc6cb8ac50d32 0x2024059887f10e2) (w 0xeba252c04301f6 0x113e6a383ab089e 0x25743938c3f1455 0xc446a1874917fe)) (q (w 0x1294227830b0626 0x172c02180fb0176 0x79424f40198032 0x1df2021c8951872) (w 0x3ee3c386b11b12 0x230a24fc6cb0035 0xc4442444a584b6 0x1d3466987808957)))) (q (q (q (w 0x10b2257c7770f0e 0x7040f584d30792 0x36da0e0c3af160e 0x11fc6428a231592) (w 0xd547028d6d0382 0xdac60e83af043e 0x174c25380430756 0x702259c0bb0032)) (q (w 0xeac59984b584f2 0x329c0e044c1875e 0x134e1d5836b075e 0x134c25984b50f79) (w 0xdac25380430982 0x87c05d80190ba6 0x1e2a259c3ab075e 0x12d63bb87871b62))) (q (q (w 0x8ea260c03f0ead 0xe4e4ac8393148e 0x1d1c269c1750ed5 0xe4c31a859d09bf) (w 0x27f402184b50982 0x362a25acaf1094e 0x14460218dd71b2a 0x146e3c780790f15)) (q (w 0x21143ae84b71071 0x1bb434c823b00de 0x22b456289590c46 0x130426f859d0c6a) (w 0x174428886930a36 0x332c6af8099096a 0xe1c0d581c9056e 0x347c578805d1a36))))) (q (q (q (q (w 0xd54128821f0966 0x2ec70283ab075e 0x2e045d944b38032 0x28240b681711bca) (w 0x167407d44b581ea 0x1b3c3c4878f0f16 0x127c13f831301f7 0x129c02184b50966)) (q (w 0x144605d80190ba6 0x288c2ce8dcd0f79 0x306c6428a191592 0x307424f827f0a22) (w 0xc4418580bb0ba6 0x4e42eb427f8966 0x3d40b68def1bca 0x10c07d449f959a))) (q (q (w 0xd8437740fb894e 0x1d3428e859d143e 0x1e3c3bb87870f16 0x1bc27545118f12) (w 0x323c1b081150a3f 0x9d44fc8a231556 0x2a34552452384a2 0xd5403c84de8a9f)) (q (w 0xc2c2918569875a 0x111457883110626 0x160e253804313fa 0x9d42d5cb3d159d) (w 0x10a43de81150b3a 0x160c405876f110a 0x27f424f80fb0a22 0xc44189830b0032)))) (q (q (q (w 0x2bc405d84b3088a 0x166c66040fb84fe 0x3d40b681711bde 0x2ec00c827f159a) (w 0x135417284648a23 0xd8428d4583879a 0x146e3c787770e9a 0x253c27f45b78d9e)) (q (w 0x323a2c1c6930b06 0x178e4fc8c851c0e 0xc2c2f182750ad1 0x1dba2b4c3110626) (w 0x146c2db8569024e 0x3ec2e885110b06 0xc4413f8af1088a 0x6405d84b30626))) (q (q (w 0x9fe257878881f7 0x5d43a1851f0e75 0x1da201fc03f022a 0xe4c36183d50a3a) (w 0x9fc01f87570ece 0x211408a835c807f 0x202c3b784290f1e 0x6ac0688423007e)) (q (w 0xbfc57c82ed0b9a 0x87c1c382971286 0xebc02e835504a2 0x172c4fe8e050756) (w 0x119c67b403f95e2 0x264a02ec0470012 0x5c4023805d1662 0x22ba02ec0f502da)))))))) (q (q (q (q (q (q (q (w 0xd761e684d505ca 0xe4e70486cf04fd 0x2594345840f1ae9 0x5921eac6270c56) (w 0xefc26083d51826 0x16c552843b08ba 0x153c06880f71bd6 0xeb41aa8a11044a)) (q (w 0xc2c4fe827f0a46 0x2bc422283110626 0xd742e683931c32 0xc4402e83a909fe) (w 0x173c578803f0626 0x2ec07d803f8b96 0x86c50840fb8032 0xebc1d68249068e))) (q (q (w 0x6407d81c512e6 0x9fe2e786c881f7 0xef21c9c0fb0176 0x3242222c48b16e6) (w 0x288a233c3911aa6 0x9446428c8f1b66 0xeac1d783791a36 0x3ec36480ba895f)) (q (w 0x4b45c089928967 0x130607a8d0902da 0x14461d78aa7160d 0x288a1aecce906b9) (w 0xd541be8d871c1e 0x15cc58583bc8a3f 0x1192291c2e51a2a 0x122c29185699876)))) (q (q (q (w 0x6405d85110622 0x39447682ea8a23 0xeac07b80ef06f2 0x2ffc23f835d115e) (w 0x1bc2e6851e81cb 0xde41288c8f1556 0xd765ff83ab075e 0xfcc5298b3f0d79)) (q (w 0x313428e806f024a 0x28643de8a231556 0xd7418585cd191e 0x11fc5ff846701ca) (w 0x12cc2e584c10a22 0x6405d839315e2 0x9a401e40e581f6 0x25cc12440fb8622))) (q (q (w 0x3ec5a984a70a2a 0x173c425435d838a 0x2d4c25983938942 0x39600c80e501f6) (w 0x704189817b0e91 0x11fc70a41c18e4e 0x12d43c681c11c26 0x7062e984a70086)) (q (w 0x28ac250cacd1bdd 0x347c39383130e92 0x39405d80190382 0x12d607a854e8967) (w 0x1d2415cc3130571 0x12d43c6876d02ea 0x384c70e80e50176 0x2ec0e084ab0966))))) (q (q (q (q (w 0x230a0e0c0e50032 0x7021f8c25b07e2 0x387405d8019007e 0xfc43938e1308fe) (w 0x172c2e788791012 0x221c05d87d70382 0xd7401fc0e510fe 0x3ec68a83930032)) (q (w 0x6600c803f038a 0x28240b68ccd02e1 0xdac476403f81ea 0x2e8a072c3ab15c6) (w 0x12645ca8421084a 0x288c6428ac91a0e 0x355407281c18616 0x2d545db8adf007e))) (q (q (w 0x6405d85d31236 0xc2c600403f9b2e 0xae421586ce81cb 0x6461f8d550a36) (w 0x20ea1aec03f0176 0x15142a383938842 0xfc578801906ba 0x2ec0e084ae86bb)) (q (w 0x644e2891b1b2e 0xeac1bc8cfe8383 0x2b742458aae87e3 0x7042e88421084a) (w 0xfc5788c3f1aaa 0x151400c835d0176 0x27141f8830b1a0e 0xfc578891b06ba)))) (q (q (q (w 0x354c6a1403f8032 0x70648d8b551c2a 0x202405984690d49 0x2714622844e86bb) (w 0x1bb434f862306ba 0x2cc5ed87030c6a 0x246c0e08809187e 0x21c43eb88830a8a)) (q (w 0x6405d8d97007e 0x174c2538df8807f 0x2a1c01189748383 0x11c0e0849f0942) (w 0x38140b681710626 0x3882011cd9d01ea 0x356c4fc8c910572 0x1b3a0e0cd9d16aa))) (q (q (w 0x35540e0851b0572 0x1084367877c8383 0xae421581c10a8e 0x6405d803f0046) (w 0x6ac3c985b08383 0x22b44ac823b0dbe 0x1a1446582f304a2 0xeac1d6859d0a82)) (q (w 0x129c5648c851446 0x36742e98d5b06de 0xd7600c89c51aaa 0xeac17683550df1) (w 0x2adc081898087e3 0x3441f882f30626 0x1674381896702ca 0x121c62643f1824a)))))) (q (q (q (q (q (w 0x323c2338d5507e2 0x2aaa1f8c9c501ca 0xfc42a3844f8842 0x39464287bd1196) (w 0x36740e089c506ba 0x2ec00c803f0046 0xd762158dbc8383 0x3946a143f18032)) (q (w 0x7043c683f1138a 0x36740118d550036 0x8e00c80bb007e 0xd840fd8791159d) (w 0x1e3c3c387810b3e 0x2b7c3bb87850e9a 0x379c2e68de8807f 0x70607a816d02e2))) (q (q (w 0xae421586cf007d 0x246c0e085cd15e2 0x8c00c85cf0b96 0xd743c6403f8176) (w 0x173c05d81c1007e 0xfe00c891b0046 0xbdc08982510b55 0x18d40fd80f502da)) (q (w 0x232c46c41c18166 0x2b3c1aa83ad04a2 0x25640fd8019024a 0x2ec0e080b30c6a) (w 0xbdc2e68c4c85ef 0x341c2cf81c108ce 0x3946478d431446 0x2b7c48d803f138a)))) (q (q (q (w 0x8c2e585cf15e2 0x6ea01fc0190176 0x18cc470863d0002 0x12b404a4001831e) (w 0xaac0eb80010952 0x28e419e823d042e 0x297c4a281fb11b2 0x6313862b1252)) (q (w 0x27144c9870f18bd 0xc2c02e812b008e 0x3d4702816d02e2 0x1c2a02ec5cb09de) (w 0x1b3c3a6872d0302 0xae40ddc42b012b 0x4942a080008383 0x1a9c0d486be8003))) (q (q (w 0x2a415582910ca6 0x4940fd8a39067a 0x8f451784108153 0x2a433489450d16) (w 0x3446278aab07e6 0x232c092800102ca 0x288c626854103f6 0x39464784670e1e)) (q (w 0x1746aa81c1138a 0x173c27785cd15e2 0x15742e5803f0962 0x6405d82c90046) (w 0x8e29f883a8003 0x8ac00c8b55176d 0xc441ef403f8002 0x27dc5d28bb680bb))))) (q (q (q (q (w 0x9c4115803f00ba 0x118201fc0190002 0x23bc1de80a98876 0x14c460c8c6905ca) (w 0xfc2e585cf0462 0x4138822b0176 0x324c486403f8032 0x92407d803d0616)) (q (w 0x4138803f038a 0x662e480018032 0x28e423985610b61 0x32446268c1309b6) (w 0x288c6838d43190a 0xfe6cb8c8f1432 0x31ec36788db0f0d 0x123401f82751276))) (q (q (w 0x256431188a3090a 0x1c0c31a86ff0d3e 0x273c17983130622 0x94469c8c3f0426) (w 0x2bc40e780011c16 0x27e201fc0191b2e 0x2ee4c08c9102ea 0xe041bf83130622)) (q (w 0xeb469c8c3f075e 0x2bc40e78001007e 0x170c00085c50032 0xdec640403f8002) (w 0x257c2bb87a681f7 0x70601f80011a72 0x75e3c88c130f01 0x3bc2428489088d)))) (q (q (q (w 0x224c1df846508ba 0x1acc5118c850932 0x167c64780b30dfe 0x15dc6838d430b86) (w 0x160400c8d3912be 0x401f81c10b8a 0x34e44af8a188383 0xfc0e085c300ba)) (q (w 0x113a01fc0190002 0x14342e38c4d07e6 0x341c56f8c850932 0x170c2e28a2303f6) (w 0x2cc2cf8ac514be 0x271c6838c8f1a86 0x171456f891b1a72 0xfc00c800115e2))) (q (q (w 0x8ac2978bb68033 0x66000803f0032 0x12846f28c510021 0x457881cf1a72) (w 0x25201fc0190956 0x123415c80bb18a2 0x73c69c84ab007e 0x400c85c915e2)) (q (w 0x2ee1f9891c807f 0xfe00085c3007d 0x1724253805d16a5 0x642e2803f0b86) (w 0x271c48641c18002 0x367401f827101f6 0x400c81c10b86 0xfe14d80988033))))))) (q (q (q (q (q (q (w 0x19da04cc3451c09 0x6f41ca40fb83fe 0x73e0398d9a8383 0x14ca0ffc37506a5) (w 0x2141258ab30446 0x264a109c20b07fa 0x4d43a642239622 0x4bc38042318276)) (q (w 0x4e465e42b9826e 0xd763da8c0685ef 0xfc609b813b0e09 0x119e22383bb1a05) (w 0x11a640b853d1031 0x118224fc07317d5 0x2b443cc446788ce 0x23620c6c18d031e))) (q (q (w 0x9b40e0418f84ae 0x1d0c0c787068383 0x8e011886a831f 0x1286059838f0fe9) (w 0x8c29e85431079 0x1e1429e87868047 0x13c02386128953 0xbde09e82f68957)) (q (w 0x208220ac41507fd 0xbcc17444ad8b86 0x12be28984d685d3 0x2a7c04483d10836) (w 0x2c7c0e4800713a2 0x50624381408393 0x17540a085cd1599 0x23d419d41c98392)))) (q (q (q (w 0x506594814087a3 0x3c40e480091be1 0x32742e68141028a 0x17540a0814501e2) (w 0x3dc23d84608283 0x31cc52541418282 0x72654f89d1000e 0x5c40a4441b8282)) (q (w 0x11ec1a782f088f7 0x3dc232802f0052 0x5b20a0c1410836 0x5121a7c14101e2) (w 0xd3e1a7841b94ca 0x118423284391705 0x7241a7c34f01ee 0x1e0424a88388393))) (q (q (w 0xa4633847b94c2 0x72407b8465079e 0x5060038141069e 0x2f1a0e4c5571345) (w 0x125441d434f81ee 0x125441f43cf8f0a 0x79c07d44b38f12 0x2e0a07dc24d049e)) (q (w 0x12d656a84650876 0x130642b84930f09 0x144643084930f1d 0x144e42b84911075) (w 0x146e42d8491107d 0x1c0228fc4910e39 0x2346134523830a 0x1e3c24a88448a5f))))) (q (q (q (q (w 0x20c255816e8a63 0x27440a08c730aaf 0x1ad40a34581953e 0x5b419a8083011a) (w 0x2a7c2c085cf02e2 0x1e2219ac14113a2 0x3a2c0c85b0926 0x18722c1cd3d12b6)) (q (w 0x122c04a459f8b1e 0x3a423d84231272 0x16ae2e6833501ea 0x16ac054c0a91271) (w 0x88a2dbc5cd066a 0x16ac19a84610886 0x17342db847b0282 0x29d454284608447))) (q (q (w 0x224c5b48c42866b 0x126437688990df6 0x216424987868887 0x110e2218b6c8b57) (w 0x20f22dbc4951081 0x1e2a24ac787092a 0x10e456e45b78b6e 0x110a309c89b0bc7)) (q (w 0x124c3c544438afe 0x22e422e462d90ba 0x106c24184790c67 0x14c422189e888f3) (w 0xf3c25984950b6e 0x1744111841b08f2 0x171c30943cf8b8e 0xf3c53281451722)))) (q (q (q (w 0x2521e7c2230b8e 0x1144245846101d2 0x274423d84231272 0x11e651483cf879e) (w 0x11e448580831469 0x5b224ac3cf0282 0x12ce07a82f785ee 0x12561e78141092a)) (q (w 0x11e44858a73079d 0x17f435d45318282 0x7ec429884d109e 0x174412d87fb109a) (w 0x14c404085d50f92 0x242c09e8a970e36 0x88c0a0884f08f2 0x50425985c7079e))) (q (q (w 0x2e442164479879e 0x242c09e8a970967 0xf3c11181411452 0x14c624a84790b8e) (w 0x119421c87ab07ad 0x125429880f508c2 0x88c0a085c708f2 0x5042ab4479879e)) (q (w 0x23435a4495879e 0x504485814102e2 0x12561e7849518c6 0x1aba298ca27079d) (w 0x264c29880bd0cfe 0xf3c24a80f50282 0xf3c24a80f51562 0x119c05f8a26892b)))))) (q (q (q (q (q (w 0x125454f80f508c2 0x50411183cf08f2 0x3d40a082f68447 0xf3e210822285ef) (w 0xf3c11184f9153d 0x1fe424887fc88f3 0x21842488844892b 0x1d745ea87f88a63)) (q (w 0x11ec2f18a948aaf 0x88c2128479079e 0x11e421283d71a4a 0x88e0a08223079e) (w 0x2ec45e281991871 0x12443e543cf879a 0x147c38c44798f8e 0x155e4e085568a3f))) (q (q (w 0x5c405f8047151d 0x12443b045b782da 0xf244e646138eba 0x51423d8483077a) (w 0x299463e41458446 0xf261118bb11612 0x5141e48a6513a1 0x18ee21d8b088793)) (q (w 0x514111863d9272 0x5161e48c110792 0x5042db42f785ee 0xf2607a8461028a) (w 0x3d462782f7028a 0x34a217bc1450446 0xef41f383e10ba2 0xbdc1118a9f0906)))) (q (q (q (w 0x18fe0c888488b6f 0x5c407081810de1 0x514211871b0106 0x10741de848b0ebe) (w 0x31ba070c2f70b6e 0x2c5412d8d4d128e 0x1fec10e87c906c2 0x289c4ba8137038a)) (q (w 0x1d7c07086951216 0x24f4245845710aa 0x1074427871b077a 0xbdc2db84210846) (w 0x5042fe86010be6 0x1734070c1450446 0xbde07a80a88283 0x5140a083c9153d))) (q (q (w 0x310442587c88793 0x122c22b875f162a 0x1fec42a89390a3a 0x874423884f109a) (w 0x170c1e4842105ee 0x3840a085cb0b9e 0x1f92070c223028a 0x50607087750926)) (q (w 0x5163fe84930eed 0x120c1de83e11399 0x11ea17bc41b0447 0x13021e4c2f70842) (w 0xf242c080430886 0x18b44f185ab094e 0x11ec1e3893d0a22 0x34d220dc2f713a2))))) (q (q (q (q (w 0xbf4378816b073e 0xbdc0a082f30606 0x16c444f86a88887 0x174c26d81450886) (w 0x118458480d10982 0x24e41ee845108b2 0x106c1e485810846 0xf1c49e85110afe)) (q (w 0x11ec4e885f90be6 0xbdc31689e30282 0x1b442218ae4828b 0x136c2bd854d0506) (w 0x2c2428e84c10946 0x116422b80d10a22 0xf7449d85810876 0x108c20e89390152))) (q (q (w 0x18042f985ab0842 0x50423d85f90bfa 0xbdc4e8814513c6 0x18720a0c1450b96) (w 0x51622884571612 0x10841e4c41d1272 0x274423d81410837 0x19c252414185ee)) (q (w 0x1f5c404887f05ef 0x210c44388790e4e 0x60c0c287068887 0x1c240c3872a88f7) (w 0x3cc590447b88f6 0x129624888588927 0x147a260c0f302d9 0x129441e45118302)))) (q (q (q (w 0x1606641816c894b 0x16ae0c181870e11 0x16de0a080ed1725 0x16aa2f9c5ab02d5) (w 0x3b419a45fd97b2 0x124442e43358282 0x3cc25a44919082 0xf2c22f44b58282)) (q (w 0x18b61b18a6e8797 0x10ec2de88f30af5 0x30a40a046538b1e 0x1d543d087da8cef) (w 0x784676467f8fd6 0x1a5661b84ed099e 0x6ac2658289134d 0x175c24a824f06c2))) (q (q (w 0x204089813b009a 0x38454c85f91306 0x2f64309893d0a62 0x34422e8add08ae) (w 0x114423080ed151e 0x2a7c1ee8141077a 0x184c21585108513 0x11445b58a9b17b2)) (q (w 0x144654f8141077a 0x44c09d8c0f0929 0x1444216851b152e 0x184c49e8531094a) (w 0x11840768a8f17b2 0xf740a083bd08a2 0xa261448479153e 0x7ec2898c3d08b5))))))))) (q (q (q (q (q (q (q (q (w 0x109428d81d304b6 0x23bc06884270a3e 0x38454c8303153e 0x170c69083a883a7) (w 0x2a6c0e984790102 0x16dc5be8495151e 0x2e241f084b50b9e 0x129454f81410512)) (q (w 0x15b422e41d394fe 0xea61f383e10b72 0x2a7c0e982891712 0x3b40798a8e83a7) (w 0x6ba144ca9f0282 0x108c2fe445b9656 0x115c2bd4479883a 0x286c1de84a588a2))) (q (q (w 0x128c23c816b0b9e 0x107407085b70c7a 0x108c2d5447983a6 0x67419544b583a6) (w 0xd2409d83ab0342 0x12d40b5816f0bae 0x2f64228845d082e 0x3fc23c8939066a)) (q (w 0x19dc20e814101c2 0x280c232434983a6 0xd24378847981c6 0x74c49d81d30282) (w 0x127624e81d28693 0xeb43e4834712ed 0x1084427825104b6 0x38400b84230e36)))) (q (q (q (w 0x214451883478282 0x5ac2e485cf10aa 0x5c426884f093a 0x1084070834910a6) (w 0x106c0e9434983a6 0x3f40b8449d8692 0x38461684171546 0x2245d744b58282)) (q (w 0x187425384b5000e 0x24e422b841d0b9e 0xc8c3d382631716 0xd541d683ab063e) (w 0x38400b83471ad6 0x1d7c0c2816b0282 0x108c38d834918e2 0x21340e98421109e))) (q (q (w 0x172442a416b893a 0x38424e801702d6 0x74e1f0845c82d7 0x2842111c22302d5) (w 0xd1e1d783ad065a 0x12144b680611721 0x3842ea80168693 0x172c0b5c16b0446)) (q (w 0x1aa45128a5a8447 0x2bf437b86610c46 0x184c11183610922 0x38454c85310282) (w 0x2f641118b88893b 0x29fc24a8303093a 0x17440708a9f1532 0xcea24ec6f102d6))))) (q (q (q (q (w 0x19640b789290226 0xa2421682db00e2 0x2b742308af501a2 0x3174309845106c2) (w 0xa344c68bd9077a 0x88c2488b671712 0x14c454f8a99092a 0x50407085f90c02)) (q (w 0x1d7c55282348447 0x88c24184870692 0x2a5a111c6f1093a 0x174c11142358276) (w 0xc9c2f9422382d6 0x5bc0a3804d1566 0x2c2422e84170826 0x24e45ec833508a2))) (q (q (w 0x108c210816b0282 0x88c0708017083a 0x88e0b585d10de2 0x88e11185d302d5) (w 0x11c5b58c051521 0x2a7c071816d02e2 0x5ac2e882230282 0x50423c82228513)) (q (w 0x174c00b41418512 0x3860b580e10282 0x38607085c502d5 0x51c0a0c0ed13e9) (w 0x35ac50c416b891e 0x1094213835b14d6 0x6840cf8751125e 0xef4499819d184e)))) (q (q (q (w 0xef2111c0f302ce 0x4ac111828991de 0x11ea111c16b0916 0x2b3a19ac12d0856) (w 0x30c440286b915a6 0x92c4fe801b04b2 0x3846bf88cf04a2 0x27741e883a28693)) (q (w 0x1cd40c1875687a3 0x11e62d087ea8827 0x27f400d88ad03f6 0x132c19e824f127e) (w 0xa0c33a84a50cc6 0x104c4ee83d10746 0x193419a8d7f0692 0x3d456e845d119e))) (q (q (w 0x123c0b888b308a2 0x4b40268047129e 0x173c2e585c30446 0xeaa111c0e10226) (w 0x6740d089310656 0x5c445980f501e6 0xcd42cc8288866b 0x5ac245812b02a2)) (q (w 0xd84094428982b2 0x267c3ee8383058e 0x1fd43ac88210652 0x93c138800f0356) (w 0x44c65688e514ae 0x11c026812d001a 0x7ec3028ace8253 0x208440f899f06c2)))))) (q (q (q (q (q (w 0xb1e07087591032 0x198c45685a114e1 0x37dc275432981c2 0x219416a433590f2) (w 0x247c0fd82dd105a 0x168437f8acf09c2 0x19c275434981c2 0x1f843f587110707)) (q (w 0x1ca41c188448923 0x12441a4860510f6 0x11ca1c1cce5066a 0xecc67d80050712) (w 0xb746b78239036a 0x251434583330516 0x180c33e891f0d32 0x3840c686ff158a))) (q (q (w 0x234c1b08ad6800b 0x24a433f89bc831b 0x10ac2a48ac5000a 0x2ea002c0e119ca) (w 0x2114430842900ce 0x2ee070887b0e52 0x1430283610ed9 0x10ac05d8383031a)) (q (w 0x6361ae8cde800b 0xcce3fe87f91006 0xb1c12884ef12a1 0x4a400d8ce5000a) (w 0x2cc096803b0226 0x19743ee412981c2 0x2b3c0fd8742858f 0x2ec2d086050606)))) (q (q (q (w 0x6c19a849119ca 0xeac128827106aa 0x4a417982c7075e 0x38405981130856) (w 0x20844f6881a8253 0x94413787591032 0x303c3b642c791ca 0xe0e43c888710fe)) (q (w 0x1fac3aa8c0f0fd9 0x181444043898fe6 0x1d6c53e44958c16 0x12761b0835f0ec6) (w 0x21ec4228cdf10c1 0xb740d6849c896b 0x1bfc48f83490cfa 0x127607080b30b42))) (q (q (w 0x1d0c3a28c0f0e55 0x103c036849d0606 0x1a6434584b50aae 0xca456286030dda) (w 0xe0c1c485a1092a 0x10b416389fd0036 0xefc19980b30252 0x34407a8add08ba)) (q (w 0x22cc224845108b2 0x253c24785e902e2 0xec096804d008e 0x15741118289001a) (w 0x44c2e785cb0b86 0x3d4329412981c2 0x34230845d098a 0x114422d859f0b72))))) (q (q (q (q (w 0x2f641de85e902d6 0x173c2e181290752 0x2cc45a489928253 0x664252416b81ea) (w 0x123c07680f3183e 0x88e09485c302da 0x1b1446b8dc90e09 0x2a541fa8a190752)) (q (w 0x1d444978c99077a 0x6740c981a1033e 0x122c0b680ed01e6 0x172c2e1816b0446) (w 0x5ae07081290b9e 0x337a111cb8f10c1 0x181408f853f15ce 0x20644078821133e))) (q (q (w 0x207c3fa88130eb2 0x21d2144c0e10f62 0x2162163c62f0a72 0x47c1a443299bbe) (w 0x1ca43848727136e 0xd2662b87110e3a 0xd221c1c5ab0f05 0xe0c394871306b6)) (q (w 0x21621a4c39d0c9a 0x1a3c4ac88d91c02 0x38467287a5081e 0x13ac18187428707) (w 0xeac1aa8491066a 0x315c1c1800505e6 0x1667283490512 0x168419ac6051231)))) (q (q (q (w 0x1f6c3fc8809081e 0x281412880bb000a 0x286c25284c511d2 0x33941df83490512) (w 0x116c56e845d18ae 0x16c224845111ce 0x10b406880f501c6 0x5b40b7848f1306)) (q (w 0x172c2e1855d129e 0x2a5c01d800d0b9e 0x16070812902d6 0x10d41948ab910e9) (w 0xca452187f28653 0xebc1d682f306aa 0x9444458b570f9a 0x2b4a194c49519ca))) (q (q (w 0x2ec11c8a6d1a5a 0x259436689450652 0x180c451891f0d66 0x125446b86ff158a) (w 0x2bc46728c570886 0x15cc26683a901c2 0xf9c1f0845d085e 0x3d454a842d07b6)) (q (w 0x5b44c1805b01a2 0x2a5c002848b1a42 0x172c2e1812902d6 0x9423240058b9e) (w 0x181c67c40bb8052 0x203c41081298a3a 0x206c3ac88131032 0x4a43c4416b81c2))))))) (q (q (q (q (q (q (w 0x1e043be87870e9a 0x181c43f412981c2 0x38400c83298c0a 0x25ec19a8c068693) (w 0x1e043be87870f1a 0x173c3cd85cb0c22 0x5e4384433581c2 0x23a4387438382fe)) (q (w 0x129469a84c5063a 0xe0c1448a1b073e 0x172c19a809501ba 0xf7422c80050b9e) (w 0x11741df846115ba 0x253c22d842b08a2 0x26d2144c5c3091e 0x1524215828916c2))) (q (q (w 0x20fa144c0050b86 0x2c4a19ac5570c0e 0x1d843b388d3058e 0x33e21c4c0e10eba) (w 0x1d0c39d873f0a3a 0x38409481750f5e 0x18bc2d088ac886b 0x20f43f088430dda)) (q (w 0xcd60708329066a 0x16c0378bd315e1 0xf540b2444381c2 0x132c19a82c70886) (w 0x10d406e8a1b094a 0xe241b0817902d6 0xefc068879b0652 0x4a460985c30b9e)))) (q (q (q (w 0x129219ac0e10b96 0x16e426286530172 0x1144230845d0b9e 0x88c1ae84b48713) (w 0xcd443d884510c2 0x142e58289085a 0xe2422e83bf08c2 0x17a44a7845115ba)) (q (w 0xcca144c5c3091e 0x1ddc3fe8757022e 0x1d840c687668667 0x181c60984350eba) (w 0x6ec70c87af0252 0xefc199828901d2 0x123c228845d08c2 0x142e785cb0b86))) (q (q (w 0x1e1a0c6c4e90253 0x6ee3c0877d1572 0xa26070812508e5 0x216c42f8dc910ad) (w 0x1a7c0dd828910b2 0x133401188d70e06 0x1174194842f0ae6 0x172c1f383e10752)) (q (w 0x2f6407085cf0f36 0x8e0c680050252 0x2a9420680650e51 0x49423a869d0d16) (w 0x2114430853f07e6 0x8c0c6c78f10f6 0x4a424585cb0b86 0x2ae2011c0e1000a))))) (q (q (q (q (w 0x1174404842f0b42 0x201430383e10752 0x200c4058bd909d2 0x8c3ed87fd0ff2) (w 0x173c2e585c30f36 0x2482011c129000a 0x203c39d82610612 0x270441f87191086)) (q (w 0x3a46bd87788667 0x23bc1d4870b0032 0x1e245ec8aa50c0e 0x37fa19ac0e10916) (w 0x22f4562816500ca 0x49414486a10d32 0x15cc16384cd1a56 0xca41a48333085e))) (q (q (w 0xea422e80d101d2 0x10b41f383e111de 0x2a9407080b30b96 0x13a4011848b066a) (w 0x170c0c680050252 0x4a424580050b96 0x1334687418d81c2 0x10bc2b984a11572)) (q (w 0xf841d4845d0692 0x13a4402860707ce 0x1fe4401880b17b2 0x4a4011818d0ffa) (w 0x173c2e585c3000a 0x119405d83d6800b 0x3702011c0f511c6 0x2cfc537412986f2)))) (q (q (q (w 0xcce0bc8760831b 0x1d6439b81750ef1 0xd260be872a866b 0x38408f8361124d) (w 0x21e21c4c3f306bb 0x63453d43a988f2 0x1e041998812831b 0x203c29f88188667)) (q (w 0x169c325823c87ab 0x205a21ac0e1036e 0x20f2221c80f0a86 0xb72163c62f058e) (w 0x1d720d9c3010366 0x2e4500430182f2 0x181c304881a88f3 0x12764bc87888923))) (q (q (w 0x12861918913121d 0xd2224ac495110d 0x9a4487434982f2 0x132e1908d60896b) (w 0x20fa270c3f30d2d 0x21d2288c8430c16 0x216a289c8790c16 0x1e2228dc85f0c16)) (q (w 0x21b228fc78d0c16 0x2082298c8710c16 0x155e4db88870c1a 0x61439782350e0d) (w 0x2a5c2d545738306 0x15cc39587010462 0x1b8c396423182b2 0x5c403b847a8ae7)))))) (q (q (q (q (q (w 0x8c6504823101e6 0xcd619a83490ae5 0x12521a4c45115b9 0x71c5f343298652) (w 0x15ce0978900892b 0x167e34e8a5109c1 0x71e1e981c709ad 0xf4e2488c7f1041)) (q (w 0x2a4a248c1790eed 0xe0c66e45b7942a 0x11822f9c42b0707 0xd2463b45818b02) (w 0x220a2fcc00515ba 0x1fc22fec5a10b4a 0x18062fe87ef0b3a 0x1836421853f10f1))) (q (q (w 0x184e69b8a490f75 0xbc466380ef0329 0x59607081648c5f 0x11ca23ac0e108e9) (w 0x384238447381c2 0x11de070847688e3 0x103a206c0e10819 0x384205440f81c2)) (q (w 0x104607084108817 0x2ada312c0e10c49 0x38433e463d81c2 0x193607088ac8c97) (w 0x18d2329c0e11161 0x38437f463581c2 0x19760708ac48cb3 0x180a331c0e10e05)))) (q (q (q (w 0x38455e460381c2 0x19f60708ad08cef 0x2c9a25bc0e1096d 0x38400d467f81c2) (w 0x1a960708bc28037 0x2e521c2c0e10709 0x38445546a781c2 0x1ac6070891c8d5f)) (q (w 0x2bc235ac0e10df9 0x38403c46b981c2 0x1aee0708b0280f3 0x141235ec0e1124d) (w 0x3842e0450581c2 0xf0607083c08b83 0x58a35fc0e115c1 0x3846e5416381c2))) (q (q (w 0x1b160708c4a8d87 0x19e2342c0e10d09 0x384117467981c2 0x1b260708ace845f) (w 0x812365c0e11299 0x3846e6420581c2 0x115607084548d9f 0x62370c0e1176d)) (q (w 0x384000401981c2 0x38607082ce8003 0x17e2167c02512fd 0x61440e46e392da) (w 0x1dac215872503ba 0xc7c4d446ef89d2 0x10841a488508de3 0x1bc4642861b084a))))) (q (q (q (q (w 0x182440e8a9518b6 0x1d1a379c6ef110a 0x20743798b8b0302 0x1c9437788850c12) (w 0x1bbe274876b0856 0x1bce408860910a9 0x1c5237bc361134d 0x47c35e46f982f6)) (q (w 0x2a5422d86f28d7b 0x116e37784250842 0x116c2f48b15002d 0x1437785cf0b86) (w 0x170c22d8421138a 0x2f6424745e98dde 0x17a438788ed094a 0x116c6e7842518b6))) (q (q (w 0x1bbc2e686ef0b86 0x9e01381d08bd3 0x746191831f1219 0x1ef2106c20d0e35) (w 0xc7c377ca190c0e 0x1d41e746fd8646 0x2b1c40346ff9506 0x38440bd81250e8e)) (q (w 0x1b4416b88bd02ca 0x21f412d85530c9e 0x72c26a84d909da 0x17dc2fd85ef0faa) (w 0x16c52083cd10ba 0x113437f87251506 0x72e2fe8d770592 0xd940e58bf1079d)))) (q (q (q (w 0xb2422683cd0bfa 0x113454180bb1aee 0x12ba0e5cd770592 0x35dc1e68bc70056) (w 0xb5e00382c9089a 0xfe42538bc51871 0x5f43a343f9879a 0x1c1fc82d6895f)) (q (w 0xb5e164844d1aee 0x113458483c70a05 0xf3c1fd8d770592 0xb5c6bb82c9089a) (w 0x2a0c04181ca85af 0xb242268d7705ae 0x72c0bf881c8397 0x20c03a8a410e4a))) (q (q (w 0xb2422682d71506 0x2ec1e740759aee 0x1d421c89388397 0xb5c5418b090396) (w 0x1d6164844d1aee 0x9d40e5c2c51479 0x11341b28b390756 0x17f419285bd0592)) (q (w 0x240c1b2822b160e 0xb2422685fd064a 0xeac13181ca85af 0xb2422683651672) (w 0x6c2fe83250b7a 0x15a20e5c5fb05ae 0x12145c442d788a2 0x1ba21fcc93d078f)))))))) (q (q (q (q (q (w 0x5c40b680bf008e 0x11342d680e316d6 0x1daa1fdcd770592 0x13b639284399b4e) (w 0xfec520817f02f2 0x72e16481cb103a 0x103a1fdc4870889 0x122c2694445877e)) (q (w 0x29040e58747077a 0xfe42fe8b910592 0x1c405144d39aee 0x28f4374805504ea) (w 0x153c01c86f101da 0x12845b983bd085a 0x1d4164844d0b5a 0x17f46bb84d30396))) (q (q (w 0xfe45c8896c8073 0xfcc0fd86b089a7 0x15a61fd876a8a07 0x134c01c45f78306) (w 0x1d1c2fb881d0a92 0x35dc164844d0396 0x164c54a40398bfa 0x21f40e5caf516f2)) (q (w 0xb242fe844d0072 0x72c1fc89fa8073 0x10841a48a9487f3 0x27ec1fc8b87089b) (w 0x21441e481cb8396 0x21440bc856887f3 0x39426f44d38f16 0xe43f7881d1386)))) (q (q (q (w 0x32122b4c78b09a6 0x11fc6be83af043e 0x5ec3924593862a 0x270c3a385690b26) (w 0xe43f784d3103a 0x17427d44d38f16 0xc545cc844106e2 0x13ea02ecb151952)) (q (w 0x72c02e8d6307ce 0x1fbc58a84531952 0x35f43f7405d8072 0x115439245698072) (w 0x1bc2b482c50b26 0x13644f3805d0faa 0x17ec2f78ca9162a 0x72c43e80390fde))) (q (q (w 0x21bc1fc88410f16 0x12ba02ec4d313f6 0x172467544558636 0x110444d8afb0b2a) (w 0x16fc2de80390fde 0x16f42df89e708a6 0x134c4fd83f90396 0x1e2c02e881d08aa)) (q (w 0x2a2a02ec0390fde 0x2fc0178447027e 0x114c49c802307ae 0x11940e588ef0c3a) (w 0xe43f780f508c2 0x1182011c9fb00ba 0x1fbc07a802f85ae 0x2144011805d0072))))) (q (q (q (q (w 0x1fbc07a85808047 0x176011815f0072 0x244ba81c51bdd 0x64436984a68397) (w 0xbc42408ce703ce 0xba16bc1c5184a 0x57c6cb802f81d2 0x57e01c87ef0046)) (q (w 0x1d1c02e817d0f15 0x17bc00c881d02be 0x8e01180390fde 0x16fc2de84f515e5) (w 0x1760f383de8073 0x33d40b6812b0dd1 0xd5c1d1415f82d2 0x7e430a819b05ea))) (q (q (w 0x8e40d681b503ea 0xe2c33d89590476 0x1dc03886e882d3 0xd5e071885085eb) (w 0xf5e06f80d90dd1 0xfe6190831d1909 0x11060b288bd0c69 0x257409484b51909)) (q (w 0x12e426a886e88a7 0x8ec629840f0356 0x14e4392825b0806 0xfec42844559082) (w 0x22143038c531a76 0xd546a54465891a 0x1194128825f075a 0x115400d84531106)))) (q (q (q (w 0x1a344ac86c70dda 0x20c433186350c9a 0xf6c39280230f6e 0x1234442860717b2) (w 0x6212fc8410a72 0x2cc40380151952 0xf9c43e860704be 0x13a4442841d07c2)) (q (w 0x97e6d3848d17b2 0x114e0598015100d 0x162c36e8691086d 0x1eec2f280af055a) (w 0x201a156c3610d4a 0x21dc15684378ba6 0x188c36386ed031a 0x198c31a864d0d3e))) (q (w 0x8c2d48b1508a6 0x115c22488410a72 0x1c94552848310ba 0x1d1c12f876b0302) (w 0x55b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135043458492719232),(2,133605294268622),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,12550848575),(11,14362820790),(12,136352395354240),(13,11677450286),(14,1139528366422466728),(17,16241320050),(19,1035927981128999055),(23,127008022913177),(26,828755250840281223),(28,136905372623032),(30,1040432681274704047),(31,968376736571383955),(32,549957784193497929607120731413282958934050),(33,9150666051479267893455),(43,10603716638),(44,7121258451406152687760),(46,8929061901823307538601),(47,623997044361407791257462661287),(48,133605361377481),(52,122406174417886809864421391),(53,136905573802137),(58,1089984917264023607),(60,4612231017211600814140),(73,927837191354318991),(74,86871888822416),(76,118209782210623),(77,1085473625350594713),(78,11275460745),(83,963870386419859479),(84,133605092876438),(85,8633913992795529773222),(88,106115221364872),(89,516155),(93,14429577351),(99,7261394826717245441077138673819695),(102,56826155056903920744022156),(112,316949224232560306153090056239),(114,106115154485405),(124,7933045807683017572498),(125,6899915548466227757198),(132,12214329375),(147,1134990677302829085),(148,136902151151773),(153,963873135131844742),(160,118211795476627),(161,981886983952629915),(162,9187559530829721493704),(164,981886983952621703),(175,73145878858449768911347826),(177,11693407055853687609605208276125465695437935886367),(178,10551816850382935736334),(180,39553315457701124317728498323452528351573342044174),(181,5111761502069282085085689812615227),(198,14021182926793393184875),(199,6125867102185684126416274194628622),(200,1040455771153162409),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,194621209362531),(215,8966153565948933161160),(217,767559398716874619215617007638),(221,4746623651377128762809836527665182),(224,1085468127255666827),(227,1040455773166362759),(228,132507057529013),(229,8523364136589682958480),(230,1035927981531660455),(231,1058442681200550027),(232,9187347845152077373612),(233,14430126281),(234,117570471175457090184601610),(235,981871590654828571),(237,931042135182654066981214208041),(238,139104932995265),(254,163425616307353245215308726278),(255,6899884019420209848474),(258,2810231495336859307078945888352322437582929976),(262,963857191339941903),(263,1053944578930204810),(265,76171182131349388753494155),(270,14362869946),(273,9298140883638609731611),(276,101167351849095),(279,34088149114895),(280,7932942212247070113857),(282,102815008694411),(288,127558852501670),(290,1040432681274720431),(302,4237577169922119083631046638158712068173692962),(303,133053860257906),(319,14429937821),(324,1558295504352665631),(327,6826119559474173952063),(328,11289920813158069854226),(332,851283146326794409),(334,1135041808822624435),(336,851282596369686674),(337,1089973376620331187),(338,56826413423925238221193362),(339,1089973376486105234),(342,5050919216555080897599291624669297),(344,1819518574713471015),(348,6899798441129537486876),(355,131957100494959),(358,309520977762821076142776508458),(359,824254950485975175),(360,12952510521),(361,9187347847351838892209),(362,247607957310063223079140941863),(363,5030636814507178863934856179679382),(372,824256598410469415),(378,8928940284290255675506),(379,37783101309046414865981457),(383,103916131229862),(384,927827290380312607),(395,12416393279),(403,138554573168833),(404,138555110064257),(406,1116994424628682904),(409,981890282487513178),(410,105563720745112),(412,1414163272303001642),(413,1414163272303001626),(414,1414163272302936090),(415,1414162721943142426),(417,133601266843678),(418,118209916428351),(419,623996740321928747607938793624),(420,1035946126091075784),(421,106115422945461),(423,118211393020039),(424,842269348727054478),(427,1089958531266961522),(430,4612095886679368613917),(434,136904701386921),(449,86871888756801),(450,38689869460746876463071270),(452,37782879876059936313393181),(455,10603733055),(456,7121294485151041167390),(457,132506587021390),(458,96768768655499),(463,12953395353),(468,1117021362663121002),(476,14942313105852063088706),(480,15237587128865493147707),(482,963876435009052784),(483,139104463020233),(484,136905305546959),(485,968389382095683719),(487,1040449725315235974),(488,41873846240055317046344154575976923162),(489,138554572800129),(490,1053955575388168256),(491,8928940288138948984946),(492,8892199937224012447774),(494,14430044295),(495,8929061902373466005673),(497,8043618173089699971210),(498,12765628834200219279389),(503,7600842272124739649670),(504,9150427321111833264248),(506,15503794342),(507,11585361491348481859613),(508,8929093428119875035250),(509,133056410869917),(512,15705137307),(513,8929151952371149299727),(515,109962840768558),(516,117658213687313),(517,1504262753983479878),(518,1504262753983479822),(519,1504262753983447054),(520,12322920480632667160590),(521,837755302798958650),(522,119860391698570),(524,63140865388220204789723465664258441250),(525,16711868623),(527,16174973135),(532,9298212957725321977899),(538,316945899317405285277269049358),(539,133056678477882),(540,133050638680092),(542,102815008669835),(544,316948317427298918372003201038),(545,1035941176878686272),(546,1504311684331331598),(550,132506587947208),(551,1085466477786890318),(553,133053121708095),(554,33618262294160234826144664376852332439432713453615),(557,9298280541960866373746),(563,599232500292500697545736077446),(564,1053968769527701568),(567,503678053003407286058384147794367854493723),(568,190221619183690),(569,190221619183642),(570,190221619118106),(571,1558295504352788506),(572,102266997989527),(573,85772108693569),(575,106115154387089),(576,1116998273120706712),(584,837756396472057885),(585,118208171483271),(586,1040428282691068039),(589,194620672491619),(590,8855491084563197567006),(591,1085463728873414795),(592,16711688361),(593,15705358563),(594,133605831123122),(595,16242262243),(596,1053968767246000158),(597,8486466158036507517062),(598,133603548692544),(601,9298280542513844043920),(603,7708172398800220013494626989596701),(605,5111783787408652625982233968566452),(608,118208171556999),(613,106114617516185),(623,1089956881932107807),(624,109412398870107956041179215),(625,117660227707025),(628,1974429),(629,32340979549718945017839630),(630,133048557600784),(631,9298244509318174482601),(633,8523364137141049614495),(635,75264524470952838343073969),(636,1974491),(641,264946674384332430903957905422),(642,7708172342585058639871938595741722),(648,1117024662808698958),(649,1117024664687747178),(653,1117024663614005338),(655,1117024659587473438),(657,5756041752418271633425),(661,139102583734417),(663,7637740263871517638790),(664,1117024664419311718),(679,14429634705),(683,138555109671041),(697,968376734893449369),(699,106115154436265),(705,7121253956603356496011),(710,139104933011688),(715,309521584070549420860808593434),(716,85222285762590),(717,118207903088787),(719,104878927046553096636031055),(725,85771571175449),(726,127008022716551),(730,133055336636566),(731,614090802156015483349516877968),(733,5756041755717075517471),(736,38689980141187678482087983),(751,127558851551271),(752,1116971880478384153),(753,8486488680436583743688),(756,136905371951218),(758,1094506661450473502),(761,132501755625537),(764,1035947775492735176),(768,136355683680375),(769,1909596618669015102),(774,1117021364273741935),(776,1094487969752801310),(777,37783396492986988307562525),(778,14942159955973048975366),(779,14315123789751604543522),(780,15089887040847405711394),(781,1121528813870096557),(782,1121530463741853896),(783,111611101716619),(784,86744486120295427716988942),(785,3547451),(786,38690238400125354017112124),(790,14020088508102268690461),(791,64986515114354248252702858),(793,118211728785615),(794,1945625415687979070),(795,3187043),(796,7084337941660231131200),(797,1094501717474189519),(798,37783396492997435614281784),(799,8929264587446643253417),(800,247605539200129040543652315146),(801,8929021365024385925136),(802,126457662529583),(805,316948317427298932117844934678),(806,1860057022767939646),(808,3186995),(809,316949224417054772337985437752),(810,133601266450462),(811,113812742332555),(812,1891582220159533118),(813,932356186829086879),(814,1873567821650051134),(815,864786796167815192),(816,3547447),(817,1927611017178497086),(818,2744635),(822,118208171458695),(824,3350845),(825,80273610948675),(827,35667591841224500594753610),(828,4722830383871055749134),(829,3547457),(830,38689980154697927004340250),(831,38690238400125353480118301),(832,6752292044734167334958),(833,15052993570294320398402),(834,15938563406965527920702),(835,3023183),(837,3481935),(838,3514703),(841,131955220668463),(842,623997044324487282064853745838),(843,13356005721448725102666),(844,3416411),(847,3514715),(849,80273610948709),(850,1558295504352665629),(851,316948317648898581472310083646),(852,11437499272096421175318),(855,4464634545523806371902),(856,23879015334761403544584206),(857,3449191),(858,38690238445175096065491006),(859,11437499272096421175334),(860,12483674158),(861,38689980154698477364199450),(862,3357640720776872411165),(863,4612217505313005748272),(865,18136064199188363872485390),(866,316948317427298927719261487142),(868,38689980154698477364133914),(869,38689869474234035106930714),(870,3481969),(871,316950433342874388617904349246),(874,160632553325371316884425004354507932778534),(875,3449203),(880,1085473625350701102),(881,126458267287752),(882,118209782210714),(884,1089951383434608754),(885,1080944184179867760),(887,9298239976027773534337),(888,136903493427381),(889,138552827969665),(891,2535593372139415359103045017485334),(892,864770297587556377),(893,3383667),(894,76171514195240371220742273),(896,702641815480746012),(898,1116972981198831736),(903,124806650757288),(919,684627416971264024),(936,1053922586415644778),(952,11806479192865622130736),(953,2535600816706752625042968336105510),(968,711654509138894875),(971,7121294494496553648182),(973,102266796490815),(977,927821796849270862),(979,117659825176744),(980,981864992377716826),(983,1080950782457741424),(984,105565600006207),(986,2842959),(988,92368641532038),(990,1135006073687965820),(999,7932942225442484772927),(1000,2308402099796724131998143935266975169005355046),(1011,1040455770549117063),(1092,133605361377478),(1095,13208400242012188368963),(1097,13208413754460270772294),(1102,2941231),(1104,968361341193633816),(1105,3449209),(1106,1094503917638443206),(1108,96768768532615),(1113,118208171548814),(1114,3481959),(1115,8892380082307343507486),(1117,292171985335611996830599266330),(1119,1058448728514674830),(1120,747749032988717620942231429162),(1121,37783101309035419011506190),(1122,8670739917045080899614),(1123,100617260548135),(1124,7084391984856363483200),(1125,132501754732559),(1126,105565331374143),(1127,102266795728959),(1129,1116992773615968284),(1130,136353804632183),(1131,136354878374007),(1132,11142315338119512449038),(1134,102266258858047),(1135,932354533937168400),(1137,968374535870169230),(1138,792729753094414482),(1140,132506721984685),(1142,98968060395688),(1143,14430052502),(1147,1728719),(1148,1044962122311065775),(1149,9187564043226314105007),(1150,559606930624056423382736355374),(1151,1121502422772408501),(1152,118208171557017),(1153,136905372786872),(1154,87421510426678),(1155,7121240444704224657556),(1156,113811198828698),(1157,117657543196806),(1158,810744701695393960),(1159,136902151110825),(1160,102814941265950),(1162,968361341327933576),(1163,6973580914923319853086),(1165,132504104657065),(1167,3449143),(1169,9187347845151808798750),(1170,3383643),(1172,3416379),(1173,810742502202146832),(1175,1134987379708313724),(1176,864771402066083904),(1177,837749804301860922),(1178,9298028310144627409052),(1180,1736911),(1181,2072783),(1182,2072776),(1183,9150639005139001606187),(1186,3481903),(1188,61147023406922231373194528528215171106),(1189,1058442130840731787),(1191,138553096478876),(1193,9298212923638247186507),(1194,819735405792378934),(1195,1134993977985957913),(1196,3547439),(1198,106114617548957),(1199,139101174358189),(1200,7017998479299016757760075512365062),(1201,1040432131183337622),(1202,3416445),(1203,3514655),(1204,932341340804661275),(1205,9298239996920776065168),(1206,1794248),(1207,113810125045899),(1208,113812004135051),(1213,1116992773750186014),(1214,1080977170870689822),(1216,810742502202212376),(1217,96217939001483),(1218,105565666492480),(1219,851281496790737046),(1220,102815008759955),(1221,819734300642762777),(1223,7932964739041501298752),(1224,716150965162065966),(1225,824241204979908742),(1226,842260551895662682),(1228,105565331505215),(1229,100615985512601),(1230,623994626140594960057253593254),(1233,12953493680),(1234,117108257243272),(1237,120410952949907),(1238,3383631),(1239,2072817),(1240,138555109851265),(1241,1134993976173994014),(1244,1121502420356202632),(1245,138546787516494),(1247,6973711525362110013470),(1249,136902151168153),(1250,132504104575133),(1251,139104395731117),(1252,106115154256008),(1253,12684796050),(1255,102266259619903),(1257,1080992564033478686),(1258,1044962120432017583),(1259,1040432130981970062),(1260,1035941174596984862),(1261,1053955573106466846),(1262,1134992872366907451),(1263,8560329705972183711912),(1264,105564794503231),(1269,12080865429),(1271,8929278060856559296542),(1272,842269899086766219),(1273,932347939015483531),(1276,810742502202245148),(1279,3383659),(1282,9298244509318241452204),(1283,76171219020309195453202601),(1284,118210050646163),(1285,8486484158686758821927),(1286,20106926480521241346459497879342301232),(1287,1117019162029252638),(1288,9298010295746184970396),(1291,309521584107519482296520900664),(1292,1080962878159519856),(1293,869296994879168658),(1294,2028404384168011861222355525255174),(1295,9298275992726473170974),(1296,3416435),(1297,1053941280395296874),(1302,9298244509318241558704),(1305,111830250545372059864285234),(1307,8633913992245169733770),(1309,98967926169768),(1310,8929043885775195013239),(1312,1089971175985963038),(1314,96768768688143),(1317,113810125013127),(1318,7084261359569871495198),(1319,111829992263922432835280951),(1320,3481963),(1322,103915594293390),(1324,127008291610823),(1325,11585073225236054728730),(1327,3416427),(1330,1794255),(1331,932332543839166510),(1332,113810125037703),(1333,1080959577744744497),(1335,1711436585461702716),(1339,6936818046562083356826),(1340,7084252354570109820987),(1341,1657393389933256752),(1342,2028404386284037923462673126735878),(1344,1135044011536949432),(1345,1040449725315760270),(1348,115461607047232),(1349,8929061901822569136274),(1353,9150454358654328406168),(1354,1974484),(1355,87421510361227),(1358,101716571013289),(1360,87421577486478),(1361,10671513742),(1362,1736849),(1364,12953518253),(1365,927840490828922958),(1369,1062978720112394410),(1372,38689980141204722456059966),(1373,1040449725517127830),(1375,102815008792718),(1376,106115221495953),(1381,118209782210702),(1382,8929264565456209174663),(1386,14430126215),(1387,1135043457754038391),(1388,12952477745),(1389,130870573684138420438614038),(1390,1035946125889749192),(1396,824256049930616982),(1398,963876435680223377),(1399,139101174407321),(1402,136905574195431),(1404,1080963428250927248),(1406,1711436585998639164),(1407,7600896314764337471503),(1408,102266258841655),(1411,8855306451275415355536),(1412,127008023134415),(1415,6863008546769201127487),(1419,118211795427475),(1420,1058442130840871051),(1421,10671472667),(1422,10670530575),(1426,309519165923762284773838913562),(1431,37783212016548398074658864),(1432,133605092679827),(1434,981886983818403975),(1435,623997044361407791257462669479),(1436,136902151110809),(1437,106114683740217),(1440,963866538195558417),(1443,12953550905),(1450,132504104689837),(1452,14429634643),(1454,833262149740863630),(1455,106115490046105),(1459,138555177189608),(1461,118211594150041),(1463,139101174210609),(1464,1089990971021230278),(1465,1089998118048161993),(1466,132504104698001),(1467,12215238719),(1468,1135044011537342695),(1469,132506990485680),(1471,127008761258150),(1474,828762947421692051),(1475,1135044011537342665),(1476,133055538454729),(1477,136902151209113),(1480,138555177189577),(1481,133605092409491),(1483,6899906541816393212043),(1484,1135041812513849533),(1486,287236849790274271574143680582),(1487,136902151168176),(1488,1121523863517593781),(1493,1085497268072095913),(1494,9187564043226314367183),(1496,127008023109779),(1498,788217355763310608),(1500,139104932528309),(1501,1139516820946280621),(1502,2974031),(1503,9150634525731381903510),(1504,2535600817311215543840439949131810),(1506,118210788909194),(1507,118211392749703),(1511,87421510344839),(1512,74962293182682366792278184),(1514,14020102025498287628317),(1515,2535600816102142132265419658395682),(1516,1638557),(1518,819754099772031030),(1519,111830250545372059864416338),(1520,8966158069548157419667),(1521,869296444452053046),(1522,864791194617643062),(1524,106115020226717),(1526,1085463729074946190),(1527,8523413693231168536710),(1528,932356186829086859),(1529,8486322025257252274310),(1530,1044962122311000233),(1531,6899902026121131114550),(1532,106114684625049),(1533,106115490029721),(1534,106115020071065),(1536,106115221594269),(1537,7121294492848293650486),(1538,118207567487111),(1539,1504261105521385542),(1540,1040428282691272873),(1541,7121294495598012334134),(1542,8671005660219421614219),(1543,37783101309035418944249882),(1545,981870484633411611),(1547,851283145722814630),(1548,9150670557827942441133),(1549,106115422855313),(1551,98416425255046),(1552,579425458483194356600140841094),(1553,309519165923762284773838815246),(1554,1040432681274695830),(1555,788210208669253766),(1556,118211392823431),(1557,8043748777478558138458),(1559,64986219880867479893917830),(1560,1117024661198004336),(1561,1035927980054863896),(1562,118208171581587),(1563,75264524642109965081100456),(1564,1040455773166624934),(1571,851277098341736590),(1572,15385116046009188368434),(1574,981883686357368922),(1575,127008023109782),(1576,139101174341777),(1577,13577380161131920351280),(1578,6863008549519725232191),(1580,13060772240176380764199),(1581,136905372475561),(1583,127008760782983),(1584,15385116045458291703858),(1585,100615985488010),(1586,963870386017198219),(1590,1121528813870399654),(1592,1695901),(1597,927828394320977935),(1601,16242073755),(1602,1089970077414260850),(1604,7121253958802984001682),(1606,716156463526002742),(1607,837768498281513018),(1608,810742502202261534),(1610,13577380161131920097327),(1611,842253403929231450),(1613,105565666361408),(1615,96217938993287),(1616,981886985562701887),(1617,120407194804371),(1618,864790096045736000),(1620,136904768495799),(1621,58035339234529919429312576),(1623,139101106339898),(1624,133603548201018),(1626,2072721),(1627,815247750492995727),(1628,136902151053457),(1629,19109822912278910582534009236425588762),(1630,7932924197847889428614),(1631,119861130453138),(1633,837755296490397713),(1634,58337644503430362229317649),(1635,968374537145409671),(1636,9187532497135450030186),(1639,1974473),(1640,14429708423),(1643,9298248963432396005392),(1644,56826413423925238221193367),(1645,8486321992267675230262),(1647,1558304301049831450),(1649,7637780809464317075622),(1650,128656685785135),(1651,842273747646120104),(1652,136355549880488),(1653,8929061902373466046630),(1655,8892199938323725557814),(1656,7121262966551994310710),(1657,954860439459954856),(1658,87421443252359),(1662,98967590600871),(1664,824253850236149898),(1667,1035926881885814886),(1669,601696894284332867983982583872),(1670,4929100957977402469016370397888576),(1672,792729752087707787),(1674,9150666051479267508390),(1677,8929075414271926919334),(1681,96217939026059),(1688,6752296548333794738314),(1689,96217938968721),(1690,6789158507985086054534),(1692,139101174423733),(1693,9150675058121249792105),(1694,869293696008708238),(1695,963876434874704025),(1697,1116991675178483832),(1700,16309338339),(1703,109411845440759198718222378),(1704,968374537145278527),(1705,106115490046133),(1706,132504104452159),(1707,7121294495597609738408),(1708,810742502202335366),(1714,930969599633477189230731780152),(1715,12215107647),(1716,1121502422369714342),(1718,10603716655),(1721,129203219939358),(1726,136902151209143),(1728,109412398870107956040917039),(1729,106115489980561),(1730,113261912113215),(1733,1022435325195247754),(1734,222109000056931),(1736,123617129618052973334986786),(1737,1558357077607800863),(1740,96217939001489),(1743,87421711687819),(1744,15680308985534809235504),(1745,9187347844052834156712),(1746,11806713413031996907576),(1747,1286289),(1748,14362484764),(1750,1121531010343166133),(1751,963876435814318237),(1754,13577312602188029632529),(1756,963876434941812889),(1757,93697912912762799110152242),(1760,136902151209141),(1762,1094475326778867880),(1768,1040455770616176806),(1769,70729023424464184121835655),(1770,1040455771018895529),(1777,120407194738827),(1778,968374535870103697),(1781,53198934853679317580349574),(1787,9150512881256066572303),(1794,118209849516191),(1798,14362828906),(1802,9150454359204419666040),(1803,8929093430319905046642),(1807,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c23581b31781 0x34ec10285b10a9a 0x15243db883110de 0x198444183030bb2) (w 0x193436f86c70c6a 0x25243ea41b38046 0xa140d5894b045e 0xbd4374840f100e)) (q (w 0xefc2e982db05ba 0x153c22e80d101da 0x21dc0d988510b5a 0x198436386ed031a) (w 0x198c31a864d0d1a 0x643f784530606 0x20c422882ad1106 0x137c3c580230f6e))) (q (q (w 0x2a9422488410a72 0x97c3b581810e4a 0x32d439241b38e8e 0x1d1c12f876b0302) (w 0x22120d9c1b3110a 0x6ca102c607196a 0x60439282050846 0x6ce3a3825f0ed6)) (q (w 0x6cc117c42b10f9 0x97c3b581810e4a 0xb5411d41b38e8e 0x18d435d86c912b2) (w 0x219c42084030a8e 0x34d212fc0231062 0x2fb2156c10d01be 0x8b416e42d58102)))) (q (q (q (w 0x97c31a86c90cc2 0xf5c16a87d50a8e 0x8b6420802301a2 0x8b40b8809d0215) (w 0xeb41b0811f0436 0x2d5413b8605100e 0xbcc19283f91106 0xe7c3f78453055a)) (q (w 0x22140bb878b0136 0x122422c876b10ba 0x10843928bd90906 0x6cc212842b152a) (w 0x97e4f5810a845b 0x5b40d181a7013a 0x160a156c1710366 0x14ec29c801b1322))) (q (q (w 0x201a16dc1a3034e 0x1724033825111b2 0x1c941d687d510ee 0xdfc4af85c51082) (w 0x10da17ac93b18a2 0x1f540da81ad14fa 0x22140c688771632 0x1bb416e81ab05ea)) (q (w 0x19344ac86610d8e 0xec16d864b0c6a 0x182c15680d107ae 0xc4c19287ef1106) (w 0x20c443382f3062e 0x8b443e81b30046 0x6ca108caa90422 0x27405842ad86ae))))) (q (q (q (q (w 0xfe41568171073e 0x6ca108c1b30422 0x261c64242ad873e 0xebc1d5821f055a) (w 0x364c02942ad8366 0x27401986e90d3e 0x14e408580c30cc6 0x1164228885d0286)) (q (w 0x108c552896d1082 0x1dac0bb8725084e 0x86c1be88070546 0x1e2c011836d044a) (w 0x256436384548187 0x198c31a864d0d1a 0x122c5ec893907c2 0x1c9429d81770ed6))) (q (q (w 0xeb413182750faa 0x220c3058ce90186 0xc84192831d07f2 0x8c15683170626) (w 0x1e2c116887d0366 0x44c22040c38422 0x5dc031876b02ae 0x8843ea87250a76)) (q (w 0x8c1d2826304ea 0xc5c06882110f16 0x182c061810507f2 0x21f40d983251106) (w 0x14e42204063845a 0x108c051884100b6 0x1dac08a81770e4a 0xdb4112837d100e)))) (q (q (q (w 0x220c3058063075a 0xc5c19283f9020e 0x8b443e81b30046 0x30c06882110f16) (w 0x28e211884080c7 0x4544b3816500de 0xe6c29d88070cc6 0x81413c87d51c2e)) (q (w 0x1dac0bb87250c86 0x8b443e839d0046 0x30c06882110f16 0x30e03183af0756) (w 0x30c5fe839f1909 0x18c1d783ab043e 0x109c39240638366 0x123449e876b030a))) (q (q (w 0x972061c063103a 0x18d4326867b0dda 0x41e30480b306b6 0x114c35f85d310ed) (w 0x41c403812f1336 0x8c3db883110ce 0xf6c0bf878b110a 0x109443e82610186)) (q (w 0x20740c2876b17b2 0x12cc441410780c6 0x10744208539020e 0x2f64212887d0186) (w 0x18c40e81850ed6 0x367c1eb41078e4a 0x22cc428414382be 0x1fba0afc10700e2)))))) (q (q (q (q (q (w 0x5a41d1823b05d2 0x96431a867b12b2 0x16c3ea88dd100e 0x34cc0528137017a) (w 0xf5c374817102da 0x20c4433853902be 0x33d430480230f6e 0x41c0a1876b06c6)) (q (w 0x18c40e80c3110a 0x10e2051c1070146 0x2074051878b02f2 0x41c117810700c6) (w 0x2960068d108147 0x1d1c0c3818309d9 0x18e031881d0146 0x2051c1fb0cf9))) (q (q (w 0x105c04740019386 0x2fc1a98a55178a 0x32ac652829b08c2 0x70c0c9803f061e) (w 0x27840de80b30fea 0x32ec40740bd919a 0x1fc1df842f022e 0x118440988190eb2)) (q (w 0xdd452a881d178a 0xd4c2e785d50ba6 0x71440b81ab0ef2 0xc3c6558ca50536) (w 0x1fd40e18193007e 0x23344f081bd0166 0x70c0c9859b017a 0x2e7205ec8cd13c2)))) (q (q (q (w 0x15fc24c881b09b6 0x8fc4108819140a 0x2fc1a985c90412 0x11845df83bf085e) (w 0xaf42e7881d178a 0x2f440f8481065e 0x71440b81bd0bfe 0x64c01f83170536)) (q (w 0x1fd446689e10386 0x5ec39b40bd8166 0x41e3da840c8187 0x27843bc826b0df1) (w 0x91c03986f88287 0x24c439b82070286 0xfc17780f701d2 0x2cc3fa81bd1022))) (q (q (w 0x50e46689e10ef2 0xf0c10a843303f9 0x130c6a785070ad6 0x1a6c45a8a510dae) (w 0x205c0d583e50d3a 0x4d44eb824f0eb2 0x17fc2fd880d008e 0xec4668d6d0ef2)) (q (w 0x278405987f5040e 0x127c38a415f87e6 0x2c940b4c1771036 0x32945cb8759022e) (w 0xb9c1a9835514aa 0x81c4668779049e 0x6ce4f080b30fea 0x99c102cc231035))))) (q (q (q (q (w 0xb9c124821184a2 0x2e5c652837506a6 0x1cc38a81770eb2 0x204c0af81b300b6) (w 0x1de42e485d51042 0x1fd41038143119a 0x57e40e89e10166 0x2e5c09a81ff1949)) (q (w 0x1c5209ac0b30fea 0x13840b441b382ee 0x5a61f2869d14a2 0x326a0ffc0b3195d) (w 0x1d640ff882102d2 0x1de40af8283026a 0x1fd41038143119a 0x204a0afc9e10166))) (q (q (w 0x17541338821040a 0x94402d8ce70b92 0x71401e89d705d6 0x23340af8499102e) (w 0x2cc3fa82070286 0x1fd44c2881d13c2 0x167c1f2415f8166 0x816233881082d3)) (q (w 0x57c61282158baa 0x340038405119a 0x57e4f080b30fea 0x57e0af80b31961) (w 0x70c498803f1021 0x23344f080b30fea 0x3dc498422182be 0x2cc3fa803f01ef)))) (q (q (q (w 0x57c01fc8cd1022 0x57c11082ee82bf 0xb1459b415f919a 0x206c3b9881f0b7a) (w 0x6ac1aa8821103a 0x13c1a94221902e 0x17ec40d82210fa2 0x6ac05987f50bfe)) (q (w 0x205c40e84991042 0x174c40c85cf0842 0x23344eb82e703fe 0x2144f98251049e) (w 0x278405987f5040e 0xfe0af880f007e 0x147440f857f1419 0x172440c882100be))) (q (q (w 0x339c5f685d31036 0x173c40e82ed0506 0xfc61288170286 0x93c4f98251119a) (w 0x1fd4103880f010a 0x17e0af89e10166 0xbb40e1829b0325 0x278401f805f05de)) (q (w 0xfe46680b30fea 0x233417880bd1021 0xa6c602819680bf 0x2cc3fa88cd00be) (w 0xa4c4f080fb1022 0x233402f803f05c2 0x85202fc0b30fea 0x233405987f505ae))))))) (q (q (q (q (q (q (w 0x2784042800d000e 0x2f601f831700be 0x8441ca81c50409 0x17542e988131032) (w 0xc6465285c91042 0x203c2e780bd061e 0xfc466805b010a 0x1fd402f800d000e)) (q (w 0x203a05ec9e10166 0x13c24c81690fa2 0x206c2e78353103a 0x17fc2fd8bed14aa) (w 0x6ac4eb88170ef2 0x4d43ac824b04a2 0x93c17081ff1042 0xfc05e8b5d119a))) (q (q (w 0x2cc3fa805f040e 0x108440d40fb93c2 0x126440884670fa2 0x173c1a9881d009e) (w 0x204c07d800f057a 0x3400385ff0bf6 0x9440d589d7102e 0xb840ff88210496)) (q (w 0x2f45ae88cd049e 0x1fd402f8207007e 0x1fd42ea89e10166 0x2cc3fa89850166) (w 0x2f610f8ca480bf 0x4d403981b30eb1 0x17c17189e10ef2 0x2f207dc03f119a)))) (q (q (q (w 0x24c405b8353057a 0xa3c127824901f6 0x278405987f5059e 0x233402f82e305ca) (w 0x18bc40840bd807e 0x2f409ac20701f7 0xb944f080b30fea 0xfc466805f05c6)) (q (w 0x17e343840c807f 0x71426b40bd94f6 0x57e1a881728287 0x24c20b4c0990029) (w 0x20420b9c0f301da 0x2cc3fa803f02d2 0x2a545bc8348807f 0x15743798b870842))) (q (q (w 0x5a61e9855708b6 0x183c42741979276 0x1a7c66f41c39022 0x6dc14686d483ff) (w 0x8162fa85f10bde 0x24c2103c0051711 0x81c0e14211816e 0x65c0b4893d090a)) (q (w 0x65c4d78168832f 0x65e1c7803e82d3 0x19620e1c9990035 0x180a10ac5670dae) (w 0x1a7c14442218d9a 0x2112116c56b0db2 0x312432e422f8c0e 0x91e2358960847f))))) (q (q (q (q (w 0x213442a83f30179 0x2f629c85d30b92 0xc8c37688d50c99 0xd543d38a6f0622) (w 0x181c1d689a3075e 0x1bc400c88d484bb 0x94413c86bf0f4e 0x383460d860704ba)) (q (w 0x24f441b88550a72 0x213c2138aa50846 0x1564263824884bb 0xdcc204881084c3) (w 0x2fec39e428986d6 0xa3e0c281811022 0x242a149cbf91aad 0x1dfc4c48cf5046a))) (q (q (w 0xc5447f8934846b 0x215430380191afa 0x213c00b84e30a56 0xab657682a38856) (w 0x10ac156801504b9 0x8d439e425d8546 0x204410e818302f2 0x5a11acda904ba)) (q (w 0x7c097821d1392 0x97606f817102da 0x52642380bd0291 0x20dc0a482a5002d) (w 0x8645af841d109e 0x36bc5ec848704ee 0x944106839f0f4e 0x34fc5fe8db90f92)))) (q (q (q (w 0x9743bf817f1022 0x52600482350e36 0x1e9c13b80bd109d 0xeac5fd82510642) (w 0x83600b8837075a 0xdb43d383210069 0x4fc423820d0512 0x16c00f89c9002e)) (q (w 0x37c534817102da 0x6140bb88110efe 0x8d438d81490ebe 0x4bc5e78abe803f) (w 0x1e9c30583c4806b 0xc4406fc8530032 0x3941d683ab1afa 0x5ec3bf8035002e))) (q (q (w 0x6043af81871022 0x8d438d801f0e7a 0x36bc1888228827f 0x5c6318171027e) (w 0x20443af877f006a 0x1cf40c3818102f6 0x8d438d8007003e 0x181c2df8018803f)) (q (w 0x6043af838110aa 0x8d438d89c90e7a 0x7ac0f4891b109e 0x1cf209fc311075e) (w 0xca40004149873e 0x1dfc39e809b1386 0x743af81770302 0x8d438d813f1b5e)))))) (q (q (q (q (q (w 0xc4418580de8003 0x41d683ab1afa 0x4bc66c816c8003 0x6040bd875f0efe) (w 0xc9418f873d1476 0x400b82350e36 0x761d683ab03ce 0x2624485813b0549)) (q (w 0xa9206fc017003e 0x4cc1a98907016a 0x37c3bf81770ebe 0x1c6c54987a71476) (w 0x400b801f046a 0x741d683ab03ce 0x5b402c80fc803b 0x1d7c0bd81330efe))) (q (q (w 0x7418e828f0e7a 0x7c11a871b0756 0x52200ec001002e 0xdb43af87a70302) (w 0x5c00e836f0512 0x611a871b0002 0x213c24380bd108d 0x1f2441b825709d2)) (q (w 0x2d04485805b0106 0x1d7c3bf8989157e 0x61c0c2817f0e7a 0x7c000821d1022) (w 0x33a000c2350e36 0x2944301401788b2 0x7e22284d4803b 0x9e12580270491)))) (q (q (q (w 0x90425381e313bd 0x1a3433140b58ba6 0x2302067c40d017b 0x26cc3c640df8a8a) (w 0x2cc00a87da81fb 0x4fe0fb8a1c8267 0xeb41d581e71475 0x79e07980008293)) (q (w 0x5c20f4c0ed0001 0x21c33641e783ce 0x8362bf86b483ef 0x2d210ecaa902d1) (w 0x2d6423940b58b9e 0x95e21786a6846b 0x275a12ecd690031 0x5e43b4428998be))) (q (q (w 0xa8e6d685bc851f 0x7428642ad8976 0x1d9c0bc8818803b 0xb5e56d8634859f) (w 0xb6e2d2828d0cf9 0xb8638383030e4d 0xc546be82d3075d 0x181c29b866285cf)) (q (w 0x1c1c0be870a85d3 0xedc283882c85e3 0x168c01142f58766 0xc661cc8056862f) (w 0x105202fc05f0aa1 0x1bc208432f8096 0xd5e13388ec86a3 0xcd210ac4990429))))) (q (q (q (q (w 0xe3401f437786ee 0x15602a8dea8703 0x16f21c6c5210c81 0xa762e482e3053a) (w 0x196202ac00700a9 0x9bc1d742e39146 0xe6613183ae871f 0xe960ac83190881)) (q (w 0x1345f98a830001 0x5c405b802d184e 0x196c04682c91212 0xb2400a40b780ae) (w 0x24cc0158a4a8787 0xf4e05983fd078b 0xf5e0468aa11211 0x200426d81291011))) (q (q (w 0xb42a984d909a2 0x1a740b885170d9a 0x24cc1e98475049e 0x13c20087fd028e) (w 0xf5c484811308fa 0x9441388d3d100a 0xe2c01f85ff0bea 0x4a605983ed011a)) (q (w 0x14412680b30789 0xf5c04681290496 0x361402b80b70786 0x543e040b78592) (w 0x2cc1648397016e 0x1a045338170816f 0x1f043df813b026e 0x1f22094c0570166)))) (q (q (q (w 0x4a40b687bf01ea 0x4a605b80570f8e 0x11c6be83411265 0xc545c280b30452) (w 0x6418a82ed02e2 0x108c57c424f8bea 0x24ec096893509ee 0xebc16987f91266)) (q (w 0x2e1412780f11afa 0x17d400c83150166 0x1fe44b78932849f 0x2cc07880eb05ce) (w 0x5b412785f50032 0x4a40998381049e 0x4ca094c0b700ae 0x82c4eb40b7816e))) (q (q (w 0x23407a8d31181a 0x1344eb84aa849f 0x3c407a8d311212 0x15c0468171011a) (w 0x20da078c0b70252 0x2dc07887f90f9e 0x2de05980570252 0x3c60cb82e50695)) (q (w 0x2cdc27881c5080d 0x17242e780191952 0x35541cd85f501e2 0xb9405b8159032e) (w 0x65c2fa825c81e3 0x62094c0b702b2 0x5640cb85f5053a 0x3c4094425d816e)))))))) (q (q (q (q (q (q (q (w 0xbfc6be40f184ba 0x4a467180b91912 0x3c44e780b30ff2 0x65c2fa8019062a) (w 0xa8a05cc0b702b2 0x65c094c019062a 0xe64647425d8bea 0xc5405c81bd04ba)) (q (w 0x3c44e780b30032 0x2dc0ac85f5032e 0x2e605b81591ace 0x62078c109016d) (w 0x5640cb80f10bea 0x65c07882e7016e 0x12ea084c0b702b2 0x6f42b78c8f1776))) (q (q (w 0x309417782ed0576 0x273c00c83150b7a 0x355405c80f10212 0x17d405b8159032e) (w 0x2e7c00c40b78166 0xc540e282ac8173 0x346c6be40f18032 0x6418a80f10213)) (q (w 0x6418a810881e3 0x90c2ca8d3c8213 0xc5407881090b7a 0x164469e40f18032) (w 0x37146b485bd0486 0x2e4134826301e2 0x35f205cc019062a 0x640f08d59043e)))) (q (q (q (w 0x6418a83af0056 0x87c6ac40f18252 0x346a084c47f075e 0x9e413a8d7d1b8a) (w 0x646b48315075e 0x9762508b068253 0x6418a80f10252 0x4a610f88ec81e3)) (q (w 0x35f415b83af03c2 0x6418a82ed05de 0x78458340f181e2 0xadc0944279875e) (w 0xc546be83af08fe 0x2e605c80f08253 0x211469c81091af9 0x108c18a883f0c0e))) (q (q (w 0xc546b482ed0056 0x182c6a140f18172 0x34e462881099432 0x3c214ec32908fe) (w 0x3c605c829d0252 0x1db2094c22f107d 0x170c1ef422f8302 0x170c67542a38622)) (q (w 0x5ec28f427984f2 0xca41518278855b 0x2e40d283110942 0x24ec194427981e2) (w 0x872151c0b90a22 0x6043b442d3862a 0x1d1439180e505cb 0x2e41698a191386))))) (q (q (q (q (w 0xb4e151827901e2 0xc5413c80f1160d 0x356467542ef8546 0x2eec2e18bb90016) (w 0xa8c18a827905de 0xc5410e87bc8017 0xd060c0876e85df 0x270c3a582ef01ca)) (q (w 0xb4c303800b0e52 0x2e407882790546 0xc2c17f83aa8017 0x3c630287bc8173) (w 0x108400542799a86 0x271c69c8aaa8547 0xb4e151800b1236 0x64177c6051085))) (q (q (w 0x13dc13b8aaa8733 0xc5448d8d7d075e 0x2c16988450732 0x9c41d7400b8546) (w 0x642e483288547 0xe6600582e705a7 0x3852173c2e70015 0x354c078c36b01e2)) (q (w 0x34e4227439b84f2 0x6448d8b550736 0x2e17383990016 0x206440b82151039) (w 0xdc41bb421582d2 0x1d640d9877885cf 0x169403a41b38706 0xae609d82b880eb)))) (q (q (q (w 0x5a214ec29d02d1 0x80416a43778dfa 0x37e1cb80de8403 0x103a16ac54706a1) (w 0x167451943518a72 0x5161dd81448733 0x3c202ac1a300a9 0x308c05b40f186e2)) (q (w 0xf4e2a28434878b 0x140a1a4c3bb0691 0x14f406343db8166 0x8362ce820c818f) (w 0x5a202fc53900bd 0x181c367439b8736 0x38630580e087bf 0x8520ddc0570375))) (q (q (w 0x2cc1e84215807e 0x156c263851887a3 0x14b45f6804b1566 0x12e13382030492) (w 0x353a1bbc3770651 0x3c40b443e58a7e 0xf4e1cb83d281e3 0x832063c5a7018d)) (q (w 0x14d41ef420d8c0a 0x38629d80e087bf 0x1dd210ac4690429 0x2ff40a443f9949a) (w 0x100e2b88b088803 0xeb4185827704f1 0xca2203c3290756 0x102600c848509f2)))))) (q (q (q (q (q (w 0x1056393860b0e45 0x105e42f860510c1 0x10ce39486050e4d 0x24aa21ac42b0539) (w 0x1b8403384331a72 0x10de48d84350016 0x19c10d8bed0035 0x10dc4e38433080e)) (q (w 0x10d42fa800b1236 0x257c084443780b6 0x19c69c801b0aee 0x10d421b84150652) (w 0xeb221ac00b0bea 0x6221bc26314aa 0x18144054435886a 0x41c23a44399012))) (q (q (w 0x8be1178748820f 0x8bc30283410e95 0x10cc0d389350626 0x271c5aa80190856) (w 0x18143b6422f938a 0x88e20b811f0446 0x3440d5862102c9 0x151c21a80b905da)) (q (w 0x268c128830b0016 0x17d4370809b01fa 0x88c13c8407056e 0x8bc48d839b0872) (w 0x25204dc4090032 0x26e04d842b02b2 0x26c07e8e051361 0x246c00c82790616)))) (q (q (q (w 0xd5435e409b845e 0x7ec1ed8251075a 0x323c2e28a2307e6 0x34e462689f90b92) (w 0x246c21a84090136 0x26e005822f0dc2 0x641ed8b6f04f1 0x313437084350016)) (q (w 0x246c204809b01ca 0x9e400c40b9845e 0x26c07285c5056f 0x332176c91b045e) (w 0x2e451140cd808a 0x26c0728c8f05da 0xada05cc22f1236 0x26c07280b90b92))) (q (q (w 0xb4c04dc91b045e 0x1db430587688173 0x105428f817701cb 0x642468328845f) (w 0x182c40442b78136 0x381442942d3900a 0x5dc28f42ed8622 0x39420a860b05da)) (q (w 0x6404d829d056e 0xa7415b822e85db 0x213a117c0190136 0xc44176822f1c0a) (w 0x1714289422f8136 0xeb435c825107b6 0x8bc084837f12be 0x146c1948d3905a6))))) (q (q (q (q (w 0x10d404d80b90032 0x368c005c00b0812 0x1dbc30387688033 0x87c47f80188137) (w 0x2c6be8315075e 0x359c005c00b0942 0xc0c3294019832e 0x7ac60440b98b42)) (q (w 0x784574421f97ea 0x24006808e83c3 0xa764a98860845f 0x33a15bc15d0819) (w 0xfe43c640cf87e6 0x1e146b2878c85db 0xc463c886c88617 0x1e6a171c2e30615))) (q (q (w 0x2002189c1970016 0x103218ac7db0b4e 0x1bc41f437f977a 0xd8c405439b8f12) (w 0xd5a1fcc9dd0eae 0x4e4498435784da 0x3cc4084407827a 0x5c41eb86571262)) (q (w 0x1bdc4104409811a 0x207403a85c5051a 0x1fd42e587590356 0x24c4464812d1632) (w 0x93c3ee8409005a 0x3440b7811307ae 0x28a03ac08d02e2 0x9ac64840a38a82)))) (q (q (q (w 0x369c19a424f84ca 0x29ba21acd830813 0x1e1c4e9865d12ca 0x25ec07e878f00ae) (w 0x2a72220c7890016 0x7bc4ce8441118a 0xe3c648832303c6 0x8ac1b5836d04de)) (q (w 0x95a220c3550662 0x11845028b37143e 0x15c2e7878b13de 0x78c12784a90f0a) (w 0x1e142d381e506ea 0x26fc0de8775037e 0x29c220816906e6 0x196448f82dd01a2))) (q (q (w 0x1e1425482fb0b4e 0x6ac0de81bf0eea 0x1de44df85d300ae 0x305c396844102d2) (w 0x110419a8373049e 0x3242053c43505ce 0x132c1d6836b06da 0x158c3c541bd84de)) (q (w 0x27fc32685cf09c2 0xfcc53786250dda 0xd8c24e85d50f02 0x10ac3c48cb50f1e) (w 0x6f43bc816900ae 0x174c4ed87870efa 0x369c05384230e9a 0x6f600285d6814f))))))) (q (q (q (q (q (q (w 0x3f20dfc8f71611 0x6fc50741e58bd2 0x1844b6424f8792 0x93c12bc00500c3) (w 0xbc3bf424f8efe 0xe0c2158788805f 0x2c017833485cf 0x100c5d6402f97b2)) (q (w 0x1dfc4bd85b9000a 0x1a642824373916e 0x193432e83110dda 0x108430843118f22) (w 0x173c3bb83610622 0x1e0402b81e506e6 0x1d3449e878f12da 0xd0c2ae802f17b2))) (q (q (w 0xc465ea865483cb 0x1274303864d0dda 0x7943c485ed049e 0x24f43c780570b96) (w 0x13820f2cbd90e9a 0x1e043be81bb0abe 0x3e20ddc7870c0e 0x3e621780011762)) (q (w 0x6ec07c814d08e5 0x29bc316877900d6 0x287c376869914be 0xf7c326865d0afa) (w 0x1e0402b878713a6 0x1e2c5ec874d12da 0x181c01781e51482 0x3e649e878f0f12)))) (q (q (q (w 0x184a0a6cb090efd 0x23dc0a641bb851a 0xd0e25b8d72829b 0x1bb43c5865d0d32) (w 0x188c4b687810c9a 0x15c0a6897d0c6a 0x24f43c787890c0e 0x1d3401781e51482)) (q (w 0x276a07cc0f917b2 0x6ec3bb84210ba6 0x2f643a6802f0eea 0x15c03c896d0f02) (w 0x7945bc878d0f16 0x53649e878f01f2 0xebc1d5836b07b1 0x2442176c2f305da))) (q (q (w 0x136405a43738a82 0xdcc32686df0b62 0xeac1d682710036 0x1de4176878d00ae) (w 0x1ddc0a6835506c6 0x1e3407e8a1f0376 0x1e2c52080f916f2 0x1e04017877503ca)) (q (w 0x1d3449e878f12da 0x10844ec402f97b2 0xeb41aa80f980f2 0x19e20a6c78d00ae) (w 0x944138801b1196 0xbc3c28057029a 0x1e2c49e80fd0f1e 0x14dc171414d8eea))))) (q (q (q (q (w 0xc0c19a814d0f12 0xc5c5ec80570e5a 0x3f43c6802f0f0a 0x1dd43c5893d143e) (w 0x16c45a38778829b 0x1e436f835506c6 0x15c29b84db0c9a 0xeb20f2c3170f16)) (q (w 0x3242171cbfb07b2 0xb8c1b583d917f2 0xd8c07c42e396aa 0x7943c482e30ef2) (w 0x1dd40dd8777029a 0x1e3c4b6878100ae 0xbc3c28bd90e9a 0x24f450f80fd0f1a))) (q (q (w 0x14dc17340f98f16 0x2c3bc836300f2 0x1e3c02b878d01f2 0x1e2c5ec874d127a) (w 0x187207cc02f0f0a 0x1a7c1a1414d8afa 0x1934376878b05d2 0x18d4311896d0f02)) (q (w 0x1e2430380570a6e 0x1e1418b893d0f1e 0x7965ec874d005e 0x7943c3814d07bd) (w 0x24f43c780570f12 0x3e40178785062e 0xbc226877e81f3 0x172c07cc0f9005f)))) (q (q (q (w 0x53424e8310829b 0x19343768bd90e9a 0x1e3c3c486070bda 0xbc1278057127a) (w 0x1214103402f81f2 0x15e49d8001127a 0x10320f2c345032d 0xafc085420787e6)) (q (w 0x1e443ab410f821e 0x93e60987fd022e 0xb8e39081770ecd 0x296a173c1fb0d91) (w 0x189c49486a91676 0x1c42174c629123e 0xc0440742ed99e2 0x1db435787648603))) (q (q (w 0xa3c3c443118ed2 0xc5e0058014851f 0xc243aa800b0eb1 0xd2a184c72b0606) (w 0x76425f4343863e 0xb2c3b841d983be 0x19342e086c50cea 0xb2e1ad81fb059a)) (q (w 0x2fc2166ccdb0fd5 0xdce1e783cd07fa 0x11da1bac00b1021 0x88464a4383824a) (w 0x287c18543cf8a76 0xd3e1a780008617 0xcd4074854f0365 0xadc23a43d98016)))))) (q (q (q (q (q (w 0x133c0f78d14856f 0xfac0f884fe87fb 0x1d941b9875c83e3 0x14d429b85390ece) (w 0xc14183841887d7 0x2c6c88754860b 0x1d5c1fc835f0eb2 0xc1e2ec874f0ec6)) (q (w 0x139c5eb82ab0081 0x167430585b11aca 0xd9a020c5290afe 0xc1415783070662) (w 0x1a0c1dc86710082 0x1bb436b85290a4e 0x193432c8079041a 0x182c3ad874f0ec6))) (q (q (w 0x1062bf859d07be 0x1d9462780e707d5 0x14e429b87530eba 0x17443b043058a76) (w 0x1ab424d86a70862 0xabc2948bd70c32 0x1d3c3b18079041a 0xf7c3b3860b0eb6)) (q (w 0x77e0ef857f0b3a 0xc240ef83050ebd 0x167430585b30b5e 0x2c220efc57f0d5e) (w 0x10c24b8565085e 0x193429c875d0ebe 0xc440ef86df0df6 0x15fc2ce860b0a92)))) (q (q (q (w 0x108c04a40438eda 0x1d4c18283eb1852 0x1d7c29c875d0a76 0xc161d3875883bf) (w 0x154c17982510742 0xd5430584e50b62 0xbcc1288304860f 0x136c6b285531b6a)) (q (w 0x1d7430b86370936 0x387c49c870903b6 0x182c3a78763091e 0x112c11f86a70556) (w 0x14a418380410892 0x83436386df06aa 0x10c0ef864d00f2 0x16742ec860b07be))) (q (q (w 0x3632020c76d0afe 0x7ec46c80df00d2 0x1a41e981a88087 0x95430b819b0c6e) (w 0x7ec6c0804304a6 0x3cc07687048087 0x16942e6802280d3 0x76e28e867e8353)) (q (w 0x13c0efca830009 0x6a40b7817100d2 0x169401188d70b42 0x1c1211fc2c90002) (w 0x224041806917c2 0x8c46b823f000a 0x6a42d080010b4a 0x2262d0878d0592))))) (q (q (q (q (w 0x8fe67e870f18d9 0x13e4002863b083d 0x94e2d280230002 0x11842de84790af5) (w 0x128c20f843b0b1e 0x169401180010b96 0xb2412988d70662 0x2a5421281ae8557)) (q (w 0x74e0e98adc835f 0x8c12982ab035d 0x120d7c0010b4a 0x169401180010352) (w 0x18741f385b88353 0x94e16488d7035e 0x6a4000856d0c65 0xb2446b82530b1e))) (q (q (w 0x5c2011c5a50046 0x6a603d8d9f185e 0x4202ac07100a9 0x2b32008c37906fa) (w 0x2fbc014802d02be 0x13ca0afc1c50286 0x2dc202815f03ca 0x1f3c000415f894e)) (q (w 0x20f2c0150032 0x640f288cf0132 0x2643e441e5807e 0x7941c081c30032) (w 0x70e58081328133 0x2640f2c00b16ed 0x16c121801e84a7 0x2fec1a28c648487)))) (q (q (q (w 0x3682155c00b0756 0x2cbc37a843117ae 0x17d42bf8afd0b2e 0x2dc05987f70f32) (w 0xc142de8808860b 0xaac1aa8a11058a 0x9c469e88050552 0x24cc09680a504a2)) (q (w 0x44c21b8aa302e2 0x642e5880702de 0x26412983170166 0x79e00c81e70bb2) (w 0x2155c68718a5 0xc1e00c8305868a 0x9c4134801112d5 0x101418383af0756))) (q (q (w 0x1ec0058b0f016e 0x94c18b81e70032 0x462ec846d0132 0x79e1d582c50b79) (w 0x11d2183c3af0131 0x16c36389251636 0xc1c12883c514f6 0x4440183f30032)) (q (w 0x2012008c0b70166 0x26412980110546 0x4600c83050166 0x94e04c800b002a) (w 0xeb2182cb551409 0x7bc48642938526 0xc141d789a316aa 0x350a183c5d9060b))))))))) (q (q (q (q (q (q (q (q (w 0xc261d789a303de 0x5b40c380d90e91 0xc4604380810e0a 0xd7e29d82211291) (w 0x55a0a4cdc10291 0x9c41834157857e 0xac01288be857f 0xc1e0df842c8057)) (q (w 0x842197c32f0a31 0xbfc0ab4211808e 0x1160228245038a 0x14e462984d90485) (w 0x11465282671036 0x1b3434584b70eb2 0x18ac494869912ca 0x204c09281650c4e))) (q (q (w 0x18c2e285d11042 0x1de4042880f0b96 0xfc0b486391262 0x2a7406885d30fea) (w 0x924128805b048a 0x258c4eb8211038a 0x3bc40840458016 0x258c005804502af)) (q (w 0x11410580fa808b 0x2042022c00b038a 0x1160058045198e 0x9243f381ef1a19) (w 0x8460e2800b007a 0x3a403986f90e6d 0x2a2c1148779183e 0x23b414a82b5196e)))) (q (q (q (w 0x174c2e58045038a 0x131423142298016 0x2aec0e5808e8487 0x11e4004800d0182) (w 0x69c1328ceb054e 0x1140e289d70452 0x72e2e985cb00ba 0x28ec14a80f71515)) (q (w 0x2c02e81cb0416 0x172c02285d3038a 0x23b428a819080bb 0xf412482b50406) (w 0x714022837500ba 0x2042022c00b0f86 0x304544405d9872 0x317c107819f183e))) (q (q (w 0x2c02284a70092 0x3a406187788183 0x1c5402e8bef11c6 0x2a2c2de8d1504e6) (w 0x3402682bb056a 0x93451b8a3b000e 0x129c0e2863f0182 0xd3400587c3008a)) (q (w 0x3a600581348183 0x83c0cf80db0901 0x5ec3bc40f78016 0x17439b8bef11c6) (w 0x9cc024830d0e2a 0xff407b83951476 0x914016819101d2 0x129c0a180c112c6))))) (q (q (q (q (w 0x2c3e181c5008a 0x1fe03f86f8826b 0x3404317877917de 0x28ec652824d072a) (w 0x71418d830f0e6e 0x6440a18963005a 0x11425380c1048a 0x4d20c8c00b0f86)) (q (w 0x3a40c880f7009a 0x3044b18245005a 0x1142538143038a 0xf62016c00b0f86) (w 0x2140408bef09d2 0x87c68a828913ae 0x7140168045094e 0x682060c00b0f86))) (q (q (w 0x99c65280c102ae 0x87c0e282491a2a 0xb402284a70512 0x1de2060c00b0f86) (w 0x3ac5f7873700fe 0x71400580ef01b6 0x36e155835080ff 0x1fc4988085101e)) (q (w 0xb2406085a911fa 0x23e426c84b102d2 0x129c1448143077e 0x9444eb805b008a) (w 0x1f0c0e2802d0492 0x174407407f8016 0xad41ab881b01b6 0x94403f8c2512c6)))) (q (q (q (w 0xb44eb824900b6 0x23e40a184d9077e 0x1f0c0e28169094e 0x2042016c00b008a) (w 0x22c04289311662 0x176016800b0f86 0x99c007830d0185 0x1de4047807f872a)) (q (w 0x22e00580250e2a 0x842060c00b1a15 0x258c15a83570aea 0x30402e81ef0116) (w 0x2c3e181c5005a 0x23c0e0807e8117 0x1de404589d50052 0x1f0c0e2802d0182))) (q (q (w 0x1fe005871500ba 0x91401e829706ad 0x2c01687c300fe 0x15e41218810807b) (w 0x1f9c014896313aa 0x7141ca89311152 0xa6005802d0f86 0x81c40988891021)) (q (w 0x36c36383bf135a 0x206c0b484d918a6 0x1b1c53d84ac80ff 0x27541df8351135a) (w 0xf5440c825100fe 0x206c3e1802d008a 0x2c02e880f007a 0xb4060822f0052)))))) (q (q (q (q (q (w 0x2c02e87c3038a 0xf942e688128053 0xefc1a8868914be 0x203c1e68810807b) (w 0x7ac24b89d5007a 0x206440d82811baa 0x8640f9802d008a 0x714014824d13ae)) (q (w 0x204201ec00b0f86 0x2042022c0511506 0xa44eb804504ae 0x3ec00587c3005a) (w 0xf41368ca5052e 0xa44eb824d0432 0x2c01687c3038a 0xf34032880e8053))) (q (q (w 0x7ac07a89d50ef2 0x16c126800b03c2 0x1943bc403d838a 0x18bc02280f5101e) (w 0xf4652829712c6 0x275c126821906ea 0x71438a802900b6 0xa6016800b0f86)) (q (w 0x275c0288a8304ad 0xff44b18d8b00e6 0xa5c122830f038a 0x9941358ca5005a) (w 0xa400587c304e6 0x3ea01ec00b1022 0xe5424a8931053e 0xb4014803d0492)))) (q (q (q (w 0xa600587c3038a 0x5ba016c6f90ef1 0x47c3ac403d819a 0x1462e98734808b) (w 0x1c1a02ec5cb00c5 0x1734031407382fe 0x22e1b0807880ff 0x1cd41c583170e6d)) (q (w 0x1094371408f8166 0x352425240c18842 0x1ccc0c280288187 0x2f460340298376) (w 0xd8402840bd8a7e 0x151c0148050819b 0x2f43a180cd00f2 0x1144395845d077e))) (q (q (w 0x1d24302859d0916 0x2a5406084210e76 0x94c031842b0e0e 0xa60608b790e96) (w 0x95c01484f90e7d 0x197a014c9af0842 0x1ccc00581970f9e 0x146059808f0e6a)) (q (w 0x5b2047c0810879 0x23e04780bd9142 0x23c060c12f0461 0x30439b408f8e6e) (w 0x1d02060c8a102da 0x18a066c7330cf2 0x3a62d280db84ae 0x3ae11d89450c05))))) (q (q (q (q (w 0x6ac1e784d90481 0x1ccc06680e901d6 0x5b402d808301ea 0x14ec0b4805102de) (w 0x1cdc047873104b2 0x30409d80290e8a 0x6c1b9873a811f 0x14ec29c87430e82)) (q (w 0x76a060c5350a6e 0x1cec3a1874b07e6 0x1d1454185cb0b86 0x1cac39f87350052) (w 0x172c3a140cd97e6 0x1cdc1ac816905ce 0x3a40ef8c3281d3 0x1b2c03180cd0e62))) (q (q (w 0x134096872b06b2 0x5bc089813d009e 0x1cd439b81690e66 0x14400380c1011e) (w 0x33656580290e8a 0x180c4a285d1031d 0x1cdc2e680630b4a 0x1d1402880070182)) (q (w 0xd42074c1690052 0x1a2c26c823b0bbe 0x169430183cf128a 0xf6c3a185cb00c6) (w 0x19e43a080e90e7e 0x1cc453586e50e66 0x20c04080470e76 0x304066805b00e2)))) (q (q (q (w 0x1440148745000e 0x23c39a873702d2 0x1cba066c0bd011f 0x22840b840e98b36) (w 0x2ec07440eb811e 0x23c45080cd01d6 0x1cdc6d38072811f 0x23c19a808f0e5a)) (q (w 0x1cec0158bc680e7 0x14e406087430036 0x18a015c5350a76 0x147410680c18b9e) (w 0x174c3a185c90e96 0x14401487450056 0x306c4c0402b8e92 0x95c54084b3063e))) (q (q (w 0x1cc01484a10792 0x10b2015c5c90056 0x1b2a066c4b3078e 0x1d2c3038361023e) (w 0x25b449e872b0e7e 0x18c06684271b4e 0x1cc005873304ae 0x1cec29c802b0e6a)) (q (w 0xa41e480290e8a 0x1074211830681d3 0x6ec3a540eb8052 0x1cac4b6893d0e7e) (w 0x2c39983bb0916 0x1d24015873500e6 0x36ec26a40ef81d2 0x10b41f083e711de))))))) (q (q (q (q (q (q (w 0x18d433080ef154a 0x1cd40288063051a 0x1d242d0860b0056 0x1cc005873301d2) (w 0x1d14075873b0a72 0x3ae07582570052 0x30c3a583f70e55 0x24e449d873f17b2)) (q (w 0x188c12b8a65083a 0xac39a80510c6a 0x3a43a485a10c16 0x14dc039800b0e66) (w 0xa43a280eb0e82 0x1cfc0dd872a81df 0x24ec5328bd90e96 0x1cd40058733083a))) (q (q (w 0x18c07487490056 0x1d2a07bc07301de 0x2e2421784850732 0x18c14686e303a6) (w 0x3bc32c86d70e6a 0x2c39985a10056 0x14407487490c16 0x1d1407587410a6e)) (q (w 0xa607b80730052 0xae096812b0329 0x1462a081fb02c5 0xa34142828b0085) (w 0x180c028895914a2 0x1f82021c5410c6a 0x16da028c71100ca 0x170c03140658016)))) (q (q (q (w 0x253c226800081d3 0x13e4253869509d2 0x8ac0ee85e90aba 0x3ae43a81690016) (w 0x24fc30289af0851 0x3be43a822b01d6 0xd2a07bc9af10e9 0x316c5aa8a231992)) (q (w 0x3dc43d860510f2 0x3be0b4887501de 0x3bc303805710f5 0x3194012809081df) (w 0x96005816d02de 0x3bc0fd89af05a5 0x16345b8800081ef 0x122449e83e707c2))) (q (q (w 0x172407b80fb890a 0x4ae177884481ef 0x4d6371825716f1 0xeac2ac80b503a5) (w 0x2c13c80f11346 0x1b8a05ac16916aa 0x2a5422880b509de 0x10840008425026a)) (q (w 0x3dc05ac22b02d2 0x2a0460d837682af 0x41e482570966 0x1c8a0b1c32902d2) (w 0x58a0c7c7290c0e 0x175a0abc0f702ae 0x201427c85e90aba 0x55c21484390c0e))))) (q (q (q (q (w 0x3be07781fb01ee 0x3de3c786070f11 0x2c3f6860b0fe1 0x18143a4415782d2) (w 0x227406341638e96 0x18143f840c781be 0xeb40b441918fe6 0x72e23080008383)) (q (w 0x6420e9c4a102d1 0x1ada0c8c1690016 0x251448f80df15b2 0xa3419c86690cce) (w 0x9e20edc1b702d2 0x2fe459c89a317a2 0x281a0efc4b102d2 0x5a4005832b065a))) (q (q (w 0x7ae21087e083c3 0x1d543f282038712 0x76c3f98c0309f2 0x7842f4832301d6) (w 0xd542a480ef0016 0x323a0f0c2bd02d2 0x1c4c39a8323198a 0x5a415e81e10872)) (q (w 0x77e0b483af03be 0x27e449581811301 0xdb41b783250646 0x5a40ef83af06d6) (w 0x78450380f083c3 0x5a40ef836d075e 0x21cc302887083bf 0xdb407884ef03c3)))) (q (q (q (w 0x1c3c34a420d82d2 0xdac1068c5b1a0e 0x8360b4800b06da 0x108441d8067040d) (w 0x215c19c86690d16 0x1fa443584f9051a 0x129c34a871f1002 0x2c2f885e90aba)) (q (w 0x8341aa80ef02d2 0x5a2107c22b03be 0x13e420b42118612 0x8441be876d0712) (w 0x83421c80ef0256 0x77c51681690456 0x1084107860510f2 0x19c332840c8423))) (q (q (w 0x88c4dd83f3067a 0x15242f884f9082e 0xdf413c42198872 0x84443d821906f2) (w 0x83c21981e109de 0x8ac0b481df041a 0x704215835501de 0x1d941c4839283bf)) (q (w 0x21ac40083ab06f2 0x9ec683831f10e6 0x1a5407781df04ee 0x2c2f4855d094e) (w 0xd2c107c22b02d2 0x341c18f84f91416 0x129c34a827704f6 0x8ac00585e90aba)))))) (q (q (q (q (q (w 0x1d52108c16903be 0xdac1bc87db0406 0x13e418f8a0b0756 0x6dc3f58cef0fe6) (w 0x1a5407781df0422 0x2c2f4855d094e 0x7aa101c22b02d2 0x13e428687e507e6)) (q (w 0x2c2f887eb059a 0x31320f5c5e902d2 0x17541a18aab07ca 0xc7c5d0421182d2) (w 0x176c102421982d2 0x84410c87bd191e 0x31c28484d90842 0x191c52f85e90932))) (q (q (w 0x31e2f885f5046e 0x215c107820d0755 0x31c683831f09f2 0x191c52f81eb01d6) (w 0x129c34a8203046e 0x17d42f885e90aba 0x9ec2a4822b0016 0x5a40ef825104ee)) (q (w 0x181443c40c781de 0x108409540eb90f6 0x18c002800083d7 0x105c1118cde8407) (w 0x191c34c896d17b2 0x17d42f880670472 0x9f421980ef04a2 0x10e4075816903be)))) (q (q (q (w 0x7ac66780c7016a 0x142a05ac9af018e 0x5a2063c5f106fe 0xddc1d540eb96ea) (w 0x21ec303887483bf 0xca444480cc840b 0x2b04377420d8002 0x5a41b6836b06ee)) (q (w 0xa74303885a841f 0xcfa108c20507e6 0x24a452f8a2108de 0x105210cc5f10bde) (w 0x3ec0728177196a 0x3744298421f816a 0xbcc0d581b7075e 0x199c48f86a905be))) (q (q (w 0x5c408980d1067e 0x17d42f7805b02de 0xa342ae84a701de 0x55c07485c905a6) (w 0x8a605a80fb02d2 0x94429883fd075d 0x8f411c81ab036e 0x17d42f88669128a)) (q (w 0x1574253815701de 0x2d407d816901d2 0x171c28d42298452 0x147c114833f023e) (w 0xa3407780e5043e 0x55c07485c905a6 0x87e24680b501f6 0x191c1d6825101bd))))) (q (q (q (q (w 0x12640ed821906aa 0xb4c28d8531051a 0x2c2e485c713be 0x55c077822b02d2) (w 0x3a42ae84a70a26 0x87c05a80fb19d2 0x76e0ba874481bf 0x26c0ed8607024d)) (q (w 0x2ce41d686ef06fa 0xca40b489a3121e 0x76e05a80df024f 0x13ac03784230251) (w 0x9d41bb83ab06aa 0x5a408a8177031e 0x94405a80df040a 0x83c0ef421983b6))) (q (q (w 0x63a0efc16904ea 0x202c0efc1df02ee 0x76c05a80df0432 0x8640ef8804841f) (w 0x2d406f820f0c0e 0xe7c58341df83b6 0x5ec3a2820f864a 0xca41158169012e)) (q (w 0x63a10cc0b501be 0x77c04d82191b4e 0x1bba10cc0df016a 0x9d410fc3771802) (w 0x8a619481691972 0x63c0bd820f0e95 0x26c10c86070452 0x8ac0b481db03be)))) (q (q (q (w 0x76e05a80df0652 0x25c11581d3160d 0x5a405a80df0652 0x1ac4243821083a7) (w 0x122c49c812900ce 0xddc1be83ad04a2 0x3bc0b485f503a6 0x20e9c0b501be)) (q (w 0x253c247842d028a 0x37c04b81d30652 0xf8410641d3816a 0x25c0e98a6512da) (w 0x1bba0e9c0b501be 0xca40b4837703ce 0x79e05a80df03bf 0x2204402835d10b5))) (q (q (w 0x16c35880c70a96 0x25b4094821107c6 0xc9402a84270846 0x79c10e82751836) (w 0x5a410280ef0bea 0x74c0c78da70136 0x2d419481db01ee 0x74c0c78cb901be)) (q (w 0x2d406f832902d2 0x172c2e28b78816b 0x10942fc40c7816a 0x174406380010842) (w 0xcbc6f540c7816a 0x117410d8225098a 0xf7413a8451075a 0xddc27d80cd077a)))))))) (q (q (q (q (q (w 0x2d9c19383c91722 0x40b484a11502 0x17442e285cb018e 0xcac10e40c7816a) (w 0x37e0b4800b04f2 0xdac21c828d00b9 0xb7c16e82f30756 0x5a405a85f50bde)) (q (w 0x3be48f80c70322 0xca427c8235082d 0x3440b680010226 0x191c324869901de) (w 0x9f4219817b01fa 0x58c0b489a30652 0x19c0f540ef818e 0x9f421980ef0476))) (q (q (w 0x17d42f889a304a2 0x3be063832902d2 0x2d2094c60b0e89 0x3be07781d38b8a) (w 0x18141fa8bd90681 0x6ac063843302c6 0x31c0c881b703c2 0x60421940eb81d6)) (q (w 0xde43b780c702c6 0x10ac0b4860501d6 0x5a2075c1d301de 0x15644d141638392) (w 0x2b419d41c982d2 0x7e42ee819b0c2a 0x8e42b5856703ea 0x1a244ac86231442)))) (q (q (q (w 0x17d42f885ef0d1e 0xa342f88497003e 0x277c0c880630872 0x62c0d582a90016) (w 0x20cc44381b5035a 0x6dc0f085cb10d2 0x9440b4822b0322 0x10846fb812b0ab6)) (q (w 0x10ac07781d30392 0x3ac06380b502c6 0xca200fc0b50ba6 0x7c056c0b50b8a) (w 0x87413c401f818e 0x2c00f832b03a6 0xe1a00fc0c702d2 0x68c0d284e90ba6))) (q (q (w 0x7c0638329016a 0x5a4194827b0382 0x1d2200fc01f018e 0x171400f40c78252) (w 0x2fec13c401f816a 0x3ae0b48b5501e2 0x10bc0008ad51a69 0x296c335869f08e6)) (q (w 0xb0c11185cb00c6 0x6445fd8bfd06aa 0x2eac07584390856 0x2d405684f9082e) (w 0x7c0b4831d03a6 0x2b40b48bab04f2 0x117400040ef83a6 0x70410d8519098a))))) (q (q (q (q (w 0x88c033810707da 0x2a545ec812b08a2 0x9dc2ad8b7b0842 0x17c427c841701de) (w 0x10e405a842b0866 0x2b40b48bab01d6 0x277a075c1d3003e 0x2c2aa839f0a1e)) (q (w 0x2b407581690456 0x2fe205ac0b5003e 0x8469a40eb84f6 0x9e418e810d0222) (w 0xef4215845902d2 0x74c0b4842501d6 0x2d421284fd11d2 0x5a400f80ad01d6))) (q (q (w 0x844e5810c815b 0x2841f480370012 0x2e2c59c839f0162 0x5a400f80ad064a) (w 0xfcc49c8510803f 0x5b42da80008043 0x1a8433086a901a2 0x39408f802108ea)) (q (w 0xeac1798489091a 0x144c2e482d302ae 0x146c2e180630b8a 0x6c0e082710b8e) (w 0xab40b485f5003e 0x10540848aef018e 0x9c4134826304de 0x17d400f801b0382)))) (w 0x862f580fb02d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,214),(2,133605294268622),(5,1581239),(7,98967590600843),(8,102262970736703),(9,657604719695413264),(10,12550848575),(11,98966516703378),(12,1294399),(13,11677450286),(14,316948317427501617192095957034),(15,1056815),(16,2072705),(17,126451823632439),(18,529900603615079837267882344592),(19,8486322025807343861928),(20,14429650968),(21,770202957992124550),(22,864777999537930265),(23,13423067166),(26,102815008792711),(28,136905372623032),(30,465519862299957406928664150155),(31,12885426239),(32,74959156763271189135605788),(33,11693407055854186212164676883689382728837458313247),(34,7084252335878412132379),(37,1085496714558021771),(40,7600878292668978028559),(42,6494033124102673408139),(43,253),(44,7121258451406152687760),(46,1925234),(47,38689795678260987381022734),(48,16309248215),(49,1982578),(50,74962256122560483270262928),(52,9150553421901131235448),(53,136905573802137),(57,118210386133016),(58,8670902065331216572480),(60,4612231017211600814140),(63,1794162),(68,136347428249630),(69,37783396492997433869426717),(71,968379483672477720),(73,927837191354318991),(74,86871888822416),(76,1572927),(77,1135039057962737692),(78,11275460745),(81,38689980141187128122269722),(82,96768768565387),(83,842269348190101534),(84,133605092876438),(85,8633913992795529773222),(88,106115221364872),(89,516155),(91,639039),(92,316949224343240762349010214937),(93,14429577351),(94,968361341394960408),(96,1532018),(97,133606099558578),(102,9187568551773005791376),(103,316948317427501613344140804110),(109,14430093426),(111,9298276004824523931777),(112,4464621029224614330415),(116,2072690),(123,1135039058096955422),(124,133054330028062),(126,1135043456143466526),(131,4058693567217867636750),(135,99516071198856),(147,1135039059304914975),(153,12214329398),(154,9298280541962410508488),(159,145657469730894100294003807565203273498630),(160,118211795476627),(161,1040455772025577647),(162,1121528263040737487),(164,136902151209131),(166,129206039330846),(175,599233709697832062657223712831),(178,10551816850382935736334),(180,1572993),(181,5111761502069282085085689812615227),(185,7932964730244871307328),(198,14021182926793393184875),(199,1135039057157431312),(200,138555109154870),(201,91819019944070),(202,94018043199622),(203,12886196287),(204,124804368777350),(206,92918531571846),(207,95117554827398),(208,99515601338502),(212,7932888169051608719494),(215,132499137585207),(217,105563720745104),(221,37783396492986988307603485),(222,9298212975323616231610),(223,15503909071),(224,12617908353),(225,102266796621887),(227,1040455773166362759),(229,1720470),(230,1035927981531660455),(231,1058442681200550027),(232,9187347845152077373612),(234,117570471175457090184601610),(235,981871590654828571),(236,108203214782563297027104809),(238,139104932995265),(239,1135039059036799105),(242,12953436223),(244,10671546515),(248,136355549880457),(251,118209245339783),(254,163425616307353245215308726278),(255,1932103070121582618),(256,1085463729074856075),(257,14631420018),(259,12322920496026970873870),(265,76171182131349388753494155),(266,599233709660938538771716505650),(271,76171181942166315949334657),(272,1661898639163637822),(278,292188609504635376562065522719),(279,927828394523099279),(280,7932942212247070113857),(287,9187564043223227007144),(288,127558852501670),(291,470970902724739800220033574057265697333254),(295,8043618172539943247899),(297,8389353535),(302,9187559518733147160720),(303,810733155346727048),(304,8892380109250009358506),(316,9298276004824792498305),(319,14429937821),(327,1080950782457413697),(328,11289920813158069854226),(329,869297544232296601),(332,851283146326794409),(336,851282596369686674),(337,132504104665263),(338,56826413423925238221193362),(344,1819518574713471015),(347,104584406317152653684588575),(348,842260551895662620),(351,8892384591956231446653),(355,131957100494959),(357,21270183506138260232078243377550065711),(359,1053947876390813727),(360,12952510521),(362,12322780866295170981919),(363,316948317427298931567753478166),(365,38689869474233485082574874),(368,9150269686871960772624),(369,1053928084376207391),(370,1080949679992283153),(372,710635919714376543991970873366),(374,7121262966551993565200),(376,711652313672458256),(378,1630431715351429187),(379,37783101309046414865981457),(384,927847086824210463),(386,76171219020313594237943983),(389,511826555561565755779890192313857715142686),(392,614071155856915004781746462737),(393,12483543103),(394,1035930181091385402),(395,12953542719),(396,10603716663),(403,138554573168833),(404,138555110064257),(409,981890282487513178),(410,105563720745112),(412,1414163272303001642),(414,1414163272302936090),(416,1134992876326035473),(418,118209916428351),(419,623996740321928747607938793624),(420,126458267345102),(423,13893034119),(430,4612095886679368613917),(431,1427417853996387390669939887490637419833057314),(434,136904701386921),(443,1135039059909247105),(448,12885418031),(449,12765556771658043711519),(450,38689869460746876463071270),(454,18777556488058128429460754557214982154),(455,106115221545105),(456,7121294485151041167390),(461,8855364983772758269967),(463,12953395353),(466,316948317427267393174611607566),(468,1117021362663121002),(480,15237587128865493147707),(481,12549873719),(485,968389382095683719),(488,5111553496100502555621359379415066),(491,113811198828691),(492,118209782202524),(494,14430044295),(495,4612217506962676211774),(497,8043618173089699971210),(503,7600842272124739649670),(504,9150427321111833264248),(508,1135009371148263485),(509,133056410869917),(512,869298093652418713),(515,8080538682834816122944),(516,105563720712337),(517,1504262753983479878),(519,1504262753983447054),(520,12322920480632667160590),(521,837755302798958650),(523,1135043460169998426),(525,16711868623),(539,106114617548942),(540,1135043458022514746),(545,1035941176878686272),(564,1053968769527701568),(568,190221619183690),(571,1558295504352788506),(573,85772108693569),(584,837756396472057885),(585,118208171483271),(589,194620672491619),(592,16711688361),(594,133605831123122),(595,16242262243),(601,9298280542513844043920),(603,7708172398800220013494626989596701),(608,118208171556999),(628,1974429),(631,9298244509318174482601),(636,1974491),(642,7708172342585058639871938595741722),(657,5756041752418271633425),(663,7637740263871517638790),(679,14429634705),(697,968376734893449369),(716,85222285762590),(717,118207903088787),(725,85771571175449),(733,5756041755717075517471),(736,38689980141187678482087983),(752,1116971880478384153),(753,8486488680436583743688),(761,132501755625537),(768,136355683680375),(769,1909596618669015102),(774,1117021364273741935),(778,14942159955973048975366),(779,14315123789751604543522),(781,1121528813870096557),(783,111611101716619),(785,3547451),(794,1945625415687979070),(796,7084337941660231131200),(798,37783396492997435614281784),(800,247605539200129040543652315146),(802,126457662529583),(805,316948317427298932117844934678),(806,1860057022767939646),(808,3186995),(811,113812742332555),(812,1891582220159533118),(814,1873567821650051134),(816,3547447),(817,1927611017178497086),(825,80273610948675),(827,35667591841224500594753610),(828,4722830383871055749134),(829,3547457),(834,15938563406965527920702),(837,3481935),(838,3514703),(841,131955220668463),(843,13356005721448725102666),(844,3416411),(847,3514715),(849,80273610948709),(850,1558295504352665629),(851,316948317648898581472310083646),(852,11437499272096421175318),(857,3449191),(859,11437499272096421175334),(860,12483674158),(861,38689980154698477364199450),(865,18136064199188363872485390),(869,38689869474234035106930714),(870,3481969),(875,3449203),(881,126458267287752),(885,1080944184179867760),(888,136903493427381),(893,3383667),(896,702641815480746012),(898,1116972981198831736),(919,684627416971264024),(936,1053922586415644778),(968,711654509138894875),(971,7121294494496553648182),(973,102266796490815),(977,927821796849270862),(980,981864992377716826),(983,1080950782457741424),(984,105565600006207),(988,92368641532038),(999,7932942225442484772927),(1095,13208400242012188368963),(1097,13208413754460270772294),(1104,968361341193633816),(1105,3449209),(1106,1094503917638443206),(1113,118208171548814),(1114,3481959),(1117,292171985335611996830599266330),(1121,37783101309035419011506190),(1123,100617260548135),(1129,1116992773615968284),(1130,136353804632183),(1135,932354533937168400),(1137,968374535870169230),(1138,792729753094414482),(1140,132506721984685),(1143,14430052502),(1149,9187564043226314105007),(1152,118208171557017),(1153,136905372786872),(1154,87421510426678),(1156,113811198828698),(1159,136902151110825),(1162,968361341327933576),(1163,6973580914923319853086),(1167,3449143),(1169,9187347845151808798750),(1172,3416379),(1173,810742502202146832),(1175,1134987379708313724),(1176,864771402066083904),(1177,837749804301860922),(1180,1736911),(1181,2072783),(1182,2072776),(1188,61147023406922231373194528528215171106),(1191,138553096478876),(1194,819735405792378934),(1195,1134993977985957913),(1196,3547439),(1198,106114617548957),(1202,3416445),(1204,932341340804661275),(1206,1794248),(1208,113812004135051),(1213,1116992773750186014),(1214,1080977170870689822),(1216,810742502202212376),(1217,96217939001483),(1221,819734300642762777),(1223,7932964739041501298752),(1225,824241204979908742),(1226,842260551895662682),(1230,623994626140594960057253593254),(1233,12953493680),(1234,117108257243272),(1237,120410952949907),(1239,2072817),(1244,1121502420356202632),(1263,8560329705972183711912),(1272,842269899086766219),(1276,810742502202245148),(1284,118210050646163),(1288,9298010295746184970396),(1291,309521584107519482296520900664),(1293,869296994879168658),(1296,3416435),(1297,1053941280395296874),(1309,98967926169768),(1310,8929043885775195013239),(1314,96768768688143),(1319,111829992263922432835280951),(1320,3481963),(1324,127008291610823),(1330,1794255),(1335,1711436585461702716),(1339,6936818046562083356826),(1340,7084252354570109820987),(1345,1040449725315760270),(1353,9150454358654328406168),(1354,1974484),(1355,87421510361227),(1362,1736849),(1372,38689980141204722456059966),(1375,102815008792718),(1381,118209782210702),(1387,1135043457754038391),(1402,136905574195431),(1407,7600896314764337471503),(1411,8855306451275415355536),(1415,6863008546769201127487),(1419,118211795427475),(1421,10671472667),(1422,10670530575),(1432,133605092679827),(1434,981886983818403975),(1436,136902151110809),(1450,132504104689837),(1461,118211594150041),(1465,1089998118048161993),(1467,12215238719),(1471,127008761258150),(1476,133055538454729),(1480,138555177189577),(1481,133605092409491),(1484,1135041812513849533),(1498,788217355763310608),(1501,1139516820946280621),(1516,1638557),(1518,819754099772031030),(1519,111830250545372059864416338),(1521,869296444452053046),(1522,864791194617643062),(1524,106115020226717),(1529,8486322025257252274310),(1531,6899902026121131114550),(1532,106114684625049),(1537,7121294492848293650486),(1541,7121294495598012334134),(1543,37783101309035418944249882),(1548,9150670557827942441133),(1549,106115422855313),(1552,579425458483194356600140841094),(1555,788210208669253766),(1556,118211392823431),(1557,8043748777478558138458),(1560,1117024661198004336),(1562,118208171581587),(1563,75264524642109965081100456),(1564,1040455773166624934),(1571,851277098341736590),(1577,13577380161131920351280),(1578,6863008549519725232191),(1580,13060772240176380764199),(1581,136905372475561),(1584,15385116045458291703858),(1592,1695901),(1597,927828394320977935),(1601,16242073755),(1606,716156463526002742),(1611,842253403929231450),(1615,96217938993287),(1616,981886985562701887),(1617,120407194804371),(1626,2072721),(1627,815247750492995727),(1630,7932924197847889428614),(1631,119861130453138),(1633,837755296490397713),(1640,14429708423),(1643,9298248963432396005392),(1647,1558304301049831450),(1650,128656685785135),(1656,7121262966551994310710),(1657,954860439459954856),(1681,96217939026059),(1690,6789158507985086054534),(1704,968374537145278527),(1729,106115489980561),(1740,96217939001489),(1743,87421711687819),(1746,11806713413031996907576),(1747,1286289),(1769,70729023424464184121835655),(1777,120407194738827),(1778,968374535870103697),(1807,1794193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c00d82a30651 0xde01081690bea 0x267400584e9068d 0x7bc0f181a317f2) (w 0x7c00d8271006e 0x8419481690bea 0x9c44d180de806f 0x7c00d80210652)) (q (w 0x2b601b81690bea 0x9c413c82270381 0x7c00d80210652 0x2d601b81690bea) (w 0xa8414684a500c5 0x2a540d5822f1176 0x1e4412482610842 0x23a460c84370856))) (q (q (w 0x2d420b895d0436 0xbcc21c835504f2 0xa4c1d689a309f2 0x17bc0ac80ad075e) (w 0x5a413881910016 0x7c00d80210652 0x64a05ac0370bea 0x8044d2824901b2)) (q (w 0x13e424787b90436 0x10ac2748c9f04f2 0x3f40e089a3015a 0xca41388037016a) (w 0x5a42fa801f0036 0xb142de80378042 0x77a056c1690756 0x6c138826904c6)))) (q (q (q (w 0x840b485f5003e 0x7c125801a816b 0x7a40cf40c78bea 0xddc06380870102) (w 0x17d400f801b075e 0x72a06cc02102d2 0x67c06c816d017e 0xddc06380870102)) (q (w 0x7c00d80f7075e 0x2d401081690bea 0x74430d8026818f 0x9e1d783ad18b6) (w 0x2d401b81690016 0x17d400f801b018e 0x2c1388026816b 0x5a42fa801f0036))) (q (q (w 0x49c05a4027806e 0x87a063c021004e 0x9a4013802104c6 0x7c00d8169018e) (w 0x5dc04d40d98bea 0x31c137818f01b2 0x17d400f801b02d2 0x9e05a8021004e)) (q (w 0xebc13480ad1475 0x7c00d821b06ee 0x8401381690bea 0x9c01b81690292) (w 0xeb410d81d08043 0x9c40138037075e 0x17d400f801b02d2 0x33c42f401f8042))))) (q (q (q (q (w 0xfc2010c01f10f2 0x2c3f84027810e 0x214a01bc319032e 0xe2c3f8829b1aa2) (w 0x2043828317103e 0xc4201bc037010e 0x207c03d8727004e 0x2242ea8020804f)) (q (w 0x1834013800b0fe2 0x16c0ac808d1086 0x1d22010c0370ba6 0x2e4c031402797f2) (w 0x5ec013881e806f 0x9e393878d02fe 0x1f7204dc4230365 0x2b6365881107b2))) (q (q (w 0x2d62118e1f0009 0x26e29c809b101d 0x31e00080b50365 0x2b206cc42b0365) (w 0x18c06c881b0136 0x20841b08779022a 0x7c3ac81b3196a 0x7bc088409b818e)) (q (w 0xada056c1f109fe 0x4440540d987e6 0x1fd2008c0b31942 0x5ac3fa409b8136) (w 0x14e4110855281bf 0x5fc39640e5803e 0x2075c2f1030e 0x8cc16b40ef9166)))) (q (q (q (w 0xe5c16d85a5051a 0x303c56b40f1803e 0xea461887550fb6 0x9f46d38bf70b86) (w 0x1c4408980f30b96 0x2244bd816f02e2 0x2a9207bc00b11aa 0x10fc03140fb8de2)) (q (w 0x4262ae84a681fb 0x111a08ac01f0745 0x7c2d841278aba 0x4ae00f85e68253) (w 0x192a0a4c01f0bc9 0x22940314157803e 0x5a600f864c82c7 0x19620c5c01f0c69))) (q (q (w 0x7c32e418f803e 0x66e00f86628323 0x2ae20d1c01f0c05 0x7c25b41c1803e) (w 0x72e2ae8b908393 0x18a0e8c55d1711 0x15745cc41d39662 0x77e2ae8c8283b7)) (q (w 0x1a9a0f0c01f0709 0x7c62941e7803e 0x7ae2ae8cd683d3 0x14120f7c01f0d75) (w 0x7c2e041f1803e 0x81600f83c08403 0x19e2106c01f0d09 0x157451e420f803e)))))) (q (q (q (q (q (w 0x86600f86ca8423 0x18a10ec55d0965 0x157430040a98152 0x160028062843f) (w 0xb6a110c01f07a1 0x7c02f4223803e 0x7600f801c80bf 0x852112c01f0749)) (q (w 0x15745b942158aba 0x28e00f80a2844f 0x3e205cc01f0171 0x15740af40f98aba) (w 0x33e00f80ce82bf 0xc2a114c01f06bd 0x7c165422f803e 0x8d62ae83fa8467))) (q (q (w 0x18a061c0c300c5 0x1574066406180c2 0x7e00f8042819b 0x18a021c0b500c5) (w 0x3dc03140b5818e 0xfe1c5803e80c7 0x174c063c2710609 0x81c64b40f78b92)) (q (w 0x1d443d1819b0d1a 0x28244aa82c70b42 0x2040468021002a 0x2c0fb816f00b6) (w 0x36a010c0f70ba6 0x84103cd99043a 0x8648480f70b92 0x14fc12981ff0335)))) (q (q (q (w 0x3dc2e4892e81ef 0x2c5fb81130b4a 0x1e8c2e98751132a 0x4dc0fb813b0a5e) (w 0x842010c0c10042 0x24bc0b380f71326 0x265408985c9184e 0x14bc2e987510f46)) (q (w 0x7dc0cf819d0342 0x4de06081370276 0x8449881871769 0x5bc0fb85730e5e) (w 0x6c416c4167826e 0x7432081fd05f2 0x14942c2855f0ac2 0x46c09581c10292))) (q (q (w 0x59c3808363023a 0x8ac2e4892f19be 0x1a8c33989310662 0x66c34f81690dda) (w 0xfc29f818f123e 0x14bc3d183f30042 0x3040fb8c9703ee 0x842e987508043)) (q (w 0x302010ca0903ee 0x86010811b8b4a 0x845048cbd12a9 0x8609b898303ee) (w 0x47c1b081f10679 0x2041058bf2823b 0x7243ac412b800e 0x4fa09bcc351026))))) (q (q (q (q (w 0x16140ec81190372 0x1aa410c82df0672 0x1fc14682150932 0x20541b0811d1026) (w 0x206440b879d101a 0x66c34f81690dda 0x64449481a3116a 0x1ec4234818f123e)) (q (w 0x4dc01b41198fea 0x5c40438639080e 0xde01087f502da 0xec69181190eb1) (w 0x24a401b80d102e6 0x66c0c886ed0d3e 0x8c3d8846902d2 0xda01dc0210fea))) (q (q (w 0x644376869f1252 0x5cc22181690336 0x8c01d812b00ea 0xde01087f50f62) (w 0x5ac29c821900b9 0x203c38a82731036 0x44c541818106c2 0x29409e87370eb2)) (q (w 0x2046918983009e 0xdc4c7817301c6 0xde01088210fea 0x944110828d01b5) (w 0x366405284230226 0x60c2d582fb0e02 0x3b40108413011e 0x4a01dc0f301c6)))) (q (q (q (w 0x348c45081870352 0xee07680f30076 0x67447284e90501 0x1ec61a802b033e) (w 0x2ed2015c0870102 0xac23080bf0a46 0x5b40b88081010e 0x150400d402b8076)) (q (w 0x29440d1403b8bfe 0x21e1a283128103 0x28a047c28d02ad 0x124c4aa40a5851a) (w 0x262a05fcc351b3e 0x38c47741199b4e 0x7b404e88b2823b 0xef422c89a5021a))) (q (q (w 0x2352086c0e3023a 0x2844dc411d80d6 0x2f8c08841379672 0xa42050c2750142) (w 0x7bc3528589015e 0x1e5c0a48079023e 0x2841d783ad06aa 0x1bb434f81370fe2)) (q (w 0x14e408e81690336 0x116422b87ed16d6 0x4cc1de842b08a2 0x1fcc70f87e5084e) (w 0x18c432887e100ae 0x56404b80ff0312 0x2be3aa8423073a 0x255400080ed0a9d))))))) (q (q (q (q (q (q (w 0x25b402a83e300ee 0x243c2138c0b17ba 0x1561d689a3015e 0x14e403c80db0fc5) (w 0x1fcc099842b0fda 0x1fc41d6835500ae 0x15621187e100aa 0x27c114821f00c5)) (q (w 0x1f7c3ca848f0892 0x56402b87f30266 0x9f43f68251012e 0x9bc3df8cf10552) (w 0x3ec70f87f100aa 0x1cca02ac05519e2 0x154388818101de 0x97c48240638eaa))) (q (q (w 0x2c418e800101c6 0x1ccc031839f013a 0x1d5402a87110302 0x306c04587da80ab) (w 0xebc1928be30fe2 0x11643f680a10a72 0x108c552842b0fc2 0x15c3f981330086)) (q (w 0x1ccc0bb87110002 0x1543ba875502ea 0x11445b5800080ab 0x60c3998e1f091e) (w 0x1c4402b81790eea 0x1d5402a87dd030a 0x17a031cda700ab 0x202fc51d07e6)))) (q (q (q (w 0x2f945ec83e9122a 0x203bc06300aa 0x1fa43f58163044e 0x19c12d80e100be) (w 0x2f8c3f8895d0f7e 0xfa43f281111372 0x10b424383e707c2 0x15c3f981330fda)) (q (w 0x18c388807700aa 0x31c402a84e90fc2 0x4b4482406780aa 0x32340a7816c80ef) (w 0x15403b805500ce 0x4941f6810680ef 0xa9404987db00a6 0x2f7420087e512ba))) (q (q (w 0x5540a9814f090e 0x19c06280c9073e 0x1fb429c8be500a2 0x15403b877509d2) (w 0x832029c0630fc2 0x1fac11d816312b2 0xc402f81ab039a 0x1fc43df809304b6)) (q (w 0xc94082832112ba 0xf841f487e517c6 0x2f6424383ab07ce 0x15c3f9813302aa) (w 0x1fb429c8be500a2 0x1f8403b877509d2 0x14c4aa80630e22 0xc602a8067018a))))) (q (q (q (q (w 0x15403380cb1271 0x72c5ec40318062 0x121c638820280a3 0x14602b805500a2) (w 0x5f40bd82ed0fb9 0x92029c0310e66 0x54403c8269000a 0x14e454983551806)) (q (w 0x10943ee87e10fda 0x2f642438187083a 0x1446d387f10e22 0x1fcc09980530eea) (w 0xc4399805500ae 0x1e400287e2804b 0x61c3ee83ad06aa 0x109c3f087110a72))) (q (q (w 0x4cc5ec8487083a 0x1ccc02a80570fe6 0x14601287f10062 0x300a029c4e900a9) (w 0x61c3ee83ad121e 0x1ccc02a8da70e22 0x14c3f680510062 0x2fc0004025804a)) (q (w 0x121c0e887e280a3 0x1c42029c05517b2 0x14402a40579b4e 0x5c402e8dd280a3) (w 0x348c65b8955157e 0x33cc012805500a6 0x15402880590916 0x14601281a7034a)))) (q (q (q (w 0x14e3ee818700ad 0xc4399805500a2 0x1ccc029805480a3 0x1540288be90062) (w 0x4643ba4025804a 0x1540188733004a 0xc62438004804b 0x4a028c05b041d)) (q (w 0x1144094053830a 0xc74190800e808b 0x14ec0788224801f 0x24f40e8800080ab) (w 0x169402a4057890a 0x6b412a823a80ab 0x14ec0b081d50c2e 0xda410b823880b3))) (q (q (w 0x159a02fc337055e 0x8040fa849b0562 0x1aac337805f0672 0x4840db81b50c2a) (w 0x55c16f812302ba 0x19844ac828d00aa 0x63c36b818b0c46 0x159a02fc5a50a76)) (q (w 0xabc15986b718b2 0x7e430a80590d56 0x28c10c822303ea 0x17c06b80d502b6) (w 0x63c4ac86610dae 0xa342d2853b0316 0x17e07b875080b3 0x642031c6d7031d)))))) (q (q (q (q (q (w 0xb0411f40678d32 0x9b4133890315ea 0x62c33d811480ef 0x4e409e89328127) (w 0xfe453c8820812f 0x29bc4b28190813b 0x1a2c0d140a18a6a 0x2be128820e8147)) (q (w 0x27604e83f90fe9 0x12011c0230629 0x39c0cf40b1824e 0xeb41b880c6817f) (w 0xedc5ef40c584e2 0x1fdc06080c7876a 0x63c00e86d703f6 0x16841cb83b70766))) (q (q (w 0x1f12064c22b0076 0x172441a80c9018a 0xafc61b40c98a02 0x13bc16480c10212) (w 0x20cc0ee88350a02 0x7ec00e40c98192 0xedc1d986b90076 0x104201dc7f70166)) (q (w 0x7434681f3148a 0x208c29f80d58336 0x6bc01d82710842 0xec406487f70166) (w 0x352064c3b70766 0xecc1d887f7035e 0x102a06ac53f076e 0xecc1d8819b0d1a)))) (q (q (q (w 0x14fc064803f01af 0x6bc08d87f68193 0x2092064c8230192 0x32606480e1837e) (w 0x3be1da83b7149d 0x28e2a380a305a9 0x3c61da83b30705 0x28e1d983b10145)) (q (w 0x32407fc05d1059 0x17442388826820b 0xecc07786d90d3e 0x1694064882d076a) (w 0x174c3fb4105820a 0x3244168105020f 0x11dc4b4877a8193 0x1744413810581e2))) (q (q (w 0x1aa42a180d11046 0x2884330869f0322 0xecc07786db0db2 0x17441585a7076a) (w 0x412088c1070192 0x68a082c3b50766 0x4560db84c3116a 0x44408cc7c50a8a)) (q (w 0x20ac2d383b70762 0x2dac3bd41118192 0xa344138825045a 0xedc02e85d10072) (w 0x32441585a7076a 0x174c3fb811105e6 0x46e151880c8073 0xbcc01c883305fa))))) (q (q (q (q (w 0xbec08d40398222 0x44417980390e72 0x169c1db83b10232 0x41a01cc0c91056) (w 0x31401cc0390166 0x1fdc05980d4818b 0xe44168271018a 0xfc29e80d6818b)) (q (w 0x32441585a7018a 0x208a01fc039105a 0x45201fc03f0842 0x14f401f87c5072e) (w 0x20ac2d38039105a 0xe61db83b10192 0x2d40bf8da70e2d 0x20d201fc80d0ef6))) (q (q (w 0x2944062c6970b92 0xecc06085a50346 0x20bc29d8397076e 0x15fc0f340c98072) (w 0x20b206ac3b5076e 0x3263e280c90ba6 0x1dec2088b1d08ed 0x66c051868b0d3e)) (q (w 0xed41d983b10346 0x1d6a088c53b104e 0x7ec1ae87171b4e 0x20d4416882705ee) (w 0xecc074805d00fe 0x20bc06485a50fee 0x44208ac7c50072 0x20bc3e2839700fe)))) (q (q (q (w 0x3ba088c1150072 0x454088806380c6 0x20bc3e2853b072e 0x3be06487f70072) (w 0x1f1429d839700c5 0x3243fb8039105e 0xb2407080228223 0x8e07788230192)) (q (w 0x8c01d811101fd 0x19c07840238192 0x3043fb807f104e 0xe4417882b0a6e) (w 0x19ca01dc405016e 0x20b4082812b01da 0x209c0cd801d0d3e 0x2fcc3fb81f300fe))) (q (q (w 0x1dec04680211852 0xb241db83b30076 0x20bc41585370046 0x209420280b70072) (w 0xbd41c6801c8077 0x137414385d3105a 0x1b5c52884bd0ad6 0xcc40c781a30d66)) (q (w 0x20a41db83b30762 0x8c11583b50006 0x2dc01c882f0a6e 0x18c3fb4003880a) (w 0x101405b803b0006 0xe4417882b0a6e 0xee05980628007 0x2cc00180d71045)))))))) (q (q (q (q (q (q (q (w 0xe4417882b0a6e 0x14dc06b40638fee 0x208c01c882f1056 0x8c01083190006) (w 0x1fda001c82500c6 0xa011c0b30786 0x314416400381c2 0x8c0d18a51076e)) (q (w 0x208c29c803b0fee 0xecc01c882f0006 0x14e401d87f70ba6 0xe441780031046) (w 0x11dc58d877a8007 0xee1da83b301e2 0x20d2031c00300b9 0x68c528869701d2))) (q (q (w 0xc031882d0a6a 0xe441783b70766 0x6fc00240038046 0x169c41585a5104a) (w 0xc2d2807f0006 0x208c1e688248007 0x1fc21080048047 0x20c01f4039904a)) (q (w 0x208c00187df0016 0x44c471877a80c7 0x1b0434f847701e2 0x7ec339850d00c6) (w 0x14ec02e882d03a6 0x20bc1da83b70766 0x209c06087f70072 0x1f7c1a7882500fe)))) (q (q (q (w 0x2092031c8230006 0xfc00187df1596 0xfe00187df0016 0x1f140e98673010a) (w 0xc3ef834f00c6 0x2092031c8251046 0x11dc089816d01ea 0x1a64078877b076a)) (q (w 0xfc02d84110d12 0xe441780630a72 0x1fc41383b30762 0xc3ef80c10fee) (w 0xedc63081908073 0x1c5a01fc039076a 0xf640c280f50a9e 0x2c40682350eb6))) (q (q (w 0x209400187df0072 0x224c2dc883280c7 0x223c26c8421105e 0x79c0c7857d0d66) (w 0xe041da83b70762 0x151401c85a30016 0x1f7c3e280631056 0x3d446340678006)) (q (w 0xa0c359877b0986 0xec401f818f0146 0x168c0058381076e 0x18c41585450072) (w 0x208c00187df0f8a 0x20ba033c82500ce 0x1acc41a8893135e 0xedc1d8818f01aa))))) (q (q (q (q (w 0x19da042c0390b3a 0x174441a88270afe 0xed41db83b30b8a 0x20b401c88330b3a) (w 0x2092051c82b0a7a 0x65c3fb80c58f9e 0x20ac05180850166 0x19c00187df0016)) (q (w 0x41c0af40859066 0xe400580b3032e 0x28e00187df00ce 0x50c06a853f0045) (w 0x17244168109106a 0xe4419859d0ba6 0x28c03380030fbe 0x1bb40a44023810a))) (q (q (w 0x15fc063835b0df6 0xe42ce800b101a 0x24f2051c0030fbe 0x20d42e2810916fe) (w 0x71401187f70146 0x19c01c8833010a 0xea011c0030fbe 0x1dea042c41100b6)) (q (w 0x19c078803b011a 0x1a6434680848077 0xec42a181910336 0xe42d180b30766) (w 0x14dc210882e810b 0x208c01d86990322 0x168c3fb80b3010a 0xee01c80631056)))) (q (q (q (w 0xbac12482f31b49 0xfc0d581f30506 0x14f40f0801d0cea 0x171c4168835040a) (w 0xedc1d983b10ba2 0x1f7c033800b101a 0x168c3fb80b30006 0x209c01c80631056)) (q (w 0x18c415401d8076 0x92201dc0390b46 0x20bc0e2820900ee 0x14fc29c882b105a) (w 0xc3ef80670a86 0x35c0628196807f 0xc3ef80670016 0xec011801d007e))) (q (q (w 0x71461c403b9046 0x1f7c2d1882b104a 0xfe03380390006 0xecc29a80810d2d) (w 0x20b420280b7076e 0x42401f85c9106a 0xec01c801d0ba6 0x64434c847080c7)) (q (w 0x101405b83b50766 0x42401f85d5104e 0xec01c801d0ba6 0x14f447d882a8077) (w 0x424031882f0076 0x8c00e85d3105a 0xc3ef80670072 0x3042e981088007)))))) (q (q (q (q (q (w 0x3cc076892e803b 0x3ac01687368047 0x5ec6d38728805b 0xeba01cc78f12ae) (w 0xee1388001010e 0xea01fc0870001 0x2c5bb800b002a 0x79401080188077)) (q (w 0xdec1348c548033 0x2eec00583ab075e 0x6404381e500c7 0x22cc6518b0e80cf) (w 0x7a203bc00b0f36 0x2cc40280b704a2 0x1b9c36683af0076 0x15fc26d83030252))) (q (q (w 0xec40285fb1012 0x200439a800b0fb6 0xeec2f140818166 0x2dc20285bd03b6) (w 0x25c1034085810e 0x2dc2028085038e 0x19c005879b0076 0x424059801903ca)) (q (w 0x296426640858ba2 0x15fc1818a1709b2 0x147404288090102 0xd542e888030212) (w 0x2c3ed803b100a 0x1cd4033880b010e 0x2cc00c81e500ee 0x6600c80870756)))) (q (q (q (w 0x70c04380630021 0x2c00a80190016 0x1fc00840158002 0x4618b80150016) (w 0x440e1803f00c5 0x4604c83170016 0x1e240bb8e1f0e45 0x37423040158ed2)) (q (w 0x1a4c1cd82248033 0x440b2403b8f12 0x18e00882de807f 0x55a033c0110c79) (w 0x440b440778022 0x216008818a8103 0x66a043c011031d 0x4400d40998022))) (q (q (w 0x1e600880788037 0x2522051c01107bd 0x4405c40b38006 0x2e600880ce816f) (w 0x8ca020c0110081 0x4400f40c58022 0x44072401f8006 0x22e008808a818f)) (q (w 0x282047c011011d 0x4404940a18022 0xc00880588127 0x460ac824e8007) (w 0x32fa02cc15907b1 0x2c50d40b18162 0x2962d280a48193 0xf2067c00b068d))))) (q (q (q (q (w 0x14fc05c403d801a 0x1fd410c87dc8173 0x35e02e8ce481ab 0x1c6203ac075101d) (w 0xde449540e18a72 0x174438e40e586fa 0x6c03a881881d3 0x206c29d85350a72)) (q (w 0x21e451808680eb 0x18a05bc57f016d 0xa342d286b70202 0x864168807680c7) (w 0x202a075c5a5051a 0x166a05bc809016e 0x5641f181470b32 0x2942e8875081df))) (q (q (w 0x944d5809700fe 0x369c07740978226 0x25e249800b012e 0x1c02052c07d0009) (w 0x294075811f1b4e 0x124c49980d11856 0x27c1d740ef81da 0x1694146807705e6)) (q (w 0x1e8c2a380ef00fe 0x344076807d1266 0x9404b816d02de 0x1d4203fc4930016) (w 0x2942d285d30172 0x5bc02d807d0f46 0x124c50485d50f52 0x174c2d2805e80fb)))) (q (q (q (w 0x24bc21187a30182 0x28242ea87a90b92 0x1fc249807d0226 0x91a02fc00b004a) (w 0x103c05b880900da 0xd2426283bf0b72 0x634401851908ba 0x1b1c376868d0d3e)) (q (w 0x1ff43fc87ff0f32 0x20404c88051016 0x77c22b85a501d6 0xc9c5528693000a) (w 0x4ec02680d10856 0x32d421181710226 0x187c0388de3152e 0xa4005802500be))) (q (q (w 0x17e6618712809b 0x1b638c88df0cad 0x6043b28a830eb9 0x4b42a3854500da) (w 0x24e2027c04f008e 0x3ac00281bf0186 0x5c4068805f009e 0x44c0968047027a)) (q (w 0x134014800b004a 0x36a023c00d0192 0x13e023816f0106 0xb8438e84f904b9) (w 0x3ac03b811f05e6 0x17c02785a5051a 0x2c012814b0302 0x344026822b0052))))))) (q (q (q (q (q (q (w 0x1d9a036c04702da 0x240c583407180ba 0x1db40db84a10eca 0x1984179830300c6) (w 0x17c146808500ee 0x2c01285a50456 0x121c0e88bd880c7 0x1b4027806300fb)) (q (w 0x5b4068804d0052 0x8d43ae404f808e 0x35c32287190302 0x5bc041804f0a8e) (w 0x11e0268029008e 0x13e3ae84210ed1 0x30d42a38cd10f45 0x1084391406398e2))) (q (q (w 0x18c02781810e32 0x1c8a027c5470a76 0x16c057406385ca 0x5141f1871f019e) (w 0x24e449d8a65037e 0x1443b2406d8842 0x96c53281bf07c6 0x1084031806d0302)) (q (w 0x134014800b004a 0x1040384051808e 0x15c066876f05ee 0x17c384875d01b6) (w 0x15240288029009a 0x1ca4045872680db 0x60406d8057019a 0x11c027854900da)))) (q (q (q (w 0x144014804d00be 0x1c605d809080db 0xf8c0488b350981 0x144036806309f2) (w 0x11c026822b0052 0x8c03c806880a3 0x334032845f06aa 0x121c54a80b107c2)) (q (w 0x12342458bd90062 0x13c0288c3518e2 0x1341158029008e 0x11e1a087288047) (w 0x1d3c384825b0165 0x60402e8720809f 0x5242c48587009e 0x20437686c70142))) (q (q (w 0x1e400580250b42 0x11c03183550a76 0x16a4032836f06e2 0xa402680230456) (w 0xdbc03c8046809f 0x1dc141835306aa 0x3442e9804919ca 0xfbc4d7800502de)) (q (w 0x8ac00389710276 0x9418185a10baa 0x2440b740078016 0x8ac03840518982) (w 0x4c0c082b880cb 0x144032817101e6 0x1c2108a090456 0x8c0268029009e))))) (q (q (q (q (w 0x13e2f0876c800f 0x106c4a781350859 0x134014804f0b92 0x1e00380230baa) (w 0x2440248a770079 0xdbc01a8c710756 0x8ac0038abf025e 0xc2003c023009a)) (q (w 0x332011cc7100fa 0x22a01ac1cb026a 0x18c020818101c2 0xd402780cf04e2) (w 0x17c06d8057008e 0x1c00d80210046 0x84c297403d8052 0xf5c04689091842))) (q (q (w 0x108449d81bf1852 0x6c010800b007a 0x311c508403d800e 0x9bc03d8da7196a) (w 0x8401e838f1b06 0x922003c0070036 0x11442dc845d0992 0x108c21386e308ae)) (q (w 0xe1c067821b154a 0xe3c6c182bd04de 0xa644fc403d9b4e 0xf40538c1b02ea) (w 0x360c15e80070052 0xf665a8da7071e 0x16c361812501d1 0x924055824d03e6)))) (q (q (q (w 0xdbc389835512ba 0x39413483af03c6 0x1c7c26d80c68093 0x1c9c2d08031046a) (w 0x9c44958723063e 0xeb41d5825104d2 0x5ec06987190092 0x31c44ae800b004a)) (q (w 0x1c01e80950052 0x1234043822e8093 0x25f40448031046a 0x9c417989230f12) (w 0x31c44ae83ad0756 0x19c081808e809b 0x17e274897c80a3 0xbcc02f80510061))) (q (q (w 0x243c1d780270112 0x245c1c8877704d2 0x31c4024804d06de 0x941ce803d012a) (w 0x9e00380290016 0x941ce80410005 0x1743b1874f0016 0xc2e987568007)) (q (w 0x6c6d3802902ea 0x109c0a64003804e 0xba001c0070006 0x3043ab403d884e) (w 0x24f401c8041003e 0x6c3b1874f004a 0x1d9c00588d3004e 0xa4003803d02ea)))))) (q (q (q (q (q (w 0x42001cda70006 0x1bc4fc82251836 0x36c3ae83650b4a 0x25b407d84230dc6) (w 0x6c29d8003084e 0x2c01280d3004e 0x369c213803d02ea 0x1eba001c0070052)) (q (w 0x1c6d380030856 0xc01180948007 0x7440184003800e 0x1da2003cc7117b2) (w 0xb8a00fc76f0082 0x6ec38980a30ba6 0x1c9c38e872903d6 0x106c00f81770e46))) (q (q (w 0x16944a7802f085a 0x2c012802300ae 0xb8c2e98712804f 0x7ac29c80a30116) (w 0x5dc38c87270e52 0xc600580250b4a 0x1e3c04585d50eed 0x7c018897d0f1a)) (q (w 0x9c5328015006a 0x16ea00ac02300ae 0xf7400c8d35001e 0x10940178b55073e) (w 0x8c54a845908a2 0xba43fc401f8006 0x31ec112803f0a8e 0x3c02582770036)))) (q (q (q (w 0x118469a85bb01a2 0x16940de83dd0032 0x1164228842100ae 0x13e400f8011152a) (w 0xbc00580250046 0xc1cf8015084a 0x30c06080c8801f 0x2a449c81bf01ba)) (q (w 0xc007801581b6 0x64c13789f0801f 0x2c00e824113be 0x28440e780be8033) (w 0x153c1c78d8304de 0x15457f8224803b 0x7e2d286930076 0x7c00d801d0379))) (q (q (w 0xf41cf80190022 0x108c3718e1f0086 0x153c0688b1707ba 0x116422b806b015a) (w 0x15c213842b154a 0x94001800f0086 0x2e0078da70016 0x2daa007c0150005)) (q (w 0xc005890103be 0x6043ac4003801e 0xb2005c47b0e2a 0x6ca007c3351b4e) (w 0xfa4668800317b2 0x4401984088023 0x3a008ccd10006 0xf2a007ccd10006))))) (q (q (q (q (w 0x24e42438bd90162 0x39c08580090196 0x42c00b8011001e 0x2400780e7021e) (w 0x387c0d940098022 0x1e2007c4870006 0x11ec023804f00ea 0x29940308aa5019a)) (q (w 0xc014848309f2 0x5b407184870b8e 0xc2e38487013a 0x60c5b580728023) (w 0x4f409884070e02 0x26ac00480030022 0x440ef80fc8023 0x1c040c180bc8023))) (q (q (w 0x11ea00ac9ab0012 0x5600a89011bc6 0xa40c08de30e29 0x543ac89311202) (w 0x121c4d580090006 0xa2007c00f0022 0x1c086800b8016 0xc00540118006)) (q (w 0x4600780108017 0x27e200ac0e30a9d 0x67c0ce81831b4e 0x2400189310342) (w 0x5c0768170802f 0x230c28c8a22802f 0x24bc37582590a66 0x24cc0d0819f033a)))) (q (q (q (w 0x5044988199032a 0x5c02d807b0036 0x240018aa5196a 0x108c1ff80290856) (w 0x5e008800f002a 0x94001802b006d 0x660068de5196a 0x1da43b382590189)) (q (w 0x37c0c184130ede 0x142d28092803b 0x60c17d876904b2 0x11406a805c800b) (w 0x3c00e80050fea 0x274014842b004a 0xc0068de51b3e 0x5c00c801b196a))) (q (q (w 0x6400d86930022 0x16008842b002e 0x2a94002845116d5 0x1600884230022) (w 0x1d5a006c1d70431 0x14e418040118922 0x44006801792fa 0x2741ec828f004a)) (q (w 0x32d46d380b50136 0x10ac002800f0006 0x6cc0078006801b 0x1e0018005001a) (w 0x362118c710365 0x160028003000e 0x3dc003c5d3059d 0x203c4b68813022e))))))))) (q (q (q (w 0x20840028423084e 0x942d28cb50eb2 0x369c05a877900b2 0x9fc0d9400f8006) (w 0x3e0018005001e 0x1a006c0030019 0x264346869f01b2 0x3e419985a50602)) (q (w 0xf642138e1f004a 0x6cc2f9828f002e 0xc00780db000a 0x1e002827f001a) (w 0x67c0c388b31301 0x4c04881a1033a 0x1c50489310042 0x360048003000a))) (q (q (w 0x8c2007c015000d 0x2824498800f1b4e 0x240018005000e 0x9fc005400d801a) (w 0x4ec54b816d01c6 0x2e0028007001a 0x8c4380800f00a5 0x2c4b889310046)) (w 0x1c50480090006 0x1000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,(R (R Z1903 u97 97) u102 102),(R u63 Z3246 63)⟩,⟨⟨Z340,Z4164,Z340,Z340⟩,Z1234,(R u125 Z2319 125),Z3639⟩,⟨(R u16 Z571 16),Z1403,Z2700,Z3884⟩,⟨(R u16 Z788 16),Z1542,Z2968,Z3971⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4078,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R u112 (R u104 Z2045 104) 112),Z3337⟩,⟨(R u104 Z398 104),Z1282,Z2525,Z3741⟩,⟨Z630,Z1437,Z2757,Z3913⟩,⟨(R u82 Z903 82),Z1617,(R u63 Z3025 63),Z3991⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2103,Z3517⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2619,Z3808⟩,⟨Z665,Z1479,(R u63 Z2821 63),Z3934⟩,⟨Z952,Z1752,(R (R Z3123 u108 108) u128 128),Z4018⟩⟩,⟨⟨⟨Z307,Z4132,Z307,Z307⟩,Z1202,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3579⟩,⟨Z544,Z1369,Z2656,Z3859⟩,⟨(R u16 Z729 16),Z1510,Z2922,Z3951⟩,⟨(R u82 Z997 82),(R u104 (R u98 Z1826 98) 104),(R (R Z3198 u46 46) u61 61),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z1976,(R u63 Z3268 63)⟩,⟨Z344,Z1242,(R u112 (R u110 Z2367 110) 112),Z3682⟩,⟨(R Z612 u80 80),Z1413,(R Z2722 u61 61),Z3896⟩,⟨(R (R u16 Z802 16) u48 48),(R u63 Z1557 63),Z2978,Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u104 Z2056 104),Z3463⟩,⟨(R u1 Z420 1),Z1288,(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨Z638,Z1443,Z2768,Z3917⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1654 u95 95) u128 128),Z3071,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4116 u43 43),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),Z2117,Z3539⟩,⟨Z497,Z1341,Z2630,Z3827⟩,⟨Z670,(R u125 Z1483 125),Z2859,Z3938⟩,⟨Z963,Z1780,(R u127 (R u125 Z3154 125) 127),(R Z4023 u43 43)⟩⟩,⟨⟨⟨Z314,Z4149,Z314,Z314⟩,Z1213,Z2239,Z3594⟩,⟨Z548,(R Z1388 u95 95),Z2670,Z3866⟩,⟨(R (R Z771 u80 80) u95 95),Z1526,(R Z2935 u61 61),Z3957⟩,⟨(R u82 Z1008 82),(R u104 (R u98 Z1838 98) 104),(R u125 (R u110 Z3209 110) 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z1984,Z3317⟩,⟨Z349,Z1259,(R u63 Z2396 63),Z3697⟩,⟨(R (R Z617 u80 80) u108 108),Z1425,Z2733,Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 Z1566 63),Z2995,Z3981⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,Z1140,Z2070,Z3469⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),Z2594,Z3786⟩,⟨Z648,Z1447,(R (R Z2804 u102 102) u114 114),Z3922⟩,⟨Z925,(R u34 (R u1 Z1663 1) 34),Z3093,Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4121 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1182,(R u110 (R u98 Z2148 98) 110),Z3553⟩,⟨Z512,Z1355,(R Z2643 u119 119),Z3832⟩,⟨(R u110 Z707 110),(R u125 Z1493 125),(R Z2883 u40 40),Z3942⟩,⟨Z967,Z1791,(R u127 (R u125 Z3164 125) 127),Z4029⟩⟩,⟨⟨⟨Z328,Z4156,Z328,Z328⟩,Z1217,(R (R Z2297 u46 46) u61 61),Z3604⟩,⟨Z555,(R (R Z1393 u95 95) u123 123),Z2681,Z3875⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1530,Z2946,Z3962⟩,⟨(R u82 Z1012 82),Z1860,(R u63 Z3234 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),Z1997,Z3328⟩,⟨(R u104 Z383 104),Z1267,Z2499,Z3735⟩,⟨Z624,Z1429,(R Z2749 u119 119),Z3906⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 Z1572 63),(R Z3016 u114 114),Z3985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1153,Z2091,Z3496⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2604,Z3800⟩,⟨Z657,(R Z1469 u61 61),(R u63 Z2814 63),Z3926⟩,⟨Z937,(R u34 (R Z1729 u2 2) 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4128,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1191,(R u110 (R u98 Z2161 98) 110),Z3574⟩,⟨Z539,Z1363,Z2647,Z3840⟩,⟨Z724,Z1503,(R u104 Z2904 104),Z3946⟩,⟨(R u18 Z972 18),(R Z1796 u97 97),Z3177,Z4033⟩⟩,⟨⟨⟨Z332,Z4160,Z332,Z332⟩,Z1225,(R u125 (R u110 Z2308 110) 125),Z3617⟩,⟨Z559,Z1399,Z2693,Z3880⟩,⟨(R u16 Z780 16),Z1538,Z2958,Z3966⟩,⟨Z1037,Z1892,(R u63 Z3242 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1053,(R u34 Z1911 34),(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z341,Z4165,Z341,Z341⟩,Z1235,(R u112 (R u110 Z2356 110) 112),Z3641⟩,⟨(R u16 Z572 16),Z1404,Z2707,Z3885⟩,⟨(R u16 Z789 16),Z1549,Z2969,Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R u112 (R u104 Z2046 104) 112),Z3339⟩,⟨(R Z400 u80 80),Z1283,(R (R Z2537 u97 97) u114 114),Z3756⟩,⟨Z632,Z1438,Z2761,Z3914⟩,⟨(R u82 Z906 82),Z1628,(R u63 Z3029 63),Z3994⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4112,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1161,Z2106,Z3524⟩,⟨Z455,(R u82 Z1331 82),Z2620,Z3809⟩,⟨Z667,(R u125 Z1480 125),(R u63 Z2823 63),Z3935⟩,⟨Z960,Z1765,(R u127 (R u125 Z3151 125) 127),Z4019⟩⟩,⟨⟨⟨Z308,Z4141,Z308,Z308⟩,Z1210,(R (R Z2220 u108 108) u123 123),Z3589⟩,⟨Z545,Z1370,Z2657,Z3860⟩,⟨Z735,Z1516,Z2926,Z3953⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),(R Z3199 u61 61),(R Z4039 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R Z1979 u40 40),(R u63 Z3269 63)⟩,⟨Z345,Z1247,(R u112 (R u110 Z2368 110) 112),Z3684⟩,⟨(R (R Z613 u80 80) u108 108),Z1421,(R Z2724 u61 61),Z3897⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 Z1560 63),Z2989,Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u112 (R u104 Z2057 104) 112),Z3464⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z645,Z1444,Z2781,Z3918⟩,⟨Z917,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3073,Z4003⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4118 u43 43),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3540⟩,⟨Z498,Z1343,Z2636,Z3828⟩,⟨Z671,Z1490,Z2874,Z3939⟩,⟨Z964,Z1781,(R u127 (R u125 Z3161 125) 127),Z4024⟩⟩,⟨⟨⟨Z317,Z4153,Z317,Z317⟩,Z1214,Z2243,Z3595⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),Z2673,Z3868⟩,⟨(R (R Z772 u80 80) u111 111),Z1527,(R Z2938 u61 61),Z3958⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),(R u125 (R u110 Z3213 110) 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4069,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u104 Z1985 104),Z3318⟩,⟨Z350,Z1262,(R u63 Z2398 63),Z3704⟩,⟨Z618,Z1426,(R u125 Z2743 125),Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z1568 63),Z3003,Z3982⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,Z1141,Z2083,Z3488⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),Z2596,Z3787⟩,⟨Z650,Z1452,(R (R Z2805 u102 102) u114 114),Z3923⟩,⟨Z926,(R u34 (R u1 Z1666 1) 34),Z3094,Z4009⟩⟩,⟨⟨⟨Z244,(R Z4122 u43 43),Z244,Z244⟩,Z1186,(R u98 Z2151 98),Z3559⟩,⟨Z518,Z1356,(R Z2644 u123 123),Z3833⟩,⟨(R u110 Z715 110),(R Z1494 u95 95),(R Z2884 u40 40),Z3943⟩,⟨Z969,Z1792,(R u127 (R u125 Z3165 125) 127),Z4030⟩⟩,⟨⟨⟨Z329,Z4157,Z329,Z329⟩,Z1218,(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨Z556,Z1394,Z2682,Z3876⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R u125 Z2955 125),Z3963⟩,⟨Z1023,Z1866,(R u63 Z3235 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),Z3331⟩,⟨Z385,Z1273,Z2511,Z3737⟩,⟨Z625,Z1430,Z2753,(R Z3907 u43 43)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z1573 63),(R Z3017 u114 114),Z3986⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,Z1154,Z2093,Z3498⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2614,Z3801⟩,⟨Z658,(R Z1470 u61 61),(R u63 Z2815 63),Z3928⟩,⟨Z941,(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z300,Z4129,Z300,Z300⟩,Z1192,Z2211,Z3575⟩,⟨Z541,Z1364,Z2652,Z3841⟩,⟨(R u16 Z725 16),Z1504,(R (R Z2907 u119 119) u128 128),Z3947⟩,⟨(R u18 Z981 18),Z1799,Z3188,Z4034⟩⟩,⟨⟨⟨Z334,Z4161,Z334,Z334⟩,Z1226,(R u110 Z2309 110),Z3619⟩,⟨Z560,Z1400,(R Z2696 u114 114),Z3881⟩,⟨(R u16 Z782 16),Z1539,(R Z2962 u123 123),Z3967⟩,⟨Z1038,Z1893,(R u63 Z3243 63),(R Z4054 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1059,Z1958,(R u63 Z3265 63)⟩,⟨⟨Z342,Z4166,Z342,Z342⟩,Z1236,(R u112 (R u110 Z2358 110) 112),Z3651⟩,⟨Z594,Z1407,Z2710,Z3886⟩,⟨(R u16 Z791 16),Z1550,Z2972,Z3975⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4081 u43 43),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),(R u112 (R u104 Z2054 104) 112),Z3341⟩,⟨Z406,Z1285,(R (R Z2538 u97 97) u114 114),Z3763⟩,⟨Z634,Z1439,Z2762,Z3915⟩,⟨(R u82 Z907 82),Z1643,(R u63 Z3031 63),(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4113,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,(R Z2112 u97 97),Z3536⟩,⟨Z486,(R u82 Z1332 82),Z2623,Z3823⟩,⟨Z668,Z1481,(R u63 Z2824 63),Z3936⟩,⟨Z961,(R Z1768 u43 43),(R u127 (R u125 Z3152 125) 127),Z4020⟩⟩,⟨⟨⟨Z309,Z4143,Z309,Z309⟩,Z1211,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3591⟩,⟨Z546,Z1375,Z2664,Z3861⟩,⟨Z750,Z1519,(R Z2933 u61 61),Z3955⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),(R (R Z3200 u46 46) u61 61),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,(R Z1982 u40 40),(R u63 Z3271 63)⟩,⟨Z346,Z1248,(R u112 (R u110 Z2371 110) 112),Z3686⟩,⟨(R (R Z614 u80 80) u108 108),Z1423,(R Z2726 u61 61),Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 Z1562 63),Z2992,Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1130,(R u104 (R Z2060 u102 102) 104),Z3465⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z646,Z1445,Z2783,Z3919⟩,⟨Z922,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3086,Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u43 43),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3542⟩,⟨(R Z509 u66 66),Z1345,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R u16 Z674 16),(R u125 Z1491 125),(R Z2880 u40 40),Z3940⟩,⟨Z965,Z1789,(R u127 (R u125 Z3162 125) 127),Z4026⟩⟩,⟨⟨⟨Z319,Z4154,Z319,Z319⟩,Z1215,Z2276,Z3596⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),Z2678,Z3873⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1528,(R u125 Z2944 125),Z3959⟩,⟨(R u82 Z1010 82),Z1852,(R u110 Z3222 110),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u18 Z1083 18),(R u104 Z1988 104),Z3325⟩,⟨Z351,Z1264,(R u63 Z2402 63),Z3706⟩,⟨Z621,Z1427,(R u125 Z2744 125),Z3903⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z1569 63),Z3004,Z3983⟩⟩,⟨⟨⟨Z175,Z4101,Z175,Z175⟩,Z1150,(R Z2086 u43 43),Z3489⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),Z2598,Z3789⟩,⟨Z652,Z1453,(R u63 Z2808 63),Z3924⟩,⟨Z934,(R u34 (R u1 Z1668 1) 34),Z3096,Z4010⟩⟩,⟨⟨⟨Z276,(R Z4123 u43 43),Z276,Z276⟩,Z1189,(R u98 Z2152 98),Z3561⟩,⟨Z524,Z1357,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u110 Z716 110),Z1500,(R u104 Z2897 104),Z3944⟩,⟨Z970,(R Z1794 u97 97),(R u127 (R u125 Z3166 125) 127),Z4031⟩⟩,⟨⟨⟨Z330,Z4158,Z330,Z330⟩,Z1222,(R (R Z2300 u46 46) u61 61),Z3614⟩,⟨Z557,Z1395,Z2690,Z3877⟩,⟨(R u16 Z778 16),Z1534,(R u125 Z2956 125),Z3964⟩,⟨Z1025,Z1867,(R u63 Z3236 63),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u112 (R u104 Z2042 104) 112),Z3333⟩,⟨(R u104 Z386 104),Z1274,Z2512,Z3738⟩,⟨Z627,Z1432,Z2755,Z3908⟩,⟨(R u82 Z901 82),Z1606,(R u63 Z3019 63),Z3987⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1155,Z2094,Z3500⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2615,Z3803⟩,⟨Z659,(R Z1471 u61 61),(R u63 Z2817 63),(R Z3929 u43 43)⟩,⟨Z948,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨Z303,Z4130,Z303,Z303⟩,Z1200,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3577⟩,⟨Z542,Z1366,Z2654,Z3842⟩,⟨(R u16 Z726 16),Z1507,Z2912,Z3949⟩,⟨(R u18 Z983 18),(R u34 Z1802 34),Z3190,Z4035⟩⟩,⟨⟨⟨Z335,Z4162,Z335,Z335⟩,Z1228,(R u110 Z2311 110),Z3620⟩,⟨Z562,Z1401,(R Z2697 u114 114),Z3882⟩,⟨(R u16 Z783 16),Z1540,Z2965,Z3969⟩,⟨Z1044,Z1894,(R u63 Z3244 63),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z1974,(R u63 Z3266 63)⟩,⟨⟨Z343,Z4167,Z343,Z343⟩,Z1239,(R u112 (R u110 Z2359 110) 112),Z3680⟩,⟨Z599,Z1412,(R Z2721 u61 61),Z3895⟩,⟨(R u16 Z794 16),Z1551,Z2977,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R u112 (R u104 Z2055 104) 112),Z3462⟩,⟨(R u1 Z417 1),Z1286,(R (R Z2539 u97 97) u114 114),Z3765⟩,⟨Z637,Z1441,Z2767,Z3916⟩,⟨(R u82 Z910 82),(R (R Z1653 u80 80) u95 95),(R u63 Z3036 63),(R Z3996 u43 43)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4114 u43 43),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),(R Z2115 u97 97),Z3538⟩,⟨Z491,Z1337,Z2624,Z3826⟩,⟨Z669,(R u125 Z1482 125),(R u63 Z2826 63),Z3937⟩,⟨Z962,Z1777,(R u127 (R u125 Z3153 125) 127),Z4022⟩⟩,⟨⟨⟨Z310,Z4147,Z310,Z310⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨Z547,Z1381,Z2665,Z3862⟩,⟨Z761,Z1521,(R Z2934 u61 61),Z3956⟩,⟨(R u82 Z1007 82),(R u104 (R u98 Z1837 98) 104),(R (R Z3201 u46 46) u61 61),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,(R Z1983 u40 40),(R u63 Z3273 63)⟩,⟨Z348,Z1256,(R u110 (R Z2380 u102 102) 110),Z3688⟩,⟨(R (R Z616 u80 80) u108 108),Z1424,(R u125 Z2731 125),Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),(R u63 Z1563 63),Z2994,Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,Z2064,Z3467⟩,⟨(R u1 Z426 1),(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z647,Z1446,Z2794,Z3921⟩,⟨Z924,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3092,Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4120 u43 43),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3543⟩,⟨(R Z510 u66 66),Z1350,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R u110 Z704 110),(R u125 Z1492 125),Z2881,Z3941⟩,⟨Z966,Z1790,(R u127 (R u125 Z3163 125) 127),Z4028⟩⟩,⟨⟨⟨Z320,Z4155,Z320,Z320⟩,Z1216,Z2294,Z3603⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),Z2680,Z3874⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1529,(R u125 Z2945 125),Z3960⟩,⟨(R u82 Z1011 82),Z1854,(R u63 Z3233 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u104 Z1991 104),Z3327⟩,⟨Z353,Z1265,Z2488,Z3733⟩,⟨Z622,Z1428,Z2745,Z3904⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z1571 63),Z3007,Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4103 u43 43),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1151,(R Z2088 u43 43),Z3495⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2602,Z3799⟩,⟨Z656,Z1455,(R u63 Z2811 63),Z3925⟩,⟨Z935,(R u34 (R u1 Z1669 1) 34),Z3112,Z4011⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4127,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,Z1190,(R u110 (R u98 Z2160 98) 110),Z3572⟩,⟨Z529,Z1361,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R Z718 u80 80),Z1501,(R u104 Z2901 104),Z3945⟩,⟨(R u18 Z971 18),(R Z1795 u97 97),(R u125 Z3175 125),Z4032⟩⟩,⟨⟨⟨Z331,Z4159,Z331,Z331⟩,Z1223,(R Z2302 u61 61),Z3615⟩,⟨Z558,Z1398,Z2691,Z3879⟩,⟨(R u16 Z779 16),Z1536,(R u125 Z2957 125),Z3965⟩,⟨Z1032,Z1872,(R u63 Z3241 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),(R u104 Z2043 104),Z3335⟩,⟨(R u104 Z389 104),Z1277,Z2513,Z3739⟩,⟨Z628,Z1433,Z2756,Z3912⟩,⟨(R u82 Z902 82),Z1611,(R u63 Z3023 63),Z3988⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2102,Z3506⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2616,Z3806⟩,⟨Z660,(R Z1473 u61 61),(R u63 Z2820 63),Z3930⟩,⟨Z950,Z1746,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨Z306,Z4131,Z306,Z306⟩,Z1201,(R (R Z2218 u108 108) u111 111),Z3578⟩,⟨Z543,Z1367,Z2655,Z3858⟩,⟨(R u16 Z728 16),Z1509,Z2920,(R Z3950 u43 43)⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),Z3195,Z4036⟩⟩,⟨⟨⟨Z336,Z4163,Z336,Z336⟩,Z1231,(R u125 (R u110 Z2312 110) 125),Z3632⟩,⟨Z565,Z1402,(R Z2699 u114 114),Z3883⟩,⟨(R u16 Z785 16),Z1541,Z2966,(R Z3970 u43 43)⟩,⟨Z1051,(R (R Z1900 u97 97) u102 102),(R u63 Z3245 63),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
