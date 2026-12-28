import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568496 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510351) (lf 5973401685) (lf 3408183)) (node (lf 3154255887) (lf 33539064487963) (lf 1135028616763703452) (lf 3195235)) (node (lf 118207768879239) (lf 5839069255) (lf 202317388120112) (lf 133050571571216)) (node (lf 88521223381137) (lf 14027391120) (lf 139104664527069) (lf 117660629778496))) (node (node (lf 4764917767) (lf 4362477609) (lf 67626206978131) (lf 3522881)) (node (lf 1187857) (lf 846779546229620890) (lf 893029) (lf 3375473)) (node (lf 1269787) (lf 12101532535098123534344) (lf 134706483716307) (lf 95667980976156)) (node (lf 30239724199943) (lf 120410953375891) (lf 3326211) (lf 14630559834))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 121510733373595) (lf 3359055)) (node (lf 3422773267) (lf 11658900734477227950108) (lf 7047028777) (lf 3277175)) (node (lf 102814874558611) (lf 58829979607051) (lf 138554908754132) (lf 14630469667)) (node (lf 58827026554891) (lf 16443482325) (lf 3375385) (lf 58827026554891))) (node (node (lf 10403029131) (lf 65424633159703) (lf 68725718605853) (lf 3359067)) (node (lf 116558434312338) (lf 175926223011888) (lf 1071986469458690218) (lf 3408255)) (node (lf 121506840682651) (lf 15906480331) (lf 8255332411) (lf 12214362166)) (node (lf 1400973) (lf 12618104419557713690646) (lf 3326245) (lf 1400973)))) (node (node (node (lf 1138823) (lf 1071953480082866342) (lf 5973286937) (lf 3359035)) (node (lf 122891) (lf 67624059232283) (lf 14967062742) (lf 3211625)) (node (lf 819738705199775878) (lf 14430052551) (lf 65428794531939) (lf 95667712540696)) (node (lf 88521156264080) (lf 63228026216531) (lf 139104597278908) (lf 133053792796736))) (node (node (lf 13355786375) (lf 106114751783057) (lf 50033349713947) (lf 3227973)) (node (lf 88520417992845) (lf 846779546229620890) (lf 16040927431) (lf 3506545)) (node (lf 6107144219) (lf 14564335817) (lf 134156727894226) (lf 10469531676)) (node (lf 12282355879) (lf 1089988771796639890) (lf 3514795) (lf 15704342629))) (node (node (lf 109961364447366) (lf 102266796662930) (lf 999920078253867210) (lf 3490127)) (node (lf 12013707411) (lf 139101174472891) (lf 59930565173323) (lf 3162491)) (node (lf 120409073885339) (lf 129207314768011) (lf 1684411689229533238) (lf 100067235512366)) (node (lf 12550791339) (lf 48934106587207) (lf 3391773) (lf 12550791339))) (node (node (lf 11476885643) (lf 1396180759362191382) (lf 6241755165) (lf 3539291)) (node (lf 1677910023) (lf 581699) (lf 8389501035) (lf 3539327)) (node (lf 121508719763613) (lf 14027432077) (lf 114248065300118170422165562) (lf 128655075131446)) (node (lf 1941681) (lf 122610110881991) (lf 3195179) (lf 1941681)))) (node (node (node (lf 1105927) (lf 1071952929991475342) (lf 14564384969) (lf 3522875)) (node (lf 3154239495) (lf 11585104750433446281258) (lf 2883672) (lf 3391851)) (node (lf 1261021641035644936) (lf 117661167575174) (lf 65428660183123) (lf 10201096216)) (node (lf 319523) (lf 102158438002440724053245970) (lf 1958111) (lf 15704342595))) (node (node (lf 11208417415) (lf 63225610018867) (lf 12765696388745191374874) (lf 3162439)) (node (lf 7674638256168252850316) (lf 35738222026781) (lf 15235342503) (lf 3539315)) (node (lf 3959644179) (lf 14564270217) (lf 2007157) (lf 128653330300956)) (node (lf 3288670247) (lf 7852433491) (lf 3195149) (lf 138554169589866))) (node (node (lf 5033271307) (lf 4094074931) (lf 999919527894007962) (lf 3359063)) (node (lf 14161207443) (lf 12953559197) (lf 58830516477995) (lf 3342715)) (node (lf 981870491076804746) (lf 128657491845258) (lf 1908953) (lf 117659421818926)) (node (lf 15772115115) (lf 48934106488855) (lf 3473695) (lf 15772115115))) (node (node (lf 1207006483456303114) (lf 12282290327) (lf 121510733455517) (lf 3375457)) (node (lf 3691175955) (lf 696393) (lf 139104127639757) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 68727329366109) (lf 12482797626)) (node (lf 1062952877965000844) (lf 122609976533143) (lf 3359023) (lf 1062952877965000844)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 14564270233) (lf 3375425)) (node (lf 79174434898054) (lf 103916399648939) (lf 16309379299) (lf 3178861)) (node (lf 10805780631) (lf 4899528713) (lf 111830139851395719213367346) (lf 128653061865496)) (node (lf 434211) (lf 118211795902611) (lf 3195139) (lf 14362124374))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 122610379350219) (lf 3162443)) (node (lf 1812111379) (lf 68723570860061) (lf 127558517047462) (lf 3342709)) (node (lf 6107389979) (lf 7181279307) (lf 16980549875) (lf 12214255651)) (node (lf 7046832169) (lf 16443416787) (lf 3424531) (lf 7046832169))) (node (node (lf 2885902347) (lf 1499191) (lf 8389369947) (lf 3539287)) (node (lf 29138736029715) (lf 1135012671898730652) (lf 13355992207901063725098) (lf 3473789)) (node (lf 1286173) (lf 7315628109) (lf 8389615707) (lf 133052584837166)) (node (lf 129204361715851) (lf 65426780905495) (lf 3195173) (lf 129204361715851))) (node (node (lf 13758505101) (lf 1499289) (lf 139103053717661) (lf 3490145)) (node (lf 5838921751) (lf 1745097) (lf 1958123) (lf 117657408552976)) (node (lf 19193348118) (lf 22414934030) (lf 14020088513050675347516) (lf 128655343566906)) (node (lf 1360113478899417126) (lf 972895731106496662) (lf 3522863) (lf 1360113478899417126))))) (node (node (node (node (lf 155655) (lf 97318524477583) (lf 5973401673) (lf 3424567)) (node (lf 139279) (lf 67624059232307) (lf 1135028616763637916) (lf 3309923)) (node (lf 118209782161559) (lf 4899528711) (lf 24696946736) (lf 138548129792016)) (node (lf 106113677893785) (lf 1728595) (lf 139104127525053) (lf 119859653066816))) (node (node (lf 4765048839) (lf 4362477585) (lf 51133398278171) (lf 3547567)) (node (lf 1224988445433233416) (lf 103366643826858) (lf 958565) (lf 3408241)) (node (lf 1946378259) (lf 14564270279) (lf 134706483716275) (lf 100066027552796)) (node (lf 10846892702916925472774) (lf 133605092909203) (lf 3350935) (lf 128657491050586))) (node (node (lf 110510650499207) (lf 133603213631667) (lf 122610245066955) (lf 3408207)) (node (lf 5570256915) (lf 11658900736126696718364) (lf 1621353596925313064) (lf 3309943)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 7986896983) (lf 15704342563)) (node (lf 10994520702000933650442) (lf 14832803989) (lf 3424537) (lf 10994520702000933650442))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 8389369941) (lf 3391835)) (node (lf 116558702747794) (lf 21475369008) (lf 1071986469458493610) (lf 3441023)) (node (lf 86322065875085) (lf 13758980237) (lf 8255266907) (lf 117659958689846)) (node (lf 1941675) (lf 12618104419007622332438) (lf 3162407) (lf 1941675)))) (node (node (node (lf 1204359) (lf 8781442908838841073806) (lf 12691760790363645214744) (lf 3391803)) (node (lf 3154239499) (lf 67623924949019) (lf 23623073880) (lf 3309929)) (node (lf 963870386017198226) (lf 118210990497927) (lf 65428794531923) (lf 100065759117336)) (node (lf 105563922071704) (lf 50033618214931) (lf 139104060407996) (lf 138551351017536))) (node (node (lf 10134610055) (lf 12953460881) (lf 67626072694811) (lf 3260741)) (node (lf 6493974569610265067656) (lf 102816283967642) (lf 15637995687) (lf 3539313)) (node (lf 32437539397651) (lf 15638077641) (lf 134156727894194) (lf 117658213859356)) (node (lf 11745419399) (lf 1089990970819895442) (lf 3547567) (lf 16241279077))) (node (node (lf 1138699) (lf 133053390700723) (lf 999920078253867162) (lf 3539279)) (node (lf 14161191059) (lf 12685107357) (lf 59930565173291) (lf 3187075)) (node (lf 120409073868947) (lf 128657491853515) (lf 16443580633) (lf 102266258800686)) (node (lf 11745452171) (lf 65426915254355) (lf 3359007) (lf 11745452171))) (node (node (lf 13624369291) (lf 11437512780695877238806) (lf 8389369885) (lf 3244381)) (node (lf 3691192343) (lf 614467) (lf 7315742797) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 2072701) (lf 133053121708086)) (node (lf 1548429) (lf 122609976631495) (lf 3244331) (lf 1548429)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 119311441666201) (lf 3277117)) (node (lf 385039) (lf 11585104750433446281242) (lf 1859683) (lf 3457387)) (node (lf 1261056275853262868) (lf 1646665) (lf 65428660183091) (lf 117657945423896)) (node (lf 352291) (lf 102158438020455122562727954) (lf 1949918) (lf 16241279043))) (node (node (lf 13355901063) (lf 63225878454323) (lf 12765696388745191309338) (lf 3211591)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 16040648871) (lf 3195253)) (node (lf 6107127827) (lf 15638012041) (lf 68727329415221) (lf 133051376877596)) (node (lf 2751782921) (lf 6241853525) (lf 3326221) (lf 138554706460786))) (node (node (lf 1812062219) (lf 7852171315) (lf 1810525) (lf 3424599)) (node (lf 12013756563) (lf 16980123837) (lf 67627146371115) (lf 3375485)) (node (lf 981886983818403986) (lf 1679437) (lf 16376463576) (lf 119858445107246)) (node (lf 15771984011) (lf 65426915254295) (lf 3490079) (lf 15771984011))) (node (node (lf 10537246859) (lf 100617260679318) (lf 139103053766861) (lf 3408225)) (node (lf 5838659603) (lf 696397) (lf 16980484331) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 5033746447) (lf 68727329235005) (lf 117660227125306)) (node (lf 1433647) (lf 999917878962176198) (lf 3408175) (lf 1433647)))) (node (node (node (lf 2617368583) (lf 4362477615) (lf 977398781112287384) (lf 3408193)) (node (lf 95667176464522) (lf 103916399648923) (lf 16242262243) (lf 3244397)) (node (lf 10805780629) (lf 7047159881) (lf 111830139851395719213236274) (lf 133051108442136)) (node (lf 1315106070263562274) (lf 133605361361107) (lf 3227907) (lf 128657222615126))) (node (node (lf 40133852209159) (lf 63225878437907) (lf 122610379350171) (lf 3195211)) (node (lf 1812127763) (lf 35738221977629) (lf 130857454583974) (lf 3162487)) (node (lf 50031738707987) (lf 7181393995) (lf 16443662549) (lf 12482723875)) (node (lf 1400875) (lf 14295916693) (lf 3178773) (lf 1400875))) (node (node (lf 5033385995) (lf 30239992635415) (lf 6241869853) (lf 3178841)) (node (lf 29139004497941) (lf 1581121) (lf 13355992207350703931434) (lf 3539325)) (node (lf 33537051025429) (lf 6241755149) (lf 8389615675) (lf 138550143057966)) (node (lf 129205167022219) (lf 12618104419557713788998) (lf 3227941) (lf 129205167022219))) (node (node (lf 13758603405) (lf 1581209) (lf 139103053652125) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 1745101) (lf 16040943791) (lf 119856431841296)) (node (lf 19193348110) (lf 183623408467982) (lf 14020088513050675216444) (lf 133053390143546)) (node (lf 1360113478899417102) (lf 999917878962077846) (lf 3162419) (lf 1360113478899417102))))) (node (node (node (node (lf 548871) (lf 96218744414351) (lf 5973401625) (lf 3506487)) (node (lf 3154255887) (lf 33539064422427) (lf 1135028616360984732) (lf 3342691)) (node (lf 118209782145171) (lf 5839052807) (lf 24696913968) (lf 85772107743256)) (node (lf 106113677893777) (lf 47834460741651) (lf 139104597410012) (lf 12885729344))) (node (node (lf 9597689991) (lf 12953460911) (lf 51133398212635) (lf 3178821)) (node (lf 1225005488064806924) (lf 103366643826842) (lf 15638225095) (lf 3457393)) (node (lf 1946378251) (lf 15638012103) (lf 134706483585203) (lf 102265050841116)) (node (lf 10846928731713944436742) (lf 133605361344659) (lf 3449251) (lf 133055537627226))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 122610245066907) (lf 3440975)) (node (lf 82814444134824463330082835) (lf 12953559227) (lf 1908937) (lf 3342711)) (node (lf 102814874558603) (lf 129207314784459) (lf 7986896951) (lf 16241279011)) (node (lf 10994736874783047434250) (lf 16443416725) (lf 3522841) (lf 10994736874783047434250))) (node (node (lf 11476787339) (lf 1396180759362289702) (lf 6241820701) (lf 3473755)) (node (lf 1237015) (lf 12953460897) (lf 1071985919098699946) (lf 3473791)) (node (lf 121506572230805) (lf 14832771277) (lf 8255266875) (lf 119858981978166)) (node (lf 1548465) (lf 122610110882003) (lf 3211559) (lf 1548465)))) (node (node (node (lf 1204363) (lf 1071953480082866318) (lf 14564384981) (lf 3473723)) (node (lf 3154239495) (lf 67623924883483) (lf 23623073880) (lf 3342697)) (node (lf 963870386017198214) (lf 13490512007) (lf 65428794531891) (lf 102264782405656)) (node (lf 105563922071696) (lf 63228026183699) (lf 1007735) (lf 14362001475))) (node (node (lf 11208351879) (lf 1466419) (lf 67626072629275) (lf 3293509)) (node (lf 7674566190327676371080) (lf 1548349) (lf 16040878279) (lf 3391859)) (node (lf 32437539397643) (lf 14027399305) (lf 134156727763122) (lf 119857237147676)) (node (lf 12282290311) (lf 5973385299) (lf 3383707) (lf 16912449637))) (node (node (lf 1812045835) (lf 133053122240658) (lf 999920078253801626) (lf 3277139)) (node (lf 10403111059) (lf 16980091067) (lf 67627280851019) (lf 3219847)) (node (lf 120409073868939) (lf 119860459298954) (lf 2007273) (lf 105564793733166)) (node (lf 15772016811) (lf 48934106587159) (lf 3408159) (lf 15772016811))) (node (node (lf 13624500363) (lf 12282388647) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 5838675991) (lf 680003) (lf 8389501005) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 68727732019293) (lf 138550679928886)) (node (lf 1941693) (lf 122609976631447) (lf 3309867) (lf 1941693)))) (node (node (node (lf 2617319431) (lf 35737416622121) (lf 14564384921) (lf 3326269)) (node (lf 96216999387275) (lf 11585104750433446215706) (lf 13060772240729089523746) (lf 3506539)) (node (lf 1261056275853262856) (lf 5973286983) (lf 65428660052019) (lf 119856968712216)) (node (lf 417827) (lf 120410953392339) (lf 3162371) (lf 16912449603))) (node (node (lf 13356032135) (lf 32439284424723) (lf 12765696388194831515674) (lf 3342663)) (node (lf 7674638256168252833928) (lf 33539064504349) (lf 130857454813382) (lf 3277173)) (node (lf 3959644171) (lf 1663051) (lf 13724904574675183108148) (lf 138548935098396)) (node (lf 7046766631) (lf 14564368595) (lf 3457297) (lf 7046766631))) (node (node (lf 2885804043) (lf 4094074901) (lf 6241869909) (lf 3473751)) (node (lf 14161240211) (lf 139101174472861) (lf 13355992207901063921738) (lf 3391869)) (node (lf 981886983818403978) (lf 6241755211) (lf 8389615731) (lf 11677769774)) (node (lf 102816082649227) (lf 65426781003847) (lf 3522847) (lf 102816082649227))) (node (node (lf 10537279629) (lf 12953510041) (lf 121510733389981) (lf 3440993)) (node (lf 3691175943) (lf 11953940565911115726914) (lf 15906726093) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 22414966854) (lf 68726792364093) (lf 119859250413626)) (node (lf 26941189349415) (lf 8191327264458147414166) (lf 3457327) (lf 26941189349415)))) (node (node (node (lf 4764852231) (lf 3288719377) (lf 1794139) (lf 3473729)) (node (lf 95667176464518) (lf 103916399583387) (lf 827491) (lf 3309933)) (node (lf 14563942553) (lf 5973286921) (lf 111830139842387969061830706) (lf 138548666662936)) (node (lf 1368103) (lf 133604958691475) (lf 3260675) (lf 133055269191766))) (node (node (lf 22541666230281) (lf 92487031301390908245950482) (lf 121510733439179) (lf 3244363)) (node (lf 3422740499) (lf 68723839311925) (lf 130857051930790) (lf 3211639)) (node (lf 50031738707979) (lf 6107521035) (lf 139104664576213) (lf 12885426211)) (node (lf 32438747488267) (lf 14832836821) (lf 3211543) (lf 32438747488267))) (node (node (lf 5033517067) (lf 65424633258023) (lf 68725718605909) (lf 3211609)) (node (lf 10182981059645553156114) (lf 175926223011888) (lf 130307900334251) (lf 3359103)) (node (lf 51131384569877) (lf 14027432139) (lf 8255332459) (lf 102266795671606)) (node (lf 1450155) (lf 12617969311018801217558) (lf 3260709) (lf 1450155))) (node (node (lf 1171471) (lf 12886392984) (lf 1135028616763703500) (lf 3539297)) (node (lf 118207768879251) (lf 14228750536) (lf 1958063) (lf 9664503824)) (node (lf 19193315342) (lf 14027423944) (lf 14020088513050138345532) (lf 138550948364346)) (node (lf 1360113478899384334) (lf 999917328870719638) (lf 3309875) (lf 1360113478899384334))))) (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 5973385241) (lf 3522871)) (node (lf 3154239499) (lf 67624059232299) (lf 14967070935) (lf 3178857)) (node (lf 118209782145159) (lf 12027664485213765386246) (lf 1990771) (lf 10200834072)) (node (lf 106113677861009) (lf 63228026200147) (lf 139104597409980) (lf 128655746220096))) (node (node (lf 11208302727) (lf 11879702673) (lf 67626206978075) (lf 3195205)) (node (lf 1225005488064806920) (lf 103366643761306) (lf 15638225063) (lf 3482023)) (node (lf 3959660571) (lf 13490512009) (lf 133605898215603) (lf 105563585773596)) (node (lf 100617059360903) (lf 981902380739747986) (lf 3482023) (lf 138553095848026))) (node (node (lf 109960827576454) (lf 133603213598867) (lf 122610245001371) (lf 3457359)) (node (lf 10403094675) (lf 106115557187741) (lf 1925227) (lf 3449251)) (node (lf 120407060603019) (lf 120410282221707) (lf 7986667575) (lf 16912449571)) (node (lf 10994736881380117200906) (lf 1761367) (lf 3244315) (lf 10994736881380117200906))) (node (node (lf 13624270987) (lf 1396180759362289686) (lf 8389369933) (lf 3490139)) (node (lf 1677910035) (lf 106115489988768) (lf 1941613) (lf 3506559)) (node (lf 121506572230797) (lf 15906513101) (lf 8255135803) (lf 12214640694)) (node (lf 1450125) (lf 119311441748167) (lf 3326247) (lf 1450125)))) (node (node (node (lf 9799024774) (lf 1071953480082833550) (lf 119311441764505) (lf 3506491)) (node (lf 122887) (lf 11584825526706189451290) (lf 2883676) (lf 3359083)) (node (lf 1253401) (lf 14430036103) (lf 64329148424243) (lf 105563317338136)) (node (lf 105563922038928) (lf 102157552558725185994768402) (lf 25636585590) (lf 14630469699))) (node (node (lf 13355835527) (lf 32439284441139) (lf 12765696388745191374922) (lf 3342661)) (node (lf 7674638247921714299016) (lf 35738222026805) (lf 16040878247) (lf 3424627)) (node (lf 50031738724379) (lf 15638143177) (lf 133605831098546) (lf 10469810204)) (node (lf 100067236438150) (lf 6241820755) (lf 3178761) (lf 133056611369066))) (node (node (lf 2885787659) (lf 133053390676114) (lf 990912328639266970) (lf 3342675)) (node (lf 12013723795) (lf 139100906021021) (lf 59930564976683) (lf 3309947)) (node (lf 837755303000948874) (lf 128656552321162) (lf 2007257) (lf 11677491246)) (node (lf 12550758539) (lf 65426915254343) (lf 3440927) (lf 12550758539))) (node (node (lf 7453250302387237781643) (lf 12282388631) (lf 139103053766869) (lf 3318163)) (node (lf 47832447000599) (lf 811075) (lf 13429788191944845590604) (lf 9663963152)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 68727731888189) (lf 105565599039546)) (node (lf 1941645) (lf 118211661586583) (lf 3326251) (lf 1941645)))) (node (node (node (lf 4764803079) (lf 3288719401) (lf 14564368537) (lf 3350935)) (node (lf 96216999387271) (lf 11585104749883086422042) (lf 13060808269526108487714) (lf 3539307)) (node (lf 10268893333) (lf 7047028807) (lf 111830139851395719213367378) (lf 10201374744)) (node (lf 811043) (lf 133605092925651) (lf 3187075) (lf 119861129461846))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 122610379350227) (lf 3424585)) (node (lf 1204243) (lf 68723570860085) (lf 130857454813350) (lf 3309941)) (node (lf 6107127819) (lf 6107537483) (lf 13724936101521842143284) (lf 11677319203)) (node (lf 3288670217) (lf 14832804051) (lf 3522833) (lf 3288670217))) (node (node (lf 5033287691) (lf 7852236853) (lf 6241869901) (lf 3490135)) (node (lf 14161436819) (lf 16980091037) (lf 13355992207901063921706) (lf 3416479)) (node (lf 981886983751221386) (lf 7315497035) (lf 8389615723) (lf 128654538260526)) (node (lf 129205167055019) (lf 65426781003799) (lf 3178789) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 1581239) (lf 139103053766813) (lf 3473761)) (node (lf 5838659591) (lf 1679561) (lf 16980484301) (lf 105562780467216)) (node (lf 1812127759) (lf 22414966798) (lf 14020088513050675347548) (lf 12483076154)) (node (lf 26941189316623) (lf 999917878962176150) (lf 3506479) (lf 26941189316623)))) (node (node (node (lf 2617434119) (lf 35737416572945) (lf 51133398278219) (lf 3506497)) (node (lf 95667109314694) (lf 102816351084699) (lf 860261) (lf 3285391)) (node (lf 7969714099905612644488) (lf 7047028745) (lf 111830139851395168316571698) (lf 10469269532)) (node (lf 30239724216359) (lf 133605361377491) (lf 3293443) (lf 138552827412566))) (node (node (lf 9740205152083657170950) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3342667)) (node (lf 5570224147) (lf 68723839311901) (lf 1908841) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 7181262859) (lf 16980549845) (lf 14362001443)) (node (lf 58827831894059) (lf 16443449557) (lf 3277079) (lf 58827831894059))) (node (node (lf 9597722763) (lf 65424633258007) (lf 68725718605901) (lf 3277145)) (node (lf 86321931657363) (lf 21475369020) (lf 1071986469458690250) (lf 3383707)) (node (lf 10478164998020038606860) (lf 14832738507) (lf 8255332443) (lf 105565330604086)) (node (lf 1548459) (lf 12618104419557713788950) (lf 3309861) (lf 1548459))) (node (node (lf 1140973575) (lf 1531963) (lf 995415378645057692) (lf 3162467)) (node (lf 100615582834823) (lf 1630279) (lf 24696946792) (lf 128652524994576)) (node (lf 157231907782670) (lf 14027423888) (lf 14020088509751603462204) (lf 12885450816)) (node (lf 1360112928808026126) (lf 1777753) (lf 3359031) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d323dac4a109dd 0x1bda3dbc21d0446 0x1ede3db86f10436 0x7ea3dcc32905f9) (w 0x1b7c2e547bb8102 0x5e43dfc6190f7b 0x1f0e36f86188f83 0xb8c310c5ab0c41)) (q (w 0xb8c2d4861e8f8b 0x126425a47c78ba6 0x104e20982fc8f93 0x19d23e5c6df0be1) (w 0x1ef433847cd8d8e 0x163a3e8c17d0f9f 0x1b723e9c5ad0dba 0x1f562c786710dbe))) (q (q (w 0x1b7c30447d78922 0x1f663e185f08c13 0x1b743edc6df0d41 0x1f7e1b882fc8fbb) (w 0x1a6a3f0c5ab0ba9 0xbd427786290d7e 0x1a6e0eb821089df 0x4843f1c1bb054d)) (q (w 0x172c2f8817b03f6 0x1f2c35045cb8b5a 0x1f9e09082a68fcb 0x163a3f4c21b05c5) (w 0x16ac37447eb8dce 0x17423f6c5d50b1e 0xfea3f7c5f50d4e 0x15943ba47f18202)))) (q (q (q (w 0x4e40bd47f38ac6 0x1fde0df81fa8feb 0x17ea3fcc247001d 0x66c11e85d70d96) (w 0x17ee15982dc847b 0x5ea013c0270091 0x3ac0be47fb8fde 0x77c0f185868ffb)) (q (w 0x200630486188fff 0x200e15982df0522 0x14b2402c1a9096d 0x1efc0be48078a72) (w 0x19ca405c2e11013 0x19e2406c6d50dae 0x204630f880f8cf6 0x1a9c3234813891e))) (q (q (w 0x192633d8648902b 0x169430148178bee 0x206e3e7848e9033 0x207636a86d70c35) (w 0x50c40fc147001d 0x208e36f86609043 0x15643be48258ce2 0x16a430748278eea)) (q (w 0x182e36b860a9053 0x20a4333482b8b9a 0x20b641087749053 0x20be0a08145001d) (w 0x208c369482d905a 0x20ce40982e09063 0x178417a85a30c5d 0x1b8e371858e906b))))) (q (q (q (q (w 0x822209c40f0825 0xe7c1f948378352 0x17d62d385f49073 0x7f241dc61d03fa) (w 0x54a2f8c5ad0be2 0x17fa0a9c155001a 0x8b414941558dbe 0x9a42d486048bff)) (q (w 0x1b1c329483d8ba6 0xf84420c5cf107f 0x194636f86509087 0x1aaa422c8190b9d) (w 0x1d7a423c5050b56 0x17e2424c7810a8e 0x20fc322484b8b56 0x213e0e5820c909b))) (q (q (w 0xb4c428c22505cd 0x21562a3876c90a7 0xbf242bc1a904e5 0x1944338485988e6) (w 0x217636b86d490b7 0x15ea2d4c5a90ba5 0x189417a485f8aaa 0x66c2d185e090c3)) (q (w 0x178603182108b47 0xa8c069826d001e 0xa92431c1c9054e 0x1a415148658592) (w 0x1f2c3384867854a 0x21ae40882e090d3 0x138a436c3a107ed 0x150c3c4486f83ae)))) (q (q (q (w 0x14e429548718f02 0x21d624c84e090e7 0x83a43bc83b05c1 0x1b7c32048798352) (w 0x198a43ec67110f7 0x1264297487f8dae 0x220e29c85529103 0xde4442c8150ba1)) (q (w 0x5f2444c17d110f 0x159c3d148439086 0x12ea3f9c7f30ef2 0x842445c1a909fa) (w 0xac439a488d8352 0x1f0c36e488f8566 0x1dea3e1c58f05c2 0x1d6a448c7330562))) (q (q (w 0x5f2449c721057e 0x178415348958f8e 0x8322f0c59103aa 0x1fbc0be489783aa) (w 0xb5c0b9489983fa 0xe641fb489b88f6 0x19ec3734399881e 0x1fb40be440f8ba6)) (q (w 0x1b9e2d386a48ba7 0x227603584e30935 0x227e0ef81ed09c5 0xa52450c6df0d1d) (w 0xb8a451c2b9037e 0x20ec17148a58432 0x1abe36386ae914f 0xa92454c7db0d1d)))))) (q (q (q (q (q (w 0x207416f48ab8482 0xfd620983f4915b 0x180635686d70c01 0xa4a457c22d0545) (w 0x1652458c2df1002 0x1c2eb88b38d96 0x22de0e088b58336 0x7fa356c6d70d59)) (q (w 0x1f6417048b9837e 0x165400348bb83f6 0x1a3c26b45958b2e 0x217435145978b5a) (w 0x1a8e29885788d1f 0xa5245ec2ad05bd 0x16ac30848019002 0x184630486d28b57))) (q (q (w 0x22fe032806709c9 0x1414320c7db0c81 0x1a942d3861c8fb7 0x14c415685888b4f) (w 0x230611b851e8d4b 0x112442cc46f10b1 0x23160a5844a9187 0x832463c6a70d25)) (q (w 0xa4a464c1df03ca 0x1b5c34848cb846e 0x2336273858a8d23 0x16ac14848cf855a) (w 0x1f963f281fa91a3 0x16962d2860304c9 0x1622301c6cb0c71 0x14fc2c446398592)))) (q (q (q (w 0x2356274857c91a7 0x140a46bc39f08a1 0xae439348d989d2 0x23761de82fc91b7) (w 0x1dba46fc5310aa5 0x15042a948e1837e 0x239625f88de91c7 0x140a473c8c709b1)) (q (w 0x211c2fc48e98fca 0x16b4369857c8bf3 0x1c45986248b5b 0x8d445a462585ea) (w 0x90c1394847845e 0x23ae12182aa9167 0x66a476c2c5054d 0x13e43cd4835906a))) (q (q (w 0x23c6156858a91df 0x120a435c86b0919 0x1aa2240c48105f6 0xe7c1fb44838cf6) (w 0x1fc620987f091e7 0x112c47ac3c10a51 0x101424648f78736 0xff419183f691f3)) (q (w 0x1d2404086f291f7 0x21d627c887491fb 0x16340bc884107bd 0x23fe3e7848c9083) (w 0xd7c225490182f2 0x3b40bc490388a2 0x241e36b85cc920b 0x1b823eac7d50919))))) (q (q (q (q (w 0x24262c7842f10fe 0xcf4312490b88b2 0x7b42c2490d866e 0x1124035834e921f) (w 0x21140be49118896 0xafc16f491384ce 0x10bc2d68660922b 0xddc43e848a8b5b)) (q (w 0x155c27484d48cc3 0xa41938048922f 0x246642d8490864f 0x4e40bc491b87c2) (w 0x247e1e9848c923b 0x198a490c2b30ed9 0x10cc48e8663920e 0x4a421949078272))) (q (q (w 0x1992491c5630676 0x1242332c6930d4e 0x24960bd86938f9e 0x49c0bc49278106) (w 0xbf41ca834c9253 0x2c401280489257 0x11642194025816a 0x2094246492d8ab2)) (q (w 0x5ea498c431125f 0x103e049858f081e 0x19e2499c4f109bd 0x90c29544838906) (w 0x24d643e83748cf3 0x211413349378922 0xfe249cc179108b 0x1f34246493b881a)))) (q (q (q (w 0x1a4c0bc46538ca6 0x24f6339848c8f9b 0x1f5249fc6e10b1d 0x14ec294494188d6) (w 0x251616787209287 0x1b824a3c4590fa9 0x163c370c6d50dae 0x18be31782f49293)) (q (w 0x250a4a5c12102f1 0x15644a3494d8932 0xb7c40e857c928f 0x25463a5894f8566) (w 0x195a4a9c671091d 0x16ac37446578cf6 0x255e2c7829712ab 0x24524acc7cf02f1))) (q (q (w 0x181a4adc67d0c42 0x99c37486078c46 0xcc1fb495d8b1e 0x1b842bc495f87e6) (w 0x120c24546e18b1e 0x13fa4b1c4ff12c3 0x5ea4b2c3750c82 0xbf23e7c48f0f9e)) (q (w 0x25a64a6896789ea 0x1c224b5c825091d 0x3e40bc496d84f2 0x1f763ee858e92df) (w 0x25c633a883f07bd 0x259a4b9c4f90b25 0x12fc4b149758772 0x1d324bbc3eb096a))))))) (q (q (q (q (q (q (w 0x14ac13b824312a2 0x151c3a489670772 0x139c22c89770ea2 0x163427c849912d2) (w 0x259e1cd896692a3 0x243c2c4497792d2 0x14e417e83b712f3 0x25b43a4497b89e2)) (q (w 0xe5c3a88547080a 0x1d6c4a884f505fa 0x25cc4bb875312f6 0x1b5c49e495192d2) (w 0x18a417a46d58daa 0x24f64ba89688c53 0xcd44b6c92f085d 0x12641c181e309ca))) (q (q (w 0x1d6c22c855909f2 0x99a4bac96912f6 0x25f63a4897781f2 0x19ec384860504f2) (w 0x10bc3a88667080a 0x139417e8335072e 0x14ac11681e309ea 0xe0c22c8975127a)) (q (w 0x15644a884f90932 0x24f64b4897b0eb6 0x25a449e89670ea5 0x13fc3478576927b) (w 0x12dc01a83108d1f 0x4e43a54951896a 0x25a629c858492cf 0x254a4bac139052d)))) (q (q (q (w 0x1b762c786dd0dbe 0x10ca36fc4590ab2 0x194c1f0497b8272 0x18b631682f48ca7) (w 0x188c07285d502f9 0x25fe43e848e8bab 0x260e041898186ee 0x4e409489450e95)) (q (w 0x199e33d8666928b 0x163a33dc14d08a1 0xb4c3a6495592aa 0x261e2378584930b) (w 0xd324adc95b0919 0x262627084df00da 0x1d6a4aac9550525 0x262e22984590b0a))) (q (q (w 0xa924c6c33509bd 0x9140d7498f858e 0x12d425b8035001e 0x14bc03685290a9a) (w 0x24f424c84df10ea 0x20c0bd499189f2 0x191c17f83789327 0x1b9407286a707f6)) (q (w 0x5ea323c58f0ba6 0x38a4cac083110e 0x121c46b40e38192 0x265e16d87b691af) (w 0xc1a0e2c1930389 0xbac1a1430785d2 0x71e0c981c68687 0x14da261c49f0985))))) (q (q (q (q (w 0x128c29a45378946 0x8fe0ca823e8a6b 0xe3a1c9c2ed0725 0xbb41c8438f85da) (w 0x70e0c981c28723 0x68a0d2c1910349 0x65c24b41a38322 0x12560cb8494892f)) (q (w 0x226a1ccc0fd0731 0x65411e489b80f6 0x228e2ad88a2847b 0x241a485c5591215) (w 0x64c45b49078ace 0x2436175890c916f 0x1a2d6c5590b59 0x1684003459f8b3e))) (q (q (w 0x16662cc80068b43 0x1a2cdc59b000d 0x16e406240078b3a 0x16762eb819a818b) (w 0x66a2dcc5d90335 0x17740cd45d78bb6 0x66e2ef819a8bb3 0xbd22edc62705e9)) (q (w 0x18dc19042f58c56 0x177636085488643 0x15222efc6bd0a91 0x1b142a446278d86) (w 0x152635d85488c57 0x15a231bc6cf0ad1 0x1b242b446bb8da2 0x1af6374858e8ad3)))) (q (q (q (w 0x17222c7c6e50b1d 0x1b1c2e145c98dae 0x31636380c48b87 0x16d2190c6c70641) (w 0x188c2db45b58d4e 0x171631185c48b6f 0x18c2311c6cb0cfd 0x1b2c2f146318d96)) (q (w 0x152636585488bc7 0x1a022b4c6cb0ad1 0x1b342d8467f8d9a 0x17a636685e88b63) (w 0x1aca31dc6cd0c75 0x1b342cc46818d9a 0x16e636685b88b33 0x166a2edc6cd0bb5))) (q (q (w 0x1afc2eb459b8d7e 0x18a635f86288baf 0x1762003c69f000d 0x1a7c17a45d98d3e) (w 0x167e337859e85eb 0x16ca316c66f0c59 0x185c2f345b38c2e 0x17be30b85ee8bcf)) (q (w 0x168230ac6170c29 0xbbc24b45a18c2e 0x12561778494892f 0x125224bc49d092d) (w 0x156c4014495893a 0x19be034889c8c2f 0xdea34fc55b129d 0x205421a83e302ee)))))) (q (q (q (q (q (w 0x1b8c2c7887f107e 0x21fc32146a7927e 0x1afe3f0891c8d67 0xb7a360c26f0491) (w 0x77c15246c38562 0x1b1e06a86c58556 0x140a364c7d30c31 0xa1426c46cb8fba)) (q (w 0x1b3e2d385028d9b 0x99a2fec59f0bf9 0x4a44b746d18c0e 0x1b961db88f48daf) (w 0x1ba629583b90a5d 0xdec401c88502f5 0x23d6463858e913b 0x16824a7c1ed0b11))) (q (q (w 0x26660be80f701e6 0x4bc2be88310865 0x18924cdc2b908c2 0xb9a4cec3050602) (w 0x169c170499f85a2 0x118449149a18566 0x269637385029347 0x1a124d3c0d7074d)) (q (w 0x15f24d4c4970b42 0x1b3c17049ab855a 0x26b636482e28d9f 0x8b44d7c3830a59) (w 0x12fc0ce84ba9363 0x200e40183769367 0xb242c549b58106 0x1b2e27486ca936f)))) (q (q (q (w 0x1c8415981490e95 0x112a4dcc91505be 0xff24ddc1210706 0x16a40bc49bd861e) (w 0xe3448649bf8fd6 0x270e31082de9383 0x16b24e2c6d30af5 0xb7a2d6c4e90676)) (q (w 0x198c21849c78d92 0x272e27384de9393 0x24e24e6c3b90b11 0xb3c2c44939846e) (w 0x274607283fa939f 0x13fa4e9c0ef07bd 0x275e2c289d589ce 0x1a2a4ecc02d001d))) (q (q (w 0x33400749db8c5a 0x277e1fb895f13bb 0x112c066806b001d 0x27861fb895f0892) (w 0x13a427f49e3872a 0x14fc279858493cb 0x27a629f897893cf 0xcd44f5c1210899)) (q (w 0x27be29f858493db 0xfda4f8c3350891 0x169c28249f38706 0x118421849f585c6) (w 0x31c07049f78252 0xdda4fcc17502e2 0xcec48449fb80fa 0x27f6407848a9213))))) (q (q (q (q (w 0xddc1ba801d060d 0x742d0863493ff 0xddc4ff838d00a6 0x157c217843306ea) (w 0x11e423d82fc9403 0x1c84502c58b1407 0x10ba4a2c129128a 0x13e41c184df066a)) (q (w 0x10ca503c9910932 0x19c44118a09928a 0x13a42bb4a0b8916 0xbfc1c183f2941b) (w 0xfcc06883aa941f 0x23c2d04a1187f6 0x28561c184309427 0x1f2250bc3090969))) (q (q (w 0x30c4d447c989f2 0x10bc26a8053003a 0x22841ba83770866 0x122c338887b1046) (w 0xbc44ff49a98676 0x166432686330722 0x14c00e80c3000e 0xdd41bb8433085e)) (q (w 0x122c338887b1046 0x286624c84de93ff 0xe5c2944a1b89f2 0xd541ba4a1d8a7a) (w 0x15c00c85a0943f 0xe4a510c37906ea 0x288e1ed83e1017e 0x2fc1c98a210c9d)))) (q (q (q (w 0xc04512c3db07c2 0x264418982f4944f 0xf6c51183830c9a 0x288e3ac874f0eaa) (w 0x28a617e839b1321 0x19ae314866b08d9 0x112422683a1103d 0x15c1a1481f890e)) (q (w 0x26f2515c37906ea 0xe840074a2d820e 0x28c60008306945f 0x28ce1ac835509a9) (w 0x2786243839f13c1 0x28a251ac5a30d19 0x51c2424a37868a 0x1b542bd4a3991ae))) (q (q (w 0x1f2419783f29477 0x28e251ec9910612 0x26441a482f705f2 0x21644f84a39873e) (w 0xfcc17f830906ea 0x137425a4a3f890e 0x160c27f82a7097e 0xcd41bb44dd89ce)) (q (w 0x290e0f184e49483 0x13e4522c4991432 0x6b418684bc948f 0x13e424c8245001e) (w 0x12f419284b69493 0x293616482a69497 0x12324b8c9710919 0xd7c4c44a4f88d6)))))))) (q (q (q (q (q (q (q (w 0xfea50cc4991432 0x9341554a51861e 0x224234862494a7 0x206c0bc4a5582f6) (w 0x29660a282a694af 0x3541d441db83b6 0xbfc25a4a5b889a 0x12fc25a4a5d897e)) (q (w 0x29862498a5c94bf 0x28ce5198a1f09fe 0x1b1a531c2b30f85 0x74415346c781ae) (w 0x299e27684fe94cb 0x29a617c83091421 0x1132535c3350899 0x3406a8a6d869e))) (q (q (w 0x5e2537c9110752 0x22445a49c99392 0xaec11080e701d2 0xb7c171817902f6) (w 0x130a538c6210fc2 0xbe44714a738372 0x11d423882fc94eb 0x290e52184de94ef)) (q (w 0x28ac53cc60310c1 0x29f618583fa94f7 0x119c4edc9db0985 0x12440dc831b08c6) (w 0x203c27f8503091e 0x29fe2c787eb0dce 0xae4247880d0af9 0xd40d7480d88d6)))) (q (q (q (w 0x9ca540c4b7096a 0xffc2484a83849e 0x203453b8720950b 0xcfc26181c30626) (w 0x245c26b868d0bd6 0x14cc28485a30bae 0x13fc28185770372 0x228439b875509d2)) (q (w 0x217433b86e70ce2 0x1a36229848f0ce6 0x2a1e184841107f5 0x203c544c453091d) (w 0x103417e4a8b8fd6 0xf2428b4a8d8822 0x188c30184951456 0x1004201857110c2))) (q (q (w 0x203c2768491091e 0x1fac53f86af102a 0x15c62a186e30b1e 0x294250bc4c5142d) (w 0x10042454a8f820e 0x1d542b84a9188c6 0x1d443ad84c70e9e 0x1d643a98973090e)) (q (w 0x12d419189508ae3 0x106420b82fc9527 0x2a5e4078490952b 0x1ee254cc3c111c5) (w 0x238a3dcc3bd06ca 0x49c14a4a9b898a 0x1d442a18a8a953b 0x112254fc973090e))))) (q (q (q (q (w 0xf242484a5b94b6 0x12d429884930a2e 0xbf417f84c50aa6 0x13e419a834506ea) (w 0x162a550c4870ea2 0x2a84551c4f3113e 0x1abc40a880f12e6 0x1d64371858f0fd6)) (q (w 0x25ca4f3c9e709f2 0x2a862a18751090e 0x1f5a4f3c75913ce 0x279c5508aa587fe) (w 0x2a7c2b887530eb2 0x29fa2b8c7530eb2 0xfca4f3c74f0eaa 0xbf417f8347145e))) (q (q (w 0xcd425f84c512ca 0x121c4f1881f11c6 0x2a8615982de953f 0xc6c4edc1b913b5) (w 0x1c82553c4ff0a06 0x2a3c247846b153e 0x1d4424385450e92 0x1d643ad89e70a86)) (q (w 0x12fc4f188e2953f 0x2a7c33b86e709fe 0x279c2a18751090e 0x112a54fc7590eb6) (w 0x3c1d081438286 0x207e243881f068e 0x2a7e3ad84e9153d 0xbfc1f389f1126d)))) (q (q (q (w 0x1d324f8c48707fe 0x11ac2be889304ee 0x12e40d6881f0e42 0x13fc54684bf13e2) (w 0x1b9c42e87510e92 0x19dc33985430a8a 0x1d3c3aa849114fe 0x2a7c27483ff0eb6)) (q (w 0x1d6c3ab849b0eb2 0x24a253fc5710ea6 0xb341ba874b07a2 0x19ac29f8a5b066a) (w 0x139c27585850b16 0x1d3c3aa84bf09fe 0x100c1d987530ad6 0x23c416f4a9f8ea2))) (q (q (w 0x14fc3a68a6f09ee 0x1d5c54f855304f6 0x1d4420287090ea6 0xf440798a2091e3) (w 0x18bc166874b1252 0x139c275858b0cd6 0x15ac39b874f0eaa 0x28cc4ed4a6f8766)) (q (w 0x164453784ff0a06 0x1d543a8840311e2 0x16a435086190e9e 0x24fc34887eb0c92) (w 0x29fc248848f0766 0x15c43ab87d30ce2 0x1c8454e874a91e3 0x145c26582d7059a)))))) (q (q (q (q (q (w 0x16142c58531055a 0x132e25f84ff09ce 0x12e40188271035d 0xc6c52a427187f6) (w 0x13fc39082390242 0x132440f8749089a 0xdd417e8273066a 0xc3c18484b307de)) (q (w 0x146c116827105fe 0x154c2c985310a2e 0x28fc04783830996 0x23c424389e30c8e) (w 0x1d54248848f0766 0x1a8433887370e9e 0x1fac32485a90fa6 0x24fc30586e30d5e))) (q (q (w 0x15c43ab849b14fe 0x277a265c7590ea6 0x121c224844b068e 0x8cc11d88b48c8f) (w 0xde4264808f0a3a 0x124055451d86ea 0xbfc1fd81030316 0x270c32586b10a3a)) (q (w 0x1d343db874b0442 0xab416981eb059a 0x84c2c2858b0a62 0x1d5427f850509ce) (w 0x164a081c7370e9e 0x24a407283fb0952 0x534355874b0fc2 0xd1c22680630206)))) (q (q (q (w 0xe0c1d0800f0096 0xbf440f87210c8e 0x2a3c4f184bf098a 0xb341274103890e) (w 0xe841f7858b04e6 0x12cc17e864709ee 0x40c2c982710612 0x1d443a4848713c6)) (q (w 0x1d6426585430a8a 0x29fc2b8849b0eae 0x152c4eb41038ea6 0x270c3a644a9897e) (w 0x13dc2c582ad05a6 0x1f4c2a18751151a 0x40c542867d0ce2 0x279a081c75914fe))) (q (q (w 0x1d5c3ac868d09d2 0xc2413844b38eb6 0x121c54684c50997 0x11cc54585430ea2) (w 0x126c08184b310b2 0x40e3a987590ae2 0x162a259c3451265 0x15c6279851d859a)) (q (w 0x10e4323c1d109c5 0x160427c89730d1b 0x15c442c84c50aa6 0xa9c069824c903f) (w 0x1d4a499c2a311e3 0x1d5c2b0874b103e 0x40c2aa875b0aba 0x3b448d481f8eb2))))) (q (q (q (q (w 0x25cc26e868c93af 0x1f84373894b09f2 0x1d4433e867701da 0x1064208848b0e12) (w 0x15c422988590646 0x1d2c3ab881f07fe 0x15542b0855d0eb6 0x40e3a987590206)) (q (w 0xcae17c832b11c5 0x145a26ec5a10c7d 0x272a346c6e30d5e 0x22ac007481f866a) (w 0xc1451083e29157 0x125428f80c1121a 0xe242a1855f0e6e 0xcdc31686830c5e))) (q (q (w 0x10c44a5c74f0eaa 0x192432b86670d5e 0x10043f586e31216 0x150c1c487d50806) (w 0x116426387590abe 0x13fa485c1030eb6 0x19dc373857711ca 0x24ea472c67310ba)) (q (w 0x5e421880e50706 0xab40ed800e9277 0xfe442f8107020a 0x15143a483830a16) (w 0x1d2c1658a649397 0x48409487210272 0x7c249dc4a51276 0x1d2c109807503a2)))) (q (q (q (w 0xacc44982e3132e 0x9dc42f874d055a 0x157c49d85530a62 0x2a6c17e493b8eb6) (w 0x10743ac89891276 0x1d2a49dc5910206 0x4e417f87211396 0x10bc21983750252)) (q (w 0x208c43d84590abe 0x2626339885d0ce2 0x10c4072838307f1 0x7443a549cb82f2) (w 0x137c25289cb0272 0x238c4c4833509c6 0x2394273893b05f6 0x18843f0882310ba))) (q (q (w 0x123c33e86710ce6 0x1d242c884590abe 0x1d6c08186df0a8a 0x25cc48587510eb2) (w 0x24ee16b858a9217 0x116c390898989e6 0x10044a549e388a6 0x1f54218842f0806)) (q (w 0x195c33386af13c6 0xe243f586e30c92 0x1d64081855f0a86 0x1b724a5c90b098e) (w 0x40c48589e30abe 0x29c439049e78eb2 0x1d5417e894508f6 0xab42c587370e9e))))))) (q (q (q (q (q (q (w 0x272a519c62105be 0xc4c1848a010852 0x28cc3a64a3f8abe 0x3ec2a9853f04ee) (w 0x1c26f85bf094a 0x10cc044808f066a 0x25140bc817b1396 0x1cdc3a7838d147e)) (q (w 0x21ec33e87e109f2 0x123c27986711046 0x252c3a889e30abe 0x279c2a287490206) (w 0x1d2a2dfc90b0eb2 0x10bc09c83350c8e 0x208c27985bf0862 0x13e44f1848f0ce2))) (q (q (w 0x242c3ac81030abe 0x242e4d085048b7f 0x13a44a5c8e5091d 0x1d5c3ac855f1343) (w 0x16fc3ad810308b2 0x116c49d87209397 0xc54500493b88a6 0x24ec48487d50712)) (q (w 0x1d3c1ba84ff09ce 0x12fc4e5833b0e6e 0x199c32487d30d42 0x157c2df87570fd6) (w 0x70a4f3c7590206 0xa9c4b34a338272 0x14440dd84350242 0x208c45084d509b2)))) (q (q (q (w 0x157c27384ff0d42 0x162c3ac87570676 0x114c22d872105ae 0x208c5004967897e) (w 0x258c350831510f6 0x259619d896509fe 0x139c500c96b1411 0x150c262896712ca)) (q (w 0x1cdc3a784bf13ce 0x1d5c19d87590abe 0x25964e581030b7e 0x140c27f831713b5) (w 0x1d3c3aa84e706ea 0x115422b893b12cf 0x1f4c3f586a10c92 0x1d5c19d87590abe))) (q (q (w 0x24ee4e581030b7e 0x279e5348591142d 0xbf451fc4f70b15 0x1d4429f82d713ce) (w 0x1c8449d85430aa6 0x10743ac845308b6 0x272c2df849b0206 0x259c504493b92ca)) (q (w 0x1d444f382fd06a6 0x19243338389070e 0x1f4c3f589090d42 0x126c3ac855f083a) (w 0x40c2df87570676 0x25942a9853f1276 0x13dc50049679396 0x150c3a889e705fa))))) (q (q (q (q (w 0x10742a9853f12ce 0xcec24d87590abe 0x272c08185bf0eae 0x27022dfc93b12ca) (w 0x157c3ea493b870e 0x11642df83ff0eb2 0x39408a49658206 0x2706072817892cf)) (q (w 0x259a4e5c5510b7d 0x16541fe88610632 0x14c1c18387071a 0x24b421782ff003a) (w 0x21ec411837506ee 0x122c33e86710b8a 0x157c39b874f0eaa 0x259e2a1875108b2))) (q (q (w 0x217c15681db1155 0x48428587210e96 0x126c0d681290272 0x12d425d892d085e) (w 0x157c4b3859107d2 0x15143a485430ea2 0x217433888230eb2 0xffc22c848b0ce6)) (q (w 0xc0c260832083b7 0x166c31485d70076 0xa5c15b81c50bd6 0xe3428a842910be) (w 0x1d3c3aa850b070e 0xcf419d855f0e6e 0xc0e09c84308077 0xc8619d89730ead)))) (q (q (q (w 0x138c15384e71355 0x1d2c2738646867b 0x157c285803b0aee 0xcec3ab84f9066a) (w 0x1d2c0e8833c8077 0xcf627c81210272 0x1d5c19e803b0861 0x21740ed83350676)) (q (w 0x19cc33a85ab1046 0x272c245867d0ce2 0x2a3420a83530e12 0x11644b285430ea2) (w 0xffc3ac81030abe 0x17b4519403b8b7e 0xe34288859f09b6 0x10cc217801d00a6))) (q (q (w 0x21ec41188a106ea 0x1d3c330848b0ce2 0x1aa20edc55f0e6e 0xe1e27f833d952e) (w 0x208c1fe83830869 0x1f3433882ff01ca 0x13c44a28491126e 0x1d6c1ff81030abe)) (q (w 0x1d442088a8d0076 0x10a62df87590a86 0x1c8416b854f0b11 0xffc0ed845308b6) (w 0x1d6c08184290eae 0x76e2df87590076 0x12a4229836b1415 0xffc24886770dce)))))) (q (q (q (q (q (w 0x10ca214c411151a 0x278c24684a9904a 0x12d424d84f1128a 0x76c2c883e90852) (w 0x1d6c1ff81030abe 0x1d442088a8d0076 0x76e2df87590a86 0x2ba190c1030642)) (q (w 0x74c0f087b9013e 0x9c0d68aa303ba 0x249c37885510976 0x138c19083e9128a) (w 0xcec3ab84f909e2 0x104420a81db066a 0x15143a88749151a 0xffc08187590a86))) (q (q (w 0xee01d875b0b7e 0x1d64081855f1549 0x281a01dc03b0b7e 0x2642081c93d125e) (w 0x13e41918a9307ce 0x281a0e9c7c90932 0x1634262893d12d6 0xfca0edc75b08b2)) (q (w 0x76c01d4321864a 0xc96456857a83b7 0xcd41f3c97f06e9 0x1f2452382ff0853) (w 0x1d6c01d845903b6 0x130651b8a4683b7 0x121c51e4511898a 0xe9429745bf873e)))) (q (q (q (w 0xd240078a490baf 0x12dc4a881ad148e 0x151c3a4849909f2 0x1d4c28885bf0ea2) (w 0x40a0edc03b03b6 0x1634197893d1316 0x40e29c81d307fe 0x131449e8a1912d1)) (q (w 0x40c2a985bf89f2 0x25a2081c539083a 0x1f222f5c93d10b2 0x154a323c323065e) (w 0x17ac3238661898a 0x76c29c81030ea6 0x1d3c4ff41038076 0x13a44b141db8e6e))) (q (q (w 0xec28381da8ceb 0x13a44d441db8b1a 0x1cdc3a7875b08b2 0x1d5c2c6803b0a0e) (w 0x1c82354c3ff0206 0x114c22d858905ae 0x217e40884908de3 0xb543a6893d85be)) (q (w 0x116c2c48721055a 0xcec1e381db08a6 0xec29c83ff0eae 0xdd41ea842e83b7) (w 0x122c338887b1046 0x1d5c19d83ff0b1a 0x40c35481db0ea2 0xec35485390de2))))) (q (q (q (q (w 0x163422c89a083b7 0x120c24743d58eae 0x1d6a390c4ff0d53 0x275450443d587aa) (w 0x19c433b88230dce 0xcec262848f0b1a 0xec29c8553097e 0x14e437883d50eae)) (q (w 0x40c01d81db07aa 0x14d417884c283b7 0x17642dc86b50d12 0x15dc2be81b904ae) (w 0x19cc373885d0a06 0x13a433a848b0cee 0x3ac0bc42f18a0e 0xdac1b0844887ab))) (q (q (w 0x1cdc3aa82f08ceb 0xec1ff87570b1a 0x251623989688d6b 0x2a3433a86b50eb6) (w 0x1ad601d839f090e 0x1cdc3aa83ff05e1 0x1d5c3ad803b0b1a 0x62c05a42f18206)) (q (w 0x1ee40f78331132e 0x16242c3885908ee 0xb8c16f8213055a 0x1d34246867d0c42) (w 0xbc429c827904ee 0x1ad43a885470e92 0xec0ed87530206 0x3941fe42f187fe)))) (q (q (q (w 0x4841ff89f10f9a 0xcc61cf84870896 0x1d2c35ac2b31279 0x14b413b82430e9a) (w 0x51c0b6493d8076 0xffc2a7893c92cb 0xcc43a885470e92 0x76c3a982f108a6)) (q (w 0xcfc0e1493d8076 0xb7c48b84d70566 0x19c424b86211142 0x12442f786830cfa) (w 0x1d34189862f0c5a 0x1d5413c82770836 0xffc2c685070e9e 0x151c3a4846708c6))) (q (q (w 0xbc422983310ea2 0x13a401d81db0ea6 0x24f41da81030eae 0x19d454643318eb6) (w 0x25a249ec39f090e 0x259e29c894f929e 0xec17884530662 0x2784229894a85e3)) (q (w 0x1d5c2c6875b09d2 0x252e20284908663 0xa924c5c2790e12 0xacc3a589a98486) (w 0x188416f89b9055a 0x9dc4c5874d0cfa 0x1d442a387490076 0xcc63ad803b0662))))))))) (q (q (q (q (q (q (q (q (w 0xe7c243832110b1 0x21644a7432193c2 0x14e44c5c553098a 0x1d4c17883311357) (w 0x40e01d810303b6 0xea0edc3ff128e 0x19c424842f183a6 0x1d5c2ab87d68663)) (q (w 0x40c1cf84111322 0xec0ed875307fe 0x130626087529323 0x155c3e986a113c9) (w 0xcbc26087571373 0xec0ed8103097e 0x289c4ed42f185e2 0x1f54548850308ce))) (q (q (w 0x1a8433884e913ca 0x1fac32b86490fa6 0xbc43ab84c18aae 0x1d6c0ed89910ea2) (w 0x141c39b874f0eaa 0x76e1ff81030076 0xec0ed85bf03a5 0xcbc0e942f1883a)) (q (w 0x76c17887530bd6 0x40c3ea41d38076 0x14e437882f187fe 0x1d5c2b1803b03b6) (w 0x24f44a245eb83a6 0x90c4be46f1951a 0x13dc4b4493d845a 0x1c224a2c85905fa)))) (q (q (q (w 0xf7c4a2841901da 0x24f42968383076a 0x19f433886070ca2 0x1bc43a8853907fe) (w 0xbc42b2874b091a 0xec0ed83ff0206 0x17ac3a981d30eae 0xbc6229894e83a7)) (q (w 0xec0ed853903a6 0x76e08186dc83a7 0x17ae3ad84590ab2 0x1f223a5c5110ea5) (w 0x14443ab493d85fe 0x1f4c350875b13ca 0xec2f587530206 0x100c3144511897e))) (q (q (w 0x24f45158a230c7a 0x141c3a78755098e 0x13a455384c0928b 0x1d3c3aa89450eae) (w 0x1f4c35085070e6e 0x40c3f586570c92 0x1d443ad846708c6 0x1d4c0ed845313c2)) (q (w 0x14440e9803b0bd6 0x155c3a5875683b7 0x10a446b44c18eb6 0x28e41f989df05fe) (w 0x10a64f0839f090e 0xbcc1c284dd0685 0x28941ed80570032 0x21ec328837506f2))))) (q (q (q (q (w 0xbce24586530ce2 0xe160e8889f054d 0x1140c080750155 0x9ec3a687b71126) (w 0x154c298857f0426 0x19cc373885d0a06 0x28a4247875b0cee 0x29ec03e835309da)) (q (w 0x1004201875506f2 0x24f417984050e12 0x1d443a787370a0e 0x1d6c2ab87570852) (w 0x17ac0ed84c10ea6 0x25fc01d81d30206 0xbce19a8a46808b 0x10a63ab881506ea))) (q (q (w 0x251443d86a1154d 0x1d5421486551446 0x118c2b685070e9e 0x27843a8893d08ce) (w 0x1d5c3a9804508a6 0x76c260875b0aae 0xec08181d30bd6 0x158c2df8756808b)) (q (w 0x76e29c85530ea6 0x161c15682df1309 0x258c33e84e70c42 0x204c16f44298916) (w 0x1c8226ec2ad0983 0x1d3426e858709ce 0x10a4202870904f6 0x1f4c0ed83210ea2)))) (q (q (q (w 0x154c25f810312a6 0x11401d81d30a72 0xec022853905e2 0x14a44d3852a8077) (w 0x126427c8a16808b 0x147c12985368207 0x10144e941d38a2e 0x94e13c8a8083b7)) (q (w 0xbf2178c9e905f9 0x2662190c85913de 0x1132214c17b024a 0xbe423f44dd94ee) (w 0x15fe11085a28a23 0x5f22dfc12102f5 0x1adc29a45eb81f2 0x10ac0bc45358c5a))) (q (q (w 0xd7c46e442b87be 0x195625f84ba8ca7 0x1142384c3971285 0x19f239bc3a50296) (w 0x6b425d474b8f8a 0x50e1d281428eab 0x14123abc5310a35 0x1d6e24884838906)) (q (w 0xa52449c7f90549 0x3ac48949459052 0x254e2d58294929f 0x161a4b1c0310211) (w 0x6ac107497d83d2 0x1db4167872292ff 0xa9a4c2c45908b6 0x11ac4ad499183aa)))))) (q (q (q (q (q (w 0xafc235886a92b7 0x266633e848e90d7 0x269e22c88130bf5 0x1d724e5c49909c9) (w 0x155c46a49d38ab6 0x276e2d388d891ab 0x7ea4efc33b0ec9 0x4d42d047d98fb2)) (q (w 0xaf416f49e18262 0x27a610a859c93c7 0x167a4bdc56712f5 0xb7a4f7c133026e) (w 0x52415349f1855e 0xb410181ae93ff 0x281e22d89309403 0x28261df83b50a51))) (q (q (w 0xa9a505c097041d 0x12645044a2383ae 0x83c0ee8210944b 0x113406a8448944f) (w 0x210e07688429453 0x139427083610699 0x28de43e83769467 0x267a51cc55b14c5)) (q (w 0xc9c0564a3d8456 0x5c40638174864f 0x2d41998024818f 0x2a4c19782fc8667) (w 0x289624c84f9144a 0x292600787f90bad 0x295615380d30545 0x112a531c12902f5)))) (q (q (q (w 0x2a642a94a6f90b2 0x29ee11b851894e3 0x14c428b860104d1 0x212c0fd46018aa6) (w 0x17e62fc81fc94ff 0x1f9646c81bf0fc9 0x2a2e17e83bd0895 0x14ba400c80105c1)) (q (w 0xe7c2974a918492 0x2a661cf8a90952f 0x17ea545c9031515 0x2a6e11189db93b6) (w 0xbf254ec1af0979 0x258446c4a9f8612 0x161c1b5847e92c3 0xffc2a94aa78b12))) (q (q (w 0x8dc1324aa98a62 0xb401784bc9557 0xfdc1848a8a955b 0x12fc2804a8b87fa) (w 0x2ac616682a4955f 0x19ec1d483b70899 0x11bc4e68a6e9567 0xadc14849cd85f2)) (q (w 0x138c3d14a6f845e 0x13cc1668586956b 0x14ac29480d70492 0xd842724ab78a72) (w 0x265437a4ab989c2 0x2af604985d29577 0x225251bca370921 0x12fc1c34abf8436))))) (q (q (q (q (w 0x110c50d8a9309ce 0x25cc27c83e5008a 0x282650483ff0a52 0x2a4e3b285470f2d) (w 0x1394153806b0699 0xbf41cd84e103da 0x35c12481d11572 0x244a560c5290a56)) (q (w 0x13145604ac381f2 0x282627c8a090aa6 0xacc468c8d10d79 0x167c2f64ac18ab6) (w 0x1e22563c1c3158b 0x2442564c7010452 0x18c4ec4acb8b22 0x29544ecc20d0412))) (q (q (w 0xedc1d54acd854e 0x3fc1394acf887e 0xcec3c14ad1834e 0x2b5606b845095a7) (w 0x12f256bca4b0621 0xbfc25e4ad98932 0x2b76166893295b7 0xf0456fc1e30b15)) (q (w 0x13cc27043c18ffe 0x72446482a695c3 0x116422d873495c7 0x1f7e1c087de95cb) (w 0x125a573c45b0e49 0xdd2574c5a30d0a 0xcec1bb4aeb8676 0x2bbe11386fe95db)))) (q (q (q (w 0x2bc62288903069d 0x12ea579c1a704e5 0x9341524af589f2 0x1cb423587a695ef) (w 0x14e42c34ae595ca 0x2bee25f84b695f3 0x26ba34dc4fb0d35 0x124c26b49af8a62)) (q (w 0xfdc4af810895fb 0x25fe556897e95ff 0xd24580c1470899 0xc7400a803e9607) (w 0xdfc17b8380802b 0x78c0f48208807f 0x21341ba431d8b22 0x27fa1c0c3db06ff))) (q (q (w 0x1ac0a743db859e 0x213619d8432829f 0xa524ffc1490895 0x1f2c30481fb00a6) (w 0x135a582c1bf0aca 0x156c2c74b07837e 0x2c2e229858a9613 0x55a586c4c505f9)) (q (w 0x35c1274b0f80d6 0xcec3d84b118a4a 0x2c5620287189627 0x82258bc4050e35) (w 0x13ec2c94b1980ca 0x2c6658c820e9637 0x69258ec4fd0b25 0x1a242f185db000a))))))) (q (q (q (q (q (q (w 0x127c0da84c30d0e 0x114c4668502800b 0xc8c25d4b1f8d42 0xbec20d432f865e) (w 0x3545674b2185ee 0x20e62438838959f 0x52437c4fb10dd 0x14f44c340158366)) (q (w 0x261e2ad8a6e8a7b 0x76a537c10715e5 0x10444f341db8a8e 0x2bce2b28b0693cf) (w 0x14d24cdc55b1335 0x10144eb45358946 0x2b1e0c98ac693af 0x2032484c5631211))) (q (q (w 0x1514300480d8ab6 0x26c004809c8c03 0x42c005810c8137 0x42e2ac89f6813b) (w 0x2a0a086c4f91431 0x13f444649f7834e 0x286615f8324911b 0x822583c4530895)) (q (w 0xcec4cd4b2383c6 0x2c9642e88d49337 0x72c0074b278ce6 0x13a426b4b29848a) (w 0x2cb603489d89657 0x12f251aca350985 0xcec21a4ad795ae 0x2cc619d84da965f)))) (q (q (q (w 0x262599c0cd02a1 0x2cd61078b190056 0x136a59bc0cd0549 0xe2428b46658cca) (w 0x2cee24385929673 0x2b3259ec1e30545 0x9b41514b3f8392 0xee42a04b41840e)) (q (w 0x2d162ec86129687 0x2954153806b02a1 0x52c56a82a4968f 0x13a4437876895ab) (w 0x13ec5664b4989ce 0xe7c4af4b4b83ae 0x49409185a0969b 0x2c9e593848e8247))) (q (q (w 0x11325a7c0e90b41 0x11ac5924b518292 0x1b9c2824b258ce6 0x2d5616582a696a7) (w 0x138a5abc0970421 0x2d6e19a8b5989f2 0xa825aec2430545 0xc8c46e42a18282)) (q (w 0x232246ec3f707fa 0x2d7e15182ab00c6 0x13825b0c1e51631 0xe0c5834b6383d2) (w 0x10c44d7857a960f 0x2d960a589d8935f 0x27162ac87d31389 0x235a5b3c23704cd))))) (q (q (q (q (w 0x5f25b4c06900da 0x1b1c2964b6b87b2 0x113c090895696db 0x2dbe356893e889f) (w 0x113c1c18b718a36 0x113e2b0833509a2 0x29525b9c61905c5 0x49c3964b758392)) (q (w 0x2de60bd87f516ef 0x2dda5bdc5650529 0xcec4834b778272 0x2df616482a2920f) (w 0x8225bfc2c90b0d 0x15144a74b818376 0x2e0e3ce87130ec6 0x2e162b0855d0ef1))) (q (q (w 0x2e1e07c80eb0e25 0x2e263ae81bf0ed1 0x1dca5c5c1290e49 0x1d8a5c6c70d01da) (w 0x2e1e5c3870b01da 0x1fd25c7caed0ed1 0x7ea5c8c1fb0fde 0x2064322486990d2)) (q (w 0x7ec40b83769727 0x2e560408b90902f 0x2a2e243839f1515 0x2e5e24780930fa1) (w 0x2b825ccc0f904d1 0x7445ae4ae183a2 0x2e7610d82e09737 0x22620dac1b50985)))) (q (q (q (w 0x24c0be48998126 0x2e86049817a973f 0x22525d1c0870b3d 0x16225d2c2190102) (w 0x1e7c3cb872b08ee 0x15142a3879c974f 0x2eae09389549753 0x2eb6032805f03e1)) (q (w 0xb9a5d7c4e915e5 0x90c2964bb18452 0x159c4a284329767 0x2e1c2a28938928b) (w 0x6a418e49398ec6 0x2e560df8b94976b 0x18b25dbc1d71599 0xaf42d14bb988c6))) (q (q (w 0x2ef60eb83da9777 0x2efe23384630c5d 0x2ee25e0c34909c9 0x86c3a84bb988ce) (w 0x1a0e34184969787 0x12425e2c57f0d09 0x68a5e3c4ff0636 0x7545af41a3803e)) (q (w 0x2f260a0800e96bf 0x123a5e5c0931175 0x187437385030ada 0x2ea22b6c61f101e) (w 0xe944624bcd8932 0x13be1ac84ee979f 0x292c25e8aad0621 0x225e04a88968623)))))) (q (q (q (q (q (w 0x1b2a5e8c8c709ad 0x16845df46cb8aae 0x168431a830697a7 0x2f5e235872a97ab) (w 0x2f6615682c711aa 0x136a5edc22d0c2d 0x1824450829513da 0x2f7609a859493db)) (q (w 0x2c225efc1cd0f35 0x2f462ad84e917a2 0x1a5a4a9c9530d79 0x6ec27484d71386) (w 0xacc2ad852b0926 0x2f863b98bdf0f02 0x135c24b8bc50bf5 0x18842d588a1130e))) (q (q (w 0x13a42bc86db0da6 0x1cfc3cc8be10a62 0x1e04159855b0ec6 0x141c3b98bdf0376) (w 0x1dcc0dd8ac0978b 0x2f143ce8ba9046e 0x2f163b987810ec6 0x139c50485310dc1)) (q (w 0xacc2ad88750932 0x15e2370c79b0f02 0x14c42738bdf915a 0x1b845e68a0909c2) (w 0x1e04159855b0ec6 0x271a370c79b09f6 0x1e045f0c2b30ab6 0x1b8637087631752)))) (q (q (q (w 0x2aa625f8aa90921 0x2f8e27489e50af2 0x187c42e86e7101e 0xb7c5f2c61b0c3a) (w 0x1b843c082b30ab6 0x1412370c773178a 0x1ba41d34bc58446 0x67413546e98a5e)) (q (w 0x2fa622c881a97cf 0x26be42e887f135d 0x267a5f5c07d041d 0x6144cf4bed8306) (w 0x2fbe04186f9133f 0x1c401cc0390145 0x119c5df85b313c2 0xde42478491062a))) (q (q (w 0xb4417381850df2 0x1ef42da88150ce2 0x1c4c5f787fd0ba2 0x4d4395822517da) (w 0x1cfc3cc878d024e 0x2fc637087730ec6 0x5e45f9c27b170d 0x119c29a857897eb)) (q (w 0x1024203848f09ce 0x1be404c8927175a 0xb4438982e7030a 0x1dcc2ad878d17da) (w 0x11ac24745358a0e 0x8240d585350e56 0xa5411781bb041a 0x182c42e86710526))))) (q (q (q (q (w 0x8945fa85cd0f7a 0x1d8c58e859117e2 0x14d63b986e10ab6 0xf4051805100e1) (w 0x2efc233819b0b66 0x102424783771772 0x16d440a8671124e 0x1c4c2e887bd0df2)) (q (w 0xb9c5f6817b030a 0x1e345f8822517de 0x1cac370873f0f32 0x1dcc15c82b7055a) (w 0x20c5c1403d8a6a 0xb9c5f681850df2 0x1dcc3b1879d046e 0x2e0e1128bec8a6b))) (q (q (w 0xc6c31785ef0389 0x141414883b308ce 0x16ac3eb86dd11b2 0x2c2435e81350dce) (w 0x156c3cc878d12aa 0x2ea411b81f30426 0x2c263b9879d0ec6 0x9ac03e819d040d)) (q (w 0x6ec3898b870ffa 0x16ac39582911706 0x1af409387e10c0e 0x8dc5d4855b12aa) (w 0x1dcc58487630f3a 0x2e0c5c3895c9613 0x156c58482b90e56 0x1d8c3ce82371752)))) (q (q (q (w 0xf6370803d0ee6 0xa54370c82b02fd 0x2eb623586dc9613 0x2f8c3cd8bcd16c5) (w 0x16525f6c6bd09fa 0x2fb43b14bef81ea 0x1b9c30d885d0c42 0x6ec30f880f0c3a)) (q (w 0xb8430c86090522 0x8b42ad82b30426 0x13925f6c773007a 0x8345e6807d1482) (w 0xa445f181bb0f36 0x21ec42e86e7101e 0x186c30e861f0c12 0xb7c159855b0c32))) (q (q (w 0xacc116876317c2 0x2a5403b80aa97c3 0xf427e8be097c7 0x2f863c0877317da) (w 0x183c5f6c80f091d 0x11ac5fac29317e3 0x2fde2ad82b9024e 0x267a5fcc0d70491)) (q (w 0x116452b4bfb8452 0x6741314bfd8272 0x3440c8099144e 0x1ff412485cf0016) (w 0x2fec37c84fd0106 0x2e0c5c387130ec6 0xf41168bf70e56 0x162201ecbe10ee6)))))))) (q (q (q (q (q (q (q (w 0xb5c3cf4be18a72 0x123c2738b0a97ef 0x187c373880f0a06 0x2fdc585c2e30c3a) (w 0x1e0401e879f0426 0x300650a852c97ff 0x1e7a5fbc03d17ed 0x301601e8c0397c2)) (q (w 0x1fd42e6887f1801 0x159c3ff820d00fa 0x2be42c084fd0272 0x301422984770f2e) (w 0x1e7c3b98bff17ee 0x198c4914bf7807a 0xf4487879e97ff 0xf429c879e921f))) (q (q (w 0x232403e87ce9803 0x13f44878453180b 0x1dcc39581271802 0x10dc23f490f97ee) (w 0xdac2c9852d076e 0x13f429c8be10b0e 0x2fdc01e879f121e 0x2fde21b852c921f)) (q (w 0x3006140828912b9 0x280a603c7bf05bd 0x1e5a604c5890832 0x302e0908139089a) (w 0x14da606c383100d 0x178c2ce45378762 0x15845d489ac981f 0x1e0410987630f3a)))) (q (q (q (w 0x2ea44e387809823 0x1dcc3b1879d0ac2 0x1fd403e820c9827 0x1fac4ab85a90376) (w 0x113c4fd4c158272 0x13cc0f1879b041a 0x1ab428c87eb0c92 0x30543cb8561127e)) (q (w 0x14c42c58b1d0b22 0x1e742b082370b12 0x1e7c15687631752 0x30446098773007a) (w 0x2eaa227c90f0ee6 0x1e7411b85611752 0x27ee3c082b10ec6 0x2eae29c82d70b11))) (q (q (w 0x304601e879f1826 0x3044395896713f5 0x27ee3b9803d0f3e 0x324608c1ef02e5) (w 0x148c5888a9101a6 0x1cac12585890b16 0x113c4fd82ad0562 0x1e0401e879f0ee6)) (q (w 0x8dc487879c8497 0x113e3b18773045a 0x1e5c2b3813917e9 0x2b12487c45308ee) (w 0x24a40e280f101ea 0xa3c0af8565009e 0x1ef430485c90526 0x13e09386190c36))))) (q (q (q (q (w 0x1cac02782df0f01 0x1d8c39f878d121e 0x25ea027c45303e6 0x15402b82971052) (w 0x5ec07880f50b2a 0x57e09c856702f2 0x1e340af82210b39 0xb8c40d873f0f32)) (q (w 0x1cac23b87971026 0x1d8c02782b1055e 0x113c12584530f02 0x13e01e879f0ee6) (w 0x1e720afc5611195 0x28c41a1424b8ac2 0xf4169879e851f 0x14d4395444f809e))) (q (q (w 0x9ec3ce8939024e 0x1dcc112844f17c2 0x113e027803d0f3e 0x11dc3cb813914ad) (w 0x49c52b453588a6 0x9ec5c385350e56 0x113c229804f0ee6 0x2be201ec03d0f3e)) (q (w 0x15843cd879d09e6 0x86c4ed404f8aca 0x7e412e8290889f 0x21d40dd8bca8a6b) (w 0x2824298857909ce 0x2174227879b179a 0x17ec51c861b1752 0x156c3a887630436)))) (q (q (q (w 0x17263cf87810566 0x21d450484e70d45 0xf42e487728d47 0x1f2c30485348b93) (w 0x1a8e24c86a28a6b 0x66c24a85330a31 0x2ec2d0859f0d0a 0x2aac5b381a1033e)) (q (w 0x255a414c2370ab6 0x9aa465c131046a 0x22d2487c1ff02ee 0x24c0ff81a1033e) (w 0x1cfc3cc878d026a 0x7fc12d817e9273 0x1d4449c89570126 0x1fac2d488cb007a))) (q (q (w 0x1af42d589871096 0x1dcc3cf87630ab6 0xa4412f817c9197 0x17cc2fb860b0b52) (w 0x6140b845f38ab6 0x1be4168807514ee 0x49c10e87970e56 0x292c58481210272)) (q (w 0x7ec0ff819d04c2 0x13e45e6855b0be6 0xf43a887730126 0x1d8c46585c90f3e) (w 0x17ce2f9879e9273 0x1a144638497175d 0x2c2414889e10c1a 0x7fc0d0826104ba)))))) (q (q (q (q (q (w 0x156c39f878d0be6 0x1e6c04985070f3e 0x1dcc01e87511272 0x12da2f9c7631196) (w 0x9ec38949398a9a 0x276e2fb85a90ffa 0xa5a4fdc13117b9 0x67c2ce89fb0dc2)) (q (w 0x9760d0826104ba 0x1e3412e89db03fd 0x156c3a8873f0f32 0x17cc04982b70ec6) (w 0x1e7c01e87511196 0x1a8a12ec5c90ee6 0x1b4c0df879b0376 0x2e822e4c55b0fa6))) (q (q (w 0x16a42e485f3850a 0x9743cf855b0fd6 0x172601e87510ee6 0x2ae417e84c51501) (w 0x2f3450484f90a76 0x6ec0df879b0b92 0x1d443b1877304ba 0x27ec2ce425d807a)) (q (w 0x243c0d0819f0b93 0x181c4258957130e 0x1a8e2ad86bd0b56 0x16ac303882902bd) (w 0x156c37186af0d7a 0x8dc35181bf037a 0x17cc3c687990e7e 0x8dc3f585a90d46)))) (q (q (q (w 0x1e3412e879d1752 0x1d443b1873f0f32 0x1dcc3cf855b007a 0x17ce0788bee84bb) (w 0xb72370c1bf11a1 0x186416e482983ea 0x1e6c0df821b0a6a 0x1d8c5e68ab685bb)) (q (w 0x1dcc4e382dd0a6b 0x97401e87510ec6 0x146429b851e85bb 0x188c35c84950a6f) (w 0x992465c59d0b46 0x188430382911052 0x8dc49f86bd0c16 0x1dcc16e879d1752))) (q (q (w 0xb7601e87510ec6 0x1e74414c499156d 0x23462b285610f36 0x1e0412e877305ba) (w 0x2bcc4fe869485bb 0x124c24c83ff0f36 0x11dc26280450aa6 0x139c22984791406)) (q (w 0x11e629c8af917c2 0x1e5c26c84771199 0x2e9a09ec13d00b6 0x167c09d80c30eae) (w 0x12540df8957027a 0x168c31186b90a6e 0x6840cf819b0b3a 0x1a4435686071556))))) (q (q (q (q (w 0x2ea411b893f0d7a 0x1e643c684790f3a 0xabc156856b0e7e 0x1e7209dc2b10e56) (w 0x159c2b08ba70a72 0xb7415682b10276 0x1d443b187730f02 0x4ee12e856b007a)) (q (w 0x154c40783ff0919 0xbf457984c50d2a 0x114c1b583b709ce 0x124c169858915f2) (w 0x1e6c29c88730a5a 0x2bcc2738af8827b 0x162216ec49305a6 0x2fe4294462390b2))) (q (q (w 0x183446382dd0eaf 0x6fc29c822d0522 0x1dcc12e88290f36 0x20a409e803d0ea2) (w 0xf43a8825d0276 0x181c555460d8ee6 0x13cc2c348cd8d7a 0x124c28c853105a6)) (q (w 0x139c55749db8f36 0x7d44ed84e1096e 0x13e40dd88cd033a 0x1ab4350879b0522) (w 0x24fc3e986e10c16 0x18343ce8ba9046e 0xf43a887630ee6 0x2e8a0fac13b04ba)))) (q (q (q (w 0xb4c027460d811a 0x1dcc46881f4809f 0x1d5c43941f584ba 0x21cc16e879a8eaf) (w 0x8b411b879d1052 0xb743ab48cd8ec6 0x1dcc41485390f36 0x4ec12e803d0ea2)) (q (w 0x1af4303826485bb 0x255c5f98c008eaf 0x24fc34888cd0ec6 0x168405f8b6691a3) (w 0x146428d84950d0a 0x6fc0de88cb04ae 0x1d5c0d0819f11a2 0x181c46682dd0f3a))) (q (q (w 0x24fc35e86910d5a 0x1dcc39f87990f1a 0x1d440fa856b0ec6 0x2fe09d825d007a) (w 0x4f65d4822d0279 0x4f45f9860704c5 0x2ea416e86970a6a 0x4ec12e8763017e)) (q (w 0x6f63b9803d0ea2 0xb0c096812b0b3d 0x4ae0cd85d90c26 0x4ac15a8139174d) (w 0xa5c0de81a1033e 0x1a5c0df85ab027a 0x14d429c82dd0f36 0x1e643c680bf1752))))))) (q (q (q (q (q (q (w 0x1d443b187730e7e 0xb6c12e856b007a 0x13c0fa82ad0276 0xf612e87730276) (w 0x13e10c808110ed 0x2fe57a849b0971 0x156c22c8139135d 0x5f404789e08257)) (q (w 0x17fc095412d82f2 0x13fa095c55b0272 0x1b9c40785791552 0x186c30e861f10ba) (w 0x4f603e8a408277 0x16440e6820d09c6 0xc6c17a85dc837b 0x139c0de82130a0a))) (q (q (w 0x1e643c6813b0922 0x186443d850704b2 0x187c407861d0dce 0x6f6409846308ce) (w 0x2efc09680e913c1 0x2f943cd412d8812 0x156c4e382df037a 0xf43b9879f0566)) (q (w 0x197420541bd963a 0x7a427141f58bb6 0x114c605425783ba 0x203c0bd8a41091e) (w 0x186430f87bd10f6 0x1d44049821b05c2 0x1dcc3cf82b3037a 0xb0e52084e284bb)))) (q (q (q (w 0x6ec3cd887b09ce 0x22ec3f286190276 0x9742c8821b05c2 0x156c0de87510126) (w 0x4ee3b9879f0566 0x1be45ac80831481 0x20dc0e6822703d2 0xb7c0e6861910f6)) (q (w 0x1d443b9879f0566 0x15fc28041bd807a 0x20143178533097e 0x119c2318579178e) (w 0x1a7c42e86e7101e 0xb7c30d861d0c3e 0x156c39f87990f1a 0x1e7401e87730566))) (q (q (w 0xb7625f880484bb 0x4ec24d825d0ea1 0x1e7c0de879b09d2 0x6f60498a408277) (w 0x123c0bd812d0921 0x1e3413c87130126 0x203c3de803d0f32 0xb8430c873f0c3e)) (q (w 0x1dcc3cf82b30436 0x23ba096c7810276 0x4b427e8751089e 0x4b63c0879f0ee6) (w 0x82410981e51615 0x4ee01e81cd0352 0x126c37382dd0a09 0x7941718af90c3a))))) (q (q (q (q (w 0x97601e821303d2 0x77c57c849b0621 0x97410782091646 0x1d4409d803d0352) (w 0x18aa09dc12d0f02 0x12dc2d0849b0a0e 0xa440ce801b0182 0x182458281f916f6)) (q (w 0x1f0c45d86190f96 0x6e0df856505c2 0x227a12ec1df10e9 0xb8430c887b037a) (w 0x4ec3c0821b055a 0xbf450188d2837b 0x146e10d8b0a85bb 0x4ec3c0812d037a))) (q (q (w 0x6c25f8504837b 0x6e170861d0dce 0x96439f878d055a 0x1dcc3cd821b007a) (w 0x6e10d801a8a6b 0x7e42ecc7cb16e5 0x12de10d84b7033a 0x12de25b84c51409)) (q (w 0x7e40ce8a4b05b9 0x126c25b84f70bb2 0x6c158872b08f2 0x6f43cd81bf0a6a) (w 0x1cfc3c6813b0436 0x1e0401e82590ee6 0x4ee27e801b825a 0xc6c27583b30c49)))) (q (q (q (w 0x140c24784910182 0x203c1488b7b0a0a 0x22c04886090dce 0x22ec30c861d0c3e) (w 0x1e34156821b05c2 0x6fc2b2873f0f32 0x1e6c3b9813b0ea2 0x146c3c0801b09f2)) (q (w 0x4b43c0813b0ea2 0x22e04987f48037 0x2463c582190f75 0x4ee2ab85590f45) (w 0x8fa0dec5550f49 0x20c2f541f98bfa 0x168c10f87c6847f 0x123c5df82df057a))) (q (q (w 0x17ac3de86710c32 0xb763e88490843f 0x296223cc1c916a9 0x15543c444b783aa) (w 0x14d60a4848889d7 0x3a2ecc1e102e5 0x171c09f45fd812a 0x1fbc0ff413f8b36)) (q (w 0xa9a2e3c17d0b37 0x2e82309c1ed03c6 0x15644d7469f8fc2 0xba417683e28d5b) (w 0x7dc107803a8eaf 0x1f46109807d033a 0x7e60ca80c103f1 0x1fbe04982191015)))))) (q (q (q (q (w 0x26fc2e987d1121d 0x1af4303884b01f2 0x233653f86bc9197 0x234607c884512dd) (w 0xb2c2ecc5d9054d 0x12341eb895891a7 0x2722477c58d1262 0xf2e47783cb07a6)) (q (w 0x1f8443d8b6b06f1 0x2222477c67d0ce2 0x23bc24883d3079e 0x23be2a386f30106) (w 0x2102487cb450581 0xf1c29a44218842 0x14d408d88d28a6b 0x11642ac857a8a6b))) (q (q (w 0x272624c8ab8935f 0x1daa4edc4f509c5 0x6f24fec5470a86 0x15543d741bd8ab2) (w 0x3e45cb4a058aae 0x7240e8803b0ed2 0x72410d803a9463 0x296607c8a569483)) (q (w 0xb7c1568a410545 0x1ef4116861905c6 0x2452468c96f11a2 0x29fe2358a419026) (w 0x151c4684aa98e46 0x2abe0908aa911a3 0x48455788d10ed9 0x2b8c01d48d18a6a)))) (q (q (w 0xea557c07d0126 0x24c4894ab78126 0x224047813e958b 0x2c260eb8b56960b) (w 0xec46585570e61 0xa9c57181bb03a2 0x245416f82e3055a 0x99c03e81550c32)) (w 0x8b42a380f91586 0x14d4465c6c51552 0x53591a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874194599633979097127),(3,14794586003383372562438),(10,1188999232510689289),(13,117660630597718),(18,62871522110311706454532236),(19,109962371203209),(28,10035141375435468800007),(29,1425454),(30,117660227911766),(31,1712272),(34,9003105606939157643476),(39,292766964282343441),(69,157236270161967),(72,91283197404676953634848785),(77,11678122127),(78,117659959230615),(95,133056477839526),(98,127242468005662085500534803),(99,8117414157133615882380),(113,116560246309013),(129,133606435119305),(133,1558314196654506013),(134,1094504467595501786),(145,15089733908563463725062),(149,126042102344546816096698427),(150,1135024766727962710),(157,128657491206267),(158,22416023695),(159,1825580289944514897476308764278790),(161,8966117539901095518355),(167,914332989407846546),(169,119859250954395),(170,3383607),(175,11585073225236054728730),(205,1819509228529057826),(209,1324083581899038743),(210,1324087979945549830),(218,197919140020263),(222,133055537717371),(225,1342104577880973322),(226,1342130966160039946),(227,1342130966965346314),(233,7545972485668694524207276902482002),(237,1540278906819895321),(250,247614909629780805311978291224),(252,282270278373146871828672757766),(271,20771215890523005616836593143892811790),(286,34458075451054643992657938),(287,157236001693713),(293,1089988765822926907),(297,1071984269831028889),(299,130857655943345),(302,133606502391997),(312,70126036465887687812366510),(327,6694002338150520328914122431856711),(336,6936818042713054355603),(353,12323497027707438710798),(366,5905760270),(376,139102986535112),(377,16309379147),(378,14794739153262386675778),(385,12765696388745191374907),(387,1468220762355195910),(392,1071980970490773647),(398,130307094601894),(400,1139540462795325640),(402,4612235521359776063548),(403,62871485144761566481203340),(405,1135040161501552841),(407,130856447975590),(408,3375192),(409,70427603630808318149271692),(414,3022936),(417,12175328519691929477130),(447,23018946630),(448,4353827965996922126406),(450,1071985917487964314),(451,7248609368),(455,12470404365078758055954),(456,12470512451469814947858),(457,12470512453668838203410),(460,999917329071677587),(480,139102516641963),(485,4501541532924430180378),(490,157233853972505),(493,1139531114798727325),(499,6174621766),(506,67103316034431699526033558),(519,67078128525338),(521,119311441690777),(528,37177900457423507539836950),(532,123623216985055448724119566),(533,846837429605733070939257233430),(551,563008781655957551),(572,102816082534554),(576,138553297944732),(577,23690281008),(586,23757406307),(587,23757471843),(596,13023950805777125031962),(601,9335124487216131956941),(603,846779546028187787),(608,6174548028),(609,197919140020264),(613,70126036465887687812391086),(622,8191340768109532520602),(629,1089976671329542208),(631,307042076882518961542083969090),(648,995415378108162204),(653,139100837912623),(654,139104060407995),(666,343044174912702664173905971402863578636353),(667,7545972485668694524207276902219826),(670,1139544312226996437),(676,1751965683640090678),(692,117572611304058400652607546),(694,176480005873712),(696,139103993299131),(703,15089887047994768236578),(711,28455157878),(714,14351864145614343323654),(715,15237560103419438186538),(716,14499438098204019736582),(717,1292558934397468686),(718,1747451634491129890),(719,14942159955973048975366),(720,15089733908562725388294),(721,1842027226665910306),(722,1896080318000414758),(723,3023169),(724,3514655),(725,3547451),(726,4612167954171159003196),(728,3219725),(729,3350797),(730,3481873),(731,3547409),(732,1769969632627982370),(735,19194404878),(737,3449113),(738,3547417),(739,211692274780913678),(740,247607957310049706232072331270),(741,15237857384421594095630),(745,67078128320526),(746,29059375118),(747,1094498968963268755),(748,8117414171977022914708),(749,14499591248083033849922),(750,1801505279541166134),(751,1765476482522202166),(752,8228094636420488282251),(753,3186983),(755,3350823),(756,3219755),(757,157236001693710),(759,3350827),(760,1860013037537509390),(761,14351864157160289263626),(762,3481903),(764,468400752680026126),(765,1441220604597854256),(766,788210208870621318),(767,11585361489697134043162),(768,4706053855020639513415508895776790),(769,3187019),(771,3547447),(772,3383611),(773,3416379),(774,14942159963120948363279),(776,3121467),(777,15906332826),(778,3350845),(779,562985691509047338),(784,3547457),(785,1139544860841803964),(786,2028448957264014187361744988487686),(787,1819519678050648118),(788,14647165200672710262850),(789,1837534076560130102),(790,14942313105852063088706),(791,15052993570294320398402),(792,3187015),(795,122106083127613260057755706),(796,1139544860908855483),(797,3219787),(800,3023183),(803,133606435135689),(804,3514703),(808,3383639),(809,121510599155912),(810,130855172620393),(811,3514711),(816,16376332489),(817,2842911),(818,12802589885139417382954),(819,3514715),(821,2515266406971510306941989988876316),(823,8929296118144344219787),(826,1067475172176052429),(828,1099011914909311159),(829,8191340772507713495179),(831,3219811),(832,3219829),(833,27112915043),(838,4501537042520553046098),(839,4612235521360850124892),(840,3416427),(841,2351192),(845,1058448728514674830),(847,29058523162),(849,20771581006080498721295233621917253666),(850,139102985822269),(851,36876591339722985632776262),(852,3022940),(854,1032515441575152628765896966170),(855,3449203),(857,2842959),(858,68725382848571),(861,123315008947227889232461882),(862,28992028790),(863,238050374803478),(864,102266595106962),(865,175926223003677),(866,12550815898),(867,14161502355),(868,21542944886),(869,68727396458544),(870,896305464665092210984210620443),(871,59377990467632),(872,1950123513528860694),(874,25569230936),(875,1288079527045947421),(878,8188248156),(879,8389574747),(880,36876591411765734720028719),(881,28186722422),(882,133605831188693),(883,3481969),(884,8966135553199758000274),(888,1139544311086129367),(900,133605831139541),(912,7248609372),(923,8966117539350199099539),(933,23689961520),(938,1071984267952054407),(939,1540295949585768470),(941,6980042800),(986,1639378441399517260),(987,105564794388529),(988,14832836817),(989,1360113478899417105),(990,3383583),(991,2629919),(992,21542158358),(993,549504030087807024),(994,29058670640),(995,19260776496),(996,133606435258566),(997,3383599),(998,5905793046),(999,6174228494),(1000,130845172359183),(1001,27716960374),(1002,67078128894040),(1003,8188248152),(1004,1445681871819456526),(1005,22482321456),(1006,24764170358),(1007,71334740879529738610278540),(1008,3547423),(1009,103366643630123),(1010,4612167936026331176974),(1011,103366643761179),(1012,21475369007),(1013,28723593334),(1014,19261243510),(1015,292766964282212369),(1016,8191322754810400415879),(1017,128657491705979),(1018,157236270161934),(1019,11142315338119512449038),(1020,1094477525801844870),(1021,20334198798),(1022,157233853964302),(1023,16980541611),(1024,36874635845224188527067162),(1025,4966268942),(1026,1071984269831102639),(1027,139104530088114),(1028,21542125582),(1029,292766964349321230),(1030,68726724976669),(1031,3514721),(1032,2892097),(1033,2629724),(1034,3481935),(1035,333292763858944014),(1036,3449143),(1037,2351196),(1038,3121473),(1039,1071985919097937995),(1040,120407060603014),(1041,3383643),(1042,2892123),(1043,1135026965348048954),(1044,139104530292918),(1045,2580767),(1046,707150362641645626),(1047,102814874558598),(1048,3121499),(1049,50581897445424),(1050,247613398103517356856889901090),(1051,1071957328440713386),(1052,1094495120471548102),(1053,1445681871819423758),(1054,1292597967932669974),(1055,3449175),(1056,4538295406734017249302),(1057,4353827965996116418574),(1058,1292597967932768278),(1059,2028404386284037923460473700827142),(1060,963875885588340800),(1061,3547439),(1062,12765696396991595765786),(1063,1071953480082636939),(1064,106115489980576),(1065,139101174358176),(1066,1135007169977966679),(1067,100617260753046),(1068,139103053766856),(1069,2892119),(1070,3416445),(1071,2629720),(1072,14315123807345938333762),(1073,8781496958632311775366),(1074,1139516821147631770),(1075,103366643826827),(1076,1589797059895312398),(1077,562998336295403549),(1078,8191340775807120490643),(1079,1062978718233223343),(1080,1089988770453708864),(1081,139104530219186),(1082,133606502391978),(1083,2398346971951317434382),(1084,1071957328440713358),(1085,3383631),(1086,2892111),(1087,3416411),(1088,133606435078322),(1089,139104530268376),(1090,2744607),(1091,19260817422),(1092,4697800718),(1093,127556637876399),(1094,100617059385486),(1095,1134992872366907451),(1096,8929061886975671803965),(1097,8965964399367460831366),(1098,35737349308430),(1099,8781492448984833335435),(1100,26391433494550),(1101,1139523416203935892),(1102,40686628061198),(1103,130857655943357),(1104,3383659),(1105,94905289007684416478355482),(1106,175926222905361),(1107,292760367212576782),(1108,3023211),(1109,6936818045460759527558),(1110,25569009724),(1111,103366643761203),(1112,4501298320950218342426),(1113,1094477526070509718),(1114,247607957051741242705001398278),(1115,2170465435547780508135207559380998),(1116,11142315338119445266446),(1117,2398346971951317467150),(1118,21476384833),(1119,1071985919098216587),(1120,916112505662629218849355423799),(1121,9335052420824927125704),(1122,8191345281055680061587),(1123,3481963),(1124,130854568714382),(1125,589315982697225483808831889473),(1126,4501537005132593840142),(1127,139102985756733),(1128,41875205389316605601948775098102767681),(1129,990894732896059540),(1130,1711436585058926652),(1131,1094495120404332698),(1132,202318528995376),(1133,7084252354570109820987),(1134,8191349782456284315798),(1135,15571026037),(1136,7084387452663326171179),(1137,1135040162575352020),(1138,13024374162286120370268),(1139,15680281961188467228714),(1140,486415151189540878),(1141,1094477526070542490),(1142,106115422830746),(1143,100065222778967),(1144,8929070911221921112234),(1145,8966117539351138853014),(1146,24361517174),(1147,8966135555399117086874),(1148,193520221216793),(1149,999917328870744214),(1150,819750799357165583),(1151,19260997720),(1152,50583440670742),(1153,999919527894032538),(1154,157236001456153),(1155,481935743770910742),(1156,531483586076565586),(1157,563007132388515888),(1158,247615514018863101733507317766),(1159,307039355139028688265290203164),(1160,8634076146574324023500),(1161,531454995955105806),(1162,175930249584669),(1163,1630371791766306890),(1164,2809944),(1165,531473140380385302),(1166,157236270161942),(1167,1585332495950995479),(1168,9297978704020017471542),(1169,1558304301117038621),(1170,5905793038),(1171,5905793041),(1172,157234122432534),(1173,7933050323380293140618),(1174,1558314196654440474),(1175,23287529560),(1176,4501419935184533995546),(1177,1089974476467519658),(1178,23690035270),(1179,5906186310),(1180,134706148163750),(1181,284756435538809090376894529542),(1182,133606435258439),(1183,27918286966),(1184,563017031550173213),(1185,133605831123154),(1186,27808651491857247890653210),(1187,68727396327512),(1188,25569476726),(1189,23623032857),(1190,133606435102930),(1191,531454995955130382),(1192,1071984269831356616),(1193,4501537011730468913178),(1194,4501537011730468978714),(1195,4501537011180109119514),(1196,23689642006),(1197,68725382848541),(1198,549504029416636438),(1199,999917878962176135),(1200,563008783468134448),(1201,819746951604134034),(1202,66499000473371151367766155),(1203,16980533468),(1204,139104530301148),(1205,2842716),(1206,4501419935184533995594),(1207,157236001693722),(1208,4353845980945523032086),(1209,1925342),(1210,11585104767475876511786),(1211,1396180761509814322),(1212,16980541660),(1213,1558296054712582203),(1214,139104597016753),(1215,1071980967940710535),(1216,6174621710),(1217,6174621713),(1218,6973711533054328791094),(1219,11585118260682304167978),(1220,139103993299101),(1221,1139544862452572376),(1222,1071986469458690123),(1223,869297544366366874),(1224,846779546028163211),(1225,19193348113),(1226,4697833489),(1227,95667175825457),(1228,3539036),(1229,4612172466017123393565),(1230,2028456387322249135360833805762570),(1231,106114684526737),(1232,972846247176921180),(1233,1558314197728321565),(1234,28522151984),(1235,562999985562935344),(1236,1094478076094898330),(1237,139104530161880),(1238,67078128672816),(1239,1711436585662898236),(1240,134156726722611),(1241,130855172120615),(1242,4966268945),(1243,1139540462862344379),(1244,68727396458600),(1245,999920078252826651),(1246,999917328870326407),(1247,67078128353302),(1248,19194372122),(1249,29058670652),(1250,4612217506961266794556),(1251,67078128672828),(1252,1094505567106998442),(1253,1094505567106973866),(1254,9335052420825128337562),(1255,1139544860908806301),(1256,999917878962077719),(1257,837769594638655542),(1258,24698003560),(1259,64877025083417),(1260,8781442908838840983698),(1261,1071985917689413802),(1262,85222285721734),(1263,981884781506158646),(1264,15089733922307694616582),(1265,175930249584693),(1266,202318528995432),(1267,1089995369269092553),(1268,117269494144196338226946082),(1269,999920078253801499),(1270,68625898522088103085171870705044119594),(1271,14942272563556993163270),(1272,175926223003701),(1273,999917878961684563),(1274,6979854384),(1275,73146875099735434166681735),(1276,66498742345056558871937164),(1277,14351864159359312551942),(1278,133053121749079),(1279,8191345281055680061597),(1280,100067437764751),(1281,139103053611165),(1282,133056611459195),(1283,4501415429935236096026),(1284,1099011915513610422),(1285,8781442908838572466311),(1286,14020088513050675339356),(1287,999917878961135687),(1288,73148203422957272563351750),(1289,15089733908562725429258),(1290,12766097225604768948250),(1291,130857052070089),(1292,4612235521359776063517),(1293,133606502392010),(1294,1139544311555875029),(1295,183624683593798),(1296,123624987795925331175727122),(1297,1058449279075868826),(1298,1094503916631670988),(1299,130853629116558),(1300,999920078253801619),(1301,12323911287395169435718),(1302,999917328870596743),(1303,986406530055225478),(1304,6899902032714912202839),(1305,8781708649257623699594),(1306,3874266655027651477538),(1307,5906186254),(1308,563014828969910320),(1309,4612235521359776251964),(1310,106113610784913),(1311,139102986543292),(1312,68725651283997),(1313,130857656139978),(1314,133606636609738),(1315,16309379274),(1316,8966135553747701547142),(1317,130857051955366),(1318,1139516821147566234),(1319,193522435817501),(1320,999917878961684615),(1321,8929066404872709161106),(1322,103366643761299),(1323,6174228502),(1324,50583373799450),(1325,73148203431966121018425546),(1326,130857051168839),(1327,130857051930729),(1328,130848930947143),(1329,157236269916174),(1330,129205234262170),(1331,202318528970829),(1332,8929224050653963935945),(1333,999920078253408331),(1334,70730351792736861997449354),(1335,968374537145409671),(1336,1135040162575392984),(1337,197919140020273),(1338,1135040162575352009),(1339,121510733349021),(1340,12212194982943049449538),(1341,916112505662633731795905372215),(1342,8191327264457543041159),(1343,8389140509),(1344,1071984269831094446),(1345,8929061901822569136274),(1346,2883801),(1347,122060220735638),(1348,2883805),(1349,1094495120403939478),(1350,14564384972),(1351,999917878961954951),(1352,8966135548799832473746),(1353,981902378725728346),(1354,14564294809),(1355,1094498968963571890),(1356,73450582456316567458594962),(1357,563008781655957521),(1358,8781668101465398689926),(1359,118211728736455),(1360,175930249584699),(1361,1139541563380826314),(1362,14563623030),(1363,9335151499467107565724),(1364,819740902477537334),(1365,11437512813681830191142),(1366,130857051480199),(1367,130854434324495),(1368,139100771729562),(1369,4908892835657731691631724427624587),(1370,71939794112169007653929050),(1371,1425423),(1372,1071985919098724522),(1373,837748700226207770),(1374,67078128525334),(1375,35737282199566),(1376,4612217478921505357866),(1377,531472588476923918),(1378,531454995955310614),(1379,19949416053143155257720838),(1380,8929021365024385925136),(1381,8818597630506947985612),(1382,8781496958631842013354),(1383,133055739748507),(1384,824256600088977543),(1385,981890279064297536),(1386,8191340768108727459987),(1387,1071980970490773638),(1388,1094505567106941094),(1389,130857051668551),(1390,1139543759182545066),(1391,139102986404011),(1392,1139541563380875451),(1393,1071959527396688014),(1394,138553096110173),(1395,837755298839748666),(1396,4206308063197830381602),(1397,183625623232582),(1398,183625623232526),(1399,1053939631328673808),(1400,8634076146023963771018),(1401,13355929156955920621615),(1402,129208187142310),(1403,8929070911221920907410),(1404,139104530301116),(1405,130857051668585),(1406,13356465093558586400810),(1407,67103352950441142543122578),(1408,8191345281055142944907),(1409,8670969634721742692491),(1410,222849156487367541195838472207),(1411,999919524135018579),(1412,71939757079054428111249543),(1413,139100837912624),(1414,15638102220),(1415,981896331680506002),(1417,1135035757280059467),(1418,1053925882802675799),(1419,1089954680358510679),(1420,1071953480082833547),(1421,15772401839),(1422,1818799),(1423,1855622147314786352),(1424,119311374590104),(1425,1071987015254663334),(1426,1589839395119661085),(1427,68726658138172),(1428,8965941876972687024262),(1429,13356005726396527427626),(1430,8781442908837834277003),(1431,12765696396991528583194),(1432,13355992207350704070698),(1433,981870491076845706),(1434,8781442908838572515472),(1435,846779546229465235),(1436,916112505662633731795905634391),(1437,15973703895),(1438,130304745889970),(1439,1071960077957988527),(1440,56826413428426639160983694),(1441,138554908754131),(1443,8043694750228364476572),(1444,61057653792573688533327926),(1445,1058449279075877039),(1446,8966117539351138852999),(1447,123615100178949695544115210),(1448,8191345281055143190685),(1449,28522119216),(1450,102815746990234),(1452,129758144315562),(1453,129758144053323),(1454,1094478076094898346),(1455,1071959527598186635),(1456,1071960626908414091),(1457,1071985919098495146),(1458,71939166783244619765596315),(1459,11437512813681830191126),(1460,1094495120404078731),(1461,1288094920208867342),(1462,1099011912291991699),(1463,24898388086),(1464,4501537042520552914994),(1465,27649384496),(1466,103366643802259),(1467,119857236893723),(1468,1288149350664855566),(1469,11585037196439035658266),(1470,1139516821147631786),(1471,1139544861982597307),(1472,1071953480082833451),(1473,106114617417881),(1474,128655343706227),(1475,117659959230487),(1476,8633913996085943459883),(1477,837755298705260571),(1478,963872585039691799),(1479,12323478983612450652174),(1480,3357573160184586780686),(1481,2744631),(1482,3948013091778749390865),(1483,6174400534),(1484,1396180761509814310),(1485,1094503914685292727),(1486,175926223011887),(1487,19193520150),(1488,19193520154),(1490,35737282199569),(1492,133055269232695),(1493,139104530170013),(1494,68727664984093),(1495,13356005718149585920047),(1496,869298093920878737),(1497,1099011913835569335),(1498,130307094667439),(1499,8781708628364822446255),(1500,14942425704639981224002),(1501,123617277192009961460531234),(1502,9335110967618539217053),(1503,15053106169082238533698),(1504,8781708649257690808459),(1505,963865983540797489),(1506,202317119365137),(1507,202333762715721),(1508,842259452384067718),(1511,8966117539901095764115),(1512,4612217502013866860586),(1513,2535548816574497813491397035114502),(1514,212947450041573385342862573574),(1515,963856090553622614),(1516,940899114509532887178367819862),(1517,806213057138614314),(1519,4612235521360849805372),(1520,139104530170044),(1521,537319175689583335840832143496),(1523,11437733491712570310678),(1524,19261268059),(1525,1071953480082833423),(1526,3514460),(1528,2580572),(1529,117660697673751),(1531,9003105605290091569330),(1532,116010960470195),(1533,106114617417873),(1534,68725584125974),(1535,1292591923102179357),(1537,8966108529401225248854),(1538,1071960626907807770),(1539,19260776508),(1540,9335151498915740885145),(1542,139104529825875),(1543,1328616869145673762),(1544,8744747586220979339412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568496,get4 s2568496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c588caaf1585 0x1b145abc22d168b 0x3e42a38ac49747 0xc04201891a958b) (w 0x14d45d1876c9237 0x7444ed453591a2 0x9e429a48d1868a 0x276e04185d28a6b)) (q (w 0x212437b875f01f2 0xcd45224ba3878e 0x17ac2e8881506ee 0x15543c387890106) (w 0x60437b8ba30aae 0x6345d1c75f0f16 0x2f2e55e803a974f 0x2f363c58bad0e4d))) (q (q (w 0x2c4414f84471395 0x11144404b11845a 0x1e0c3c48b110d8a 0x155c2ac85550f0e) (w 0x1d7c4248ba3179a 0x9e429a878b078e 0x220640c8be68a6b 0x1f4c588c6191229)) (q (w 0x220644085ce9747 0xde25e6c07d0bd5 0x174c3248bdd87a2 0x1eca5f2c7eb0fae) (w 0x2f9e0de87a70abe 0x240229ac27b0a69 0x247c0be49018252 0x17d42e886770b1e)))) (q (q (q (w 0x1f442f54bef83f6 0x5a40b082a497eb 0x99c5f686049803 0x302e116854701f2) (w 0x2fbc609c5570ed9 0xec47e87690432 0x302c37981c903a2 0x5a40b082a70376)) (q (w 0x14d4229818d174e 0x1d7c520872282d3 0x2d143b648fd96ae 0x604240843b11fa) (w 0x14d4229822d02d2 0x1b1421d848082d3 0x9e429a81691802 0x11644e2416984f6))) (q (q (w 0x23f6113820c8a6b 0x5a413e49c58392 0x5245578be49483 0x90c58b85550912) (w 0xf1c52084050e3a 0x15543eb4aaf82d2 0x2abc52082430e36 0x15bc16f4b4582d2)) (q (w 0x1ef430c8671091a 0x3b45e5809302fa 0x13ac5e5456f8076 0x13ae12180ed0ade) (w 0x30c029801d027d 0x24140be83df07c2 0x19f433887e10ca2 0x11e427540c381da))))) (q (q (q (q (w 0x29042448149168a 0x1242275caaf078e 0xf1c244841d0186 0x1c743a3879504fe) (w 0x56455784eb02d2 0x13ae0768b9e8187 0xec198c3310f7a 0x12240a484788adf)) (q (w 0x150c58b871b0ade 0x5a452082430186 0x30e0b4818b078e 0x9322b7c21b0f85) (w 0xb3c0a0816117c2 0x1b5c22d88fe9483 0x199c1e684308daf 0x157c2b187ae879b))) (q (q (w 0x2d1622d86dc955f 0xb8a280c5a70a01 0x164431087e117ea 0x2cf61668b3c96af) (w 0x1f543f583cd137d 0xf342c683ca879b 0xf3622d89008797 0x26fc32b842307bd)) (q (w 0xa9a211c7eb0faa 0xb340f189790876 0x23c25d3c5391203 0x5a45d382cd03c6) (w 0x23c61e384890b22 0x2e625d3c2cd15f1 0x1dac5abc60716ae 0x1b74247855d0cfa)))) (q (q (q (w 0x162c15384531462 0x9340a589fd059a 0xf1c24488f1174e 0x1b3a478c59102d2) (w 0x2cf40b449fd8436 0xa92518c8f10b22 0x25a25f7c58b0876 0x12425fac53917ee)) (q (w 0x2fde0be837907a2 0x1ef443d880f0126 0x86c17086190c3e 0x23c45188bef055a) (w 0x5a401d83c70912 0x8b456148f18b22 0x2cf43af83c71092 0x28c6049859102d2))) (q (q (w 0x1e1c532c2cd14c9 0x1e240a5855d1803 0x2fba605cba7049a 0x2af45188c0b059a) (w 0x23c4424875f01f2 0x5a401d83c70912 0x21a424741698b22 0x23c64d285d090d3)) (q (w 0x138a4d2c21b0a05 0x5a2518c5910692 0x1aa44d2416984f2 0x302e04983788d53) (w 0x24b2241c483091d 0x148c272492d8676 0xa8c52a8b47049a 0x116437d4b478b22)))))) (q (q (q (q (q (w 0xf140714c158e06 0x306640d8a62982f 0x306e3c180930e4e 0xec3e7c0930f9d) (w 0x1edc4344c1d8242 0x307415381bb0076 0xec04982cb10d3 0xd543c282f4983b)) (q (w 0x102c1bb88a50cbe 0xc541d988150c32 0x249c2e887bd05d2 0x176260fc17b132a) (w 0x114c60a8c1f0242 0xec04982cb183a 0x78422981728bb3 0x17640a482a7183a))) (q (q (w 0x46c0b4810f0596 0x29fc39545d9831a 0x54253fc7810f3e 0x18643f44c1d80c6) (w 0x307c3de817a983f 0x20443f44c218242 0x308e01d8811891e 0x29fc2438ae51836)) (q (w 0x5a42ec81810076 0x1a662ca86988bb3 0x1e7260dc6211149 0x1ef45884c258aaa) (w 0x309e60d89989623 0x21a601d809310d1 0x15142af841f03a5 0x1a0424e87ab0f42)))) (q (q (q (w 0x102c32f865d05ea 0xbac1aa83b3062a 0x1ac41bb83790922 0xbd660d864b0cfa) (w 0x19761678adf054d 0x162c32e8a411679 0x634167886908a6 0x1aac4d2465d8bb2)) (q (w 0x172c30c465f89ce 0x67417f86548b97 0x1b9c0fe83790a0a 0x186430e87cb10f6) (w 0x86c28d82ad05c2 0x1a062c887810126 0x13cc0e88b470b0d 0x21a65ff8a628d63))) (q (q (w 0x24c3c1878708b6 0x121c358851b0e4e 0x1ac60c08681059a 0xd0a2e5c5cb05c5) (w 0xddc2478359099a 0x11943174a41934a 0x133c55a4b4788d2 0x123c19a842509ce)) (q (w 0x203c0bd8377134a 0x6ec3de887b0dce 0x22ec30c861d0c3e 0x24c2c8821b05c2) (w 0x1764358865c956b 0x5a613c81690076 0xf2e09c85670795 0x176609c8567137d))))) (q (q (q (q (w 0x1df407c891b043d 0x1cec3b887770dea 0xa1c3f7421f8eba 0x156c2fa87030122) (w 0x3e42f58abd0ba2 0x86451c40918126 0x87c04886f30eda 0x24600d809311de)) (q (w 0x1d7437a80f91749 0xa1e14381fa843f 0x1c0232ec2190fde 0x17d432e86ff1052) (w 0x174c2e885650ac2 0x197604980f90bd6 0x25a415684e713f9 0x2f942b0876b17c2))) (q (q (w 0x11dc04988ef0cba 0x12240c6821f843e 0x5a401d80910036 0x24c588817c8cbb) (w 0x1d743be872501f2 0x202e10d880a8d63 0x23be44780f90126 0x1ac44778aa90ed9)) (q (w 0xb7c156851a8d63 0x24c2f587bd0c32 0xa0c56248ef8eba 0x3e40498abd1016) (w 0x18645ce42838a8e 0x49c405c17b0f7a 0xa0c39180930562 0xec358828391de)))) (q (q (q (w 0x5a400d865d0302 0x1e2441487868cbb 0x156c2b085650f16 0x1dbc3af80f91796) (w 0x5a400d865d1092 0x156c3d3465d84f2 0x17d414387ea91df 0x27a2143c5d10b52)) (q (w 0x2332554c17b13f6 0xa1c0bd8289050a 0xbd45d5877c850f 0x43c613845308b2) (w 0x9e43ae48cd8eea 0x1bd424383c7119a 0x13a466c18d0126 0xacc51c87ef04c2))) (q (q (w 0x13e10c87650f4e 0x22c3de86191149 0x2eac17a404f809e 0xbd62b58c2708a6) (w 0x6ec40a865f0585 0x2e442e887e10ed2 0xbd43b2808b172a 0x43c2c88219009e)) (q (w 0x1edc3fb86fe809f 0x1c045f487031052 0x16a42fa87eb0a8a 0x1bec2b3808b0ba2) (w 0x121c1e3804f0de6 0x233401d82790126 0x19740c681690076 0x24c5738c18809f))))))) (q (q (q (q (q (q (w 0x307a10cc7750e4a 0xec0498b790f7a 0x5a401d8219090e 0x13c0c0865d090e) (w 0xc5422a81f4809f 0x1dfc3c28927091e 0x1bdc1bb8337132a 0x121c3c183c7021e)) (q (w 0x1c9c22d848e8587 0x205433882c30302 0x1fd409c85d10f7a 0x13c3b780930f06) (w 0x5a401d865d090e 0x1e5c07c8764809f 0xb0e099862482d3 0x20a417ac1d11265))) (q (q (w 0x108621384208c4b 0x19c43f086510855 0x108424644278cfa 0x115c36e4421884e) (w 0x1e8c2ae87a4884f 0x73c153442b955e 0x197e03a81708cbb 0x1fbe004800b02a1)) (q (w 0x164430981d109c1 0x2336165865c914b 0x172a557c5471585 0x24c1658ac38436) (w 0x11ac3994b118076 0x232e2c888ca9723 0x1ef42f582cd0ed9 0x2b0c15682df0c32)))) (q (q (q (w 0xec0498c211196 0x1a0453f48cb9622 0x9e4588803b1196 0x232e15681f08d03) (w 0x5b253fc1390eb9 0xb5c32f4ac380ee 0xec0498c209623 0x21ec4078bf6972b)) (q (w 0xb7c30c861f0f7a 0x2eae03a8171055a 0x24c5d584531021 0x13c0488b950076) (w 0x246340801b0076 0xb5c2c584e71349 0x4840bd85d10dce 0x2c4423b803b0126))) (q (q (w 0x12240488477043e 0x1a0400d803b009e 0xb5c23d8a3e809f 0x13e13c804e8123) (w 0xa0c00d86b10075 0x13c340801b0076 0x159c477404f84f2 0x186413085f0843f)) (q (w 0xa0e04982e3112a 0x2ad404982ad0b95 0xdda2e5c03b090e 0x172a2f8c6dd084a) (w 0x172e01d804f0436 0x2f52340c30f15e9 0x1ac61748133026e 0x2aa207dc5bd01f5))))) (q (q (q (q (w 0x2af414385a901ea 0xa1e15780930fd6 0xa1c2dec21b0505 0x1d043d087750076) (w 0xec55a84870f1e 0x20a43d34287890e 0x1fcc2b0855b0f4a 0x121c3ba8765050e)) (q (w 0x17c40bd428784f2 0x24c3f585a90c92 0x23be2de803a8be3 0x146c47789210eb9) (w 0x13c2e582870be2 0x2ad228dc2ad0076 0x13c28d803b090e 0x13cc16b8af88a37))) (q (q (w 0x8643bd877d0be3 0x1fcc2b385590abe 0x9e428d4219890e 0x13c01d82870432) (w 0x8b4562404f8b96 0x13cc1a684e28433 0x121c2c8809103a2 0x151411b8954850f)) (q (w 0xc462c883108a37 0x3a2e5c5911465 0x24ec21848ef835a 0x158c3d849218866) (w 0x1e7a09dc13b0f4e 0x1e3c41a485590aa 0x1e8a49dc7a10e82 0x5b2519c7b108b2)))) (q (q (q (w 0x2fe42954aa983d6 0x7a40554ab58a52 0xa8c2918586958b 0x136c26a81bb09ce) (w 0x13825cac4930936 0x297c27f4bab83da 0xb345ca4a5f85fe 0x1e2c4148788972b)) (q (w 0x18925f4c5590abe 0x16445704625859a 0x2be41668ab495c3 0x151427387890a72) (w 0x2054350858f09fe 0x94c25f837710f6 0x136a5fbc75f0b22 0x190c3488b9511c2))) (q (q (w 0xcec5fb849306ee 0x1d3404987870ac6 0x17ac3c04b95809e 0x26cc27f4bf7890e) (w 0x134c26682ff03fe 0x17d440a837706f2 0x2f2c5fb85d10dce 0x121c3c0884901f2)) (q (w 0x1d7c2c88b950f06 0x13c3a680930f0e 0x190632083769367 0xcec12984bf13ca) (w 0x2e563a680930b22 0x19244dc8a5d06f1 0x1e0c24388490fd6 0x1d340498591172a)))))) (q (q (q (q (q (w 0xdda5cac557009e 0x2ffe19d8bf98c92 0x124c5ff8695122d 0x2f2a5ffc0930676) (w 0x121c3c0884901f2 0x155c5ca8bff0f06 0x1e1c3af89b30f16 0x13fa4d9c04f0e9a)) (q (w 0x19243508377103e 0x207e2c887eb0fa6 0xcd41bb86b312f5 0x139c0e88a1b0ede) (w 0xbf422c868f1572 0x2824384878b0a62 0x207c2a287891052 0x2fa42c88a170ebe))) (q (q (w 0x10742448253097e 0x1d3404989b30b22 0x1644129468f809e 0x1dbc570878a84a7) (w 0x1dba5cac5610aaa 0x14ec2ad82fd11a2 0x1e244148a090f16 0x12fc262881f172a)) (q (w 0x1e0c243884904a6 0x24c4d985910d1e 0x1dba129c04f0e9a 0x1ffc0e8853114f6) (w 0x13cc1bb833509c6 0x1a3e3af85450b22 0xab411b82f50edd 0x1abc46f85350a32)))) (q (q (q (w 0x1d7c3c485450dc6 0x1ac44904535882a 0x138c0dd81ff0342 0xde419a831509ce) (w 0x12fc1bb87d509fe 0x1a3c3c584590a6a 0x164420e8489078e 0x1d34049873d0f0a)) (q (w 0x1fac33386490926 0x1f4c35086bd1096 0x1e242a286e30d5e 0x1d7c4d982530932) (w 0x2fdc3c141a1809e 0x24c3f585a90342 0x12643c485450e9a 0x13c3af89b304a6))) (q (q (w 0x1dbc312878a8343 0x1e240d085610aaa 0x13c4d982530932 0x6860ce8ada809f) (w 0x94e3c084870f05 0x25d229ac4390b15 0x9e40274625837e 0x1a3e22d8922809f)) (q (w 0x19960df866512f5 0x158c09b83410869 0x1ac641885768683 0x2e143bd85650f5d) (w 0x1e742ae879a903f 0x237e2ae87b091a3 0x5ea027c27b009d 0x24c5314975824e))))) (q (q (q (q (w 0x29ee22d8c189367 0x1de256dcb3d17dd 0x155c3be4b958ab6 0x15943b44be98aca) (w 0x1aac46c4bef8eba 0x2ffe04981fa97ef 0x209a28dc5610a35 0x156c3d9421f843e)) (q (w 0x15543bd48278ac2 0x23a2413c8270efa 0x1dea474c1bb09ce 0x1e9260cc55f0ace) (w 0x306660c87750ac2 0x306e38a855f0e35 0x30863b285670eb9 0x3b421184050841))) (q (q (w 0x158c4264421880a 0xcec600876e8847 0x48424387830fea 0x13ac0bd83770f02) (w 0x19f433887e110f6 0x300650b82f0909b 0x259c4c487810936 0x123c2488453080a)) (q (w 0x1c3c2c88091109a 0x1e02426c1f3009e 0x24c4264c27890e 0x1014613484d84ee) (w 0x94a613c4910f06 0x309a129c4eb14c6 0x94c3de867114f6 0x1c3c049884d0e4e)))) (q (q (q (w 0x94e0f9804f04ee 0x2b942438bd70f3d 0x2f5e3f0808a909b 0x10143cf4c278cfa) (w 0xcc40964c298e3a 0x7cc027870f090e 0x1164613848c825b 0x1dbc3c5812d0f06)) (q (w 0x116440d808a825b 0x10143c084870f06 0x1e2c3b7870f025a 0x94c13b81f3009e) (w 0x101447f84ea825b 0x13c38784870f02 0x7840b848ff83e6 0x1e0415282a70186))) (q (q (w 0x1c9c24382cb0292 0x114c22c846b0f06 0x2412061c78b0b22 0x6c40d24c2b8242) (w 0x17940dd81fb03fe 0x4dc2cc82cb054e 0x2ec07487270242 0x1f840be8a6302f6)) (q (w 0x964246867d1096 0x30c3c1877f0e7a 0x9dc0f9804f0e1e 0x24341bb4c2d84a6) (w 0x5f40bd80bb01d2 0x19f433887e110f6 0x30b42038409091e 0x30c47f87830126)))))))) (q (q (q (q (q (q (q (w 0x1cf40f9804f0e1e 0x4b412982770f0a 0x5c41e180e08187 0x1f84275412d82d6) (w 0xf0e5f48b9484a7 0x1eca47fc02b1165 0x1ec246fca0511be 0x1e9a1e1cbe90786)) (q (w 0x28f25cac77d0272 0x4e437a4a3d830a 0x414083800e97d3 0x30be0498a36985b) (w 0x12e216ec09305b9 0x2b9c3ba4c318aa2 0x30d609487749867 0x8743ad4c378e4a))) (q (q (w 0x24a448e872c9873 0x92e12587729877 0x1e7a3fdc7fb03f5 0x2c543cd4c3d8aaa) (w 0x1c342028772962b 0x1c14202872a8ee7 0x122620c46b187f 0x2c605580b1065a)) (q (w 0x1eda196c4871699 0x13e44e547b783e6 0x23360a288cc9397 0x2aaa402c4fd1009) (w 0x33c59b4aab8a8a 0x2d362a38b98966f 0x25da5b3c54516cd 0x233414349778a8e)))) (q (q (q (w 0x28d624f8a34850f 0x1b825b6c24716d9 0x128427746e18aca 0x18962b1862489df) (w 0x211a332c5670cc9 0x157c4904847832a 0x27b62b289ec9243 0x2c225ccc4990a51)) (q (w 0xca41954b0989f6 0xedc17d8a6c8653 0x281a195caf10752 0x2b3c46e4a07825e) (w 0x1c042b086f494db 0x1c6c2b0870c9887 0x1c642b2870c988b 0x31260768928988f))) (q (q (w 0x3a3abc7570f19 0x13ec2704c4b8482 0x21461688850989b 0xa524e8c2ff13a1) (w 0x73410642958376 0x31461cf8448989f 0xae4629c1270525 0x27ce1ff89f298ab)) (q (w 0x8f42f280030349 0x2bca001c1950b72 0x6c4001849d0942 0x18945bd81ff04a2) (w 0x1a442fa81bf0fee 0x4e42e685d10c16 0x8f611686248007 0x16e624788250845))))) (q (q (q (q (w 0x22a2f2c12f08b6 0x21b2001c0930006 0x784058486d820a 0x24c0ff4b7b841a) (w 0x116436a89ae98af 0x9cc06b8a82935f 0x316e16682a698b3 0x75462ec2cd16b9)) (q (w 0x31862b1878298bf 0x22ea62dc1cf18b5 0xaac15281bb055a 0xe0c22989709177) (w 0x2c424b8c451089a 0x7645e04b118302 0x1e1c2ae87889783 0x175e12285d698c7))) (q (q (w 0x147a486c08f1219 0x47a632c195032e 0x34559418d831a 0x26444554ab380da) (w 0x22ac55982a69323 0x3096612879e9567 0x319e38c855d0e35 0x31a63c5846b0e4d)) (q (w 0x14ba635c4530891 0x11f2636c0d301aa 0xacc095447d8dca 0x7241084c6f8c16) (w 0x74427a8b5898e3 0x7560ea82aa89eb 0x2ac2427c225109d 0xd1c2244ab18482)))) (q (q (q (w 0xbec1b08a5a98e7 0xd1c0a6844c98eb 0x1fa410d883a98ef 0x23161d088c49077) (w 0x1c62639cc731221 0x84c5c04c7981d6 0x31ee07289bc9703 0x2ca63ec1bf09b5)) (q (w 0x20e263fc0ad03ce 0x2f143794c81953e 0x1bcc54d875c978b 0x32e06580e09907) (w 0x32163d884230f4d 0x1e8a1a5c35f0695 0x13a44cd4c8791aa 0x1c9c3c187870f16))) (q (q (w 0x174c04186fa9337 0x20c3814c898bb2 0x241e07589069917 0x2512646c8230845) (w 0x1b324a2c12f0572 0x108c19d88d509d2 0x217433888a11046 0x321a647c48d0ce6)) (q (w 0x1b54648c7830566 0x323c55087868dab 0x1b54246867d0c42 0xcec36684228dab) (w 0x1ff2366c8a11046 0x1bec3b28c8f8106 0x19f43f0818504ee 0x228c4158b789927)))))) (q (q (q (q (q (w 0x1ab2415cb770126 0x198c21145ff8bfe 0x12641b5847c8d5b 0x18242ff447d821a) (w 0x264a2ffc6190c36 0xbfc57548a39036 0xe0c36983f310f6 0x1bfa2d6c5ad11aa)) (q (w 0xe8c1244c959146 0x6e418d8a34992f 0x1a8446c848b13ca 0x1e1c27486cd0ce2) (w 0x6e615982b70e7a 0x1e1c09c85ff05bd 0x27922ffc27f043e 0x1b9c57584d514c2))) (q (q (w 0x1b4c36c887b1142 0x1b3619d88d509d2 0x6e42ff85ad0b22 0x9fc10f845308fa) (w 0x16b606786c08373 0x17fe27486b10845 0x108a037c09b00dd 0x4aa04dc8d51062)) (q (w 0x1ac62e6812b8c16 0x1b061b2836d0665 0x1b662a984a50a51 0xe0c1fb80e517f9) (w 0x1fd42e6887f0606 0x20c658e803b0126 0x124c2d5823d0a55 0xcec21186650cd2)))) (q (q (q (w 0x3ac5fe423d8272 0x8f438c87690ccb 0x4e42ff423d84f6 0x32660758b9694c3) (w 0x9fc10f84531061 0x19f43f087f49063 0x83c03e8c9b891e 0x2ad401d84a7044a)) (q (w 0x9fc13b8553047a 0x298464a423d8b22 0x8f42988139147a 0x114c240847d1062) (w 0x6e60dc827f043e 0x9dc2948c970a55 0x20c636c83f2847b 0x114c23e89a10f45))) (q (q (w 0x6e60dc827f043e 0x3212530c96b12f5 0x1e9c09c847d12d6 0x1a220dcc4530372) (w 0x2c7401d45b18b62 0x258410982e6956b 0x21746438c93055a 0x1c543d1848d0ce6)) (q (w 0x9fc10f86d492c3 0x324e19d89168dab 0x249c2118a3d0dfd 0x122c33888230272) (w 0x32542298960992b 0x114c1ff86d50902 0x1b5623e81b9082a 0xcec229892f12f5))))) (q (q (q (q (w 0x11f41ff87a70f62 0x1fc20dcc1b90daa 0x33c29746d58616 0x5e23f8c3f71522) (w 0x287423f492f907a 0x436086849906d6 0x29f2288c2f70a21 0x159c1814961820e)) (q (w 0x1b04037800e943b 0x62c13e8a8f163a 0x2ddc52b406f86da 0x21cc25283fb01ca) (w 0x1ffc03782790492 0xedc23f8aa703ca 0x154c1a588310746 0x6e40a984530a72))) (q (q (w 0x1314501406f84fe 0x14e42a9806f0697 0x201a037c9730372 0xfe223fc3ed0b5a) (w 0xc0c3c146c18db2 0x19c4310882305be 0x2a9c156848f0cfa 0x114c3608383076e)) (q (w 0x9fc3f9847f0a72 0x1fa42d384fe8607 0x154c1a583028b4f 0x1be03781b90a72) (w 0x154c037834b0219 0xa4a037c1b90a72 0x2ec2181c5670272 0x11fc1fc434b830a)))) (q (q (q (w 0x129417e83b707e6 0xb4c57c836b098a 0x1bc29c8553047a 0x10c2037c1b904fe) (w 0x16ac09c83031362 0x123433888230cfa 0xab413f87f307fe 0x1bc29c83bd154e)) (q (w 0x19f211ec4530372 0x114c3c1848d1386 0xef455382ad07fe 0x1bc11e81b90a72) (w 0x1bc1de8aa705a6 0x6e450181b90a72 0x6e211ec06f0822 0x1044501823d021a))) (q (q (w 0x1ec2037c1b900de 0x2e720dcc7351246 0x12dc449423d903a 0xef60e482a68607) (w 0x1bfa23fc1ab1415 0x1b66451817b0d5a 0x1b12356c6ad02f5 0x41c459481d8ff2)) (q (w 0x1a45e44873835a 0x4fa449cb5d1352 0xc0a4d8c0f101ea 0x1a52181c4b71792) (w 0x323435044b797da 0x15fc0e188d900b2 0x136424b86850bde 0x13a415e84b7122e))))))) (q (q (q (q (q (q (w 0x1df43b7833b0d9a 0x7cc39d87790eee 0xac63841c389fa 0x13f418781ab07f2) (w 0x270e16583028bdf 0x25ac21845ef8bde 0x149c16582a50242 0x17be22985ef0706)) (q (w 0x484108807d0db1 0xef40e481f1044e 0xb2c27e83030356 0x17bc546836b06da) (w 0x17be22985070386 0x13f418781ab0979 0x70c2f789c30db3 0x4ec037850708a6))) (q (q (w 0x12dc64941c38902 0x1da464c8718896f 0x1a7e34f86688bdf 0x270e528810104f9) (w 0x1ede3db80930ff5 0x17ba505c87304f9 0x2e743c545ef8846 0x2f2627486a894fb)) (q (w 0x1de43be876f0076 0x8f611e88d497db 0x1fe2449c8731125 0x20bc15282a7039e) (w 0x270c2298bed191b 0xb2c2298bed1126 0x20724e1c45317da 0x282c5f6481d905e)))) (q (q (q (w 0x13c466881d08a6 0x20762298bed1386 0x17ba4e1c0eb173d 0xffc090848d104a) (w 0x32561308b8e9417 0x315a64bc093172e 0x212c43d8c970fc6 0x1f54246867d0ce2)) (q (w 0x3234439803b1416 0x1f8e20a83ff08a6 0x29f45ce88d50f0d 0x19f4339862110ba) (w 0xab41ff803b091a 0x70c5f6881d0fc6 0x4ec240806f08a6 0x12ec25f87208387))) (q (q (w 0x13f4181830f0356 0xc0e3d184e90596 0x13a418186a90ea5 0x1e9c3ba87830f46) (w 0x120403784530386 0xd2c4c186f48387 0xcec27e86cd055a 0x1f8e13d870c8607)) (q (w 0xec13b875d1932 0xc0e3bc877d0606 0xb1c1de816110a1 0x7fc64a8b9e903b) (w 0x19c442587e110f6 0x24c36e848f0cfa 0x114c0b082a70376 0x1a7c2f74a0b858e))))) (q (q (q (q (w 0x4840ee82a68bdf 0x114c50582e70bde 0x224c01d827b058e 0x114c18182c7103a) (w 0x1d4c64c87648607 0x9ec40e88930e2a 0x70c1818775058e 0x4ec240806f08a6)) (q (w 0x84c1568acc8387 0xd7c437430385be 0x86c5ff45ef86d6 0x70e23e81c28d3f) (w 0x114c392896b0d1d 0x2a34330447d8eea 0x11f423d8a030cc3 0x1bc3bc81c30a72))) (q (q (w 0x11f60e1882900df 0xb8a3a9c83d173d 0xb3455343038606 0x9f420a8831076e) (w 0x20760e1853908fa 0x72457c81e91599 0x164413e804f059a 0x20760e1847d103a)) (q (w 0xedc36087ef0211 0x78c5268a55154e 0x2dfc1b58a8d04f6 0x14e423e881d0592) (w 0x5140b5447d8386 0x14e423d8660903b 0x11f60e1847d1406 0x1a64d4806916b9)))) (q (q (q (w 0x1ba330c2d50695 0x1bc2f881c3021a 0xb34034406f8386 0x2ecc1d18873001e) (w 0x70c23e806f0a72 0x1f40ce820a80df 0xb8c0be82690426 0x43631087e10c0e)) (q (w 0x9cc5378105001d 0x9cc11688b0820b 0x2d842f041c38352 0x31c401d447d8b22) (w 0x17c6106803a8bc3 0x1c2a418c4611289 0x21a43924893955e 0x2e2a4a2c7750ef2))) (q (q (w 0x1be24b5c179123a 0xb2449940818102 0x5f2526c1c91417 0x2cec3d24a7d8106) (w 0x295c27e812916c3 0x1c6c0758c990076 0x2ea40c281870e66 0x133c57a87ae96ff)) (q (w 0x7ec28184bf033a 0x2e2e2de875895eb 0x2fb613d878909fa 0x98435587e1173d) (w 0x1c0410e85f90a0a 0x116c5b045f98126 0x2ffe0e481f096c3 0x301c494825f1161)))))) (q (q (q (q (q (w 0x16343998891024e 0x2a843d94c078ef6 0xbf4325889b0c42 0xbfc184839506f2) (w 0x1e9424383fb07ee 0x1e245d484150fea 0x11e43bd4c5784f6 0x20c4c9812118ae)) (q (w 0xd541d981f498af 0xddc248848f062a 0x1ef440a867106f2 0x1c040418c570ba2) (w 0x151c3c987ab0302 0x2b942474c57821e 0x2b7458e848718e3 0xc0c30f880f0392))) (q (q (w 0x1e245f68c070392 0x32365d4825904f6 0x2e2c08c811b18ae 0xde208dc27b0f12) (w 0x27143804c5793a2 0x88c3bd8c9580fa 0x21ec1718aa106f2 0x325e33e86710c42)) (q (w 0x3c17e83471601 0x1ccc3d283a1072a 0x123c229846b08b2 0xc2417f8bed192e) (w 0x1e245d485bd0076 0xfdc1fd8a5104f6 0x11a580cba9082a 0xc3c08f817500ea)))) (q (q (q (w 0xfe417c83c5055a 0x2d0c2a0832514e2 0x15ac2c685310a9a 0x1dea192cba9082a) (w 0x2a843d782ad1696 0x84c31084e905be 0x123c241867d11ca 0x32341928553097e)) (q (w 0x121c02787a508b2 0x2ea420a858d1602 0xc9608d827b0f12 0x1ccc3d2807312c9) (w 0xf16229846b08b2 0x1ccc3bd80731039 0x130415682bf0566 0x9ec3c48117078a))) (q (q (w 0x40407e800f0236 0x126a039cba9064a 0x2ea45f68a1712e6 0x1dec19a8a608237) (w 0x14440e6828716b2 0x46c243804f0f4a 0x131424d85530b02 0x1cc3d98bed142e)) (q (w 0x46e2298ba9082a 0x1ecc08d8a031919 0x9ec3c48b8b00e6 0xb5c1668c068237) (w 0x9ec3c483258b16 0xf1603987b30236 0x46c1e284f705e1 0xc921e2c0730f66))))) (q (q (q (q (w 0xf1450b849b09e6 0x46c13d878917da 0x1ce5d480730f66 0x46e20384090c5d) (w 0x24ca192c2db04f9 0x1cc19243c58392 0xbec1be44c184b2 0x2c22a0c32911c6)) (q (w 0x24c01d8ac908fe 0xa3a40ec70100fa 0x18a42ed863d0c66 0x124423184590812) (w 0x27941bc8377091e 0x1ef437388150ce2 0x2dfa147c17d0ba2 0x2072314c1851722))) (q (q (w 0x24c01d862909fa 0xdf41a98369051e 0x1eac1948541097e 0x1c6c07585470f26) (w 0x13043c4870100e6 0x11fc5bd428f8f66 0xec27e8ac90653 0xda6380807d0126)) (q (w 0x96012833314e9 0x1e245648bb103d6 0x11ac64c45418e02 0x1c6c01280750e66) (w 0x9611587b300e6 0x1cc01285410075 0xa3c31487890e02 0x1c0426087890f66)))) (q (q (q (w 0x18cc0088306804b 0xfec51485db0212 0x124417f83350812 0x2054338837906ee) (w 0x24c5cf85d10f7a 0x1e942438b1d0eb2 0x114c234845b08ca 0x1eac0c28b7f0e66)) (q (w 0x3ac2a38ba90f26 0x13043c480730e36 0x133c3da428f84b2 0x171c10b84c309fe) (w 0x214c01d45419132 0x18cc18380230a82 0x18b42ed868b0d3a 0x12441aa84070812))) (q (q (w 0x19c41bc8377091e 0x17443de86e7102a 0x15ac14783690ffa 0x151c3c987ab004a) (w 0x1e24039871b01d6 0x1cca011c7010982 0xda40c28b7f16c2 0x1ff45cf803b09fa)) (q (w 0xffc248867d0fc2 0x3ac5d487010046 0x13043c480730e36 0x5c03880a28047) (w 0x16cc31983070002 0x10241aa862f0bb6 0x12442478159080e 0x1c6c3c987ab0312))))))))) (q (q (q (q (q (q (q (q (w 0x214439940018142 0x13f4000848f16c2 0x19c42da85471752 0x20541bc83770f7a) (w 0x1c6c075817d0ba2 0x1e24011808300e6 0x2bd444c40018982 0x43ac821d0bf2)) (q (w 0x20541bc837705fe 0x5f42e886e70bea 0x3ac01180a10106 0x98a000c0730e36) (w 0x5e415e87d103f2 0x181c16f8aa105c6 0x5e07586210fc2 0x8e19d81bf102d))) (q (q (w 0x9610980610161 0x2252039c7bf1541 0x28e10d809301da 0x82456b81cd0935) (w 0x6a427e822708fe 0x5f2058c0010ed6 0x1ef443d81f998ae 0x9dc10d8788851f)) (q (w 0x2c5a15ec0010ed6 0xda6000876b04f2 0x1a8424783590a05 0x152432d44c18ce2) (w 0x41b4810f0816 0x9dc60f87888a83 0x2d4a2a4c0010ed6 0xb8c343861d036a)))) (q (q (q (w 0x39c07480590b2a 0x5f40fe817b03f6 0x15243de87cb0126 0x1d143c985410e36) (w 0x43b582770f12 0x152622b848e8a83 0x43b582770f11 0x17e60e682088b8f)) (q (w 0x1fd2314c88506ed 0x121c17f87a5110e 0x289c1fb83f900fa 0x31643bd84fd151a) (w 0x43b5826f04da 0x1a1e3a584908c7b 0x2c4380869d8446 0x9e431e879d162e))) (q (q (w 0x18f6000876b0b8e 0xb7c30c860918a5 0x18f444d87331122 0x8b412780d30192) (w 0x18f63bd85c70b1a 0x22543a5c2230e01 0x13f4513807d0162 0x1dac13980e5185a)) (q (w 0x2c60d485c70002 0x18f6000876b0c7a 0x88c5a080970e01 0x2dd40078b0b0426) (w 0x1dac31e81c9059a 0x218a31ec5c70002 0x1dac00482cd09fa 0x84c58548178002))))) (q (q (q (q (w 0x72c41b481d8b8e 0x207427e80010ed6 0x22343b5481d8c7a 0x1f44ba48518002) (w 0x1ccc30c87bd111a 0x207415682d705be 0x18f40e588170ef6 0x18f62e380010ed6)) (q (w 0x43b581cb1119 0x1ccc156812c902f 0x4b62e3891505be 0x39c074840917a5) (w 0x203c53e8491091e 0x4b430c861f0f7a 0x18c02f8701031e 0x340258817012a))) (q (q (w 0xb6c3a287930f56 0x43b582790e36 0x17e31e87b30b8e 0x2efc096c0e70b41) (w 0x5ec0be805b0812 0x441bb8491091e 0x1f43a287930f56 0x203c30c887b0f7a)) (q (w 0x16c2d042db8c3e 0x10242478377177e 0x1c6c3a287930f56 0x1ecc000876b04f2) (w 0x5f407484910c7a 0x21ec3de807d02f6 0x2dc30f880f0c32 0x18f43d982db001e)))) (q (q (q (w 0x43b582790e36 0x90415042db80be 0x3c04b874a8543 0x1dec15681c90542) (w 0x245455082df0e66 0x43b582db05c6 0x17c31e87b30b8e 0x8b405842a190a2)) (q (w 0x2a8430c86090522 0x6ec0e4877b0566 0x18f43d9805f0542 0x171c000876b0b1a) (w 0x17e0a48b548003 0x1d6420484070a81 0x2eec16f40b18002 0x7c02c85a08543))) (q (q (w 0x5ec0fe81fb0176 0x24c3de87cb173e 0x13c1478b72803f 0xffc2e380b10e36) (w 0x1d6404983690f3a 0x1a1c2e340b18002 0xa3e0008759057a 0x139c2ba858b0f65)) (q (w 0x2c216dc453055a 0xa3c0008759057a 0x44c05c81788003 0xd9c5ac40b181ce) (w 0xa3e0068b2c8173 0x2a3215ec7e102f9 0x1f1c0bd4367868a 0x150610d809306d3)))))) (q (q (q (q (q (w 0x22722e3c1bf12ad 0x11343d2463d8126 0x6ec3fd8121085a 0xcd426687af16b2) (w 0x1a643da44cd89ce 0x5ec02e84cf0176 0x842fa85a903f6 0x133455e858f0fd6)) (q (w 0x43a2879306ae 0x10b414686ba80bb 0x7c0fd817b09a6 0x1a8442587e10fa6) (w 0x1e4c02e85030d56 0xddc1bc80010e8a 0x124443e837880bb 0xd5e15f8b9c851b))) (q (q (w 0x218221ec43d1485 0x8743dd44cd8ad2 0x15a603e888c89a7 0x1a6633e87e102fa) (w 0x1c6c58b80ed0922 0x121c3ce827903ae 0x15ac0de8a05104e 0x11a4232862c837b)) (q (w 0x3b434c891b11f2 0x1e7439982790e36 0x107424383db0c6e 0x1ecc00087930f56) (w 0x75c263827f037a 0x19bc21d834c837b 0x2b84532886f0bde 0xf6e2c884f30ae2)))) (q (q (q (w 0xa9c0f4843b0b15 0x10ac2c882cd159a 0x237a232c1c907b6 0x6f62328be7037a) (w 0x207c2c881cd106d 0x79429a4465837a 0x14d62c884f304ae 0x207c60c882708ca)) (q (w 0x1f1435541bd837a 0x17be04c88c888cb 0xaaa31bc0951389 0xcaa155c241019a) (w 0x2bc214fc241053e 0x12f2068c14b01a2 0x52c24446998352 0x1f404985e08d77))) (q (q (w 0x198c21a45e18b22 0x1d2e1af834c8cc7 0x1fd23dac2cf17c1 0x1dd23ddc1390cc6) (w 0x5e240bcc3b12d6 0x27d2043c0870be6 0x73447e481d8436 0x1644112820e90a3)) (q (w 0x221e2c889c890fb 0x292a448c3d702f1 0xb0a44dc59104da 0x117c22e84350682) (w 0x2424182830110fe 0xb0e19d86a7127e 0xc062c881cd1755 0xc16251849d0d19))))) (q (q (q (q (w 0xd060c9819709b5 0x1a9c18282e90585 0x24fc34883410712 0xf8a161c5590676) (w 0x5fe21a817f06e6 0x5ea182c2ff017d 0x239c2c743418102 0x6c13a803c88bb)) (q (w 0x117e22c848c84eb 0x2b12346c67107fe 0x153c60446a782c6 0x1514287826491cf) (w 0x167417183910362 0x1c2f983b10c9a 0x3c402b857713c6 0x5e4219862110ba))) (q (q (w 0x208c33e867302f6 0x117c49887bd02aa 0x1e7c2ac84590d1a 0x1cfc3cc83ff11ce) (w 0x5243cb81210f1a 0x20bc3b182cb0022 0x15e273878104ea 0x1f407286a7023d)) (q (w 0xe46090817b02f2 0x47a287c459091d 0x2d405981630056 0x25c5e140b38082) (w 0x5d22acc0410d4e 0x123c229855900ea 0x186433882e30f02 0xb2c02b83910f7a)))) (q (q (q (w 0x1e0413a882f0082 0xe4640982e280af 0x162c3cf855988b2 0x5960a4879702ca) (w 0x47c07287c105c5 0x20bc020812102ca 0x1e7c407845e82cb 0x153c17185870c3e)) (q (w 0x1e5c0b283ff0f02 0x1e0413a82cb0292 0x2ffc5e1416580ae 0x2f8a0b1c21302c6) (w 0x1a343de817b00fa 0x4842a785870f3e 0x20bc02081490f2e 0xb2c02b81650426))) (q (q (w 0x162c3cf457784ea 0x2ac52b816708b2 0x15dc08f80e50056 0x15c0b2821302c6) (w 0x5243cb81210f02 0x9d441780410596 0xcec4c14057947a 0x58e0c08056823f)) (q (w 0xf20b2c0df02d9 0x59e0c0805708f2 0x5ac06f865d001d 0x15c01e82cb00ea) (w 0x1d40b542758302 0x8ac408878082d7 0x1d40b880ab08a6 0xb2c13a80410302))))))) (q (q (q (q (q (q (w 0x59c02b8751007a 0x6040b540418302 0x272a02bc03d0596 0x1fac3cd8ba903a2) (w 0x5ec1bb842d0676 0x19c440787e110f6 0xf43b1848f0cfa 0x59e10d87c48157)) (q (w 0x5ae04b88110ea1 0x1f840be89b102f5 0x1cfc24780ab0cfa 0xf413f87630f1a) (w 0x5ac007804b00ce 0x5c42298a3d0f02 0x58c02b80df00ea 0x604165804100fa))) (q (q (w 0x3a020c03d02b2 0x251202bc09516ea 0x151c3b440ab9866 0xb1c15341638f36) (w 0x9d6252855282d7 0x139c2748ba70f3d 0x11e428082e288f3 0x1d8a280c553097e)) (q (w 0x126445245778506 0x1ed4395465d8f36 0x114c22c845b0f3e 0x23640a4865c8d1b) (w 0x139c4b48855109a 0x1a343cb84530a06 0x1d8c5d4803d163a 0x15dc01d839108ca)))) (q (q (q (w 0xb141128acc8aef 0x1a3627e865d8392 0x2e1c23c88f1173d 0x1e04346803b04f6) (w 0xf43b18ba90aee 0x74444382fc88f3 0x13e44b98a81098a 0xf42bb87810d1a)) (q (w 0x1e6c24c8a090a76 0x11e63b18ba908f2 0x20222bbc04f0835 0x7244e2830300fa) (w 0x2a4c230809a8d4f 0x2154090814b02c6 0x1fe439586c510ea 0xb2c0f682cd001e))) (q (q (w 0x271402b8095055a 0x88c37c847f0392 0x1e0427e84790426 0xf43b18ba90d1a) (w 0x114c2358c0280af 0x9ec3958b87172e 0x1e0437c82c5147a 0x2ea401e821b043a)) (q (w 0x15c01d84790ec6 0x1e7c2ab8ba280af 0x1e6c16582cd0e56 0x7b412e44798f02) (w 0x974162847884bb 0x9a212ec03d00ae 0x1c4c5c387fd03ee 0x1f8430386cb04f6))))) (q (q (q (q (w 0x15c3b185570d7a 0x21141ea44798ea2 0x1c4c02b8763170e 0xa8c13d8121045a) (w 0x1e7c29c87ff054e 0x97401e879b08f2 0x28242a68a8087ab 0xf561ea849909f2)) (q (w 0x2a04443853b1619 0x25cc27c81d11412 0x155c4d644798932 0x2a5413e47978436) (w 0x2f8457c836b0a02 0x1e6c3cb879f0a72 0xf543c0821b08f2 0x97402b803d0ea2))) (q (q (w 0x1e6c365879e87ab 0x84c0f4887515f2 0xef45ba81c913b2 0x15c12e83d509fa) (w 0x24c3ec425d807a 0x9321eac21b0fd2 0x5405340d781ae 0x3ac2f985af0922)) (q (w 0x2e94269883b00b2 0x1e3439f80810682 0x1f2c3de821b0ec6 0x203c30e85b50c32) (w 0x1be43a887e90c3e 0x20631f8a40802b 0x298c07a80590246 0x1cfc44a817b03f6)))) (q (q (q (w 0x1f2c3de821b0f1a 0x1874373861910f6 0x24c3f4861f101e 0x15c4d687630e56) (w 0x5402087510436 0x545c38b9e802b 0x1d443f486190f7a 0x114c46886dc802b)) (q (w 0x15c0f189b703a2 0x1e04164825d1266 0x24ca00ac03d002a 0xd060ee81e915f2) (w 0x15c3b18b870ea5 0x7dc5c385d288f3 0x974612827b00ae 0x1e6a0fbc0150ea2))) (q (q (w 0x7dc49981d10d96 0x543cf805704ba 0x1d4413d8479007a 0x30920fbc03d058a) (w 0x15c23cc9ad04ba 0x1d440fb87810436 0x13ec1814015802a 0x9743ce41f783ae)) (q (w 0x13c41a2886e8a03 0x1b2e46887d28b5f 0x1b2c13281d7115d 0x9442d2475182aa) (w 0x884468890f0dc6 0x186416f82e303ee 0x1e640ac82cf0ea2 0x9462b5827f0e7e)))))) (q (q (q (q (q (w 0x17ca2d2c45b0865 0x1e3439f817b0112 0x9a411682a50242 0x1fac40c85a904ca) (w 0x884468859d0dc6 0xb8c0fb82ad0576 0x1cfc3cc861905be 0x140428382510e56)) (q (w 0x1d8c02b80150f02 0xb343a84251807a 0x5402b876304a2 0x9462808507007a) (w 0x2e1a15dc6c903ed 0x1cac37c82690082 0x1af448a82230c0e 0xaec3658619135a))) (q (q (w 0x141c128879f184a 0x15c3b187810a02 0x2e1a020c03d002a 0x7245be42519706) (w 0x9443958bad0f3e 0xf41328269045a 0x206402080150ec6 0x15c3cd855d0dc6)) (q (w 0xb1449942518a02 0x10412881d704ba 0x1972020c03d002a 0x94601e801509f6) (w 0x214c0c380830df1 0x2e0c3958bad0f3e 0x26fc2d48b8702f6 0x15c12e88d10fd6)))) (q (q (q (w 0xef40908251002a 0x1e7a15dc03d002a 0x9443cd82c917b2 0x15c4a4803d0576) (w 0xaec164879f0aae 0x946128879b007a 0x94430c88bd0f01 0xf41e280148577)) (q (w 0x1b2a15dc2bb04ba 0x15c26382bb04ba 0x82410984788577 0x1e6c0ce84fb03ae) (w 0x10412887810576 0xf6c02b803d002a 0xf400a82bb0f36 0x1e6c00a8b1b04ba))) (q (q (w 0x19243f540158576 0x158c19d845c807b 0x5f407a81228083 0x3541d3405782f6) (w 0x1d7a128c3b7087e 0x157c3c1425d978a 0x100c31742bb8f12 0xe7c12643a78802)) (q (w 0x4bc2d243db8742 0x11762b087d2887f 0x6dc00982551169 0x45417180b10226) (w 0x12642e5425582fa 0x11240a7844a88f3 0x95612a82de829f 0x136a280c7c105bd))))) (q (q (q (q (w 0x25ec39245a591ea 0x8dc4ab45cb8e5a 0x163459546c98a8a 0xf8c1d683928d97) (w 0xabc2ce43ad87c2 0x25740bb85f30526 0x1be635e85ab108e 0x2bc2320c6410a05)) (q (w 0x1b1e006814b0d8e 0xdda3a8c973103d 0x1f8443d817b085a 0x24c247867d0ce2) (w 0x1f14325805c885b 0xb345db405d8126 0x1d8e27385028ea7 0x10ac5f385711831))) (q (q (w 0x1d4e27d87528f2f 0xaec164827705e9 0x84c3a9803b0436 0xbd62158be71832) (w 0x123c33b86e70ec5 0x1d4e17a879708a6 0xec229842d0f49 0x282c5f3442d8f2e)) (q (w 0xaec13b8c190576 0x1d8e60c842b03a2 0x114c3b182f51065 0x19bc3a542f58f2e) (w 0x75c27d8c4d10de 0xbd41568a230ea6 0x1e5c2158c19085a 0xb241128bb685eb)))) (q (q (q (w 0x2c2c15d442d89f6 0x2edc1098be7085a 0xb3460c842b09f6 0x3072216cc1917ce) (w 0x9dc499466f81a6 0x1d4e5f38c190592 0x1d8e21581d11831 0xa8c09081bb0ff5)) (q (w 0xab440547979176 0x86c45d87970242 0x1d4e3b187528f2f 0x21a3b1c09306f5) (w 0x11a404688610246 0x1ef43968b4700ae 0x27d430c82cf0636 0x1e3c3d087e91616))) (q (q (w 0x30641d9821b0e82 0xaec216803b17ce 0xe4417a855f0ea6 0x10b401d82bb0436) (w 0xaec10d86870ea6 0x1d94216803b0ea6 0x15e13c82f50abe 0x21e2a0805907a9)) (q (w 0x192c04385a10101 0x1e3c3e286ab0cfa 0x24c44a80e701d2 0xec3a982bb0436) (w 0x15c60d8741085a 0x1e7202bc2f50abe 0x2d62040c71b0146 0x2c1c1ef40878882)))))))) (q (q (q (q (q (q (w 0x236371883f0faa 0x1c6a051c21b11b1 0x215dc71d0aaa 0xd7405c42f58a86) (w 0x10b615682a68173 0x1e2a1dcc3b90755 0x22143b144418436 0x4842164541973e)) (q (w 0x5340a28ae4885b 0x11f60d4847c828b 0x157e24d859115ad 0x121c0618ae51021) (w 0x157e46680090abe 0x28c23a9c7e90185 0x31c40e7814d0c26 0x157c3a9861f101e))) (q (q (w 0x11f4466826d0076 0x2cec037447d8486 0x10dc022455f8b22 0xde2309c6e50a52) (w 0x11dc4c443cf879e 0x1ed619d88028ea7 0x47a3ecc7ed0fe9 0x2244085480988b2)) (q (w 0x202e41187bd0252 0x484419c2430d89 0x18643de8905102e 0x1c1439380ed0fd2) (w 0x107417a85470e46 0x211e4058618908b 0xcd433c88310edd 0x21d450d84990376)))) (q (q (q (w 0x19e427487868cf3 0x15f42bd84e70a62 0x28343c3467988c2 0x31b429684990a62) (w 0x26a4034815101aa 0xab415c876f0486 0x1d7c40586d30cf2 0x5642308847122a)) (q (w 0x107417a85470b1a 0xedc587817288c3 0x2e6402283bb073a 0x24c3dd40458932) (w 0x10d21cec3350706 0x16a4333817907ae 0x14bc11682970c1e 0xec3b78139073a))) (q (q (w 0xcd41cec1cd03a2 0x21d450d84990376 0x163427384e90f0e 0x6ec1ce460f85ea) (w 0x126452383350b1a 0x18f401d439d85ea 0x13143e4880505fe 0x1dbc29d813905fa)) (q (w 0x7bc0f68b9b008a 0xcd41ce84e11572 0xf1c27c8499148e 0x151c3af841d05ea) (w 0xe7622c83ca808b 0x5040dd8afd0dd1 0xf1c2c689a916ba 0x1c3a1e5c2f50486))))) (q (q (q (q (w 0x1a5c13c87e11856 0x1dbc16589a90796 0x183c0228787073a 0xbd42a387270ebe) (w 0x1fa2022c461083a 0x6b445980e50f82 0x5040e4803b001e 0x26a40348b5d0242)) (q (w 0x2cca1e5c2f50596 0x183e27e885716be 0x183c01d82791089 0x118420e83cb0d8a) (w 0xf2e17a8243008a 0xea31ec4591331 0x4841de8679972e 0xb2c31e87e102f2))) (q (q (w 0xf2c22c84610e46 0x8543e2463d8a8e 0xef44f1859d0076 0x16c09086210b2a) (w 0x247c4b689310cfa 0x3cc1e980f707ae 0x1142c684590c7a 0xb2c3b387390ec2)) (q (w 0x11842a383cb0e46 0x1bcc27e89c481ef 0x1f404980830076 0xf5e04186f28797) (w 0x5f412a805509ad 0x18843f085c51142 0x1dcc246867d0ce2 0x1dc439d858d08b2)))) (q (q (q (w 0x2e34274870d0eee 0x1de42a3875d04f2 0x3dc24982f50932 0x156202ac3c7008a) (w 0x1d74402803b0436 0x2ab451344618a8e 0x6a427e855995ae 0x1de417987628b3b)) (q (w 0x2afc274864b07b2 0x86c04985a70f8a 0x118425f859d0076 0xf1c07b875d00aa) (w 0x11602282f50a8e 0xf8202ac31709fd 0x83207bc40501de 0x14e44be42f38392))) (q (q (w 0xd401988b287c3 0x118601688fe806b 0x9ca31ecb37001d 0x316c0074273835a) (w 0x164417e8a8d12c2 0x1ba61b0858a8da7 0x164423987bb889a 0x1b4e12086d28f83)) (q (w 0x1b4c5598009053d 0x10ac46f89cd0f82 0x164415389a9054a 0xec13c8080853f) (w 0x9dc63184c5100a 0x20f40be40818936 0x68444c46d38b1a 0x319c04980ed1086)))))) (q (q (q (q (q (w 0x121c02788d1162e 0xec215849b0b1a 0x1f060a6800e8343 0x3e438d86d50029) (w 0x1b5612c82f701d6 0xc3424d84c50971 0x24c36a86d3033a 0x12e60f18adc861b)) (q (w 0x1b4e27e81ab1495 0xc36186803b0936 0x20618680810ed5 0x20436aca8d12c1) (w 0x20617b830d0ed6 0x10ac040885905e1 0x9343cb430d91be 0x207c46f89b718c6))) (q (q (w 0x2c186809309ee 0x237c01d808110b2 0x1b62405cb1d0856 0x31d428e48318936) (w 0x10ac04088591062 0xc36186881f11be 0x30c2418c2771015 0x20f654781ad061e)) (q (w 0x162c14d80930f2d 0x126c41e832b18ea 0x20442c800b0012 0x207c40588df0856) (w 0x20c4631830d0076 0x10ac040885905e2 0x52c558408191be 0x316a186c00f0537)))) (q (q (q (w 0x10ac186832b829a 0xc36040881f11be 0x1e5e00681cf14a5 0x10ac3cb86c7001d) (w 0xc361868081103e 0xc343cbc14b0f81 0x206215881f0102 0x1972186c4fd0075)) (q (w 0x202e040881f0b22 0x13c418cb1705b9 0x1dac07c880b0076 0x20424388d104ee) (w 0x86c0d0480b8856 0x318c04085910076 0x1a9c40f41a19016 0x1dac111870101f2))) (q (q (w 0x202c63181a1037a 0x20424388d10b22 0x1f1463140818856 0x14720d0c0811016) (w 0x123c281845309ce 0x68433e86ab0a3b 0x20640f88df0102 0x68617c853f0c45)) (q (w 0x19f440f851d11bd 0x188e3e2851d8d56 0x24c01d82771499 0x1472353c81f11be) (w 0x9dc3b485eb0fc2 0x157431187870d4e 0xf1440f451d8102 0x1e1c13d8b14878b))))) (q (q (q (q (w 0xf1401d821b05ba 0xf1c28e876901f2 0x26421e2c0810aba 0x1f34090829f08fe) (w 0x207c1e38279162a 0x88c37f821b0076 0x84c1e2827718c6 0x1476040855d0a3a)) (q (w 0x147407682790e31 0xf16040855d078a 0x147640f82cd11bd 0x3a311c4871639) (w 0xa940a6814b04e6 0x9ce215881f0a3a 0x23e4089815d05bd 0x170c30c8671162a))) (q (q (w 0x23440aec5cf0f7a 0x9cc072810702f2 0x3c398827918ce 0x4840a58149029a) (w 0x2042ae842b054a 0x9bc139c81f0a3a 0x1a9e2398a6c84df 0x1a9c51f86d505f9)) (q (w 0x57448241a18342 0x1cc40d088d101da 0x164c14f81210292 0x237c2158c6704de) (w 0x207c28e80810aba 0x68614f859282bb 0x6820aec27902b9 0x9040ae800f029a)))) (q (w 0x147440f842b04e6 0x12e40aec27718c6 0x207c46f851d0b16 0x5418583f48343) (w 0x39407580f90e32 0x137ca570ed2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(1,4206339583997645340719),(2,3874194599633979097127),(3,14794586003383372562438),(10,14362787926),(11,589408606575523490700873926110637325369350),(13,117660630597718),(15,15238852613418789494818),(17,3948013091778749390862),(18,396187664055295053276566831153),(19,109962371203209),(26,1094484123408851079),(28,10035141375435468800007),(29,1425454),(30,22482468982),(31,1712272),(32,531484136839012394),(34,7084112739684938604602),(39,14966702233),(42,202317387866183),(43,16242131067),(46,599230082514238566432894222383),(47,120409073991837),(52,1094478076094898315),(55,133605495619799),(57,157788307726395),(64,133056611442802),(67,8707921670214073532571),(69,157236270161967),(70,549711571813479421736699748374),(72,16980222109),(77,4612167954171158822938),(78,117659959230615),(81,1657393389530259503),(85,8634058113479887765518),(88,1288183430961635347),(89,4381515510643743258064598974210183),(92,129206643695786),(95,133056477839526),(97,122607827943471),(98,127242468005662085500534803),(99,8117414157133615882380),(101,116562393759893),(104,70730351788215666627207306),(107,133055068422323),(113,116560246309013),(123,12618104419006816903193),(125,118477903405421912725274630),(129,133606435119305),(130,7932924208295196278922),(133,1558314196654506013),(134,1072128011564532491109081210902),(141,15052993573043099418649),(143,58830046846993),(145,15089733908563463725062),(149,15385679000908801212475),(150,123615100178949695544049670),(157,138554170359931),(158,22416023695),(159,1825580289944514897476308764278790),(161,8966117539901095518355),(162,1135009920837574749),(167,67103500542408130997485714),(169,119859250954395),(170,3383607),(174,1089999767583776891),(175,11585073225236054728730),(177,1053959972763656298),(178,66496823744058005826723980),(179,29058670639),(180,981902378725490711),(181,869297543829495962),(191,57496048109920639436951885544996159510),(198,534848131166699065170480726152),(205,1819509228529057826),(208,1089999767584079995),(209,1324083581899038743),(210,1324087979945549830),(218,197919140020263),(220,104581381609606656260014171),(222,8929228535009385603186),(225,453138950417630017645032464410),(226,1342130966160039946),(227,1342130966965346314),(233,7545972485668694524207276902482002),(234,842270998598467723),(237,1540278906819895321),(250,247614909629780805311978291224),(251,1441281085925613633),(252,12323713192791696400398),(268,98412129607727),(271,138553096355963),(286,4612167954169413992495),(287,157236001693713),(293,1089988770051088470),(296,121510397894811),(297,238050106269721),(298,435608955238972847604703897867519176917002),(299,130857655943345),(302,13577668429443907780662),(311,38884422091637279086341381336098111514),(312,70126036465887687812366510),(314,134155654070471),(321,535964093476372527),(323,9335110969819441619101),(326,5906153486),(327,1071953480082743435),(330,11585325460900115079194),(333,1139531114798833811),(336,123624471534807940591845410),(341,842273747041968275),(349,1135040157205880856),(350,29058318350),(353,4612217506412517613655),(365,1089933789302071357),(366,5905965078),(376,139102986535112),(377,1071959527463968910),(378,16241320023),(384,1058470172212830383),(385,11806988166701509853249),(386,133056477577287),(387,1468220762355195910),(390,1957934),(392,1017936125694886031),(398,130307094601894),(400,1139540462795325640),(402,12215058497),(403,62871485144761566481203340),(404,71937580309202287578980494),(405,139102919286923),(406,1094495120471548039),(407,130856447975590),(408,48384350478361),(409,70427603630808318149271692),(414,3022936),(416,1139514072368595121),(417,12175328519691929477130),(421,869298093920854161),(427,1441220604597755933),(435,1058466323519693003),(436,35737349341198),(447,23018946630),(448,4353827965996922126406),(450,1071985917487964314),(451,7248609368),(455,12470404365078758055954),(456,6174548016),(457,12470512453668838203410),(460,999917329071677587),(462,68725584355387),(467,15052993573043837698114),(470,6937420967582946143707958096347154),(476,1103514964244193426),(478,103366643802266),(480,139102516641963),(481,138554170097787),(482,1089999765301583959),(485,102816551452687),(486,50033684881430),(487,1504267702456999950),(490,4362461226),(491,100065222246415),(493,986406530055585971),(496,139104529907889),(499,6174621766),(519,67078128525338),(521,119311441690777),(528,64877293658137),(529,1558304301117038618),(531,67078128885837),(532,123623216985055448724119566),(533,133056612221051),(534,102815746203675),(542,8781708649257825427667),(543,12765696388194294521885),(544,1135012667535532079),(551,563008781655957551),(558,227057070923835),(559,193522435842136),(560,1094477526070321287),(562,24763703344),(572,8966176088345451774090),(574,9298163418683137220747),(575,1071953480082661511),(576,138553297944732),(577,6980075568),(586,23757406307),(587,23757471843),(596,13023950805777125031962),(601,9335124487216131956941),(603,563008783870820443),(608,27649482800),(609,197919140020264),(613,70126036465887687812391086),(614,168800493185677839290464912911126164422714),(617,166029410254865),(622,8191340768109532520602),(629,157236001628185),(631,37480722275694266527842370),(634,129206375235771),(640,35738154647574),(647,23623344219),(648,121510666248348),(653,517946946456313882),(654,133056611983483),(666,1139539913308070065),(667,7545972485668694524207276902219826),(670,1139544312226996437),(672,40686628233238),(676,23623065677),(684,1071980970490847398),(687,133605629862103),(692,100617059385359),(694,176480005873712),(695,549504030087807023),(696,139103993299131),(699,8228225255655572308142),(703,15089887047994768236578),(711,28455157878),(714,14351864145614343323654),(715,15237560103419438186538),(716,14499438098204019736582),(717,1292558934397468686),(718,124259176734895),(719,14942159955973048975366),(720,15089733908562725388294),(721,1842027226665910306),(722,4501537037571609673770),(723,59380607754287),(724,3514655),(725,3547451),(726,12483715223),(727,9335110967619747274927),(728,2957581),(729,3350797),(730,3481873),(731,3547409),(732,58830046847002),(734,65425304379439),(735,19194404878),(737,3449113),(738,3547417),(739,36876591411765184360210458),(740,247607957310049706232072331270),(741,104580127014836859749089308),(745,67078128320526),(746,29059375118),(747,1094498968963309715),(748,64877293428758),(749,14499591248083033849922),(750,1801505279541166134),(751,1765476482522202166),(752,122608097214479),(753,3186983),(754,58829979475997),(755,3350823),(756,3219755),(757,157236001693710),(759,8781501455632251830406),(760,1071953479747092526),(761,14351864157160289263626),(762,3481903),(764,1071985915743035558),(765,1441220604597854256),(766,788210208870621318),(767,37783433390987533661986842),(768,4706053855020639513415508895776790),(769,3187019),(771,3547447),(772,3383611),(773,3416379),(774,14942159963120948363279),(775,65893357075537457482793115),(776,3121467),(777,9003105606939493245142),(778,3350845),(779,562985691509047338),(784,3547457),(785,14698602671),(786,11585037213481465954351),(787,1819519678050648118),(788,19260850190),(789,1837534076560130102),(790,14942313105852063088706),(791,15052993570294320398402),(792,3187015),(795,1071959527396614283),(796,1139544860908855483),(797,3219787),(798,846779544417419398),(800,59378594349070),(803,133606435135689),(804,3514703),(808,3383639),(809,121510599155912),(810,130855172620393),(811,3514711),(814,130854837248175),(815,8117414157133615939729),(816,1139516820342153361),(817,10588980587497104424986),(818,562999985160249369),(819,3514715),(821,2515266406971510306941989988876316),(823,981883135527706767),(826,1067475172176052429),(828,11677696022),(829,8191340772507713495179),(831,3219811),(832,1058473470210654343),(833,27112915043),(835,5906112560),(838,12953542831),(839,190222692999197),(840,3416427),(841,2351192),(844,1071980969417171119),(845,1058448728514674830),(846,5906112529),(847,166030618255402),(849,20771581006080498721295233621917253666),(850,139102985822269),(852,59379802447919),(854,481935743770640398),(855,3449203),(856,10589525541744317792315),(857,2842959),(858,68725382848571),(861,1004420377198420115),(862,28992028790),(863,238050374803478),(864,9003105601441398145174),(865,175926223003677),(866,12550815898),(867,1053964373293752467),(868,4501523500381562552346),(869,13356005724747259985962),(870,71935698502586847868969020),(871,59377990467632),(872,1950123513528860694),(873,124258304254087),(875,409875950441259037),(876,124259243778183),(878,8188248156),(879,8389574747),(880,4353913519544891490351),(881,28186722422),(882,133605831188693),(883,3481969),(884,1139531665762771132),(888,1139544311086129367),(892,1360506087004243441883761741252588921612746758),(900,133605831139541),(912,7248609372),(923,8966117539350199099539),(933,121510666264714),(936,133055806652539),(937,139103993290909),(938,1071984267952054407),(939,1540348728224276502),(941,6980042800),(945,183623408468015),(953,963872585039945786),(971,120409073868934),(986,58829979205646),(987,864770296446795802),(988,14832836817),(989,76472749435906350644691098),(990,3383583),(991,2629919),(992,986391133134405766),(993,549504030087807024),(994,29058670640),(995,19260776496),(996,133606435258566),(997,3383599),(998,5905793046),(999,6174400538),(1000,130845172359183),(1001,27716960374),(1002,67078128894040),(1003,8188248152),(1004,549504031832629262),(1005,22482321456),(1006,24764170358),(1007,71334740879529738610278540),(1008,3547423),(1009,106115354804248),(1010,4612167936026331176974),(1011,103366643761179),(1012,21475369007),(1013,28723593334),(1014,19261243510),(1015,119857237680263),(1016,601707171592830304607492587702),(1017,128657491705979),(1018,157236270161934),(1019,11142315338119512449038),(1020,1094477525801844870),(1021,216198623455821838),(1022,157233853964302),(1023,16980541611),(1024,36874635845224188527067162),(1025,4966268942),(1026,127558516924591),(1027,139104530088114),(1028,68726658129937),(1030,68726724976669),(1031,3514721),(1032,6174548015),(1033,2629724),(1034,3481935),(1035,1288149352678916118),(1036,3449143),(1037,2351196),(1038,6979854383),(1039,133056611958907),(1040,120407060603014),(1041,3383643),(1042,2892123),(1043,138554706968699),(1044,139104530292918),(1045,65892213116157068654796829),(1046,707150362641645626),(1047,102814874558598),(1048,8928908741496784936982),(1049,133603213631642),(1050,247613398103517356856889901090),(1051,1071957328440713386),(1052,1094495120471548102),(1053,35737282330638),(1055,3449175),(1056,4538295406734017249302),(1060,963875885588340800),(1061,3547439),(1062,1135029712113606742),(1063,1071962825931473035),(1064,1071985915675680910),(1066,1135024766056366199),(1067,100617260753046),(1068,139103053766856),(1069,2892119),(1070,3416445),(1071,2629720),(1072,14315123807345938333762),(1073,8781496958632311775366),(1074,1139516821147631770),(1075,103366643826827),(1076,481935743770664974),(1077,562998336295403549),(1078,8191340775807120760979),(1079,1062978718233223343),(1080,1089988770453708864),(1081,1094492919501873287),(1082,133606502391978),(1083,2398346971951317434382),(1084,1071957328440713358),(1085,3383631),(1086,1004408831521112206),(1087,3416411),(1088,10589183264321930936342),(1089,139104530268376),(1090,2744607),(1092,4697800718),(1093,127556637876399),(1094,100617059385486),(1095,1134992872366907451),(1097,6715299437805748551694),(1098,35737349308430),(1099,8781492448984833335435),(1101,1017936124822610099),(1102,40686628061198),(1103,130857655943357),(1104,3383659),(1105,6174228497),(1106,1058470172212813978),(1107,292760367212576782),(1108,3023211),(1109,6936818045460759527558),(1110,25569009724),(1112,4501298320950218342426),(1113,1094477526070509718),(1115,2170465435547780508135207559380998),(1116,11142315338119445266446),(1118,21476384833),(1119,1071985919098216587),(1120,916112505662629218849355423799),(1121,9335052420824927125704),(1122,8191345281056015605907),(1123,3481963),(1124,130854568714382),(1125,1062946280492335165),(1126,12550643851),(1127,139102985756733),(1128,1089999767046414422),(1129,990894732896059540),(1130,1711436585058926652),(1131,1094495120404332698),(1132,202318528995376),(1133,7084252354570109820987),(1134,8191349782456284315798),(1135,138554707361915),(1136,7084387452663326171179),(1137,1135040162575352020),(1138,13024374162286120370268),(1140,1067447123152592910),(1141,1094477526070542490),(1142,106115422830746),(1143,100616522317962),(1145,8966117539351138853014),(1147,8966135555399117086874),(1148,193520221216793),(1149,999917328870744214),(1152,9335151509913206481083),(1153,999919527894032538),(1154,157236001456153),(1155,3948017612971301068825),(1157,563007132388515888),(1158,247615514018863101733507317775),(1160,8634076146574324023500),(1161,531454995955105806),(1162,175930249584669),(1163,1630371791766306890),(1164,2809944),(1165,64877025107990),(1166,157236270161942),(1168,7017998479299053705291418459914246),(1169,1558304301117038621),(1170,5905793038),(1171,5905793041),(1172,157234122432534),(1173,7933050323380293140618),(1174,1558314197728321562),(1175,531454995149832214),(1177,1089974476467519658),(1178,23690035270),(1179,5906186310),(1180,134706148163750),(1181,65889777961274712714018856),(1182,133606435258439),(1183,27918286966),(1184,563017031550173213),(1185,133605831123154),(1186,70730204065627242857185294),(1187,68727396327512),(1189,23623032857),(1190,133606435102930),(1191,531454995955130382),(1192,1071984269831356616),(1193,4501537011730468913178),(1194,4501537011730468978714),(1195,4501537011180109119514),(1196,23689642006),(1197,68725382848541),(1198,549504029416636438),(1199,999917878962176135),(1201,819746951604134034),(1203,16980533468),(1204,139104530301148),(1206,4501419935184533995594),(1207,157236001693722),(1208,549711573584510968000892559382),(1209,1925342),(1210,157234122432526),(1211,170430141227058),(1212,16980541660),(1213,1558296054712582203),(1215,1071980967940710535),(1216,6174621710),(1218,6973711533054328791094),(1219,11585118260682304167978),(1220,139103993299101),(1221,1139544862452572376),(1222,1071986469458690123),(1223,869297544366366874),(1224,6936818045462168944774),(1225,19193348113),(1226,4697833489),(1227,95667175825457),(1228,3539036),(1229,76170960693838416429187131),(1230,2028456387322249135360833805762570),(1231,106114684526737),(1232,972846247176921180),(1233,1558314197728321565),(1234,202317387800623),(1235,562999985562935344),(1236,1094478076094898330),(1237,139104530161880),(1238,67078128672816),(1239,563013731203350588),(1241,157236270063645),(1242,4966268945),(1243,1139540462862344379),(1244,68727396458600),(1245,999920078252826651),(1246,999917328870326407),(1247,67078128353302),(1248,19194372122),(1249,157233854144537),(1250,1071959527396614286),(1251,67078128672828),(1253,133606435012778),(1255,1139544860908806301),(1256,999917878961037335),(1257,837769594638655542),(1258,24698003560),(1259,64877025083417),(1260,8781442908838840983698),(1261,67078128320529),(1262,85222285721734),(1263,981884781506158646),(1264,15089733922307694616582),(1265,175930249584693),(1266,202318528995432),(1267,1089995369269092553),(1268,117269494144196338226946082),(1269,999920078253801499),(1270,8377184878184582828580199610146858),(1271,14942272563556993163270),(1272,175926223003701),(1273,999917324843294803),(1274,6979854384),(1275,73146875099735434166681735),(1276,66498742345056558871937164),(1277,14351864159359312551942),(1278,59377990467631),(1279,8191345281055680061597),(1280,100067437764751),(1281,139103053611165),(1283,4501415429935236341789),(1284,1099011915513610422),(1286,14020088513050675339356),(1287,999917878961135687),(1288,73148203422957272563351750),(1289,15089733908562725429258),(1290,12766097225604768948250),(1291,130857052070089),(1292,4612235521359776063517),(1294,1558296054712647739),(1295,183624683593798),(1296,123624987795925331175727122),(1297,1058449279075868826),(1298,1094503916631670988),(1299,130853629116558),(1301,12323911287395169435718),(1302,999917328870596743),(1303,986406530055225478),(1305,1135035763588415581),(1306,472917546782490658),(1307,5906186254),(1308,563014828969910320),(1309,4612235521359776251964),(1310,12953297041),(1311,139102986543292),(1313,130857656139978),(1314,133606636609738),(1315,16309379274),(1316,8966135553747701547142),(1317,130857051955366),(1319,193522435817501),(1320,999917878961684615),(1322,103366643761299),(1323,6174228502),(1324,50583373799450),(1325,73148203431966121018425546),(1326,130857051168839),(1327,1657455519923535943),(1329,157236269916174),(1330,139103993028762),(1331,202318528970829),(1332,8929224050653963935945),(1333,999920078253408331),(1335,968374537145409671),(1337,197919140020273),(1339,121510733349021),(1340,12212194982943049449538),(1341,6107144206),(1342,19193315345),(1343,837769592356388891),(1344,1071984269831094446),(1345,8929061901822569136274),(1346,2883801),(1347,122060220735638),(1348,2883805),(1349,1094495120403939478),(1350,14564384972),(1351,999917878961954951),(1352,8966135548799832473746),(1353,981902378725728346),(1354,14564294809),(1355,1094498968963571890),(1356,73450582456316567458594962),(1357,563008781655957521),(1358,8781668101465398689926),(1359,118211728736455),(1360,175930249584699),(1361,1139541563380826314),(1362,14563623030),(1363,9335151499467107565724),(1364,8117418660733243310228),(1365,1396179110363324454),(1366,130857051480199),(1367,47832447205390),(1368,1139513522344116371),(1370,1818670),(1371,1425423),(1372,1071985919098724522),(1373,837748700226207770),(1374,67078128525334),(1376,4612217478921505357866),(1377,66498483964537087903039633),(1379,19949416053143155257720838),(1380,8929021365024385925136),(1381,8818597630506947985612),(1383,133055739748507),(1384,824256600088977543),(1385,981890279064297536),(1386,8191340768108727459987),(1387,1071980970490773638),(1388,1094505567106941094),(1389,9335056924423077978290),(1390,1139543759182545066),(1391,139102986404011),(1393,1071959527396688014),(1394,138553096110173),(1395,837755298839748666),(1396,4206308063197830381602),(1397,183625623232582),(1398,183625623232526),(1399,1053939631328673808),(1400,8634076146023963771018),(1401,13355929156955920621615),(1403,8929070911221920907410),(1404,139104530301116),(1405,130857051668585),(1407,67103352950441142543122578),(1409,8670969634721742692491),(1410,222849156487367541195838472207),(1412,8670811983992216232071),(1416,9335043379537053425809),(1417,1135035757280059467),(1418,1053959970750283865),(1420,1071953480082833547),(1421,15772401839),(1422,1818799),(1423,1855622147314786352),(1424,119311374590104),(1425,1071987015254663334),(1426,1589839395119661085),(1427,68726658138172),(1428,8965941876972687024262),(1431,12765696396991528583194),(1432,13355992207350704070698),(1434,8781442908838572515472),(1435,103366643605651),(1436,916112505662633731795905634391),(1437,15973703895),(1438,139104127246514),(1439,1071960077957988527),(1442,67078128885789),(1443,15052993575241854238749),(1444,61057653792573688533327926),(1445,1058449279075877039),(1446,170430141227046),(1447,123615100178949695544115210),(1448,8191345281055143190685),(1451,15975884735426400362551),(1452,129758144315562),(1453,129758144053323),(1454,1094478076094898346),(1457,1071985919098495146),(1458,71939166783244619765596315),(1459,1396179110363324438),(1460,1094495120404078731),(1461,1288094920208867342),(1462,134156727574675),(1463,24898388086),(1464,4501537042520552914994),(1465,27649384496),(1466,103366643802259),(1467,119857236893723),(1468,1288149350664855566),(1472,1071952929722081323),(1473,106114617417881),(1474,128655343706227),(1475,117659959230487),(1476,8633913996085943459883),(1478,963872585039691799),(1479,12323478983612450652174),(1481,2744631),(1482,1135026965348057115),(1483,6174400534),(1484,134156727967954),(1485,1094503914685292727),(1486,175926223011887),(1487,19193520150),(1488,19193520154),(1489,563017031549984797),(1493,1071985919098593450),(1494,68727664984093),(1495,13356005718149585920047),(1497,1099011913835569335),(1498,130307094667439),(1500,14942425704639981224002),(1502,9335110967618539217053),(1503,15053106169082238533698),(1504,8781708649257690849419),(1507,202333762715721),(1508,563008783467946031),(1509,95665699864598),(1510,157239760052279),(1511,8966117539901095764115),(1512,4612217502013866860586),(1514,212947450041573385342862573574),(1515,238050374803503),(1517,806213057138614314),(1518,1504251209647841294),(1519,4612235521360849805372),(1520,139104530170044),(1522,67078128853006),(1524,837748701635239952),(1525,1071953480082833423),(1527,1053944579600900150),(1528,2580572),(1529,117660697673751),(1530,9335147005763823296690),(1531,237502901084208),(1532,28790308878),(1533,106114617417873),(1534,68725584125974),(1536,9335124482267926945996),(1538,1071960626907807770),(1541,22414934063),(1542,139104529825875),(1543,1328616869145673762),(1544,8744747586220979339412),(1545,1135007169910759478),(1546,1135026962529230864),(1547,134702188167317),(1551,27649384495),(1552,981886985562972214),(1553,11677696065),(1555,194069909692463),(1556,1135024764043100249),(1558,118209782145162),(1559,5906186287),(1562,981886977240703003),(1563,981886983817609243),(1564,57180510609425),(1566,1135024762096869462),(1567,963856092365529116),(1568,7895909108660830969945),(1569,1089973374069727248),(1570,1089973374606598168),(1571,1053944577587634200),(1572,1288077326143430681),(1573,842273747645841542),(1575,1071985915743035534),(1576,8966117539901095993546),(1577,11585104750433446281245),(1578,11585118295317188853789),(1579,12323424959116941123598),(1580,8929174493463661822102),(1581,139100771532939),(1582,1139544308938367146),(1583,9335146978823103701131),(1584,981890280138301504),(1586,13651140118578511626275),(1588,1135012669683376192),(1589,999919527894007901),(1590,133605830647955),(1591,15385679000908801253435),(1593,8634076146574324023435),(1595,8191345281055344517259),(1596,1053925882802397207),(1597,999917328870203415),(1598,109412288162616966606446639),(1599,936836693155233928),(1600,8966104026902922166476),(1601,56221765875510159899893814),(1602,104581381609640741120475162),(1603,114856586921469712085499964),(1604,8043429001561834479638),(1605,138548129792015),(1607,157233853964305),(1608,940905160060981640721525850171),(1609,1630371791766306907),(1610,73148793579133496052547599),(1612,50581226250265),(1613,50583642267662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x934006834f15a9 0x10ac0d08473054a 0x207c28e815d11be 0x2b3c137800e84e7) (w 0x9cc090814b029a 0x684229847310b2 0x207c46f842b02ba 0xf12040c0810aba)) (q (w 0x20424388d10a3a 0x1ef45d040818856 0x1e1a0aec2df0c32 0xec156815d04ee) (w 0x2040ef88eb0242 0x53462f813a82bb 0x50430741a18102 0x79410341418296))) (q (q (w 0x5040078461034e 0x574040829d0342 0x5040e488ea8283 0x2d720a0c08102ba) (w 0x57604081410392 0x18640a489150e61 0x2be43de87b10276 0x4840408787120a)) (q (w 0x3fc3cd82770e32 0x1a44d4863d020e 0x166c0bd41a18102 0x26a409081bb0126) (w 0x78c0d088b3033a 0x5040ae803b16ba 0x1a431e41418102 0xb24280878280d3)))) (q (q (q (w 0x4843e082ad0276 0xb7c13b878a82bb 0x1c7448287bd0c32 0x5042ab82cd0f3e) (w 0x57408380ff055a 0x2d7447582ab0242 0x3940a085630102 0x7243f4803a82bb)) (q (w 0x1ef430c82770f16 0x155c3cf871d120a 0x3fc083815d0282 0x78c57c40ff8242) (w 0x20414e80ff0283 0x1a207fc6c502ba 0x2040ae80ff03be 0x5340a588ee80d3))) (q (q (w 0x1a441988b30276 0xa740a040698102 0x204419806918ba 0x1dbc2b2878680d3) (w 0x1cec3b8813e81ff 0xa24029801302b6 0x5f405881150226 0x18843f085c505be)) (q (w 0x163442083df0cb2 0xf0c0408c0d01da 0x4e03487f3083a 0x6c0a0c39f100d) (w 0xf0c04080ff0026 0x4e0348c470fe6 0x26aa0adc4c510b1 0x20413b801307fe))))) (q (q (q (q (w 0x9e403487f30786 0x1c942b287308027 0x57627d8bc080d3 0x31420d0c48710d9) (w 0x14e4294426f890e 0xa7624388c484e7 0x315214fc55f0c25 0x13f423f42ab8ab6)) (q (w 0xd3e2b3843e8617 0x2cc207bc54701ed 0x3406843c58ac6 0xfd62b38a0681a3) (w 0xd02059c1810165 0x158c2ff434183ca 0x10fe0ac882a8857 0xb0a23fc5630d99))) (q (q (w 0x116423f42c38a86 0x121c1cf89bc88ff 0x25bc0bc801501ca 0xcb225cc0130102) (w 0xc2c37f451d882a 0x84c10d82230076 0x12e43de861905c2 0x1ec43988769057e)) (q (w 0x52409080130f0e 0xf0c0a6814b001e 0x88c381455d8276 0xea2cdc2130616) (w 0x52c007859b0882 0x1e2c09d83c3029a 0x1e2a2cdc55d0aae 0x12e42cd85570f8e)))) (q (q (q (w 0x4c2ae85570eda 0xf0c0a6814b001e 0x20d22aec13b0242 0xebc0d9831901b6) (w 0x23e408a811308d2 0x1c7461480f703b6 0xf1c2c6875704f6 0x3e45a687ad0e8e)) (q (w 0x173c41f88190b86 0x3c25c87bd0ce2 0x1cd4090814d0296 0x157409d83c30292) (w 0x9ec58a8a4e81b7 0x1ef433883c70aba 0x5340a5800f0972 0x36c2ab87310242))) (q (q (w 0x36e09d83c30292 0xf7a07bcc130ed1 0x1b141e141139232 0x4c07b80db022b) (w 0x1ef43388a4e81b7 0xc66311813a8367 0xb72234ca8d1901 0xc3c1ff83fd01ca)) (q (w 0x5340a5800f065a 0xe7c18c81150076 0x20406d8015090e 0x36e009813b0786) (w 0x1dc208acc610f0d 0x44a18cc7910aca 0x262a089c0f90b1a 0x14b41c1811307fe)))))) (q (q (q (q (q (w 0x2045f787f30a72 0xaa2089c0db0026 0x162457c825103c6 0x36c0408539059a) (w 0x752089c113078e 0xdac57c41d5829a 0x131416682fd0b12 0x18a40be42a98a72)) (q (w 0x20408988068973 0xb342c4411381b6 0x15961098bea8abb 0x158e39885630e59) (w 0xe7c13786e91595 0x540a080da8b37 0x50604080130226 0x5406d806f17c1))) (q (q (w 0xb3404080130226 0x36e0a080db0fe6 0x1f40498c4f0075 0x4c12187f28283) (w 0x89446482e68027 0x17fe5bb8c348b87 0x1dd2309c4e91019 0x12fc4f246298676)) (q (w 0x113441687248c7b 0x1a9e20e845308d6 0x24da366c5ad0a59 0x206c5bc46d5880a) (w 0x1cd64a286e995ca 0x248c1e68c790ed1 0x1e0c11482f2879b 0x5c40b86fb0076)))) (q (q (q (w 0x1f40498089011e 0x1d943fe80eb191e 0x1f841e6878f0e2a 0x123433888230cfa) (w 0x1e0c15f8c86802f 0xbce243867310ba 0xbcc491895b0f0d 0x1644283801704ee)) (q (w 0x12343388823090e 0x208c4b381b8802f 0x22f45f041b98ce2 0x9dc0dc87a70f06) (w 0x19f4310855f090e 0xb7c31c87828373 0x2f8407582ad102e 0xf343d387150eca))) (q (q (w 0x157c24380170372 0x208c33e87e10c42 0x2b1a00bc48d0ce2 0xf143fe8093011e) (w 0x14a45d984930e46 0x25b409981370706 0xcec21185cb12f6 0x1cc4382872d0ac6)) (q (w 0x1f8424380170e52 0x19c445088230cfa 0x4ac30d4017891a 0x1fd2095c2b30bf6) (w 0x1d920dcc2b30d62 0x3212179c71501d6 0x1840ba43cd972a 0x5ba030c15702a6))))) (q (q (q (q (w 0xc3be41539552 0x1cd20abc7b10f4e 0x197413e4175890e 0x90c2c88a9d0ac7) (w 0x15342b18a808bf7 0x16442fd83eb0a52 0x11c0c645638486 0x233460b8637008f)) (q (w 0x12d413d87f907e2 0x10542c88a17009e 0x6362b185290a9a 0x233431b80e3008d) (w 0x6341f687f90cba 0x1c242c88a17082a 0x98a023c563009e 0x8b45cf85cf1032))) (q (q (w 0x164425e819d01d6 0x6ec23c8b8e81c7 0x17442fa881503fe 0x484469418d8eca) (w 0x634531817b0e46 0x121c07187650796 0x12f40ce82430abe 0x16fc15340e38b22)) (q (w 0x5ca0c6c2cb03c2 0x636165818d0b7e 0x6360c68a630e09 0x6ec23c8aed0e31) (w 0x17442fa881503fe 0x38c38a8093031a 0x1c2407080090abe 0xc3c25e819d048e)))) (q (q (q (w 0x1b64027803b0b22 0x162a023c487008e 0x12d2070c2cd167a 0x14bc29583eb0a9a) (w 0x11e2c8804701c7 0x1bdc38189a70df5 0x1644071418d8dea 0x98e09c8b2e81c7)) (q (w 0xe8c124826d0979 0x164402380e307d6 0x9b42c889388797 0xfae1e580e30a52) (w 0x5d21f6c3cb04e5 0xb441f8c07d15ca 0x14ae24385911192 0x26410280a903e1))) (q (q (w 0x1c94094842a8153 0x7c63ba877d0ef2 0x7c45bb8bf1052d 0x6ec0f0817315ca) (w 0x157c2c880a9041a 0xfc2054c487043e 0x78c0f7820d02e6 0x89429582e70152)) (q (w 0x157c243859104fa 0x223c45840a9835e 0x2b940f88b771336 0x6042f741f1843e) (w 0x7c403d815302e6 0x121c2c880a904f6 0x11e2054c1af0abe 0x121c0d780a9039a))))))) (q (q (q (q (q (q (w 0xfb450b82fd1272 0x2c0068c6d0192 0x14a429883eb1522 0x11c071822d0796) (w 0x1fda023c7090b22 0x6e43c340a98f96 0x289a071c7a30ef2 0x19c1a841f18b22)) (q (w 0x2c00680988797 0xfb658987a687d7 0x1b7c3b6442b86ee 0x159c3ec44798eca) (w 0x16fe4da8c148ac7 0xcec2df84a9091d 0x1e0c3e28bf68953 0x228a2dfc4a90f4e))) (q (q (w 0x84c2df8aef1466 0x197424c82270276 0x15742438591167e 0x4842af80470a46) (w 0x126402345bf854e 0x28cc31e85528bdf 0x19c4248848f07fe 0x17443de83ed0dce)) (q (w 0x121c049817b1006 0x4842df803b0bde 0x11c291855d054e 0x116421545bf8abe) (w 0x24c2fdc2f3091e 0x19c440a85a9173e 0x4ec3e9858f0fd6 0x203c2fd8b9e8c37)))) (q (q (q (w 0x17ee04985a90c92 0x2e5c1f686cb1465 0x154436080e50972 0x12ec34a8093090e) (w 0x17ec2fb81ff033a 0x121c30d85910126 0x3c027803b061e 0x6ec0e881c9039e)) (q (w 0x91c29384930b7e 0x11c291855d0486 0x104c2a941cf8abe 0x3c31b803f06e2) (w 0x8241e5802d094e 0x164413e804f1192 0x79414c8243048e 0x148c24381ed03d6))) (q (q (w 0x11c0e782c50abe 0x9f201fc0470932 0x301415141cf809e 0x4842c881cf0392) (w 0x121c2af80e115ca 0x73a0f5c03f0d8a 0x7ac16582a30392 0xf9429641eb807e)) (q (w 0x28f43ef42998a9e 0x154c0a88397098a 0x1b142af8b6d0a5a 0x78c243886706a2) (w 0xa6416282a303c2 0x12ec59b896282a3 0x302a1a8c59107f2 0x2b94247867110f6))))) (q (q (q (q (w 0xd4417f830f105e 0xa640a885210a9a 0x1974162803b009e 0x121c362859103d6) (w 0x17bc2af803f01c2 0x2b943e74151808e 0x21cc417860f0076 0x121c362812102a2)) (q (w 0xfe2af803f01c2 0xfe4072881b102d 0xc2c258800f0746 0xa640c4887d109e) (w 0x14ac0ba82e700fa 0x11c112803f0b22 0x38613d848715ca 0x1bac37f89070de9))) (q (q (w 0x4e43bc41518de6 0x5460a888a3023e 0x305419d8b951369 0x5d60a88a3308b2) (w 0x18c40388039060d 0x102408d88610b66 0x124419f833908c6 0x19c41bb8379091e)) (q (w 0x17443de85b5102a 0x1bec38a8c8f0106 0x1e843d187a70eca 0x2e0c01cc1750f1e) (w 0x3840ac82d10696 0x9dc01f8487078e 0xf12070c0470932 0x2f5c34b41eb837e)))) (q (q (q (w 0x28f40ba41eb83d6 0x2ae13b80930156 0x24c0a88a3d0dd1 0x9dc05581eb1466) (w 0x1ba451e80388157 0x1e9c3ba8093087e 0x9dc24980ab0f46 0x13c01d84990073)) (q (w 0x121c1e380e10157 0xfc2070c03f008e 0x47400b4151890e 0x21f425883f907fe) (w 0x164424c81510b86 0x33c02385270a46 0x38413b803f0492 0xf1c055848715ca))) (q (q (w 0x5e01f8047090e 0xd3401d84e30071 0x7840f7807b041a 0x5cc1f5818305ca) (w 0x5c1688a3d02de 0x92400680d30192 0x121c2c883c701c2 0x9dc01f80470abe)) (q (w 0x5c1698be0802f 0x157c4b340178abe 0x190454d86288073 0x63404180e309d2) (w 0x1e1c09c84a88157 0x3863f9876f0f06 0x1e9c5ca84a90f61 0x1fcc07080ab023b)))))) (q (q (q (q (q (w 0x1bea055c213044e 0x1e8c3ba87831536 0x47c5f484a882a3 0x47c6378778823f) (w 0x1164247867301c2 0x1fcc08e87f302a2 0x4763108aa081c3 0x172c09081810cbd)) (q (w 0x47e4d184230676 0x47c3bc8c6f0f0d 0x123c33886731046 0x2174648411f88b2) (w 0x3a0a8c48f0ce6 0x1d40638171051e 0x5443ba40c78302 0x19c441183cd023e))) (q (q (w 0x31c57280e1091e 0x164405580e10616 0x5c02780390abe 0x54a063c487007e) (w 0x3f408c811713b2 0x10542a9852107f2 0x13c023855f0b22 0xb6410484a70962)) (q (w 0xe405580c703be 0xfc02384870b22 0x11c24c804f002e 0x121c24c80e0818f) (w 0x38600b803f008e 0x45e5ca83ed1005 0xbcc3c1807302f9 0x116425b41198eea)))) (q (q (q (w 0x45c0718119023f 0x5c01f849301c7 0x121c0238499018e 0x1e8c27485968233) (w 0x3ac16f8bfd0c32 0x11fc38a41538566 0x11fc3b441738e32 0xacc0b981530eca)) (q (w 0x1dd408f877882a7 0x1e0c332870e823f 0x54e08f81530ebe 0xf1407586bf0d2d) (w 0x1db43be87b10e3a 0x8340dd81530f4e 0x124c2c8811900fa 0xfc10f80c7002e))) (q (q (w 0x121c07082270932 0x24c07140e1808e 0x38401d84930932 0x31c01f8047090e) (w 0x31e2af8967002e 0x29f40a082270de9 0xea070c59102fa 0x84c03e809310f2)) (q (w 0x3242071c12b0372 0x164415980e3115a 0x2ac5f586ac81c7 0x1e1c01d81390352) (w 0x164407180c30f06 0x6ec5ed810481c7 0x6a40558b190412 0xea08cc4870b22))))) (q (q (q (q (w 0x11643c18119089e 0x47c24380e31466 0x38e24c8493090e 0x2ac107807d022d) (w 0x38c0ab803b0352 0x96424385910a0e 0x5c06380390932 0x1df200bc047007e)) (q (w 0xe64478725057e 0x4ea01fc06102dd 0x4ec5f087f3059a 0x11e02b806f00ae) (w 0x1863ae85610ed5 0x19f4145860712ed 0x2ae07c84910f9a 0x2d62063c4eb0075))) (q (q (w 0xd14278858b03be 0x1f8407040e388e6 0x45e0e6808081c3 0x311408cc4050661) (w 0x121c125803b009e 0x19843c4411f80ae 0x49c31082df0e66 0x12443e6867d0512)) (q (w 0x1a4c647412b8ac2 0x6f4030812b1886 0x3b408f88270ac2 0x4ae02b84870496) (w 0x20424880e10cf9 0x3b409580e1823e 0x4ae02b84870496 0x18407c80ab01c1)))) (q (q (q (w 0x92c0958c4504f2 0xdda055c057090e 0x1dbc08680e18c96 0xa2c497410d8b1a) (w 0xcd40ce8913021a 0x14d455182090282 0x9e403080f904f6 0x16340558405188a)) (q (w 0x121c12585910102 0x45c413811f00ae 0x13cc5ac40ab823e 0x209c040811f022e) (w 0x1d4402b80ab0872 0x4364e9876c8157 0x6e00d82770029 0x21643f987ff10e9))) (q (q (w 0x45e2c180ab0a72 0x45c55383b71731 0x14e442c87f31406 0x47e28881178156) (w 0x2ac095c4c51105 0x54e08b80ab0c8e 0x19c432880ed07bd 0x55e2c6840511f2)) (q (w 0x55c00d839f11b9 0xbdc06d84530b5a 0x2ac0a9811f022e 0x1f8458e80c6823f) (w 0x237400d88f90cfa 0x311c2d6811f0706 0x36c08b82f708a6 0x106409540c782a6)))))))) (q (q (q (q (q (q (q (w 0x2ac08b80c7023f 0x11dc4b987f2818f 0x10f429440c7818e 0x1c742ad870c822f) (w 0x55e24c83c28257 0x5be1e1893d0155 0x5ce2c984f90785 0x23c0be40c7818e)) (q (w 0x2ac0ab8a4282eb 0x87c21c83c30b22 0x1b443ae4157818e 0x1064136867d171a) (w 0x131444184bb091e 0x1fcc06d8859045a 0x1644229858d0932 0x55c29c829f002e))) (q (q (w 0x60e17f80ab018e 0x14e414f84990fe5 0x2ac06381570373 0x275c08f870c83c3) (w 0x16340c181e110b2 0x55c06380170036 0x6e4063411f8156 0x3b462341578156)) (q (w 0x49c4418a57152a 0x21640a98069098a 0x114c0ab847708e6 0x2ac06380170036) (w 0x16445224069823e 0x87c21c83c3023f 0x1a60558069018e 0x2a541a28a470155)))) (q (q (q (w 0x2c82063c3c3043e 0x2ac51280c7078e 0x1c0a063c3c70786 0x9ba0a9c6f50ab6) (w 0x2ac063801b06ce 0x31e1e1821f00d2 0xd241fb89dd0895 0x5c137839f12be)) (q (w 0x60e36a812a82af 0x2aa0dcc33506e9 0x60a0f0c3c30932 0x31c0ab801b066a) (w 0x87c1e180ab00d2 0x5be262816e8307 0x2a4417e82790306 0xd1405581e11286))) (q (q (w 0x31b20f0c21f0786 0x112c0f081eb8932 0x87c1e180ab00d2 0x20fc07683e283c3) (w 0x6c2c681b90c8a 0xe0c03480c702ae 0x7841cd82fd02de 0x87c1e183450156)) (q (w 0x3e4086412b8256 0x191441f83e304f2 0xbf40b7812b0372 0x16340f083830736) (w 0x1a406381570036 0x87c1e183450156 0x6e62a0803a8257 0x89c0a980830971))))) (q (q (q (q (w 0xdec5c98b4c82a7 0x54c1048141033a 0x6c07c81b9039a 0x164419a806902ae) (w 0x2ac10f83c302de 0x60a063c12b018e 0x5bc063810d04f2 0x31c4a682fc818f)) (q (w 0xf0c1a2812b0886 0x5ca063c0ab043e 0x2ac1e180c7023e 0x1a6055806912ce) (w 0x2ae33e86211739 0x30da063c0670e95 0x24c2f8411f96ee 0x1bca095c59100fa))) (q (q (w 0x1fac07c85a91326 0xbfc6054153937e 0x5be53f876482af 0x5ce171856d1359) (w 0x1ba0c1c5911191 0x1a43f541b991ae 0x13e456c41e18b52 0xb6016802f0493)) (q (w 0x13cc3c5855b0d79 0x1dbc13588750c0e 0x91c07c819d040a 0x212456b809f045a) (w 0xe942eb852f0ebe 0x13e424c88bf001e 0x2a2a04fc02d078e 0x2a5c00780cf03d6)))) (q (q (q (w 0xb427c8499117e 0x15a016c09f0f02 0x2f5204fc487002e 0x740298389071a) (w 0x2bb41ba8423085e 0x81619d887b1046 0x92e26f88e909c9 0x10d2144c08306f1)) (q (w 0xa3e1c4828b8272 0x1e843d58b390f31 0xa6602b84a3093a 0x2472009c01300ad) (w 0x27da16ccaa10f7e 0x84c46543318016 0x1d6a19fc2e305be 0x86c4d6434d8436))) (q (q (w 0xd9e42f87e886a3 0xdc63fb860d0d05 0x2ebc1b8821715d1 0x14140da81fc86e3) (w 0x88c3c341b5843a 0x5c2c943898dfe 0xf2e412842e872f 0x53a13ac27507e5)) (q (w 0x1a620a7c39f002e 0xc141bc43cd89fa 0x1d0a101c07d0406 0xc160c98197078a) (w 0x5f40bc807f13f5 0xf164f885c880ff 0x13ec5d58b631695 0x3e43ce43e383ae)))))) (q (q (q (q (q (w 0x27c418879c87cb 0x9dc3b580eb12e6 0x3ac2e980810e36 0x1c6c13b876b0002) (w 0x1d64049875904f6 0xfe60a4898e87e3 0xfc43c487e90eb1 0x2692209c9990c42)) (q (w 0x163c373878905b6 0x15bc00083f10eb2 0xfc43c487590002 0x102426642db8826) (w 0x12440b98359080e 0x43d58793134a 0x1e2410d8081098e 0x1b9c407875907e2))) (q (q (w 0x9fc3f4861d0c3e 0x107420982db00d2 0xfc43c4871b0eb2 0x5cc02b82da82e7) (w 0x152408d87d682e7 0x17216dc7eb101e 0x13c408845308d6 0xfc43c4821b02e6)) (q (w 0x29ac1bb405d8eb2 0x1f14408864b08a6 0x1ccc3a881490126 0x5cc027805700ba) (w 0x1d641f887890436 0x1d64000821b135a 0xe4a02ec3f10f12 0x114c4c04173875e)))) (q (q (q (w 0xe4e228844b066a 0xcd43388a890891 0x4840bd88030f7a 0x1f4c58f43938726) (w 0xebe11180010dba 0x1a842818453119d 0x104e24b85a487e3 0x13f410681bb12a5)) (q (w 0x49c15c805d0002 0x1dec39987b3104e 0x28e41728788885f 0x1ecc21782130002) (w 0x1fb44ba442f8ef6 0x10bc000873300fa 0x254a217c77b104e 0x10f62ad80010566))) (q (q (w 0x10bc0c289930e01 0x156c0008952885f 0xb9c3f6842e887f 0x15ac2ad827f0002) (w 0x1a842ba8502885f 0x10bc10987d30dba 0x10f43c4843f055a 0x1a2217c55b0002)) (q (w 0xfc436e443d84fe 0x10f440080010fa6 0x84c3c4842f0f66 0xebe04083ae87e3) (w 0xfc602e822507e1 0x1daa21ec31b13a9 0x1740de809f07ca 0xe2c079817e87cb))))) (q (q (q (q (w 0x1f443c876a82ff 0xfc402e817b12de 0x1dec2c8800103c2 0x162c21e862e83c3) (w 0x6404484530b42 0x109c2b186dd0766 0x1f5c35080bd055a 0x26fc4ab89530f4a)) (q (w 0x1e7404f84870fa6 0x1dec21787b303c2 0x43d587930e8a 0x78602e81bb0392) (w 0x3c1d78145091d 0x2b8c5ba81a70e02 0x60c1088789138a 0x5ec3b5807d04ee))) (q (q (w 0x26fc33885a901f2 0x404087d30fd6 0x5160f0859100ba 0x3e40bd85690ed5) (w 0x43f589bf0b52 0x23220c1c1e100ba 0x174499889f027a 0x5e42e888150b22)) (q (w 0x5140c181bd07ca 0x325209ec1e100ba 0x1fac2d4817b1326 0x409e879d013e) (w 0x2b2209ec59100ba 0x264c095821305c6 0x1e9430c85a90ac6 0x27c24387d30fd6)))) (q (q (q (w 0x1dec0f0805d0002 0x287c1d34145827a 0x205407983d11442 0x123c034858f137e) (w 0x1eac3c987450922 0xf940bc41838002 0x19f433887e10fa6 0x5143ce81830002)) (q (w 0x100453c413d827a 0x1244026835b0686 0x19c40528377091e 0x17443de85b5102a) (w 0x209a026c08314fa 0x12e20a2c0811446 0x2041f2889f066a 0x1742c888c900fa))) (q (q (w 0x1ccc165877a8307 0x1daa0dec1290272 0x121c3ce80f90352 0x60c2e981bd0f4a) (w 0x7940ef807d0412 0x164402e80011192 0x2f743eb4183827a 0x121c3ce8177037b)) (q (w 0x2cfc3bd81390f4a 0x4f40c1805d0b22 0x786000858f102a 0x193c1d683730825) (w 0x1ebc0dd89e10d0a 0x174c0a0812b011e 0x1d14371883f03c2 0x1e7409880010f26))))))) (q (q (q (q (q (q (w 0x1dec09c87a5090e 0x60c02e8591167e 0x1d4c0a241e1827a 0x1ccc3d281e10102) (w 0x2cfc3bd81270272 0x4f4090859100ba 0x14d41d741458306 0x4e451c87a50f66)) (q (w 0x1e2415387010ef6 0x84c11281dd044e 0x4f40908183028a 0x46a000c05d0002) (w 0x2c7402e412d825a 0x6ac58440018002 0x271c140895c80bb 0x794151413d937e))) (q (q (w 0x51627e81a90412 0x2fc1bb84bf0fb5 0x95c4318335005e 0x84c34d807d03ca) (w 0x6a427e82430412 0x5160eb814503ae 0x13f40d482570411 0x60e007888d00ce)) (q (w 0x60c00682270131 0x13f40d4888d0412 0xac5134099839a 0x13f40d488570132) (w 0x8244bf8b288057 0x21d204cc4fd0352 0x126404c81dd03d2 0xfac12740998056)))) (q (q (q (w 0x264015888d044e 0x6a42fc81dd028a 0xae13b874d09fa 0x2b5c1bd81a115a5) (w 0xac3c384fd0352 0x9dc3a683cd05fe 0x1a844f2878a8133 0x154404c887b0b0e)) (q (w 0x2c8c00781df0a9a 0x1f41008065155a 0x201425f87870352 0x1d3427e802b0936) (w 0x774107406584ee 0x1d3427e81a900ca 0x1f6c1bc406584ee 0xbfc40284bf0133))) (q (q (w 0x1f4015849b079a 0x1941048213111a 0x9dc3a684fd0352 0x1b2c45489e480cb) (w 0x2be43c5414597a2 0x2c8c25f81df028a 0x1184249888b0ede 0x6ec007897f005e)) (q (w 0x13f40d482091632 0x19401587870e9a 0x2dac3c0402f84ee 0x1f4c57687831072) (w 0x1a8417f87e110f6 0x154428280990d56 0xf843c54099897e 0xde443d86a111b2))))) (q (q (q (q (w 0x3fc04c888b05fe 0x84c10081e516ba 0x1d34032802b0f0e 0xbe1f5802f04ee) (w 0x26610781dd1119 0x1d3427e81a9005e 0x20c37b402f84ee 0x1d32017c277005e)) (q (w 0x5160178277044e 0x13a426b82bd0d2d 0x78c0ef8af90f16 0x36c03e81bb0f0e) (w 0x124c42b80e50056 0x3c122810515ae 0x83c1048b1900ca 0x51418584fd0352))) (q (q (w 0xbe13b874d005e 0x2baa032c40505b9 0x315c53e4145807a 0x92400041838106) (w 0x115422b886083c3 0x91649a848a8403 0xdc2124c1bf0d45 0x231c11b822f046a)) (q (w 0x1af42c782491096 0x11d42388468845f 0x92654b8000846b 0x8dc36489bb16e1) (w 0x9442928638849f 0xbfc049888884a3 0x9dc01d8b87017e 0x9ec3ff854d0d1a)))) (q (q (q (w 0x2b7457b800b035e 0x6be34682770592 0x5417a8b87137d 0x48413d81d10102) (w 0x6be13b8add035e 0xb9a140c5390ffd 0xaf616482770682 0x19bc024837d015d)) (q (w 0x7bc17285110fde 0x5840c48af909ee 0xa8c15e88ed17c2 0xb240d7827b0502) (w 0x19f43f0890483df 0xffc03e848d1126 0x12bc0218553006e 0x216400782a9095a))) (q (q (w 0x534237843b0b26 0x2742298a5503de 0x9cc29c81610312 0x23b40908be104a2) (w 0xa04151822d057a 0x5416481af04f6 0x14bc000403784ee 0xad411982928087)) (q (w 0x5863f08928813b 0x25a20c4c8070001 0x20a400041af80de 0x36c3fc808083df) (w 0x1d7a005c00d0016 0x3fc06d824314b2 0x271437b400d8dba 0x1f404980830076)))))) (q (q (q (q (q (w 0x8b4121875f155e 0x49c3b786dd01b6 0x246c5a3400d801a 0x3fe04781770246) (w 0x34229896718d1 0x5c3c087270b22 0x48e061802e801b 0x5c00682339092)) (q (w 0x946061802b001b 0x174c034849907c5 0x1e043af80f90106 0x214437b4281802e) (w 0x12242c8802d0502 0x8cc202870f009e 0x5c3c08251001a 0x1bdc109804c8503))) (q (q (w 0x73442887cd041a 0x131c3c2877f0b22 0x1e043c1891b005a 0xb7401d402d802e) (w 0xa0436b802d009b 0x34128875f01f2 0x5c3c087270466 0x14e414f8966801b)) (q (w 0x1c72128c13b005b 0x194140c7190aae 0x3dc07c803b009e 0xc4444085ea853f) (w 0x1f02154c0f900fa 0x16441088ae30356 0xa7c15481ab8392 0x54123822d0b1a)))) (q (q (q (w 0x94401680f7002e 0xb606d80690486 0xa020d5cbcd0355 0x6ac01d804f1386) (w 0x3dc4bb86050b52 0x6ae00a80db045a 0x6ac16689010b0d 0x1a41218247002e)) (q (w 0x6ae06d802d0a46 0x161c0f48b3f039d 0x5c01b8591059a 0x148c0d5813b039f) (w 0x36c0348243005a 0x83c3f08bcc805b 0xb74248803b0cfa 0x20da0d5c0f90b22))) (q (q (w 0x1f7428241e98b22 0x9461eb8b8e848f 0x20bfc13302fd 0x25043b6429f90ea) (w 0xe7c00042a98e46 0xaf62948000856b 0x2172c52d0001 0x1fe400042e78932)) (q (w 0xd06283849a85eb 0x9321adc5270001 0x141c1d5424d8a0e 0xdee29c800086e3) (w 0xea21c5c39b0001 0xe94000439b8a0e 0xe8e1d18000873f 0x2121c2430001))))) (q (q (q (q (w 0x141c43843a58a76 0xeae28388e28753 0x21d6c8f70001 0x141c50843af92d2) (w 0xf963e4800087c3 0x21f8c6e50001 0x1c2400044138a7a 0x40e0818000884f)) (q (w 0x2217c50714d1 0x1bc4000443b9072 0x10fe2838a5a887b 0x279a230c7370001) (w 0x50c00044698a0e 0x11c654c80008287 0x223fc5071505 0x2924000448b9412))) (q (q (w 0x126e2838ace8933 0x2196c32d0001 0x2be400044a796ba 0x12be5d980008953) (w 0x225bca910001 0x2e6c00044cd96d2 0x137e545800089af 0x2272cbe10001)) (q (w 0x2f3c00045119396 0x148e5fa80008a43 0x2292c5071265 0x175c0004527948e) (w 0x14ae2838c588a53 0x2296cc6d0001 0x1fc4000406f80de 0x9be13780008a5f)))) (q (q (q (w 0x2fa29ccc810001 0x23ac00040bf8a0e 0x9ce13980008a77 0x229ec8830001) (w 0x20cc00045578b36 0x15e28380568abb 0x2040c5070101 0x141c15d451d8a3a)) (q (w 0xee628383b88577 0x2b7201ac0350001 0x250c000455f8a0e 0x15b64b380008ad3) (w 0x20dcc1b90001 0x141c030456f948a 0x5e00b800080c3 0x22bac5070ea1))) (q (q (w 0x53c0004117822e 0x7ae0f58000829f 0xa621cbc3970001 0x141c10142998a0e) (w 0xcc628383308407 0x22c1c6cd0001 0x141c06b459791e6 0x8d611a800081af)) (q (w 0x20d7c1af0001 0x73c000400d801a 0x60168000839f 0x1e0c3b786250f0d) (w 0x81418b8aea805b 0x13a4338872110f6 0x1d943b4876d091e 0x2042a287610e72))))))))) (q (q (q (q (q (q (q (q (w 0x141e15a8af0840b 0x1da22cdc6110af1 0xe0c13140418082 0x16ce2a287d68b5b) (w 0x2bac3b445b58eba 0x171e11b85c68b7f 0x142436581bb0a49 0x235450682ad0a13)) (q (w 0x15544a089730ed2 0x2284240876d090e 0x1234339885d0ce2 0x12061ff84530e46) (w 0x19c441189230ed1 0x1d9427a83ff091a 0x2a341af848108e6 0x157a240c72308a6))) (q (q (w 0xa743b244f58392 0x225c185810b001e 0x19c4379850b1046 0x293c10982231476) (w 0x1db415f886b08d6 0xffc55284fd09ea 0x1492085c4810e46 0x157e16489b703c6)) (q (w 0x42e085868d0ebd 0x155404085af0ed9 0x42e546810b00ae 0x2a322e4c9730101) (w 0x120624082cd147e 0x28322e5c9b30075 0x121c4b987690a12 0x14262aa85cb0eca)))) (q (q (q (w 0xd5c28482c50ebd 0x18843f088a110ba 0x293c33e86710ce6 0x1db42aa894108d6) (w 0xec39183ff0902 0x184552410b8216 0x233c57943578216 0x1eea240c8a113da)) (q (w 0xa4414b82ad0242 0x19c42d584810a26 0xec5c484910cfa 0x1d741ff8859163a) (w 0xa46243876900c2 0x1db415c8b25149d 0x42c3ae83ff0522 0xd5c2088a8d0e46))) (q (q (w 0x17943b242918ed2 0x42c3ae87690522 0x6ec5ad42918e46 0x16ac4118297069e) (w 0x1454246867d0ce2 0x4be09783f508b6 0x13c409780e30ec9 0x42c030875d07fe)) (q (w 0xa441ab8a8d0e46 0x16ac28682aa81c7 0x293c235867d1476 0xd5c071876d0572) (w 0x1843ae872307fe 0x15c404040e38216 0x19c422e87d30eba 0x38c00a8543150a))))) (q (q (q (q (w 0x17243ea410b88a6 0x38c00a85430216 0xb34511412f87fe 0x2a5438589050242) (w 0x1f5403080810b5e 0x1f8407180150a86 0x42c1ff848d0cfa 0x13c275870a8523)) (q (w 0x1f8409782910076 0x541ff848d0cfa 0x1f52097c10b01c6 0xffc085812f00ae) (w 0x42e07180150a86 0x155439183ff1281 0x542a1810b0eda 0xcd451b40e381c6))) (q (q (w 0x11dc01d8b510126 0x1554040876d177a 0x38c1ff857500ae 0x2e1c2a1808c8217) (w 0xd8c546412f802a 0x27fc1da80cb02da 0x32e071814916a2 0x4bc065841114ed)) (q (w 0x38c0a4810b07fe 0x592097c4150197 0x11d426e839b06c6 0x2a5420c84171206) (w 0x38c0a480cb025e 0x542a18aa48197 0x10820b2c415025f 0xdbc4fc42918a86)))) (q (q (q (w 0x2a34206847b0b16 0x5407182ab859e 0x32c3b2870b0522 0x38c03d89f8859f) (w 0xa4400a840d151a 0x1ee06587650e16 0xcd45ce8b490075 0x15f43af850b12da)) (q (w 0x116415682c7135e 0x19cc42e867d0c42 0xccc05f434f88be 0xbfc10986f3033a) (w 0x302c0fd84d303fe 0x2d6401d81bb0126 0xd7c1b6820510de 0xd3c03d87b906d6))) (q (q (w 0x19c4425887b151a 0x116422f89470cfa 0xa4400a82cf0eda 0x32c3b281650e16) (w 0x1ee08580e307fe 0x1da2065c4050d25 0xcec32040238046 0x8b4172410b89d2)) (q (w 0x1ef443d818282cb 0x97625f825c83f7 0xf8a148c85d0af1 0x121c1f942cf85ce) (w 0x99c0d182648667 0xd5e262853c8347 0x92429680cf09bd 0xad413940cf88e2)))))) (q (q (q (q (q (w 0x1db44ac8a4e8493 0x112c39181210492 0x5c1fe80e513fe 0x33c21d83ff056a) (w 0x240c54685388493 0x62a1afc2b5002e 0xf5c05680af0456 0x39403e83fd0052)) (q (w 0x19c43de817902f6 0xcb428e83ff091a 0x121424c836506da 0xd7c0908149029a) (w 0x114c06782b5002e 0xa615a827307e2 0x126419683ff126d 0x92419a814d05fe))) (q (q (w 0x33c014826f0896 0x26f2014c2b5002e 0x1f32057c2b5002e 0xcb41ff80af01ca) (w 0x5c15a844b0242 0xebc2ee82a8815f 0x2240478007078e 0x19d41a28bef113a)) (q (w 0xc8c1ff83bf05fa 0xff42cb82e505fe 0x1484066814301a6 0x1ac057800f016e) (w 0x9bc22583350242 0xad400b87610e72 0xa4c2988164815f 0x1d7408682b91476)))) (q (q (q (w 0x31ec52b410d8eda 0x434230814d001e 0x194c39181b90242 0xad400b8a7710b2) (w 0x124433e85ab08a6 0x43620883ff015e 0xa20a1c85d0af5 0x58436d416585ce)) (q (w 0x165c07284530af6 0x1c8c15c80f7002e 0xc2442c876d14ee 0x2be057810d0876) (w 0x1d7405785310b05 0x43400b8597056a 0x8443a440af82ca 0x133419a80670a82))) (q (q (w 0x2bc068800f0cf6 0xa415a81650962 0x39421d82ff065a 0x12b400b810d0b2e) (w 0xa6014810d0876 0x2a942a18a8d0029 0xfe414e824c80cf 0x1d241b3875f006e)) (q (w 0x15c3b68477177a 0x19c03080810aaa 0x15da033c0e307fe 0x1db426e8bbd013e) (w 0x155402b8149068a 0xbdc07180610102 0x4bc057c06705f6 0x4360578aa481a3))))) (q (q (q (q (w 0x137404981211249 0x1244055875e825f 0xd842c582ad05aa 0x38c1ff812f08f6) (w 0x1db43a4806705ee 0x1242055c0d1090e 0x1d740558765184e 0x273a055c74907fe)) (q (w 0x38c23d80ab0a9e 0x2e2055c0670eda 0x12ec0ce81ff0376 0x212c27c87490126) (w 0x15440ab84910cfa 0x19c443d874900ce 0x12ea05cc3ff0922 0x2b619380ad004e))) (q (q (w 0x12ec50080270169 0x2b403e828d05fe 0x6140b3875e804f 0xbdc03b8551004e) (w 0x9e1ff84910cfa 0x14403885b10369 0x2940538377063e 0x1bcc61c821d010a)) (q (w 0x21ec37380b9004e 0x19c433b884b0b6e 0x5641ff84910cfa 0x1d24033835301c6) (w 0x13e42a18015082a 0x267c3794027821a 0x28c109821d0ebe 0x19dc3b486e711b2)))) (q (q (q (w 0x38c1ff8491004e 0x157a013c0ab0e92 0x288c3b4405188f6 0x249c40480718242) (w 0x1db458e84870eca 0x61416386f300a2 0x288c02e882e80a3 0xd0431e84b480bb)) (q (w 0x19dc373805d0ed2 0x16444a3845f069e 0x13d43b6405d8eca 0xffc24383e900ba) (w 0x17601380af01c6 0x106c028818f163a 0xbec17b80e307fe 0x1f5a028c02700ce))) (q (q (w 0x21600a80778a86 0x2bc1ff8051082a 0x20241a7807080a3 0x1d9423c86f3124e) (w 0xaac243805d0eda 0x38c1ff80d1082a 0x14403d8027015e 0x176044856280a3)) (q (w 0x39c02e85a105b5 0x1ce43b385d901d2 0x233c149405d8ec2 0x10d449b851500aa) (w 0x19c4411867d0b56 0x1c624886770dce 0x162c27182ad0529 0xcd419d876909e2))))))) (q (q (q (q (q (q (w 0x1164100876d00e2 0x1d743b0876708a6 0x1c6248867d0b56 0x108c28a81c5052d) (w 0x167c2f68071143a 0x39c2d588230b2a 0x12443e6867d0ce2 0x1d8439c808f0112)) (q (w 0x1c2c02e84fd0272 0x1443ae80d1082a 0xffc03380af03e6 0xffc09c8925004e) (w 0x342028c0510eba 0x1443b280270c46 0x1463b985b4804f 0xc4202ec2231359))) (q (q (w 0x82410781d70682 0x31c2c540678b22 0xbe426283aa80e3 0xe446d878a80f7) (w 0x29e0838330814b 0x198a055c3cb091d 0x1dba056c91d0272 0x218201cc0a50072)) (q (w 0x1d043d0877500fe 0x2e5422c84670f1e 0x1f5c1d98c150b52 0x87c36e87eb137e) (w 0x1e9c056877c80ff 0x1dbc309878a814b 0xf72056c7270f0e 0x1db2057c49110b6)))) (q (q (q (w 0x2d63b2875d17fa 0x62205cc0171639 0x195c11683df0706 0x151c07787eb12ba) (w 0x346229856c818f 0x1d5a071c2611359 0x1692086c78d01f2 0xbbc175803b037e)) (q (w 0x4be3b884c70632 0x15142a380170f19 0xbbc2b088c082c3 0xf43b1416585da) (w 0xbb4175828a830b 0xbac1748184831f 0x63e2b3818e830b 0xbac17488150ec5))) (q (q (w 0x6d610d82e30c3a 0x6e617582e90ec5 0x7163bf81b50e9d 0x104c239843d0a71) (w 0x13542738585035e 0xdec0dc86430d22 0x1e420d7c2ef05d6 0x190c348891709f2)) (q (w 0x6e60dc82ef05d6 0x14e422983ff0489 0x11c2ab846f08e6 0xba40c284f90102) (w 0x6bc3c8421185d6 0x8442c6854509f2 0x6e43ca80370592 0x13c5c38540835f))))) (q (q (q (q (w 0x6e63a782eb05d2 0x7140dc81af0b25 0x6120dcc2590e9e 0x6bc59d839700ae) (w 0x5860b085928423 0x7140d781b90422 0x31f43c841af8e9e 0x63c3c780cf05ce)) (q (w 0x1d8c321887f0d22 0x1dc417782eb05d2 0x1d3c0d7858d0a8a 0x159c0c2418f84b2) (w 0xb9c06741b98f1e 0x1dc43a782590372 0x6bc0c7812f0f22 0x5942b08b6e825f))) (q (q (w 0x6bc3b8818f025e 0x151c0c2874e825f 0x6bc034812f0f1a 0xba422983e6825f) (w 0xdfc086416585d6 0x25ca086c2eb05d2 0x436040810d013e 0x61609782cf00d1)) (q (w 0x4340c280010b25 0x4363f5812f09fa 0x61617582e906e9 0x582086c10d0c92) (w 0x436097810d09fa 0xe0420282790e21 0x1d8417682eb05d2 0xbc2097c78d021a)))) (q (q (q (w 0x5941d7416188de 0x245c26a879509ce 0xdd4321869105de 0x15a20c7c2e905d6) (w 0x6b452582fd0716 0x290c1a28349001e 0x1e4427c82e70a52 0x1d84097858d031e)) (q (w 0xd24521412f821a 0x13e41738529001e 0x1d8415a8017145a 0x5942b6418f821a) (w 0x63c3c889170f2a 0x190c348812f05de 0x4be17482eb06ea 0x2ae17682eb0155))) (q (q (w 0x2ac22c856d0f29 0x1d84009878f00de 0x1b52009c12f021a 0x9e438882eb05d2) (w 0x4343b080130f1a 0x4c2c889728027 0x164a055c3970027 0x2ac24440138026)) (q (w 0x314a009c013025e 0x24ac22540ab8562 0x59c325412f868a 0x1dfa0c7c76302cb) (w 0x4343b08277036a 0x136c5c08504835f 0x190c43d86910d42 0xbbc17582e906ea)))))) (q (q (q (q (q (w 0x201425f84fd0352 0x1d8400984c70682 0x6d60d7874f021a 0x1f84171856502f9) (w 0x1f444a41b98c42 0x192c1ba41c58426 0x17e2108c2eb05d2 0x9dc3bf82e30426)) (q (w 0x13f408687610352 0x6d43c881af0e9e 0xb820d7c2110c42 0x84c310889d085a) (w 0x1a6c104864b00fa 0xba40d481d7030a 0x13e413b877f05d6 0x6bc2b087710102))) (q (q (w 0x4e08687610026 0xba4009818f0e9d 0x1d8413b877f05d6 0x256c3914013821a) (w 0x24a2086c54710aa 0x4343ae872307a6 0x18843de86bd0a8e 0xe400682df0c32)) (q (w 0x10143e6400d8036 0x9ec0938b870e16 0x6c2a3875d0e46 0x1f42e1403984ee) (w 0x1f845c38975030e 0x1d2435e89bf02a6 0x1d743918127081e 0x2cec01c82770036)))) (q (q (q (w 0x151400b82328073 0x434091875e821b 0x22409b817a821b 0x4c0738b4e826f) (w 0x174c0998a1282a7 0xb6c09b815302f2 0x1f8439e87850e1e 0x25ca0c2c0130d7a)) (q (w 0x2f52015c02b0186 0x2ec010831700b6 0x30bc16e828d124a 0x1222061c0130126) (w 0x84c1b44187802e 0x75c34d820900fa 0x13ec0d481f3005e 0x6be1ca82fc831f))) (q (q (w 0x2b8a0dac18b18fd 0x100c03f420989f6 0x181c5a6407f8fae 0x1ac46183c28423) (w 0x34c187800f029a 0xad426f88fb07fa 0x1ae00b804701b6 0x7840d6854b0915)) (q (w 0x5c528830f07ca 0x5c4b940d385ce 0x114c2b68a32843b 0x1384608800c843f) (w 0x73418080690192 0x10c36982f5001e 0x110c22383a505fa 0x122c0ae83450872))))) (q (q (q (q (w 0x16440f782e70ade 0xcfc08640c9802e 0x192c40a86210b1e 0x1af41e784908457) (w 0x4d412a42338c96 0x3b43e68119005e 0x1cbc392871f0e46 0x1f8431084870036)) (q (w 0x4c248867d0b8a 0x9263618122848b 0x1f34091812504a9 0x1ddc39d8b8d0eba) (w 0x171431082451892 0x1f84243801b0a8e 0x49600984910cfa 0x1c3438282490e15))) (q (q (w 0x18843eb8547024a 0x121c00d84910cfa 0x151c3eb412580d2 0x6ec0958974848b) (w 0x1f0c4a985a90426 0x92615881270fd6 0x4c10083150289 0x24c4e2803a84df)) (q (w 0x1faa139c59100fa 0x4c4ce428b97f2 0xa5e2c88384852b 0x82603e81210411) (w 0x1442154c5eb12de 0x21a155c973088e 0x21e2b881d109e6 0x34c018830f03c1)))) (q (q (q (w 0xf601e8c0a8063 0x34e16581d10a49 0x141a0f0c47d1895 0x3e45cf42b1890e) (w 0x2d9a15cc7eb0b52 0x204c55042c781f2 0x22da170c45905ab 0x4c00342e58026)) (q (w 0xba6009859e800f 0x19aa175c0130b41 0x4c31642ed8026 0xbde009886085df) (w 0x176a180c0130c5d 0x4c2ca43118026 0xc7e00985988633 0x27ba191c0131441))) (q (q (w 0x4c4f043278026 0xd3e0098bb88663 0x18321afc013177d 0x4c2f943618026) (w 0xd9600989fa86c7 0x2d1a1b6c01309dd 0x4c09f436f8026 0xdfe0098428827f)) (q (w 0x46a1c0c0131609 0x4c00f411b8026 0xe1600986f8803f 0x7d212ac01304a9) (w 0x4c1d341f58026 0xb6e00982da872f 0x8ba1cdc0130789 0x4c100422f8026)))))))) (q (q (q (q (q (q (w 0x4b6009812c8403 0x2d12009c01301fd 0x5642ff40ff8ace 0xe9e243859682b3) (w 0x171a1d5c4fb10a1 0x5c29743b58a8a 0xf1654d86f2877f 0x21240b18c8310a9)) (q (w 0x1db21e5c0150a8e 0x1da43af875d078a 0x1c8c309876c878b 0xbb21e7c7690eba) (w 0x124450f84030802 0x19c42c788150dba 0x4f43c543dd8fa6 0x1db407c877d04f6))) (q (q (w 0xf7e42a80690f3e 0x76c246807702e5 0x193c1ef871d1852 0x195c40781310662) (w 0x174c3f589bf011e 0x1db407c88550e8e 0x1074034877d0f3e 0x30a416e4077890e)) (q (w 0x1db407c803b009e 0x84433e41738f3e 0x195428242118922 0x275c10986e705fe) (w 0x164424881ab0cee 0x1c746148211033a 0x20400041ab8f3e 0x1f44e28c8a8423)))) (q (q (q (w 0x1e2a16ec5910ba6 0x1ef430c827b03ee 0x1db40b981ab0552 0xb7410888550f3e) (w 0x21540b9879f01f2 0x1de24380770eda 0x6a40dc867d0921 0x3b42c882770f16)) (q (w 0x30a4076804d0f3e 0x1e7c03b82790e3a 0xad4225404d890e 0xe0c07580a480ef) (w 0xc3c20a83fd0e3a 0x28b20b9c76d14a2 0x29bc36c801706b6 0xad41f681728357))) (q (q (w 0xf0c0d5830f07fa 0xfb40524173802e 0x2e520d5c383056a 0xffc3e6812115e2) (w 0x39401981ab07e6 0x5c2c6800902e6 0x41c23f40098062 0xda41b08626802f)) (q (w 0x11043de890501ce 0x271c13c86190e3a 0x9643a382df0a02 0xa7c06d82770f16) (w 0x77c0f686c50242 0xc6156803b0486 0xec13b83d50f15 0xc601884a70376))))) (q (q (q (q (w 0x48428080e510ad 0x724151853b055a 0xc413b878b0486 0xc8c50f83968063) (w 0x7943f383688067 0x19c10981dd0bc2 0x23843c34067835a 0x5ce17384b6820f)) (q (w 0x29420d5c4591935 0x174a080c101082a 0x30020f6c895021a 0x7240f441f78682) (w 0x161c0f281e8853f 0xa8e0d4831d0ffe 0x1d9c154c2eb05b5 0x270c07480e70e72))) (q (q (w 0x1fac2d48137157a 0x23c09982ea81cf 0xb6c0a985d3137e 0x16a409b87390ece) (w 0x1bbc15442dd8fd6 0x8a40c242a98dfa 0x8e410781b90552 0x257403e808f033a)) (q (w 0x3ac64787fd04d2 0x4dc07382dd0076 0x181c3f585a9021e 0x8a43c141858d7a) (w 0x1bec0ce820f0372 0x29f4134803b00fa 0xbcc3b28abd0ba6 0x16a40878591030a)))) (q (q (q (w 0x61635e86070fd6 0x16ec0db80dd0221 0x27c409883650736 0x69c4c8877502b2) (w 0xb7c0dc8407055a 0x1d043d0825505c6 0x23c09082770f06 0x174c4df803b0112)) (q (w 0x186435e8591157a 0x1fac2d487d30b82 0x121c0c3809f030a 0xddc1aa86dc81bb) (w 0xdda088c7eb0c92 0x1e8409681a780b6 0x12440bb80e90e82 0x1f4c33881770222))) (q (q (w 0x121c04f87eb0c92 0x2b7c3d341b781ba 0xab422984670256 0xb8c16f86dd0426) (w 0x5ec0448491025a 0x1e0c06e80e9036e 0x19c430c87a10e82 0x9dc3f585a90fa6)) (q (w 0x121c0c3809f030a 0x23c099831881bb 0x4dc0a985d3137e 0x14da0c2c7eb0b52) (w 0x6540cb81990a1e 0xbbc17b86b7030a 0x152437186af05b6 0x102420387d30ce2)))))) (q (q (q (q (w 0x127c25084fe836f 0x1f4c35081b70453 0x1f4c33880dd0922 0x37604f8487030e) (w 0x16444c4809103ed 0x24820dbc487030e 0x83a0fbc17b011e 0x24c01d81a9044e)) (q (w 0x83e2c8892500fa 0xec0c780ab1575 0x24c37f851506e6 0x1a3c10784310866) (w 0x1f8422d812914c6 0x19c4411867d0b56 0x2bb4398418f8922 0x47c153827303a2))) (q (q (w 0xb7c10782ad0242 0x21ec33e86210dda 0x22aa08fc4910ce2 0xb7c46681ad055a) (w 0x16441a08779097a 0xec0e684e284ab 0x71c02a869f09ce 0xc9c31a85ed060e)) (q (w 0x95414b873b02a6 0x2bb4074833505fe 0xf1c0be8a3706f2 0x43424381870b22) (w 0x212c31080dd04ee 0x19dc373867110f6 0x124433e87e1026e 0x6e202ac1390242)))) (q (q (w 0x24c0bb803b0352 0x4342c8820f00aa 0x124433e80dd04ee 0xec0ee829e8373) (w 0x15437a8093054e 0xb7c15681210272 0x27c0c7811f0372 0x9dc0868487030e)) (q (w 0x124433e862101ba 0x2660d4809880ab 0x249403e80930076 0x43434e859100aa) (w 0x2ac0dd04ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128657826734194),(1,4206339583997645340719),(2,3874194599633979097127),(3,1805962143481282566),(4,623986766425612944447399452786),(5,128655411011707),(6,5111719406062357963313874367103090),(9,292184075848326340176762855439),(10,14362787926),(11,64986625817331739166564467),(13,14362820694),(15,1860211499453505570),(17,579410947867923597763428081678),(18,396187664055295053276566831153),(19,119309226369078),(20,986406528108871734),(21,15772082240),(22,777497074875311477968066723887),(23,12281446446),(24,1135009922716500082),(25,6774572423738324215990263136575506),(26,896319142465953906),(27,139102583791803),(28,71939166810271713812496438),(29,1425454),(30,67078128713775),(31,544759510679549847462585991314),(32,70728875593782772762066986),(33,124258908258418),(34,7084112739684938604602),(35,128657491943547),(38,138553432170620),(39,14966702233),(40,64684394357916784053346362),(42,8228216231405766246425),(43,14630740083),(46,67078128672785),(47,120409073991837),(48,837769594504372278),(50,47831910129686),(51,552185941952535523781365358657),(52,1523835),(53,1053960520372019314),(55,121510666362994),(56,9335115470669484621967),(57,157788307726395),(59,8191345281056015335538),(61,138552962261107),(63,623987673119838036683603501078),(64,15704481907),(66,963870384003637336),(67,1139539913039372443),(69,157236270161967),(70,549711571813479421736699748374),(72,16980222109),(76,130854166061198),(77,4612167954171158822938),(78,94905178363248771642662938),(79,14967038075),(81,1657393389530259503),(82,623987673119747964688640065558),(83,7932937721842857205875),(84,15237492522483032907790),(85,11585104753182225350685),(86,9298212961028018503744),(87,396364601467912214),(88,1288183430961635347),(89,534852967607865303783185719431),(90,9298140900135176421398),(92,14429839474),(95,127556637737075),(97,472926345157271586),(98,127242468005662085500534803),(99,76469059609638022301540377),(100,71032620136610222199660658),(101,19260956697),(103,8338914727845095194738),(104,16979476573),(105,1058448728984363123),(107,116010692010099),(109,15704932475),(110,122609975869465),(112,28991635470),(113,4501298318200700985367),(115,6715164346862109319193),(123,1135035761172635702),(125,118477903405421912725274630),(127,64877293428765),(128,122060220342407),(129,129207046316146),(130,7932924208295196278922),(131,8633941019883402027051),(133,563008783400697870),(134,122608432373824),(136,67078128771086),(137,128654806835287),(138,1053962172458033216),(139,73753256705141637482504306),(140,5838856217),(141,1837523629521862681),(142,238052656554043),(145,14966775872),(146,8228234247457905770584),(149,122607359049743),(150,247614909260620715815583432710),(151,4766915968734585979564082393727114),(155,19193880587),(157,138554170359931),(158,4501537014479248089110),(159,222846737750257574251306500102),(160,130857655730191),(161,15385147574505182036028),(162,549504032906633286),(167,66499000721085074328666226),(168,70730204092631798191439931),(169,1841990940970115082),(170,3383607),(171,22415990831),(172,119859249913883),(173,139103859089627),(174,1058470171944280203),(175,11585073225236054728730),(176,1139531116543836360),(177,1053959972763656298),(178,22482001967),(179,29058670639),(180,981902378725490711),(181,869297543829495962),(183,981886985562406939),(185,8670915572832033456242),(186,19193315335),(191,856757880895147315218327724051),(193,12323713192791696400401),(194,123627017171989210977288217),(195,14967062642),(196,139102315233394),(198,76170370280931168071581712),(205,1819509228529057826),(208,986407080079843475),(209,93702598237104098211381288),(210,1324087979945549830),(211,183620253892619),(213,68725584125966),(215,986406530055766216),(217,157788307914781),(218,62871226872330136037998728),(219,1139533316036944029),(222,12322974545269544378382),(225,453138950417630017645032464410),(226,97316376158230),(227,1342130966965346314),(231,9335151502214208864370),(233,7545972485668694524207276902482002),(234,986391134678147211),(237,1540278906819895321),(240,9298163418683137220742),(244,1004403334030155946),(245,129203019341938),(246,8228112615076345856014),(247,139103992987762),(248,122607291908238),(250,30226429398166602210934808),(251,7018421859326256281319520256409626),(252,12323713192791696400398),(253,1860108706391973905),(256,1747451637243011144),(257,12323469973670054715507),(258,76170960693832916388438108),(260,1058448728513536015),(264,15705301115),(268,98412129607727),(270,15772344434),(271,1053962167223402589),(276,3014757),(277,101256245260336265719545978),(279,2535603293493304168036218316382242),(281,1945748561258536974),(282,995415928601813106),(286,4612167954169413992495),(287,157236001693713),(289,102816619585650),(290,67076115587127),(291,67078128992304),(292,8227797360904547819549),(293,71939757254709649066024974),(294,100067571810419),(295,36890539555398832639022803091815063594),(296,12323478983616007725110),(297,238050106269721),(299,130857655943345),(302,13577853082528738574390),(305,12765696396991528583227),(311,960678347076866881048955019353),(312,70126036465887687812366510),(314,9003033547145962250450),(320,1135035759159369752),(321,535964093476372527),(323,9335110969819441619101),(324,22414934033),(325,67078128746510),(326,5906153486),(327,104576584920183399508426811),(328,15385147574505182167100),(330,247614305093047990154204168202),(332,13651572516919498924133),(333,1139531114798833811),(334,990912328974688403),(335,1004405533523181743),(336,123624471534807940591845410),(337,1139544861110100143),(341,1058466320365084786),(344,8634062633022300176498),(346,120410953375858),(348,549504031564161071),(349,1134990677236408344),(350,134155586912370),(353,563013182521303127),(355,1396179112242405431),(359,129205167054962),(362,68725651284027),(364,562999985562935318),(365,15053092668179430989849),(366,6715164346862109376537),(368,68725584175163),(370,264949393471234821048244518918),(371,15772442738),(372,1823976541990764550),(373,1841990940500246534),(374,307039356319764441765379637276),(375,1824012830304206920),(376,139102986535112),(377,981884784526180375),(378,842271545871089778),(379,1747451636638908488),(384,1837523629186318408),(385,11806988166701509853249),(386,199027308847139),(387,1468220762355195910),(389,96768768483463),(390,1957934),(392,1769969634775760968),(396,1751918947952836614),(399,1769933346462318598),(400,1139540462795325640),(401,15090940893055143829522),(402,12215058497),(403,1824007879146037254),(404,71937580309202287578980494),(405,139102919286923),(406,986407080079450226),(407,130856447975590),(408,1842004685469474822),(409,986407080080064710),(414,3022936),(415,1441281634540290113),(416,15705333875),(417,12175328519691929477130),(421,869298093920854161),(422,57180510756911),(423,1824026575273435208),(424,67078128672815),(427,139102718074994),(431,1837537374155546696),(433,1751930493898776586),(434,1751932692922064902),(435,5906112559),(436,35737349341198),(438,4575283480919710269512),(439,1837523629790265373),(440,981901281160478835),(445,16980549746),(447,15090724729618878930958),(448,27202970916779489044348943),(450,166077403198757708083211442737870213824518),(451,7248609368),(452,1053947875585507377),(453,120410819158130),(455,12470404365078758055954),(456,6174548016),(457,122060489244686),(459,1837523629521952844),(460,999917329071677587),(462,68725584355387),(463,120410684416114),(465,118211661160562),(466,16443416690),(467,986407080079573106),(468,963875881360449600),(469,129204361502862),(470,8338928240844812271730),(471,139104060407922),(474,36876480731300742438445082),(476,1103501769634365555),(478,103366643802266),(479,68312278770055771986509938),(480,139102516641963),(481,138554170097787),(482,76170960576741529328156726),(485,623992509856350371298818523255),(486,124258102993071),(487,9298212957729215184950),(490,4362461226),(491,100065222246415),(493,986406530055585971),(494,307046006334154565206864871452),(496,67103426741923787801411699),(501,9866182799),(502,1135035763588563019),(504,124259646742642),(519,67078128525338),(529,1558304301117038618),(531,124259244089458),(533,12323560077001569042446),(535,8191336272207493537907),(541,986407080079966322),(542,1139531116812361842),(543,67103500542410331765948531),(551,563008781655957551),(558,227057070923835),(559,193522435842136),(562,24763703344),(564,1017933376983212147),(575,6863013045421294633075),(577,6980075568),(586,23757406307),(587,23757471843),(589,121510196109427),(595,846779546565165170),(596,139104060145778),(599,1098993770350174322),(601,9335124487216131956941),(603,8338874179505261527154),(604,4966236174),(608,27649482800),(609,197919140020264),(613,70126036465887687812391086),(614,986406527370879090),(619,1058449279075934322),(622,8191340768109532520602),(626,139102986403954),(629,157236001628185),(640,35738154647574),(647,23623344219),(653,517946946456313882),(657,9335115473419337351282),(658,846779546498056307),(659,15772237938),(661,7785363769252576936051),(666,1139539913308070065),(668,8080646800016024371314),(670,139103791939698),(676,23623065677),(684,1071980970490847398),(686,102816619380850),(689,64877293428750),(692,124259109847154),(694,16980344946),(696,139103993299131),(703,15089887047994768236578),(705,1098993770282803314),(711,28455157878),(717,11622011783468433637436),(718,124259176734895),(721,1842027226665910306),(723,59380607754287),(724,3514655),(725,3547451),(726,12766097225605775581243),(729,67077927534647),(730,6863008517630062166074),(732,58830046847002),(734,65425304379439),(735,12323478983612450783286),(738,3547417),(745,67078128320526),(746,29059375118),(748,64877293428758),(751,1765476482522202166),(753,3186983),(754,58829979475997),(755,3350823),(756,3219755),(757,157236001693710),(762,3481903),(764,1071985915743035558),(766,788210208870621318),(768,4706053855020639513415508895776790),(769,3187019),(771,3547447),(772,3383611),(773,3416379),(777,68726657867805),(778,3350845),(779,562985691509047338),(784,3547457),(789,1837534076560130102),(792,3187015),(795,1071959527396614283),(797,3219787),(804,3514703),(811,3514711),(814,130854837248175),(819,3514715),(828,11677696022),(831,3219811),(832,1058473470210654343),(835,5906112560),(839,190222692999197),(840,3416427),(847,166030618255402),(850,139102985822269),(851,549711573584655091987544514618),(852,59379802447919),(855,3449203),(857,2842959),(858,68725382848571),(861,1004420377198420115),(862,28992028790),(865,175926223003677),(866,12550815898),(867,1053964373293752467),(868,4501523500381562552346),(871,59377990467632),(872,1950123513528860694),(873,124258304254087),(876,124259243778183),(878,8188248156),(879,8389574747),(880,4353913519544891490351),(881,28186722422),(883,3481969),(912,7248609372),(938,1071984267952054407),(941,6980042800),(945,183623408468015),(953,963872585039945786),(971,120409073868934),(986,58829979205646),(987,864770296446795802),(990,3383583),(994,29058670640),(995,19260776496),(997,3383599),(998,5905793046),(1000,130845172359183),(1001,27716960374),(1003,8188248152),(1008,3547423),(1009,106115354804248),(1010,4612167936026331176974),(1012,21475369007),(1013,28723593334),(1017,128657491705979),(1018,157236270161934),(1021,216198623455821838),(1024,36874635845224188527067162),(1025,4966268942),(1026,127558516924591),(1031,3514721),(1032,6174548015),(1034,3481935),(1035,1288149352678916118),(1036,3449143),(1038,6979854383),(1040,120407060603014),(1041,3383643),(1042,2892123),(1046,707150362641645626),(1053,35737282330638),(1060,963875885588340800),(1061,3547439),(1062,1135029712113606742),(1066,1135024766056366199),(1068,139103053766856),(1074,1139516821147631770),(1076,481935743770664974),(1083,2398346971951317434382),(1084,1071957328440713358),(1085,3383631),(1087,3416411),(1090,2744607),(1093,127556637876399),(1094,100617059385486),(1098,35737349308430),(1101,1017936124822610099),(1103,130857655943357),(1104,3383659),(1105,6174228497),(1106,1058470172212813978),(1107,292760367212576782),(1116,11142315338119445266446),(1118,21476384833),(1123,3481963),(1124,130854568714382),(1132,202318528995376),(1138,13024374162286120370268),(1142,106115422830746),(1152,9335151509913206481083),(1153,999919527894032538),(1154,157236001456153),(1157,563007132388515888),(1158,247615514018863101733507317775),(1160,8634076146574324023500),(1161,531454995955105806),(1166,157236270161942),(1168,7017998479299053705291418459914246),(1170,5905793038),(1174,1558314197728321562),(1181,65889777961274712714018856),(1183,27918286966),(1187,68727396327512),(1189,23623032857),(1191,531454995955130382),(1192,1071984269831356616),(1194,4501537011730468978714),(1197,68725382848541),(1198,549504029416636438),(1207,157236001693722),(1208,549711573584510968000892559382),(1209,1925342),(1210,157234122432526),(1211,170430141227058),(1212,16980541660),(1218,6973711533054328791094),(1219,11585118260682304167978),(1220,139103993299101),(1222,1071986469458690123),(1225,19193348113),(1226,4697833489),(1227,95667175825457),(1232,972846247176921180),(1234,202317387800623),(1238,67078128672816),(1243,1139540462862344379),(1244,68727396458600),(1247,67078128353302),(1248,19194372122),(1249,157233854144537),(1250,1071959527396614286),(1251,67078128672828),(1256,999917878961037335),(1261,67078128320529),(1263,981884781506158646),(1265,175930249584693),(1266,202318528995432),(1268,117269494144196338226946082),(1269,999920078253801499),(1273,999917324843294803),(1274,6979854384),(1278,59377990467631),(1281,139103053611165),(1287,999917878961135687),(1290,12766097225604768948250),(1291,130857052070089),(1292,4612235521359776063517),(1295,183624683593798),(1299,130853629116558),(1301,12323911287395169435718),(1303,986406530055225478),(1306,472917546782490658),(1310,12953297041),(1313,130857656139978),(1319,193522435817501),(1320,999917878961684615),(1323,6174228502),(1326,130857051168839),(1327,1657455519923535943),(1330,139103993028762),(1331,202318528970829),(1333,999920078253408331),(1337,197919140020273),(1339,121510733349021),(1341,6107144206),(1342,19193315345),(1344,1071984269831094446),(1347,122060220735638),(1348,2883805),(1350,14564384972),(1351,999917878961954951),(1353,981902378725728346),(1354,14564294809),(1357,563008781655957521),(1359,118211728736455),(1360,175930249584699),(1362,14563623030),(1365,1396179110363324454),(1368,1139513522344116371),(1370,1818670),(1371,1425423),(1372,1071985919098724522),(1374,67078128525334),(1376,4612217478921505357866),(1377,66498483964537087903039633),(1384,824256600088977543),(1389,9335056924423077978290),(1393,1071959527396688014),(1395,837755298839748666),(1397,183625623232582),(1398,183625623232526),(1400,8634076146023963771018),(1405,130857051668585),(1407,67103352950441142543122578),(1409,8670969634721742692491),(1416,9335043379537053425809),(1418,1053959970750283865),(1420,1071953480082833547),(1421,15772401839),(1422,1818799),(1427,68726658138172),(1431,12765696396991528583194),(1434,8781442908838572515472),(1439,1071960077957988527),(1446,170430141227046),(1448,8191345281055143190685),(1451,15975884735426400362551),(1452,129758144315562),(1458,71939166783244619765596315),(1459,1396179110363324438),(1464,4501537042520552914994),(1465,27649384496),(1474,128655343706227),(1475,117659959230487),(1482,1135026965348057115),(1483,6174400534),(1486,175926223011887),(1487,19193520150),(1489,563017031549984797),(1494,68727664984093),(1498,130307094667439),(1507,202333762715721),(1508,563008783467946031),(1509,95665699864598),(1512,4612217502013866860586),(1517,806213057138614314),(1518,1504251209647841294),(1519,4612235521360849805372),(1522,67078128853006),(1529,117660697673751),(1533,106114617417873),(1534,68725584125974),(1541,22414934063),(1543,1328616869145673762),(1546,1135026962529230864),(1551,27649384495),(1552,981886985562972214),(1553,11677696065),(1556,1135024764043100249),(1558,118209782145162),(1566,1135024762096869462),(1567,963856092365529116),(1568,7895909108660830969945),(1573,842273747645841542),(1581,139100771532939),(1586,13651140118578511626275),(1588,1135012669683376192),(1589,999919527894007901),(1593,8634076146574324023435),(1595,8191345281055344517259),(1604,8043429001561834479638),(1609,1630371791766306907),(1612,50581226250265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b430a81990581 0x3a422c84570236 0xcdc31882f6823f 0x21ec1bc8377060e) (w 0xb7c08f848f0ce2 0x4dc3fa817d01d2 0x102420386210fc2 0xdb427f411f94f6)) (q (w 0x1ef45b982210986 0x1164212868902f6 0x2bb42a4848f0622 0x192c33e86ab06ee) (w 0x47e2048407023e 0x1aac575836d0a05 0x18c418387c50c96 0x102420384590402))) (q (q (w 0xe440c7c11f011e 0x123c41289208333 0x36406285ce8373 0x6641098878818b) (w 0x47c03e80930076 0x54c0bc40d98b22 0x36402a4199826e 0x3741e38277021a)) (q (w 0x366087832500ab 0x1fd439180d30eb9 0xeac01d40d394f6 0x34c03e809307ae) (w 0x814069c67d0fc2 0x15143b68459091e 0x121c0c380dd040b 0x25e45018722841f)))) (q (q (q (w 0x2a04049854d14f6 0x6da12ac5910076 0x1d742f287231406 0x1da450b82550cba) (w 0x121c0c385910682 0x114c069848e84ab 0xb4c12a84f30b16 0x15406c810d041e)) (q (w 0x121c0c380dd0a8a 0x101c204836c80ab 0x1aac248848f134a 0x34e10d87c50cfa) (w 0x22345ac81e500e1 0x34c01d81cd03d2 0x1c62b584c709e6 0x366402854d0545))) (q (q (w 0x1aac1bc8a5d0a09 0x24c10d87c50c96 0x1c41a080d90076 0x1543b281230b22) (w 0x121c0c380dd0a8a 0x164074812c80e3 0xda40f680c308ce 0x86c40e881107aa)) (q (w 0x9dc3a0809f078e 0x3742a287650246 0x121c03887a7030e 0x16601d809300aa) (w 0x6ec0828bdb0ee9 0x16440f4829f1632 0x4160d48123090e 0x8ac4fa84bf0405))))) (q (q (q (q (w 0x84c0ee81e7111a 0x27c02c8bb5020a 0x15143b2812304ee 0x1c43d3818701ba) (w 0x169a02ac055090e 0x1d9c09184a1093e 0x61c02a80dd0a8a 0x84c4fa4059890e)) (q (w 0xd040e681e900e3 0x127c02c803b01b2 0x3742a287670246 0x166243818700aa) (w 0x1643d684590e41 0x15424f84a10f42 0x222c01d4055890e 0x280c4088309098a))) (q (q (w 0x16609181b708a6 0xec37582270651 0x29ec40888a300fa 0x62c382845b0252) (w 0x48c13b859100b2 0x9e402a84870e2a 0x18840e4830280b3 0xb8433e803b0e1a)) (q (w 0x11642c8848f1022 0x9e438a80590e3a 0x16602a84870246 0x3663c181390edd) (w 0xd8c13789890e31 0x4dc3838717137e 0x1c1422987eb0b52 0xc6410040dd88b6)))) (q (q (q (w 0xdd41bb801d062a 0x37400ec133084a 0x1b7c36e87d70e3a 0x1fac2d48649026e) (w 0x1c5438b87070a8a 0x4dc00e40dd8e16 0xecc32d840a803b 0xc6411c8266820b)) (q (w 0x2240478177020a 0x181c1e3818700aa 0x416243809f0d7a 0x3c4180805b05d5) (w 0x174c088837701ea 0x1fac32483b3020a 0x16e04f86dd0fae 0x8dc4d687d104d5))) (q (q (w 0x1dd2082c6bd0c0e 0x9ec3c18105138a 0x1f404181770df6 0x7402d831506f2) (w 0x16406e804f0b22 0x1b74243818700aa 0x1fac32485a90fae 0x2714027405b813e)) (q (w 0x15402c80dd0b22 0x416243809f030e 0x15cc29885890f4d 0x8dc0af8b71055a) (w 0x1bec1c781050eea 0x16ac2438187078e 0x1b741d984530d7a 0x26fc07889930fae)))))) (q (q (q (q (q (w 0x1fac2d4817b00fa 0x74a082c64f013e 0xc541ba841f092a 0x41436f820104de) (w 0xbac18c86850d72 0x5ec07a80f10112 0x121c0c3805b137e 0x1abc3f586490b52)) (q (w 0x1f5c36e83b30dc6 0x139c020405b813e 0x14942c581bb03ae 0x3ea020c453130a) (w 0x1a945b840fb863e 0x3ec05e838d12aa 0x5ec04780410eba 0x4dc00e876d137e))) (q (q (w 0x13c02d87650dbe 0x61c02a805901ba 0x16a43eb83c7090e 0x1b7422987eb0c92) (w 0x99439c4041813e 0x10202dc1950322 0x1a84303805b0452 0x27c02c87d30d7a)) (q (w 0x16e4c487688083 0x2f6391831515d6 0x116422d81f50eda 0x12442a484530766) (w 0x1ef440a8671091e 0x1c8a082c7670ba2 0x116422d876d036e 0x61c2a2876508a6)))) (q (q (q (w 0xeac3b44123890e 0x29ec347807d07ae 0x4e4143875c8253 0xc4c23481f70682) (w 0x4a439181b71406 0x4143b38739009e 0x19cc43f85450eca 0x3740208123091e)) (q (w 0x121c0c3809f00aa 0x1d9202ac059078e 0x10402a8545040a 0x106243818700b2) (w 0x137202ac2131359 0x8740354059868e 0x27e4428c0a80d7 0x2bac321887f04c5))) (q (q (w 0xbf406a8ac281bb 0x3f406f839907ee 0xdc09d41058082 0x4a604983928247) (w 0x1242091c1230fe5 0xe5a0afc467072e 0x23c19841b785d6 0x75e2298c7283a7)) (q (w 0x2c540b182110fad 0x2c74243827704f6 0x48e023812283bb 0x8020f2c1dd0fae) (w 0x1d0c16d86dd030a 0x102409187a30f52 0x7740f2827b0e32 0x151405c8162830b))))) (q (q (q (q (w 0x2e613b8769030a 0xffc58a83db15fd 0x2c00080db04ee 0x23b2005c0690102) (w 0x1a4040814d099a 0x270c0d987b0830b 0x5241968731087a 0x1da40c282b105ea)) (q (w 0x2e401d871904ee 0x2c034808101b6 0x6cc275418584f6 0x1c640a481b38e62) (w 0x77605c803b04f6 0xe0c0ed86d10cb1 0x76e077822d15e2 0x76c036816b0365))) (q (q (w 0x3bc3d881dd12e2 0x2c0c2879b006e 0x36c040800100d2 0x1c6413b87690b1a) (w 0x2e05c803b04f6 0x9dc0b18b150fad 0x16a44e140ef84f6 0x1c6413b87690fd6)) (q (w 0x2c05c803b04f6 0x151415a812882d7 0x2c077804102d6 0x2e401d82770ed2) (w 0xec10f8c988017 0x9dc3b4800b0172 0x1da42a2827b0e32 0x1e8c09180e704ee)))) (q (q (q (w 0x9ec38c82770016 0x26fa005c0b90076 0x15c36e40b98266 0x39e02087130a86) (w 0x84403481d116b1 0x203c07384390fd6 0x150c2298581091e 0x3be020837b0e26)) (q (w 0x1a842818a7309fd 0x1a2c2c584e70fa6 0x115c38282ef05ae 0x1c5402b80e708b6) (w 0x150c20184010e2e 0x3bc020837b0e26 0x8442b8806881cf 0x84c0f1812a8253))) (q (q (w 0xb5c26081110b16 0x1f4c38b870505da 0x3cc1e883228257 0xdfc00981788267) (w 0x1924095836f0266 0x4a43f586dd0b52 0x1c5c07780e7083a 0x150c20184010e0e)) (q (w 0x1043898c2906f6 0x3be020848881cf 0x39c4bc855302b6 0x39e1ff80411852) (w 0x161c0e781e3094d 0x2a843874129859a 0xaec3e9861904ee 0x10438985430ad6))))))) (q (q (q (q (q (q (w 0x1c2c5c38b668257 0xaec35e86070256 0x10438985430ad6 0x150c15d86dc8257) (w 0x10438980e70ad6 0x2af40e4803a82d7 0xd7c382813300be 0x1c1c38b816b08d6)) (q (w 0xaec2a187eb0c92 0x3bc09587730ad6 0x104389840301ce 0x5f40e981788257) (w 0xd7c16f86190f7a 0x1c1c38b83d305aa 0xacc02087130806 0x271c07382770e1e))) (q (q (w 0x39c13b870f0566 0x1b720b5c70d00d2 0x174c047833106be 0x1c2c5c38547137e) (w 0x1c5c034870d02d6 0x39c38984030e0e 0x310452b416b8082 0xf4c36281210292)) (q (w 0x10407780e70e26 0x135a0c2c12b0486 0x2e8c0d9c001113e 0x1b142238149187e) (w 0x73e12180410b22 0x39c13b870f030a 0x4ae0b5812b01de 0xec0e882111579)))) (q (q (q (w 0x52416583bd054e 0x76e095827c830b 0x11ac0ed865d0cf1 0x39c2c88185187e) (w 0x4ac3858547170e 0x104077816b0e26 0x20741a08afa81cf 0x6b401d80d3098e)) (q (w 0x9dc3c0859100ce 0x2b6c120832b001e 0x6c61480ef059a 0x1040738405002a) (w 0x21e0438a648257 0x5ae0f087970d89 0x9dc3c080671845 0x3bc095856b02d6))) (q (q (w 0x39c20280150036 0x6ec1ea41858082 0xec0c2884d00be 0x5ac13b878100ce) (w 0x6c077812b0ad6 0x1040738405002a 0x6c1bd81288257 0x14c450c41298082)) (q (w 0x16342578c3f109a 0x3bc0e784450292 0x1e0436281291852 0x5400d82770486) (w 0x4ac0738041080a 0x15b40ad853c81cf 0x4ae15989c68253 0x56e33e82530075))))) (q (q (q (q (w 0xea08ac1230229 0xd32091c06706ce 0x312c033803b0186 0xb34077832b15b6) (w 0x1cfc00d801501ce 0x1caa033c0410a86 0x48c0b5418592b6 0x5400d806701de)) (q (w 0x39c02085430752 0x21e043821080cf 0x10400d80e70fae 0x1f5a091c06701de) (w 0x39c0208123187a 0x1a43eb412380ce 0x73e073806702d7 0x5f427582090075))) (q (q (w 0x12420edc0ed120a 0x76c3de867101ce 0x48c0e787d70422 0x148a033c0e700ce) (w 0x6c121837b1202 0x612091c041002a 0x48c01886c50292 0x6c12180e701de)) (q (w 0x1043c08041002a 0xcbc094403180ce 0x10dc42c818904da 0xbf2091c5910ada) (w 0x10c2b481499136 0xb9c29383450886 0x2c439d8380830b 0x1f842e28aa102fa)))) (q (q (q (w 0x252c3e6867d0c42 0xc4073895b01da 0x48c086804d083a 0x1d52058c0ef00ce) (w 0x12bc00780350a9a 0x1b140a58445029a 0x164407780b10486 0x5aa01ac27d00ce)) (q (w 0x26fa058c03501ce 0x1b1409084470366 0x164407780b10486 0xd401880ed00ce) (w 0xd607387d68063 0x322018c03104f9 0x110c2b480430292 0x16441738a43068a))) (q (q (w 0x1554043804c80cf 0x39c01b816a810f 0x10413b80150a86 0x150c2aa80348163) (w 0x1340208277002a 0xd607780310162 0x25e406384770071 0x16441bd803700d2)) (q (w 0xc413b801501ce 0x56c52740398082 0x164409287230cba 0x9dc020801501ce) (w 0x32c53e40b18062 0x1bcc51e80b0818f 0x2e1c00a8547018e 0x13401882770082)))))) (q (q (q (q (q (w 0xd401c80e70fae 0xaac452403181de 0x403482e703a2 0x3bc01a80310073) (w 0xd604380688063 0x150c07380ef0fae 0x21e01880410e26 0x61a058c9470e39)) (q (w 0x91438540c7810e 0xec59f870c8193 0x28c15682b30426 0x188437382df11b2) (w 0x1c74248867d0cee 0x16440c287190246 0x31c043870f01ce 0x1c4c07380c90062))) (q (q (w 0x31c01880390082 0xe43eb40c9810e 0x1c4c385854701ce 0x21c06482770082) (w 0x9e4018c031018e 0x164429a81408073 0xd9453382f6810f 0x31e3b387390eba)) (q (w 0x174c2c880550281 0x15602080150a86 0x21c198815f0099 0x1e143b7848f011e) (w 0x1f4c33880550e7a 0x542a185d3137e 0x114c58840558082 0xf5c124848f0e46)))) (q (q (q (w 0x1f4c33880310eba 0x2d344df81210ba6 0x1af430381f1033a 0x542a185d300fa) (w 0x27943bc40878082 0x674063826b046e 0x1ec4a881f1097e 0x1a842c88087009a)) (q (w 0x26fc35e86070fa6 0x23c02a834100fa 0x10400a85430ba6 0x1d7c5b3876e80ab) (w 0x150c35e860700aa 0x1f45718041002a 0x16444df85d30242 0x15602080150a86))) (q (q (w 0x1d9c39c8033091d 0x1541e880f901e6 0x1f4c33884010806 0x542a187eb0c92) (w 0x13c24483ff0082 0xce01880410072 0x21202ac59115c5 0xce01980410072)) (q (w 0xce019803500ad 0x174c090807d00a9 0x3e43f585a902f2 0x1da41618764806b) (w 0x64c0c881fe80ab 0x21613d803080f7 0x2a541ab40338066 0xc42b680911406))))) (q (q (q (q (w 0x11cc54a40878066 0xc4048c1290ada 0x184c3b440c78066 0x32064c75d0e46) (w 0x1040348279018e 0x3607780330062 0x1bda063cb570d79 0xf142d480c7047e)) (q (w 0x10400d83cb0fd6 0xc4027806700d2 0x340198039010e 0x2a5447240c781de) (w 0xc42298475091e 0x232406f85fc8197 0x13a4065817102da 0x1042c881631042))) (q (q (w 0x1d40188181009e 0x4ac3ae40cb81de 0x23240b840df8ebe 0x25bc2f5812100fa) (w 0x203c06f8a890b22 0xc2c06587eb0b52 0x31c0c08075044e 0x19c03480410036)) (q (w 0x21c0268031009e 0x3bc00680330072 0x1f843388232801b 0x29f404180398f7a) (w 0x3c35d855c809b 0x10412181d515a2 0x3bc018804f0066 0x1d660781a280cf)))) (q (q (q (w 0xc40278033059d 0x31e02686f2810f 0xf5c2e940cb8a8e 0xc401a804e81bf) (w 0x40208067002a 0x32c06f8033010e 0x40208067002a 0xd6019800d010e)) (q (w 0x25c5b282f50d89 0x72431b89c5044e 0xc402780330b22 0x3401a803181de) (w 0xf4c1ec828c806b 0x25e0998396809f 0x4443eb80cb8c92 0x1d9c1eb804f0fd6))) (q (q (w 0xc406fc0f90e72 0x1040338015006a 0xcc00680870002 0x3fc3b24001810a) (w 0x262006c75d0e46 0x1fac2d4817b00fa 0x1da42d683f68063 0x1de2019c001004e)) (q (w 0x3940e14035925a 0x19e1f5847e8083 0x4e4159804105b1 0x3e410e801a8083) (w 0xec27e8030810b 0xeec01f4031881e 0xfdc217810506e2 0x18aa01fc0010302)))))))) (q (q (q (q (q (q (q (w 0xabc5b9857f072e 0x1ef422b861905be 0x96448e8a570f9a 0x13f404c40878272) (w 0xec076c07d01cf 0x96419d80031006 0x19c07340ef8272 0x119c24740678352)) (q (w 0x41608d849081ff 0x1f8432483ff0305 0x435e87eb0fae 0x2c0c09784dc821b) (w 0xcd407041238002 0x24c10d824b0f8a 0xcc407f839681c3 0x1f4c4df808f0ce2))) (q (q (w 0x4962ad85d30fae 0x884044808f0709 0x5ca097c9ad0ba6 0xb9c1d6838b03d6) (w 0x1640d741418002 0x16600081470896 0x287a0a3c3ef0a55 0x1d1a0a4c35914be)) (q (w 0x1b0a0a5c1951582 0x5e20a6c7d30c32 0x39c01d407380e6 0xe4c0adc07d0126) (w 0xea0afc001056a 0x458e416782ce 0x5b607a817c82d7 0x44df81210119)))) (q (q (q (w 0x174c0e989be811b 0x3d407882ea82e3 0x2f744ed417182e2 0x1fac32486f50106) (w 0x48422680d88107 0x7424741738002 0x61611189f48303 0x26b404482210709)) (q (w 0x1d945978768830f 0x68e0008392832b 0xe020d7c2910b99 0x3064ae85d30182) (w 0x19c421889f308bd 0x11642e687bd10fe 0x44b941b38002 0x19dc373825c8393))) (q (q (w 0x73e36e848f0a8a 0x1bcc0e8c1fb0d41 0x1bea0e9c00104ba 0x14141118389028a) (w 0x32220eac7d30d42 0x1f5c0ea808307a2 0xe120eac0690a86 0x23c07381d30a8a)) (q (w 0x4e4401807d0112 0x1bec37e86ef0676 0x265c11083890dea 0x75400d89f5030a) (w 0xfda073c069097e 0x22540ce80e5028e 0xec4cb80931076 0x26520c2c001100a))))) (q (q (q (q (w 0x1bea0edc6f302de 0x174324838915d6 0x76c2a287eb135a 0x1a41f082ff030a) (w 0xc020c2c0010682 0x1bbc2a4891d0266 0x100420180830df6 0x127c33885a90c92)) (q (w 0x1f4c3f587d700ba 0x61400d854303aa 0x72407385530a7e 0x265c3ad405d80d2) (w 0xffc25f8b1d0107 0x1a1a073c00100ba 0x16cc0134185932e 0xffc58d818483ab))) (q (q (w 0x6120edc00100ba 0x9c0ed8341100a 0xffc07387d70a8a 0x2cd202ec06900ba) (w 0x1c60d4806700e2 0x265c0c681d10a09 0x43460a40e78002 0x1c40e981cf0a8a)) (q (w 0x12fc02e806901ce 0x30541e88288830b 0x1f5c36e807f0c92 0x39a03fc5430fd6) (w 0x6c25f818509fa 0x616034805d00fe 0x39459a81c50131 0x19e27c81a900ce)))) (q (q (q (w 0xf5c3b281ab0eb9 0x60c60a418d8eda 0x1fac36e85a90c92 0x1445341838002) (w 0x123c1ac831b0766 0x19f435589a50922 0x265c07380930f8a 0x2012073c01b0076)) (q (w 0x39c033c0670682 0x6140c18545031a 0x1a402e807f0036 0x20c27e807080bb) (w 0xffc3eb8545004e 0x1f12038c05d00d2 0x1c425f8067132e 0x12442a2867d004e))) (q (q (w 0x1a402e83ff0fae 0x158c00c818680bb 0x6a41a085588033 0x19e00084fd1636) (w 0x51c04a8c2d07ed 0x6a41a08a27097a 0x1c600084fd1636 0xf8417f81651815)) (q (w 0x207425f85530a7e 0x1c6038803b0002 0x5ac01d83ff06cd 0x302a038c07100ff) (w 0x2e7c32487d707a2 0x6c2a187eb0b52 0x40348071156a 0x3ac01f870c80e3)))))) (q (q (q (q (q (w 0x740bc82d701ca 0x16a4324845315ce 0x16d42a287eb0dba 0x1ddc39d87750eba) (w 0x19b4088846c8107 0x5c41d9817701cf 0x1e843eb86dd025e 0x4d409c85450e82)) (q (w 0x3120acc15902de 0x6642bf838d0476 0x804180812d0632 0x23c0dc818f08ae) (w 0x102408f84070112 0xcec501805a818b 0x16e53d88030e46 0x116c40a80bd03e9))) (q (q (w 0x1744229845508ae 0x82a05ec91d14ae 0x2dc255800f0396 0x2f407280fb07f6) (w 0x16c03e8089011e 0x3143858101044e 0x13f41e385450e72 0x7343b441018002)) (q (w 0x3194131820b030e 0xfdc1fd83830956 0x1f404780e50426 0x176412386670d5e) (w 0x4043f586e30ac6 0x40600084bf09fa 0x1d9c350854508b9 0x263421a411f8452)))) (q (q (q (w 0xfec0198383094a 0x394273882307ee 0x1f341c385450ce2 0x13f408087d70922) (w 0xce000811f097e 0x114c072803f05e5 0x1b74097872d055a 0x1d942a2814d0a36)) (q (w 0x56408f80330e82 0x1c42b580690106 0x20a019c001085e 0xee201fc07100d2) (w 0x39407d83f7016e 0x1f32041c001078e 0x2240478083017a 0xf1c13e810f00b6))) (q (q (w 0x151439c87650aa6 0x2de000811f085e 0x31940c3812d0105 0xfdc044808f0706) (w 0x16a435780e502f6 0x1fac37187d7137e 0xfc0ac811f016e 0x154c29f82fd06a6)) (q (w 0x10bc2b580690066 0xce000805d00e2 0x15143b280230eb9 0x86c4b98093135a) (w 0x1c403480330076 0x752011c00100ba 0x1c4034802307fe 0x6044b7402380ba))))) (q (q (q (q (w 0xce39d87750eba 0x5fc147890d0ac5 0x195c2d487650e72 0xfe2a187eb0cce) (w 0xcc01f815912dd 0x19242d487d30ce2 0x1f5c20184010fd6 0x1b8c35782990a86)) (q (w 0x1c4011801b0a86 0x8e02e80690ad6 0x15fc13c811b0e19 0x1cec3bb850514ce) (w 0xfe11082e28067 0x1cec019831b146a 0x84c2fc87788067 0x13f425f850513ca))) (q (q (w 0x1f4146405d8352 0x17444582ff0132 0x278c0b384fd0066 0x19f433b86210dce) (w 0x1dd43be8459091e 0x6ac0208ab68067 0x1c6076892480bb 0x1c406282790e39)) (q (w 0x1a402087ad0e8e 0x22a020c139078e 0x10401d821b0f8e 0xcc40a981748083) (w 0x27040e14083826a 0x9e438a811b0106 0x20e3d0874100d2 0x302c485831706bd)))) (q (q (q (w 0x20c01d821b003e 0x203c248848f01fe 0x186430f87bd10f6 0x1e843d382b305be) (w 0x7e01980410e82 0xb7c36f82b30ee9 0x1f4c0188619172a 0x1a400f801b0a86)) (q (w 0x1d742a286de803f 0x26fa019c7750efa 0x1db45ca85450032 0x285200cc7a70e8e) (w 0x9c33883f71046 0x146c00d848f01ca 0x4e41ce845917fa 0x15144e340418002))) (q (q (w 0x6415980410eca 0x8c00f8033023e 0x1bc2b6401980d2 0x1f4c0278b9e803f) (w 0x6c5b980930f7a 0x5ac01d821b003e 0x5a4097402380d2 0x12fc40240339526)) (q (w 0x1a7c17384830076 0x278c0e387790afe 0x1f8445081371926 0x19c424b86211096) (w 0x123c33f85e90cfa 0x116402285df0c56 0x1ddc39d877d0dbe 0x1743d8404184b2))))))) (q (q (q (q (q (q (w 0x2ada041c21d01de 0x6c1e9804f00e2 0x1d1c0188083010e 0x10409c805d0f5a) (w 0x2794515404180d2 0x18ec18883150636 0xbdc1b2817880bb 0x8cc20183d3011e)) (q (w 0x3fc231805d0bbe 0x1b9c4078491091e 0x18843de887b0fa6 0xb7c30c861d0c3e) (w 0x1d043d087a70566 0x1a412c80410eea 0x66a020c0190046 0x5b2038c9e3064e))) (q (q (w 0x21452b4083811e 0xfc0418071006a 0x19c431087e11046 0x1d7422c848f0cfa) (w 0xd63bb873b0efa 0x26c00d821d0ed1 0x1db4159839d08b2 0x76400740718272)) (q (w 0xefc17e83a31572 0x13f41738103084e 0x2945078374810f 0xec004808707da) (w 0x17441ff85bd102a 0x1a448e87cd0bb2 0x21e00082e10272 0xfec1c182ff01b9)))) (q (q (q (w 0x1ec438e841507ee 0x21c072808501d6 0x21e00082e100d2 0x6c42a80f9025d) (w 0x1d1c3d68069010e 0x8c01a807105c2 0x2f1c1988300806b 0x18743de86e70106)) (q (w 0x19f2038caa10c32 0x118c0398071023a 0x1e8c274815108ce 0x1dd43d08741043a) (w 0x81c255855280e3 0x3c29881bb012a 0xe8c1098bdf0c2e 0x1b3c01d86fb04be))) (q (q (w 0x4ac52883f707f6 0x1054274844f1536 0x39404282f30f46 0xacc3b2806900e2) (w 0x1d9401980010eea 0x1dd43a087a10f4e 0x640118069006a 0x458d40198082)) (q (w 0x19f43f081f88047 0xce000867110f6 0x1c3201ac1ad0d01 0x8c01d827901a6) (w 0x2c62020c4c70ad6 0x29c007834904ae 0x1c61d084f90352 0xcd41ff8a8f0d4d))))) (q (q (q (q (w 0x19f41bb8491091e 0xec10d87c50c96 0x56c00081a300e2 0x10600c80410efa) (w 0xbfc1ff84bf04e1 0x1aac60584910a0a 0x86c3e2864b0cfa 0x1c60008b1d0076)) (q (w 0x1ce10d84650145 0x106020834100e1 0x150c3eb82790ee5 0x10603480410036) (w 0xb9c070859d0075 0x1fc094407189f2 0x5ac039803a80ff 0x1c43bc807f0efa))) (q (q (w 0x10600c804102be 0x2c74038c81d0075 0x132a039c4bf0002 0xea03fc0010822) (w 0x1f41c9408782d6 0x6a44458099028e 0xbda04ac00109f2 0xd541a183b30c06)) (q (w 0xddc248848f062a 0x192c33e804b1816 0x127c1d087c5001e 0x24c10d881d0346) (w 0x1cc01a80950076 0xd600c84c7083a 0xffc32585d507ed 0x1ce000828d06f2)))) (q (q (q (w 0x51c039807d144d 0x13f40d483cd05fe 0xd425f80710682 0xbfc1ff827080e3) (w 0x192c33e8c0b0922 0x201401d821b0f8a 0xd403880010682 0x24c0de8abc806b)) (q (w 0x1fac32480230076 0xd4034801b0a86 0xf440338bca8047 0x15ac3eb822907ba) (w 0x150c3e986a1083a 0x1362033c0690036 0xbb43d8833906b2 0x100420182b3050a))) (q (q (w 0x1f5c16f848f0452 0x19c430c841d00ce 0xc409387d30d42 0x8c034801b0a86) (w 0x6c2a1893f0d22 0x10400c8069006a 0xc621e81288047 0x86c3e2867d0465)) (q (w 0x1a40b5803b0126 0x64011815f0036 0x13c01c817c8047 0x4842cd8292806b) (w 0xaf4225822d0a62 0x2ba01cc0010086 0x5dc1988295072e 0x106044808f0262)))))) (q (q (q (q (q (w 0x26fa021c3511569 0x2064163404f8182 0xe0c30040678dc6 0x2fc19980e5033a) (w 0x42628309150e 0x15141a8808680e3 0x25601180690eba 0x411181fb16e5)) (q (w 0x26e27983208133 0x29600089730681 0x13e42598a170135 0x5e44e883748137) (w 0x20043de887b099e 0x29e0008b730d9e 0xba2057c1270a01 0x2ac047819b0476))) (q (q (w 0x1ef4304817b013a 0x3c025833f0c32 0x2bc07283f70742 0x1c8c09380a70442) (w 0x162c15682d703be 0x2164178807909ee 0x1a427e86d9142e 0x1ce404c86f30ece)) (q (w 0x9c052809b0ed2 0x2dca03cc0010a8a 0xec10d80930152 0x29404d876900f2) (w 0x403480430a8a 0x1e600082748087 0x20c0c3833102f5 0x25204dc7eb0b52)))) (q (q (q (w 0x10e00c80230086 0x10428b84930291 0xdd41e883c9137e 0x14c429f843f066a) (w 0xec22984fd12f2 0x10045f28351091e 0x1d9c3ae87390fae 0x19243e986a10ce2)) (q (w 0x150c37186af0fd6 0x25600080690036 0x114c0098b110e49 0x144026848f0dea) (w 0x1f4c33887770e76 0x6c03485430242 0x3e42f5896f00ce 0x150c3f585a9012a))) (q (q (w 0x6403480430036 0xecc07340138046 0x1f5c24781870136 0x5343e98671023e) (w 0x10e3f585a90106 0x123c18d84630009 0xcc061887709da 0x24c40e821b13fa)) (q (w 0x6d2002c2b3078e 0x240c0248a7706fa 0x1f406680fd0896 0x3c1d081a307ee) (w 0x112a024c00102ba 0x29dc4108059145e 0x285c36c8049079e 0x1401d84fd014a))))) (q (q (q (q (w 0x9c3b680990de6 0x4c00c875d0e72 0x2942002c0010046 0x48441689bf01ca) (w 0x1c9422980710246 0x16d45d683ff091e 0x1f4c338841d0efa 0x151403483410926)) (q (w 0x39409e404d8002 0x31aa028c00107ee 0xffc546848d068a 0x8dc28f838300a2) (w 0x1b8c35787d30ce2 0x41a084930a8a 0x130a026c069009a 0x1243bc89b90636))) (q (q (w 0x1b6402e8a170d12 0x123c01d846309fa 0x1bd407f83ff007e 0x1ddc3be85b506a2) (w 0x1a843388619083a 0x1343f586490fa6 0x43400c80230026 0xfe002854500d2)) (q (w 0x107409587470085 0x2f443a340438a8a 0x1260c981970e86 0x140348043007d) (w 0x1600c80230026 0x1f5c09280ff012d 0x1d9c3ae87390eda 0x1fac32487d30ce2)))) (q (q (q (w 0x1df45d6804e807f 0x19c021c0f90e76 0x6c2a1803f0a86 0x6420e8069000a) (w 0x53a002c0130046 0x20b40668a5708a6 0xe9429c89030242 0xe9c19680e50b06)) (q (w 0x4e00082b5083a 0x240c07581210f99 0x1054546870d009b 0xa415a801307fe) (w 0x75c00740138002 0x240c09080cd14ae 0x3942c183a50a72 0x417382b5074e))) (q (q (w 0x2a34026871c809f 0x2402783ff082a 0x260008031056a 0x1ad2026c32d009d) (w 0x24026804f87fe 0x61a004c5bd0076 0x20c0d180490452 0x1f4c3f586a10b52)) (q (w 0xc415a80690012 0xa4067801305ce 0x2600280230032 0x1c8a009c0df018d) (w 0x1392024c4770d86 0x19f43108049117a 0x12609483ff0922 0xd7428080b3170d))))))))) (q (q (q (q (q (q (q (w 0x112448881211042 0x14600082130896 0x10428083d30d69 0x118c23380510706) (w 0x13a459386cf08a6 0x1d9c17381630192 0x1db415980130e72 0x6c01a875d0092)) (q (w 0x50c339401380d2 0x114c08b848f0a62 0x12dc0f5844a80a3 0xd14521405d8002) (w 0xe7c00786d305fa 0x5740a0805100ba 0x1d743b682b300d2 0xc4c4a8405189fa))) (q (q (w 0xbac1c3835f097e 0x10428080f307a6 0x118c23380390706 0x58c2748b2708a6) (w 0xacc39c876700a2 0x23c3ae80490eda 0x24c01d84fd0112 0xe6034801b006a)) (q (w 0x1db401c804f0025 0x12401f875d0092 0x4e00d80690eba 0x8a40c381930295) (w 0x3e42e9808f0086 0x4a42a387d30d42 0x3e42a3808d07fe 0x1a4004801b0026)))) (q (q (q (w 0x140118019083a 0xecc18a893a8013 0x2bb419c8491091e 0x261c0cf837906ee) (w 0x10ac00581bf1172 0x182c2fa88150ce2 0x24c2e685d10f7a 0x458e803b173e)) (q (w 0x2fec37d4013843a 0xde200cc91d102e 0x24c45c85f70c92 0x3941fd82ff156a) (w 0x124201cc0010016 0x4e422c8423104a 0xffc20a82f30e3a 0x98400582770072))) (q (q (w 0x15b4009808501d6 0x1a44d0401380de 0x1f845cf8ab48073 0xe41ff845f0cfa) (w 0x1df43ba84590016 0x25cc000806f0ada 0x105401c403f8002 0x214075800b0e1a)) (q (w 0x1dd43be8459007e 0xea01cc06f0ada 0x32245cf80a10032 0x6603487eb0b52) (w 0xe0c131827b05e5 0x1fac333827707ee 0xfe00080e500d2 0xffc20a80b105e5))))) (q (q (q (q (w 0x214075800b007e 0x15b401c80130032 0x6da009c27700de 0x1f5c04180b90a92) (w 0x16a43bb873b0eea 0x1fac00c80530ce2 0x151c2e989bf0fa6 0x1a4009801b01f2)) (q (w 0x1da4001803a8027 0x1d9405a81ef163a 0xe00082770eba 0x66401cc27b0e15) (w 0x18ac2b6876d0366 0x1d9461083c700de 0x2fcc13b873902de 0x4c00180e504ee))) (q (q (w 0xc16e80388007 0x9dc0098c210eca 0x13f4112820c8007 0x1b2403e803b0376) (w 0x16a409c85630116 0xea009c5450fd6 0x105458e83fb02ae 0x192413b801305e6)) (q (w 0x151407280570fd6 0x6407c801b0002 0x1f8a009c0030a8a 0x1ddc05c82eb05b6) (w 0x1fac2d481370e76 0x6407587e28033 0x16a400987750106 0xc02b85450fd6)))) (q (q (q (w 0xf5c1a5803a8027 0x342b1840f05a2 0x9dc3ae816f0eca 0x65435985be801b) (w 0x27c04540198eca 0xbfc00c8b1b0076 0x15c1fb83fb0706 0x413b80270eca)) (q (w 0x2c6c1a582508033 0x16a01fc00104ee 0xb4401f803b0126 0x2d452b845b0e46) (w 0x39448e85d1102a 0x150c00d842f0032 0x5bc3ae8027001a 0xc02b80130eca))) (q (q (w 0x11b2001c00104ee 0x8bc3eb848f0766 0x19b41458343023e 0x25d419881350c7e) (w 0x24c03d840f0222 0x1d8c42c8a6a801b 0x4e00082ff0612 0xfdc1fd8395153d)) (q (w 0x3401d40198002 0x19c420e827702d6 0x20c35e884b0fa6 0x151403487eb0b52) (w 0x3600180eb0fc6 0x15140068abd1569 0x1ca006c00100d2 0x6c15a83fd05fe)))))) (q (q (q (q (q (w 0xec04980e501f2 0x40068003163a 0x10615a81a2807f 0x174c2a380438036) (w 0xec0348093007e 0x40068003163a 0x114c4f5817a801b 0xcc325848f0fc2)) (q (w 0x5ac01d80931816 0xbfc1d0800f068e 0x294400c83fb07ee 0x287c180403f8002) (w 0x100420183d10266 0x1fac36e87d70c92 0x39401f801b0a86 0x18439c87670006))) (q (q (w 0x1260068277004e 0x43c18380110211 0xc440fa83a10c66 0xbfc18a83550666) (w 0x20541d98c0b06ee 0xcc2e8848f0922 0x5ac01d8093173e 0x1d9c00183c7007e)) (q (w 0x1240068277004e 0x1f5c20280388023 0x184008801b0a86 0x32a008c277001a) (w 0x1fac3eb8abd0222 0x2c7401d8093006a 0x44014801b00d2 0xc00687670e72)))) (q (q (q (w 0x2fa001c00104ee 0xec41c7400d85fe 0x5ea008c51f0a32 0x1b7201cc089034e) (w 0x41fd403b81a2 0x126000844c807f 0xfda027c00108a1 0x452840518002)) (q (w 0x15e0008a8e80a7 0x2d4202dc00118ed 0x4363405d8002 0x19e000824e80c3) (w 0x1fa000c00100ed 0x127428c407183e6 0x64403a40738946 0x26b455582af0362))) (q (q (w 0x1cc35e8607138e 0x158411b86e30d5e 0x1dbc001800480eb 0xe0c02740778006) (w 0x8dc364851f0242 0x13e2a286e30d5e 0x1af43f0803902e1 0x3203ec7eb0c92)) (q (w 0x243b7400d833a 0xbe40b0407f8006 0x132402787828107 0xdd40a28335099e) (w 0x1a8418d831509fe 0x15143f586490fa6 0x13c03e8300809f 0x124424783b30292))))) (q (q (q (q (w 0x19c43c2873d061a 0x1fac32487d30d42 0x1e1c3b783410a8a 0x13e0e48b850006) (w 0x2161ff82ff007d 0x13c03b854500e9 0x16242988066809f 0x1e2c156872708ee)) (q (w 0xed43708127005a 0x1e1c11b822f037e 0xc3b7873d0f0a 0x151402786bd0b56) (w 0xd42016c1c9170a 0x7245c2804f0a8a 0x2a241d7402d805a 0x27f430f84e7101e))) (q (q (w 0x139c354404f973a 0xab427284a908a6 0xc400f404f809e 0x1a4001803b1092) (w 0x2200fc02d04b2 0x7e00f803b8006 0x1f4231831b0601 0x1f5c24789e501fe)) (q (w 0x1e1c3c2873d00fe 0x1f4c35086710f16 0xc0e4801f0786 0x1c3c07587cc80cf) (w 0x41ff84150242 0x9640678235009a 0x11642dc40018006 0x2b4000878301b2)))) (q (q (q (w 0xb412c80671092 0x7c3c581c90f0e 0x20a000c03b0006 0xc083401f85f6) (w 0xc002875e805b 0x243af40058002 0x6a000c0010006 0x3941ff82ff007e)) (q (w 0x2af43eb803d17ca 0x341bc40098126 0xac000400d83fa 0x6e00180010046) (w 0x92015c4c500e1 0x1243fd87b700c6 0x1641a3818b02e6 0x68c1d0802d001e))) (q (q (w 0x7c17e88590126 0x5a00fc0030036 0x68c1d0801f035a 0xea401582790126) (w 0x140178b850012 0x5e00d83410006 0xc06c87b50f05 0x14cc15b81ae803f)) (q (w 0x960a985a302fa 0xffc08d803301fd 0xee0618386805b 0x1c3c02580250059) (w 0x68413c8057001e 0x1f9410b803b07fe 0x7c00b878b09d2 0x24c00480350752))))))) (q (q (q (q (q (q (w 0x1cf43c28787005e 0x1dc0028b850006 0xc00280230036 0xc011802e800b) (w 0x10c00f40178002 0x1e1c0498009006a 0x6c001802300d2 0x600b80050002)) (q (w 0x2001c0ff0209 0xa94000400584fe 0x5e16480008013 0x200dc2c50001) (w 0x26dc000401f859a 0x96002813e8047 0x2016cc5b0001 0x174000402f80b6))) (q (q (w 0x10e2928000806b 0x2025c05f0001 0x184000404d9562 0x16002804480b3) (w 0x2022c29d0001 0xa6c000405b8aba 0x17e432800080bb 0x201bc0370001)) (q (w 0x114c01a40018656 0xc1400e4061866a 0x1af43f087d7091e 0x1fac32487d30ce2) (w 0x1a84114858f118e 0x1543b6401d8fa6 0x18e072891280ab 0x5442a80051525)))) (q (q (q (w 0x19e0498086800b 0x60411884d10021 0x85c17283770fae 0x19243e986710f0a) (w 0x3e437186af0fd6 0x1c32687e102f6 0x212c03d80f10382 0x174c07a80870d7a)) (q (w 0x7fc0fe821b0a8a 0x21c2a286bd1096 0x114c0248782800f 0x123c3eb8181066a) (w 0x19243e9867106ee 0x21c425807b0fd6 0x1af43f0817b0242 0x174c003825b00e6))) (q (q (w 0x1fa42a286e30d5e 0x151404387d30c32 0xd443c340078102 0x21c0408545000e) (w 0x35c5528050800f 0x54090800700be 0x1f8407280f902f6 0x151404086bd0ba6)) (q (w 0x4607181fc800f 0x1d8a003c067000d 0xfc17f801313be 0x48401b8013810e) (w 0x103c32480e50ebe 0x21c3f585d306a2 0x3c01782f08093 0x35424d8121032a))))) (q (q (q (q (w 0x14c02880130706 0xac3b480270102 0x19a432580870682 0x4c07288948027) (w 0x54043821b0f8a 0x9c3b480490a86 0x21a439140138102 0x114c2398a030eca)) (q (w 0x78c1e0802305fa 0x4c3af80170086 0x1242a180150056 0x9c0408341010e) (w 0x21c04980070ed2 0x1f2c43d800c800f 0x1fa440e8619097e 0x724003400d8436))) (q (q (w 0xfc17f803c800f 0x4e043870f082a 0x22008c21b0021 0x2602c824d0036) (w 0x2413d801d0e29 0x5ec09080110026 0x1fac2d485eb002a 0x212c2e980e501d6)) (q (w 0x15140e480810d7a 0x260438093010e 0x2eb400e80390049 0x463f586490b52) (w 0x1c8a009c2e503fd 0x11ac19a8453006a 0x19f43258377091e 0x19240108c0a8037)))) (q (q (q (w 0x4605d87eb0022 0x3c2478453005d 0xe8402980190066 0x3940088543002a) (w 0x6c3f08b9f02f6 0x155439c80270346 0xcc2874011810e 0x1d9402a80150033)) (q (w 0x7243b680270022 0x1c00480870126 0xf40728084800f 0x1e02004cabd0fae) (w 0x3a008c09317ca 0xffc02e800100ae 0x19f457684910f06 0x613b87870c96))) (q (q (w 0xc3c02b8551017d 0x134016800f035a 0x43f0817b0242 0x461d480108003) (w 0x20413b80930002 0x36049800c8003 0x21c0038001010e 0x1b400740018392)) (q (w 0x1e0c02280350096 0x123c287845318d2 0xec1ff80570066 0x1e2c39e878709d2) (w 0x341e3809304ee 0x3c0068010801f 0x21c003808104ee 0xa82000c0010392)))))) (q (q (q (q (q (w 0x18643388003042a 0x6940e081fe800f 0x3607485e702a6 0x27a42f181a50025) (w 0x19f431089e3042a 0x3a410a800d0006 0x1ef40bd8b9f0176 0x1c3e58093000e)) (q (w 0x11ac15f823c8007 0x5ec090805a800f 0x3604380930002 0x1e0a007c1190e1d) (w 0x2bb417f83ff0876 0x4008cc0b0922 0x205404981c90f0e 0x270c3de86710ba2))) (q (q (w 0x4e043870f0ebe 0x21c009800f0029 0x400880868027 0x21c000804e8023) (w 0x8b403180288037 0x7606d804700d6 0x4a010c7e9010d 0x401840238036)) (q (w 0x24c00e89ac804b 0x21c10d8001010e 0xa40858764803b 0x86c2de87690eda) (w 0x7404380930002 0x7601180130392 0x44c140822d129d 0x21c0498abd01ee)))) (q (q (q (w 0x1c2c0018894804f 0x151c39c87670126 0x2e1c013885502c6 0x724011801d002a) (w 0x42001c013010e 0x174440a80870126 0x4600687bd0ce2 0x1e1c008800f0f01)) (q (w 0x8400181c9010e 0xc00687bd0c32 0x3619e80a28007 0x4272802500dd) (w 0x3e0018037002e 0x404380930081 0x1a2c10b84c28023 0x27945e3834f0a06))) (q (q (w 0x17443738c990452 0x3ac5cf87bd0ce2 0x3c008842b09d2 0x2e7c2e888150126) (w 0x72400580eb010e 0x19400a400b8006 0xc13b80870016 0x10438a400b81d6)) (q (w 0xec1ff80330a1e 0x24c3838001078e 0x151c5f24013810e 0xc13b8013002a) (w 0x1c6427480870126 0x3c005871d0502 0x643b2400b8392 0x5401d802907fe))))) (q (q (q (q (w 0x1ce400080870232 0x1c2c3b6876909d2 0x3c13b800b0126 0xe00180870392) (w 0x2e3c586df0f05 0x3e00180010121 0x2af4043821901b5 0x4400a854701f2)) (q (w 0x18425c4011810e 0x42009c093172e 0x4c39140118392 0x32003c087000e) (w 0x3dc1a8800707a6 0x21c3b4800f0eda 0x1d7c0008029002a 0x452003c1c90022))) (q (q (w 0x25dc4ae8155183e 0x54116854701f2 0xfc41db80790312 0x2a5429e84c505fa) (w 0x15b400f84a906d6 0x21c000800306f6 0x24c019848e8003 0x360438003082a)) (q (w 0x116400680050015 0x2e00387830f16 0x21c10d82830011 0x1415c40098276) (w 0x4ec0438009002a 0x400581c90002 0x2f22000c0070392 0x1d7c00d876d08b2)))) (q (w 0x21c0e487690eca 0xa000c0070002 0xa000c00104f2 0x104f6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h56 h79 h86 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2568496 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1158,(R u48 Z2224 48),Z3574⟩,⟨(R u15 Z308 15),Z1453,(R Z2378 u112 112),Z3767⟩,⟨Z547,(R u39 Z1751 39),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3915⟩,⟨Z814,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3220,Z4068⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1200 56),Z2282,Z3619⟩,⟨Z353,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z618,(R Z1824 u40 40),Z2946,Z3943⟩,⟨Z934,Z2103,Z3327,Z4125⟩⟩,⟨⟨Z172,Z1273,Z2311,Z3680⟩,⟨(R u1 Z423 1),(R Z1525 u22 22),(R u56 Z2666 56),Z3855⟩,⟨Z650,Z1872,(R (R Z3016 u90 90) u114 114),Z3997⟩,⟨Z1039,(R u98 Z2160 98),Z3432,Z1039⟩⟩,⟨⟨(R u65 Z225 65),Z1361,Z2339,Z3733⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2748 u125 125),Z3882⟩,⟨Z701,(R u98 Z1937 98),(R u63 Z3137 63),Z4036⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2195 u47 47),Z3496,(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1177 u95 95),(R u48 Z2241 48),Z3589⟩,⟨(R u39 (R u15 Z315 15) 39),Z1457,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3794⟩,⟨(R Z559 u79 79),(R u115 Z1780 115),Z2914,Z3922⟩,⟨(R (R Z825 u79 79) u112 112),Z2076,(R (R Z3226 u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z118 65),Z1216,Z2294,Z3635⟩,⟨Z381,(R Z1498 u125 125),(R u115 Z2626 115),Z3831⟩,⟨(R u15 Z622 15),(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z3947⟩,⟨(R u115 Z961 115),(R Z2114 u97 97),Z3337,Z4143⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1282 u81 81) u90 90),(R Z2323 u125 125),Z3686⟩,⟨(R u65 Z440 65),Z1530,Z2706,Z3865⟩,⟨Z654,Z1898,(R (R Z3042 u51 51) u60 60),Z4017⟩,⟨(R u86 Z1051 86),Z2172,Z3452,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u28 28) u31 31),(R u48 Z2344 48),Z3741⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1663 1) 34),(R u56 Z2755 56),Z3886⟩,⟨Z713,(R u98 Z1944 98),Z3149,Z4045⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2201,Z3519,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨Z88,(R Z1181 u95 95),(R u124 Z2257 124),Z3596⟩,⟨(R u39 Z319 39),(R Z1469 u31 31),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z3803⟩,⟨(R (R Z586 u16 16) u28 28),(R (R Z1794 u97 97) u103 103),Z2926,Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,(R u127 Z3260 127),Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1239,(R Z2299 u47 47),Z3642⟩,⟨Z403,Z1503,(R u115 Z2636 115),Z3841⟩,⟨(R u15 Z630 15),(R u98 Z1840 98),Z2965,Z3956⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3373,Z4161⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1293 18),(R Z2328 u125 125),Z3716⟩,⟨(R u65 Z447 65),(R u86 Z1540 86),Z2719,Z3872⟩,⟨(R Z666 u79 79),(R (R Z1904 u97 97) u103 103),(R u124 (R u92 Z3117 92) 124),Z4023⟩,⟨(R u86 Z1058 86),Z2179,Z3464,(R u86 Z1058 86)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u92 Z1375 92),Z2362,Z3758⟩,⟨(R u15 Z524 15),(R u34 Z1720 34),Z2787,Z3900⟩,⟨Z721,Z1955,Z3194,Z4051⟩,⟨(R u86 Z1126 86),Z2214,Z3536,(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R u124 Z2269 124),Z3614⟩,⟨(R (R Z348 u79 79) u103 103),Z1478,(R u115 Z2525 115),Z3810⟩,⟨(R u92 Z597 92),(R u34 Z1803 34),Z2934,Z3935⟩,⟨(R u18 Z887 18),Z2094,Z3319,Z4116⟩⟩,⟨⟨Z146,Z1251,Z2304,Z3661⟩,⟨(R u1 Z411 1),Z1510,(R (R u115 Z2644 115) u123 123),Z3849⟩,⟨(R u15 Z634 15),(R u39 Z1855 39),(R u124 Z2992 124),Z3983⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3405,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R u48 Z2332 48),Z3724⟩,⟨Z462,(R Z1549 u90 90),(R Z2724 u55 55),Z3877⟩,⟨Z671,(R u34 Z1922 34),(R u63 Z3127 63),Z4031⟩,⟨Z1065,Z2190,Z3489,Z1065⟩⟩,⟨⟨(R u86 Z289 86),(R u124 (R u92 Z1430 92) 124),Z2374,Z3762⟩,⟨(R u15 Z531 15),(R u98 Z1736 98),(R u127 (R u115 Z2843 115) 127),Z3907⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),(R Z3199 u64 64),Z4060⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3543,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1161,(R u48 Z2228 48),Z3575⟩,⟨(R u39 (R u15 Z309 15) 39),Z1454,(R Z2379 u112 112),Z3773⟩,⟨Z548,(R u39 Z1753 39),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3917⟩,⟨Z815,Z2064,Z3223,Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1202 56),Z2283,Z3620⟩,⟨(R (R Z375 u16 16) u40 40),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u15 Z619 15),(R u98 Z1827 98),Z2947,Z3944⟩,⟨(R Z940 u51 51),Z2106,Z3328,Z4128⟩⟩,⟨⟨Z174,Z1274,Z2313,Z3682⟩,⟨(R u1 Z424 1),(R Z1526 u22 22),(R (R Z2671 u51 51) u60 60),Z3856⟩,⟨Z651,Z1877,(R u63 Z3030 63),Z4007⟩,⟨(R Z1044 u22 22),(R u98 Z2161 98),Z3434,(R Z1044 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1362 u28 28) u31 31),(R u48 Z2341 48),Z3735⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z2750 u125 125),Z3883⟩,⟨Z702,(R u98 Z1938 98),(R u63 Z3138 63),Z4039⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2196 u47 47),Z3498,(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1178,(R Z2247 u60 60),Z3591⟩,⟨(R u39 Z316 39),Z1466,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3799⟩,⟨(R Z561 u79 79),Z1781,Z2915,Z3923⟩,⟨(R (R Z826 u79 79) u112 112),Z2077,(R (R Z3227 u125 125) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z125 65),(R u86 Z1222 86),Z2295,Z3637⟩,⟨Z400,(R (R Z1499 u95 95) u125 125),(R u115 Z2630 115),Z3832⟩,⟨Z624,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z3950⟩,⟨(R u115 Z962 115),(R Z2115 u97 97),Z3339,Z4147⟩⟩,⟨⟨Z194,(R (R Z1283 u81 81) u90 90),(R Z2325 u125 125),Z3688⟩,⟨(R u65 Z441 65),(R u86 Z1534 86),Z2707,Z3866⟩,⟨Z663,(R (R Z1899 u97 97) u103 103),(R u124 Z3111 124),Z4018⟩,⟨(R u86 Z1052 86),Z2173,Z3460,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u31 31),(R u48 Z2345 48),Z3745⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1666 1) 34),(R u56 Z2756 56),Z3895⟩,⟨Z718,(R u98 Z1948 98),Z3177,Z4047⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2207,Z3521,(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2258,Z3602⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1470 u31 31),Z2488,Z3806⟩,⟨(R (R Z588 u16 16) u28 28),Z1799,Z2927,Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R Z2300 u47 47),Z3644⟩,⟨Z404,Z1504,(R u115 Z2639 115),Z3843⟩,⟨(R u15 Z631 15),(R u98 Z1841 98),Z2972,Z3958⟩,⟨(R u18 Z973 18),(R u34 Z2128 34),Z3380,Z4166⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2329,Z3719⟩,⟨(R u65 Z449 65),(R u86 Z1541 86),Z2720,Z3873⟩,⟨(R Z667 u79 79),Z1905,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4024⟩,⟨(R u86 Z1059 86),Z2180,Z3465,(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1393 u95 95) u123 123),Z2363,Z3759⟩,⟨(R u15 Z525 15),(R u34 Z1723 34),(R u86 Z2788 86),Z3901⟩,⟨Z722,(R u39 Z1971 39),Z3196,Z4054⟩,⟨Z1129,(R Z2217 u123 123),Z3538,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z1191 56),(R Z2271 u112 112),Z3615⟩,⟨(R (R Z350 u79 79) u103 103),Z1479,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u92 Z603 92),(R u34 Z1813 34),Z2935,Z3937⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2096,Z3321,Z4119⟩⟩,⟨⟨Z150,Z1254,Z2306,Z3663⟩,⟨(R u1 Z417 1),Z1512,(R (R u115 Z2645 115) u123 123),Z3850⟩,⟨Z637,(R u39 Z1866 39),(R u124 Z2994 124),Z3985⟩,⟨Z1023,(R u98 Z2152 98),Z3412,Z1023⟩⟩,⟨⟨(R u1 Z212 1),Z1355,(R u48 Z2333 48),Z3725⟩,⟨Z471,Z1606,(R Z2726 u55 55),Z3879⟩,⟨Z677,(R u34 Z1923 34),(R u63 Z3128 63),Z4033⟩,⟨Z1069,(R Z2191 u47 47),Z3491,Z1069⟩⟩,⟨⟨(R u86 Z293 86),(R u124 (R u92 Z1439 92) 124),Z2375,Z3763⟩,⟨Z536,(R u98 Z1739 98),(R u127 Z2847 127),Z3908⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3200 u64 64),Z4062⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3553,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1167,(R u48 Z2230 48),Z3578⟩,⟨(R u39 Z310 39),Z1455,(R Z2381 u112 112),Z3774⟩,⟨Z554,(R u39 Z1764 39),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3918⟩,⟨Z817,Z2068,(R (R Z3224 u125 125) u128 128),Z4071⟩⟩,⟨⟨(R u65 Z115 65),(R u86 Z1210 86),Z2285,Z3632⟩,⟨(R (R Z377 u16 16) u40 40),(R (R Z1496 u95 95) u125 125),(R u115 Z2623 115),Z3829⟩,⟨(R u15 Z620 15),(R u98 Z1828 98),Z2948,Z3945⟩,⟨(R Z941 u51 51),Z2109,Z3333,Z4130⟩⟩,⟨⟨Z185,Z1277,Z2315,Z3683⟩,⟨Z429,(R u86 Z1528 86),(R u124 (R u115 Z2681 115) 124),Z3857⟩,⟨Z652,Z1886,(R u63 Z3031 63),Z4011⟩,⟨(R Z1046 u22 22),(R u98 Z2163 98),Z3439,(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u28 28) u31 31),(R u48 Z2342 48),Z3738⟩,⟨Z512,(R u92 Z1649 92),(R Z2752 u125 125),Z3884⟩,⟨Z704,(R u98 Z1942 98),(R u63 Z3139 63),Z4040⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2197,Z3500,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1179 u95 95),(R u124 Z2252 124),Z3594⟩,⟨(R u15 Z317 15),Z1467,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3800⟩,⟨(R Z563 u79 79),(R u115 Z1782 115),Z2916,Z3924⟩,⟨(R (R Z827 u79 79) u112 112),Z2083,(R u63 Z3237 63),Z4081⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2296,Z3639⟩,⟨Z401,Z1500,(R u115 Z2632 115),Z3835⟩,⟨Z626,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),Z3951⟩,⟨(R u115 Z963 115),(R u34 Z2119 34),Z3341,Z4151⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1285 u81 81) u90 90),(R Z2326 u125 125),Z3703⟩,⟨(R u65 Z443 65),(R u86 Z1535 86),Z2708,Z3868⟩,⟨Z664,(R (R Z1900 u97 97) u103 103),(R u124 (R u92 Z3112 92) 124),Z4019⟩,⟨(R u86 Z1053 86),Z2174,Z3462,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1369 92),Z2354,Z3749⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1668 1) 34),(R u56 Z2767 56),Z3896⟩,⟨Z719,(R u98 Z1949 98),Z3185,Z4049⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2209,Z3524,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1187,(R u124 Z2259 124),Z3604⟩,⟨Z329,(R Z1471 u31 31),(R Z2511 u51 51),Z3808⟩,⟨(R (R Z590 u16 16) u28 28),(R u34 Z1801 34),Z2928,Z3930⟩,⟨(R u18 (R u1 Z838 1) 18),Z2091,Z3317,Z4101⟩⟩,⟨⟨(R u65 Z130 65),Z1247,(R Z2302 u47 47),Z3651⟩,⟨Z405,Z1506,(R (R u115 Z2641 115) u123 123),Z3847⟩,⟨(R u15 Z632 15),Z1852,(R Z2989 u60 60),Z3960⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3395,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1305 18),(R u48 Z2330 48),Z3721⟩,⟨(R u65 Z450 65),Z1542,(R Z2721 u55 55),Z3874⟩,⟨(R Z668 u79 79),(R u34 Z1910 34),(R u63 Z3125 63),Z4026⟩,⟨Z1063,Z2184,Z3467,Z1063⟩⟩,⟨⟨(R u86 Z287 86),(R u92 Z1426 92),Z2364,Z3760⟩,⟨(R u15 Z529 15),(R u34 (R Z1729 u2 2) 34),(R u86 Z2789 86),Z3902⟩,⟨Z723,(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3197,Z4055⟩,⟨Z1130,Z2218,Z3540,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z1192 56),Z2276,Z3617⟩,⟨(R (R Z351 u79 79) u103 103),Z1481,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u92 Z610 92),(R u34 Z1814 34),Z2937,Z3939⟩,⟨Z917,Z2100,Z3323,Z4121⟩⟩,⟨⟨Z158,Z1259,Z2307,Z3665⟩,⟨(R u1 Z420 1),Z1513,(R (R u115 Z2646 115) u123 123),Z3852⟩,⟨Z638,(R u39 Z1867 39),Z2997,Z3987⟩,⟨Z1037,(R u98 Z2154 98),Z3424,Z1037⟩⟩,⟨⟨(R u1 Z213 1),Z1356,Z2335,Z3726⟩,⟨(R Z484 u2 2),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2733,Z3880⟩,⟨Z690,(R u98 Z1932 98),(R u63 Z3135 63),Z4034⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2192 u47 47),Z3493,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z300,(R u92 (R (R Z1441 u84 84) u90 90) 92),(R Z2376 u112 112),Z3764⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u115 Z2850 115) 127),Z3910⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z3201 u64 64),Z4064⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3560,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),(R u48 Z2236 48),Z3579⟩,⟨(R u15 Z314 15),Z1456,(R u127 Z2420 127),Z3793⟩,⟨Z558,(R Z1770 u51 51),Z2912,Z3920⟩,⟨Z820,Z2070,(R (R Z3225 u125 125) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z117 65),(R u86 Z1211 86),Z2286,Z3633⟩,⟨(R (R Z378 u16 16) u40 40),(R (R Z1497 u95 95) u125 125),(R u115 Z2624 115),Z3830⟩,⟨(R u15 Z621 15),(R u98 Z1829 98),Z2958,Z3946⟩,⟨Z960,(R Z2112 u97 97),Z3335,Z4132⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1280,Z2317,Z3684⟩,⟨(R u65 Z437 65),Z1529,Z2700,Z3861⟩,⟨Z653,Z1887,(R u63 Z3037 63),Z4015⟩,⟨(R Z1048 u22 22),Z2170,Z3445,(R Z1048 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u28 28) u31 31),(R u48 Z2343 48),Z3739⟩,⟨(R u15 Z513 15),(R (R Z1656 u95 95) u128 128),Z2753,Z3885⟩,⟨Z706,(R u98 Z1943 98),(R u63 Z3140 63),Z4042⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2198,Z3506,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1180 u95 95),Z2253,Z3595⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1468 u31 31),(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z3801⟩,⟨Z565,(R u115 Z1792 115),Z2922,Z3925⟩,⟨(R (R Z828 u79 79) u112 112),Z2086,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z127 65),Z1236,(R Z2297 u47 47),Z3641⟩,⟨Z402,Z1501,(R u115 Z2633 115),Z3837⟩,⟨Z628,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z3953⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2122 34),Z3351,Z4159⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1286 u81 81) u90 90),(R Z2327 u125 125),Z3706⟩,⟨(R u65 Z446 65),Z1536,Z2710,Z3871⟩,⟨(R Z665 u79 79),(R (R Z1901 u97 97) u103 103),(R u124 (R u92 Z3113 92) 124),Z4020⟩,⟨(R u86 Z1057 86),Z2178,Z3463,(R u86 Z1057 86)⟩⟩,⟨⟨Z244,(R u92 Z1370 92),Z2361,Z3756⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R Z2778 u22 22),Z3898⟩,⟨Z720,(R u98 Z1950 98),Z3187,Z4050⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2211,Z3525,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u56 Z1189 56),(R u124 Z2265 124),Z3613⟩,⟨Z332,(R Z1473 u31 31),(R Z2512 u51 51),Z3809⟩,⟨(R u92 Z594 92),(R u34 Z1802 34),Z2933,Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3318,Z4114⟩⟩,⟨⟨Z139,Z1248,Z2303,Z3654⟩,⟨Z406,Z1507,(R (R u115 Z2642 115) u123 123),Z3848⟩,⟨(R u15 Z633 15),(R u39 Z1854 39),(R Z2991 u60 60),Z3981⟩,⟨(R u18 Z982 18),(R u98 Z2148 98),Z3399,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),(R u48 Z2331 48),Z3722⟩,⟨(R u65 Z452 65),(R u86 Z1546 86),(R Z2722 u55 55),Z3875⟩,⟨(R Z670 u79 79),(R u34 Z1911 34),(R u63 Z3126 63),Z4029⟩,⟨Z1064,Z2186,Z3488,Z1064⟩⟩,⟨⟨Z288,(R u124 (R u92 Z1427 92) 124),Z2365,Z3761⟩,⟨(R u15 Z530 15),(R u98 Z1735 98),(R u86 Z2799 86),Z3903⟩,⟨(R u15 Z735 15),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),(R Z3198 u64 64),Z4057⟩,⟨Z1135,(R Z2219 u123 123),Z3542,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1199,Z2281,Z3618⟩,⟨(R (R Z352 u79 79) u103 103),Z1490,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z613,(R u34 Z1815 34),Z2938,Z3941⟩,⟨Z922,Z2102,Z3325,Z4123⟩⟩,⟨⟨(R Z165 u2 2),Z1260,Z2309,Z3670⟩,⟨(R u1 Z421 1),Z1516,Z2647,Z3854⟩,⟨Z643,(R u39 Z1868 39),(R u124 Z3003 124),Z3995⟩,⟨Z1038,(R u98 Z2157 98),Z3427,Z1038⟩⟩,⟨⟨(R u65 Z221 65),Z1357,Z2337,Z3729⟩,⟨Z486,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z2747 u125 125),Z3881⟩,⟨(R Z695 u16 16),(R u98 Z1936 98),(R u63 Z3136 63),Z4035⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2193 u47 47),Z3495,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u15 Z305 15),Z1447,(R Z2377 u112 112),Z3765⟩,⟨Z546,Z1746,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3913⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3203 u64 64),Z4065⟩,⟨(R (R Z1155 u31 31) u55 55),Z2223,Z3572,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
