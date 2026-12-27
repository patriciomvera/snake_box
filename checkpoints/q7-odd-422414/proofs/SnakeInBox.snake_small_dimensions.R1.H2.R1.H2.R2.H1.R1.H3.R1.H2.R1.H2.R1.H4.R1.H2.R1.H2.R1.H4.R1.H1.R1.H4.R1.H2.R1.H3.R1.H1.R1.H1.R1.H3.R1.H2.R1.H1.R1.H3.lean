import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 12482773050) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 1053944579064430763) (lf 14027448525) (lf 3383707)) (node (node (lf 7674638256168252850312) (lf 15704342624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094107701) (lf 53332287348821) (lf 3195205)) (node (lf 32437673631771) (lf 102816283967642) (lf 133056343867619) (lf 3252619)) (node (lf 88521357631641) (lf 15638012103) (lf 1067481769849749676) (lf 126454307012636))) (node (node (node (lf 109961364504713) (lf 14630469696) (lf 109961364504713) (lf 109961364504713)) (lf 12684992683) (lf 133605092925651) (lf 3522845)) (node (node (lf 10537345173) (lf 15436021862) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 119311240331416) (lf 3342675)) (node (lf 120409073901723) (lf 103916332548268) (lf 6913024071) (lf 3383707)) (node (lf 1417385) (lf 129206509478091) (lf 64329148424243) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 983107) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 5973385237) (lf 3309867)) (node (lf 10256777044238889312262) (lf 35737953558569) (lf 53332555817037) (lf 3490145)) (node (lf 8117414155484147122316) (lf 696397) (lf 13282128667113555558440) (lf 128652524994576)) (node (lf 126455515512999) (lf 7315496973) (lf 66528306159701) (lf 16241279011))) (node (node (node (lf 113811198828687) (lf 126458199326806) (lf 113811198828687) (lf 113811198828687)) (lf 11289920813158069854242) (lf 48934106488855) (lf 3277113)) (node (lf 84628054252200188107210772) (lf 101717040758936) (lf 121510666272924) (lf 3309933)) (node (lf 53328528793629) (lf 127008023109831) (lf 130307900334251) (lf 126454038577176)) (node (lf 12416589993) (lf 12322785372643846045710) (lf 1711436585663037532) (lf 1425528)))) (node (node (node (node (lf 1543626759) (lf 119859250413626) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 14027448465) (lf 3457297)) (node (node (lf 1466517) (lf 15435874405) (lf 1466517) (lf 1466517)) (lf 7852236853) (lf 53332287348761) (lf 3342661)) (node (lf 50029859659787) (lf 35738222026781) (lf 893029) (lf 3449251)) (node (lf 88521290514576) (lf 14027399305) (lf 201217742258254) (lf 10469998620))) (node (node (node (lf 1812045835) (lf 15435874368) (lf 1812045835) (lf 1812045835)) (lf 15906250925) (lf 16309199059) (lf 3473695)) (node (node (lf 99516339658901) (lf 15704490090) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 1558296054712582170) (lf 3490135)) (node (lf 33537319477275) (lf 35738222010401) (lf 128108608643271) (lf 9663963152)) (node (lf 1876141) (lf 128656686547147) (lf 1666395641519685682) (lf 10604216350))) (node (node (node (lf 112161730035853) (lf 13825212494) (lf 112161730035853) (lf 112161730035853)) (lf 1369121227708629008) (lf 14564368595) (lf 3244337)) (node (lf 100615985504407) (lf 66524279136281) (lf 68725718605901) (lf 3228003)) (node (lf 1288047087694594070) (lf 1876169) (lf 1049465172316979368) (lf 85772107743256)) (node (lf 3288670247) (lf 14832771277) (lf 112434528969722038816768052) (lf 12483674170))) (node (node (node (lf 44533509398543) (lf 14362312790) (lf 44533509398543) (lf 44533509398543)) (lf 133602945179827) (lf 1540279456911376406) (lf 3473723)) (node (lf 119307817394327) (lf 33539064422427) (lf 53332287299617) (lf 3244399)) (node (lf 35736342749201) (lf 126458200178887) (lf 129758144512170) (lf 10201563160)) (node (lf 15637881001) (lf 113813078204559) (lf 3162371) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1728595) (lf 3375385)) (node (node (lf 1728663) (lf 16241279077) (lf 1728663) (lf 1728663)) (lf 12148170901) (lf 66526426865689) (lf 3342667)) (node (lf 10671595675) (lf 68723570860077) (lf 1941733) (lf 3219847)) (node (lf 352291) (lf 8560262142083443769480) (lf 15906513073) (lf 10603724830))) (node (node (node (lf 5033287691) (lf 1015872) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 16309248211) (lf 3195173)) (node (lf 30238650343447) (lf 828762948696850582) (lf 120960977617098) (lf 3440987)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 127558852821190) (lf 9664200720)) (node (lf 56628540153895) (lf 5436448843) (lf 133605898215603) (lf 524323))) (node (node (node (lf 43431850270727) (lf 128656685744206) (lf 43431850270727) (lf 43431850270727)) (lf 11879702697) (lf 16443449557) (lf 3309875)) (node (lf 14429708439) (lf 66524816023593) (lf 68725987057741) (lf 3178857)) (node (lf 88521357615255) (lf 1630279) (lf 7315742763) (lf 102264782405656)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 66528305946681) (lf 14362722390))) (node (node (node (lf 82209907429036952849072136) (lf 126458467762266) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550856883) (lf 118211661586583) (lf 3375425)) (node (lf 119309428007049) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3482023)) (node (lf 53328528777241) (lf 5973352521) (lf 1941613) (lf 102265050841116)) (node (lf 58827831877675) (lf 113813011087502) (lf 3260675) (lf 12214599734)))) (node (node (node (node (lf 9740205152083120300038) (lf 12483264570) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315365933) (lf 12470404365078758056002) (lf 3244315)) (node (node (lf 945853788618670228) (lf 1015909) (lf 945853788618670228) (lf 945853788618670228)) (lf 16443187381) (lf 119311441764505) (lf 3244369)) (node (lf 14698127515) (lf 68723839311917) (lf 57731273482279) (lf 3441021)) (node (lf 368681) (lf 50033081278475) (lf 1712305) (lf 119857371365406))) (node (node (node (lf 15944059559947) (lf 786499) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 6241820755) (lf 3326245)) (node (lf 30238650327047) (lf 100617260679318) (lf 990912328639266970) (lf 3318163)) (node (lf 121508719730829) (lf 680003) (lf 127008761233574) (lf 9664462864)) (node (lf 127005338443943) (lf 7315529805) (lf 1099011914909499570) (lf 14630469667))) (node (node (node (lf 9961593089371192508422) (lf 119861129461846) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 16443416725) (lf 3424567)) (node (lf 31338296188951) (lf 101717107974297) (lf 121510733455517) (lf 3342697)) (node (lf 87421510402190) (lf 98531217785703672605851654) (lf 7181459499) (lf 117657945423896)) (node (lf 11879653543) (lf 5436465167) (lf 1693419987324829752) (lf 1876142))) (node (node (node (lf 114909770817673) (lf 14630748250) (lf 114909770817673) (lf 114909770817673)) (lf 1482805) (lf 972895731106496662) (lf 3506497)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 35736342700049) (lf 5973286921) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 129204361732267) (lf 53331750412305) (lf 3350935) (lf 128655075131446))))) (node (node (node (node (node (lf 1006706695) (lf 12482797626) (lf 1006706695) (lf 1006706695)) (lf 128654538801323) (lf 114912858316945) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 16241279072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639445) (lf 66526426882133) (lf 3227973)) (node (lf 50029859676187) (lf 1548349) (lf 133056612303075) (lf 3375481)) (node (lf 88521357631633) (lf 13490512009) (lf 876647) (lf 128653330300956))) (node (node (node (lf 109962438246537) (lf 786496) (lf 109962438246537) (lf 109962438246537)) (lf 11611234445) (lf 14430150867) (lf 3359007)) (node (node (lf 12147957909) (lf 15436054630) (lf 12147957909) (lf 12147957909)) (lf 31339772796951) (lf 1794139) (lf 3359063)) (node (lf 14698373275) (lf 103916332482716) (lf 6913024039) (lf 83572547584016)) (node (lf 1482921) (lf 129207314784459) (lf 63228563054643) (lf 128653464518686))) (node (node (node (lf 112710479126669) (lf 1015875) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 7852499029) (lf 3326251)) (node (lf 10671562903) (lf 35737953558553) (lf 68725987057755) (lf 3514795)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 15638257865) (lf 133050571571216)) (node (lf 126456052383911) (lf 14027432139) (lf 66528306159669) (lf 983075))) (node (node (node (lf 113260302041231) (lf 128657222615126) (lf 113260302041231) (lf 113260302041231)) (lf 11289920815357093109794) (lf 47834326425623) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 101716906541208) (lf 121510263619740) (lf 3342701)) (node (lf 18144022437905) (lf 117661570236615) (lf 130307900137643) (lf 128653061865496)) (node (lf 11879653513) (lf 114912858300615) (lf 1711436585663037500) (lf 1425532)))) (node (node (node (node (lf 2617368583) (lf 12483035194) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 14027432081) (lf 3178773)) (node (node (lf 1728661) (lf 15436914790) (lf 1728661) (lf 1728661)) (lf 7852171285) (lf 66526426882121) (lf 3162439)) (node (lf 50031738740763) (lf 68723839311931) (lf 958565) (lf 3506553)) (node (lf 88521290481808) (lf 15638143177) (lf 1941737) (lf 11678236702))) (node (node (node (lf 2885787659) (lf 15704342592) (lf 2885787659) (lf 2885787659)) (lf 12684992653) (lf 133605361377491) (lf 3490079)) (node (node (lf 117108525703317) (lf 16241328242) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 1558295504352788506) (lf 3539287)) (node (lf 51131384569877) (lf 11806208974138999439392) (lf 128108608643239) (lf 11678122000)) (node (lf 1876149) (lf 128657491853515) (lf 1666395090623021106) (lf 1425443))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 14832804051) (lf 3162419)) (node (lf 118208171548823) (lf 35737953542169) (lf 68725718605853) (lf 3309923)) (node (lf 1288047087694594062) (lf 1745101) (lf 1925227) (lf 86871619387416)) (node (lf 3825541159) (lf 15906513101) (lf 112434676543674628493180980) (lf 1425472))) (node (node (node (lf 44533509398541) (lf 14630518874) (lf 44533509398541) (lf 44533509398541)) (lf 12550840499) (lf 1540278906820018198) (lf 3506491)) (node (lf 119307817394325) (lf 32439015923739) (lf 1585320401323098192) (lf 3285391)) (node (lf 53328528793617) (lf 1646665) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 15637749897) (lf 114363102478534) (lf 3187075) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 128655343566906) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 63227757764691) (lf 3424537)) (node (node (lf 1466523) (lf 16242221170) (lf 1466523) (lf 1466523)) (lf 16443154611) (lf 66526963769417) (lf 3359055)) (node (lf 102815008792731) (lf 68723570860061) (lf 2007269) (lf 3375485)) (node (lf 417827) (lf 1663051) (lf 1908945) (lf 10603749406))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 1089990970954121427) (lf 3227941)) (node (lf 47830836387863) (lf 101167352135846) (lf 990912328639266970) (lf 3490139)) (node (lf 121508719730843) (lf 1441187618644951072) (lf 127558852821158) (lf 9664225296)) (node (lf 56628540137479) (lf 6241755211) (lf 134156727894226) (lf 548899))) (node (node (node (lf 43432789811215) (lf 133054732320846) (lf 43432789811215) (lf 43432789811215)) (lf 11879702673) (lf 14564368533) (lf 3326259)) (node (lf 14429905047) (lf 66524816023577) (lf 53332555702301) (lf 3211625)) (node (lf 87971601793174) (lf 47834058006599) (lf 59930565173323) (lf 10201071640)) (node (lf 7046832169) (lf 1695823) (lf 1693419988130267224) (lf 14631157850))) (node (node (node (lf 97316511015049) (lf 128657491050586) (lf 97316511015049) (lf 97316511015049)) (lf 133603213631667) (lf 118761685926086) (lf 3408193)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 12986944727638820388896) (lf 3359091)) (node (lf 35736342732817) (lf 7047094345) (lf 68726792478797) (lf 10469507100)) (node (lf 58827831861259) (lf 1712209) (lf 3285391) (lf 12214640694)))) (node (node (node (node (lf 92919001391241) (lf 548928) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 12470512451469814947906) (lf 3375389)) (node (node (lf 1220629) (lf 1876092) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 119311441666201) (lf 3162451)) (node (lf 120409073885339) (lf 68723839311901) (lf 7047274567) (lf 3473789)) (node (lf 434217) (lf 58829979607051) (lf 129757943038128) (lf 10603986974))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 96768768688294) (lf 7852433491) (lf 3162407)) (node (lf 47830836371463) (lf 1515577) (lf 120410617757850) (lf 3375457)) (node (lf 6936696433977169445004) (lf 811075) (lf 1908841) (lf 9664503824)) (node (lf 127005875314855) (lf 5436448781) (lf 133605831098546) (lf 786467))) (node (node (node (lf 96217938927759) (lf 14362083414) (lf 96217938927759) (lf 96217938927759)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3506487)) (node (lf 48929945346057) (lf 101717107875993) (lf 121510733389981) (lf 3359083)) (node (lf 1318945) (lf 118211393167559) (lf 7181262891) (lf 119856968712216)) (node (lf 12416524455) (lf 5302214727) (lf 68727329366109) (lf 15436464230))) (node (node (node (lf 7674566190327676371080) (lf 827488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639475) (lf 118761685827734) (lf 3522881)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 53328528744465) (lf 7047028745) (lf 15906726093) (lf 119857237147676)) (node (lf 129205167038635) (lf 53331750395921) (lf 3449251) (lf 133053121708086))))) (node (node (node (node (node (lf 1543577607) (lf 113262180548666) (lf 1543577607) (lf 1543577607)) (lf 128655344107691) (lf 14027448521) (lf 3178765)) (node (node (lf 1237141) (lf 983136) (lf 1237141) (lf 1237141)) (lf 7852204085) (lf 53332287348809) (lf 3260741)) (node (lf 50031738724379) (lf 35738222026805) (lf 827491) (lf 3408249)) (node (lf 88521357598865) (lf 14564335817) (lf 876623) (lf 133051376877596))) (node (node (node (lf 109962438312073) (lf 827456) (lf 109962438312073) (lf 109962438312073)) (lf 15906218155) (lf 133605361361107) (lf 3408159)) (node (node (lf 14295441557) (lf 133056611369066) (lf 14295441557) (lf 14295441557)) (lf 31339772698647) (lf 1558296054712647754) (lf 3408215)) (node (lf 981886983952629915) (lf 103915929829532) (lf 6912794663) (lf 85771570872336)) (node (lf 1876137) (lf 129207314800843) (lf 1666395641519816786) (lf 133051511095326))) (node (node (node (lf 94568470151309) (lf 117661569302606) (lf 94568470151309) (lf 94568470151309)) (lf 35737416605713) (lf 6241820693) (lf 3457325)) (node (lf 12282175639) (lf 66524816023607) (lf 53332555816989) (lf 3539297)) (node (lf 1302559) (lf 1679561) (lf 15638257833) (lf 9664659472)) (node (lf 126456052433063) (lf 14832738507) (lf 68727597867093) (lf 1015843))) (node (node (node (lf 113261375897743) (lf 133055269191766) (lf 113261375897743) (lf 113261375897743)) (lf 102816619602099) (lf 1540279456911474758) (lf 3391803)) (node (lf 84628054252200188107194376) (lf 1531963) (lf 53332555800657) (lf 3162479)) (node (lf 35736342749209) (lf 126457663258823) (lf 129207851638955) (lf 133051108442136)) (node (lf 15637815465) (lf 114912858300559) (lf 1711436585662906428) (lf 102266795671606)))) (node (node (node (node (lf 4764852231) (lf 12483076154) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 14027399313) (lf 3277077)) (node (node (lf 1269911) (lf 15704342629) (lf 1269911) (lf 1269911)) (lf 12416622771) (lf 66526426882073) (lf 3342663)) (node (lf 50031738707979) (lf 68723570860085) (lf 1876195) (lf 3539321)) (node (lf 88521156264080) (lf 14564270217) (lf 1941713) (lf 100066161770526))) (node (node (node (lf 1812062219) (lf 16241279040) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 14698602707) (lf 3522847)) (node (node (lf 954862087519273109) (lf 16241361010) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146124410372118) (lf 121510733439179) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 128108608413863) (lf 100065222246416)) (node (lf 125356406571176) (lf 128657491869899) (lf 134706483716307) (lf 12214255651))) (node (node (node (lf 17043571204107) (lf 15369617486) (lf 17043571204107) (lf 17043571204107)) (lf 11879702701) (lf 16443416787) (lf 3195187)) (node (lf 118209782161559) (lf 66524816023605) (lf 68725987057749) (lf 3342691)) (node (lf 1288047087694561294) (lf 1876173) (lf 7315742819) (lf 11678187544)) (node (lf 7046766631) (lf 15906611405) (lf 134706483601589) (lf 1425475))) (node (node (node (lf 44533509398537) (lf 14630559834) (lf 44533509398537) (lf 44533509398537)) (lf 133603213615283) (lf 119311441748167) (lf 3522875)) (node (lf 119309428007061) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3309935)) (node (lf 53330676293663) (lf 5436416071) (lf 129758144315562) (lf 11678220316)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 3195139) (lf 117659958689846)))) (node (node (node (node (lf 13745036271623) (lf 133053390143546) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 63228026200147) (lf 3490073)) (node (node (lf 1728667) (lf 983141) (lf 1728667) (lf 1728667)) (lf 12685090997) (lf 66526963769369) (lf 3457359)) (node (lf 120407194837147) (lf 68723839311925) (lf 1892455) (lf 3391869)) (node (lf 811043) (lf 50033081294923) (lf 1908913) (lf 113260301500446))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 1744981) (lf 3260709)) (node (lf 30238247673863) (lf 101167352135830) (lf 120960977617050) (lf 3539291)) (node (lf 103914654638229) (lf 581699) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 10847144904496058220550) (lf 7315497035) (lf 134156727894194) (lf 13825064995))) (node (node (node (lf 43432789794827) (lf 13825409102) (lf 43432789794827) (lf 43432789794827)) (lf 11879686289) (lf 16443482325) (lf 3359031)) (node (lf 118209782210711) (lf 94300641405253634983526424) (lf 68725987057693) (lf 3228009)) (node (lf 87971601793166) (lf 43435608825863) (lf 59930564976683) (lf 10201096216)) (node (lf 3825541129) (lf 5436465227) (lf 1693419988130267192) (lf 1425504))) (node (node (node (lf 114908697059465) (lf 133055537627226) (lf 114908697059465) (lf 114908697059465)) (lf 16308953267) (lf 972895731106496662) (lf 3440961)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 1859683) (lf 3391859)) (node (lf 53328528777233) (lf 5436416009) (lf 68726792478765) (lf 10469531676)) (node (lf 10994736873683535806474) (lf 53331750412365) (lf 3293443) (lf 15369420854)))) (node (node (node (node (lf 110511187435657) (lf 13825065024) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 12470512453668838203458) (lf 3391773)) (node (node (lf 1243039680132481045) (lf 128658296356966) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 16443220149) (lf 119311374647496) (lf 3277139)) (node (lf 12550660251) (lf 103916399665309) (lf 7047274535) (lf 3506557)) (node (lf 434221) (lf 99740291179273090748661770) (lf 1990771) (lf 10604027934))) (node (node (node (lf 42333143965709) (lf 15704342595) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688270) (lf 6241853525) (lf 3309863)) (node (lf 47832447049751) (lf 35737953558581) (lf 1810525) (lf 3408225)) (node (lf 8117288054694580748428) (lf 598083) (lf 66527500755017) (lf 15369109520)) (node (lf 127005875364007) (lf 7315628109) (lf 2007157) (lf 15435874339))) (node (node (node (lf 113810124972175) (lf 14362124374) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 1761367) (lf 3522871)) (node (lf 48932092846103) (lf 101717040857256) (lf 121510666338508) (lf 3178861)) (node (lf 18144022470681) (lf 127007486189767) (lf 13355929156955920744490) (lf 10201333784)) (node (lf 11342766217) (lf 5302214671) (lf 68727329235005) (lf 15704899690))) (node (node (node (lf 7674638247921714299016) (lf 1876064) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 118211594469526) (lf 3547567)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 133606435250403) (lf 3309941)) (node (lf 53330676293657) (lf 14027399367) (lf 15906726061) (lf 10469769244)) (node (lf 129205167055019) (lf 53331750363153) (lf 3514795) (lf 12214796342))))) (node (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 114912858284177) (lf 3244303)) (node (node (lf 1269909) (lf 1015904) (lf 1269909) (lf 1269909)) (lf 4094074901) (lf 66526963769431) (lf 3293509)) (node (lf 32437673615371) (lf 35738222026797) (lf 860261) (lf 3424633)) (node (lf 88521223381137) (lf 15638077641) (lf 843855) (lf 10469965852))) (node (node (node (lf 1006739467) (lf 1876032) (lf 1006739467) (lf 1006739467)) (lf 12685025453) (lf 14698586323) (lf 3440927)) (node (node (lf 12147990677) (lf 15704457322) (lf 12147990677) (lf 12147990677)) (lf 1396146674501828646) (lf 1558296054712647706) (lf 3424599)) (node (lf 1286173) (lf 35738222010417) (lf 13208337187768711561254) (lf 86871082516496)) (node (lf 1482925) (lf 119860593524939) (lf 1666395641519816754) (lf 10604183582))) (node (node (node (lf 112161729937549) (lf 119860592590926) (lf 112161729937549) (lf 112161729937549)) (lf 35737416572945) (lf 7852433429) (lf 3211569)) (node (lf 14429659287) (lf 66524279136297) (lf 68725718605909) (lf 3162467)) (node (lf 17044242358287) (lf 1745097) (lf 15638012073) (lf 9664692240)) (node (lf 1384489) (lf 15906480331) (lf 68727597867061) (lf 12215238710))) (node (node (node (lf 1187857) (lf 14362280022) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 1540279456911474710) (lf 3440955)) (node (lf 88520954929289) (lf 33539064487963) (lf 53332555735073) (lf 3211631)) (node (lf 53328528793625) (lf 126458200129735) (lf 129758144512202) (lf 10201530392)) (node (lf 12416524425) (lf 114912858267791) (lf 1711436585126035516) (lf 12214337590)))) (node (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 941365585509941392) (lf 3211543)) (node (node (lf 1466519) (lf 15705350250) (lf 1466519) (lf 1466519)) (lf 12685058227) (lf 66526963769429) (lf 3162443)) (node (lf 10404369013426366930954) (lf 33539064438813) (lf 1908965) (lf 3187075)) (node (lf 319523) (lf 15638012041) (lf 1941681) (lf 102265185058846))) (node (node (node (lf 2885804043) (lf 983104) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 16309215443) (lf 3178789)) (node (node (lf 1237015) (lf 1015928) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 121510733373595) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 127008828350631) (lf 102264245534736)) (node (lf 1368103) (lf 1679437) (lf 134706483716275) (lf 12482723875))) (node (node (node (lf 17043571204103) (lf 126457662455886) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 14832836821) (lf 3277107)) (node (lf 12282224791) (lf 35737953443865) (lf 53332555767837) (lf 3359079)) (node (lf 1288046537603203086) (lf 125358554317000) (lf 7315742795) (lf 100065759117336)) (node (lf 3825606697) (lf 15906480269) (lf 134705476960436) (lf 13825851470))) (node (node (node (lf 82209907429036952849072140) (lf 15369715802) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16308936883) (lf 119311441649815) (lf 3350935)) (node (lf 119309428072601) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3342703)) (node (lf 35736342732825) (lf 7047028807) (lf 129207784521898) (lf 100066027552796)) (node (lf 1400875) (lf 114363102445710) (lf 3227907) (lf 119858981978166)))) (node (node (node (node (lf 40133852274697) (lf 12483231802) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 63228026216531) (lf 3522841)) (node (node (lf 1728691) (lf 1876088) (lf 1728691) (lf 1728691)) (lf 12416622741) (lf 66526426767385) (lf 3539279)) (node (lf 12550643867) (lf 35738221912093) (lf 7047274595) (lf 3416479)) (node (lf 368675) (lf 58829979639883) (lf 15638077617) (lf 117658348077086))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 5973385299) (lf 3309861)) (node (lf 47832447000599) (lf 101167352037526) (lf 120960977551514) (lf 3244381)) (node (lf 121508719763613) (lf 614467) (lf 127558852591782) (lf 119856431841296)) (node (lf 100617059377319) (lf 6241787981) (lf 134156727763122) (lf 14362001443))) (node (node (node (lf 43432789794823) (lf 13825441870) (lf 43432789794823) (lf 43432789794823)) (lf 11879653521) (lf 14832803989) (lf 3408183)) (node (lf 1253401) (lf 94300641436780481642561560) (lf 105180088500219139439820828) (lf 3309929)) (node (lf 87971601760398) (lf 56630687948871) (lf 7181459531) (lf 113259898847256)) (node (lf 7046897705) (lf 5436465223) (lf 1693419988130136120) (lf 1425509))) (node (node (node (lf 97317584773263) (lf 14630715482) (lf 97317584773263) (lf 97317584773263)) (lf 16308986035) (lf 118761685926038) (lf 3473729)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 53330676293661) (lf 7047159881) (lf 68726792233005) (lf 113260167282716)) (node (lf 102816082665643) (lf 53331750412361) (lf 3326211) (lf 126456051843126)))) (node (node (node (node (lf 110512261243017) (lf 14362001472) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 120410953392339) (lf 3490077)) (node (node (lf 1243039680132513813) (lf 133056342933606) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 9002857885867424759956) (lf 119311374549144) (lf 3293523)) (node (lf 14698143899) (lf 103916399599773) (lf 57731273252903) (lf 3539325)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 64329148555315) (lf 15369224222))) (node (node (node (lf 9887797121271134789642) (lf 16241279043) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768655502) (lf 7852466261) (lf 3244331)) (node (lf 47832446984199) (lf 66524279136309) (lf 53332555817045) (lf 3440993)) (node (lf 8117414157133615939732) (lf 630857) (lf 66527500754985) (lf 126453501706256)) (node (lf 100067236446375) (lf 6241755149) (lf 68727597867123) (lf 15704342563))) (node (node (node (lf 113811198713999) (lf 15369683030) (lf 113811198713999) (lf 113811198713999)) (lf 11289668611578937106466) (lf 48934106587159) (lf 3211577)) (node (lf 48932092846101) (lf 101717040857240) (lf 121510666338460) (lf 3244397)) (node (lf 35736342749213) (lf 127008023060679) (lf 130307900334283) (lf 15369175064)) (node (lf 15637749927) (lf 5302181903) (lf 68726792364093) (lf 16241770610))) (node (node (node (lf 7674638256168252850316) (lf 15435874400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 1777753) (lf 3178821)) (node (lf 1269787) (lf 103366643761306) (lf 128658297356515) (lf 3342709)) (node (lf 53330676293649) (lf 14564270279) (lf 130307900154029) (lf 15369207836)) (node (lf 102266259734699) (lf 12396576851988690042896) (lf 3547567) (lf 12214829110))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a458c42b08e5 0xdf41f648b3870a 0x1c8436748b587e2 0x188e39086228d9f) (w 0x22e60a488b78ce2 0x19c245dc4950ec1 0x42c0a448bd8e42 0x230604682fc917f)) (q (w 0x17c201c40307d9 0x19ee2ff867a9187 0x22ec43f48c58666 0x17f433c48bb9142) (w 0x1c1a463c62b0666 0x232e33a88c98e12 0x14c2466c10b1015 0x126c1a748cf89fa))) (q (q (w 0x234e38486be91a3 0x235e27888d58e0e 0x5b427848d98bae 0x237631186ba91b7) (w 0x1aea46fc7210e05 0x1c8433148e18e42 0xbc4471c6bb0cc7 0x1a1c35c863691cb)) (q (w 0x23a61a188e7833e 0x1952475c1db0569 0xe9425848df91be 0x23be15d82b491db) (w 0x22ca478c42b0961 0x23d61f788f38786 0x23de06282750569 0x9d42dd852f0571)))) (q (q (q (w 0x23ee088815491f3 0xd9a47ec5fd0e15 0x18b247fc3f1116a 0x240e0a589018bfe) (w 0x7bc2b449058216 0x24260fe8240920f 0xbea485c2730569 0x7f43e3490d84e6)) (q (w 0x244605e88be921f 0x244e0ab808d02a9 0x245613b811d05f9 0x245e3c581fd0f1d) (w 0x8f412081d90385 0x246e05782b49233 0x52a48ec11f0969 0x24860b6891f8216))) (q (q (w 0xaca47ac8f507e1 0x248e0dd853703d2 0x24960b681690e71 0x18bc325c70f0c95) (w 0x562493c19f04c2 0xb14153492981aa 0x11dc22885b29257 0x14b42a4492d8842)) (q (w 0xc2c196492f8702 0x24ce14c85ce9263 0xdf41b28401069d 0x59c058814c926b) (w 0x24e63318670926f 0x5b4185832f05da 0x1ddc1d287829277 0x1124479493d8ef6))))) (q (q (q (q (w 0x1adc380868291e7 0x14ca26bc4d70686 0x22dc0a646b7837a 0x1c5c35e493f8662) (w 0x250e27789418e2a 0x1e2c3e880cb02a5 0x32c0308844928b 0x5524a3c15302aa)) (q (w 0x1843f5494980c2 0x1804389494b8f8e 0x253e36186c0929b 0x254e27789518cf2) (w 0x196234ac6f10d29 0x237427746598bf6 0x1c5438b867292ab 0x1ab24acc33112af))) (q (q (w 0x257635d895b8e42 0x19924afc5fd0cd5 0x258631286658e2e 0x20224afc95f0d65) (w 0x1c4a4b1c1170232 0x254c198496592b6 0x1834375863492cf 0xfaa04ec09d033e)) (q (w 0x1264468496986c2 0x212403087d491a3 0x25b6390865492d7 0x175a4b7c8df0555) (w 0x232c2eb48fd91fa 0x25ce4b6867092e3 0x96417749758556 0x25e62fe865a92ef)))) (q (q (q (w 0x1a9a4bdc62b0556 0x25fe313897d8e12 0x1c84351498188d2 0x189a4c2c7031307) (w 0x25e415649878cb2 0x23f435449898c56 0x1fb4162886691fb 0x6f415c498b903e)) (q (w 0x1fb424387fc931b 0x260c35d498f8fe2 0x264e38b87149323 0x2212315c5fd0c55) (w 0x26563f88823058a 0x67c32f87110c61 0x17f436084ee8cbf 0x265e030823c8bfb))) (q (q (w 0x18d413185f30c9d 0x266642f81ac8be7 0x6b24cdc67f0685 0x17e431c499d9136) (w 0xa0c47345f9833e 0x24c17d46398686 0x267e0fb88e785fe 0x54a4d0c6a308d1)) (q (w 0x269608e89a38186 0x11da4d3c9510661 0x7f42b649a9885a 0x26b603081589357) (w 0x54a4d7c4fd0ad1 0x1c8434949b1823e 0x26ce38b86ae8d27 0x13f42dd49b58d4a)))))) (q (q (q (q (q (w 0x6e42a28536936f 0x26ee4c0814c9373 0x9024dec1bd0a6d 0x161c3ca49bf837a) (w 0x16143d149c18f42 0xc243c449c38f2a 0xc2440a49c58616 0xc6c3f149c78f0a)) (q (w 0xc6c45449c98eda 0x231c0a649cb8f06 0x225432f82d4939b 0x21142c38860939f) (w 0x1df4081886a93a3 0x143428985b293a7 0x7e42bf856a93ab 0x108c23b456b8742))) (q (q (w 0x9c415a457f8932 0x1f824ecc0c513af 0x21aa4edc7d1090e 0x27763be88870996) (w 0x277e20285430721 0x2786110822d0ad9 0xb7a36dc7210db5 0x1bda16fc2e10346)) (q (w 0x1bde33382e18e12 0x1bca4f1c3c30755 0x279e33889e58e42 0x32c4f4c18102a5) (w 0x12ec1e283a893d7 0x27be03089ed896a 0x27c62f28957065d 0x1c5c32b49f38636)))) (q (q (q (w 0x253437949f58dea 0x13ce46a84f28de7 0x1c0a4a6c11102a5 0x17ec38c49f78cc6) (w 0xfba2fdc7070bca 0x14442c049f987e6 0xa3414a82fc93f7 0x27fe4c9870493fb)) (q (w 0x2806197893905dd 0x18bc501c70f0bd1 0x1752502c19f0002 0x17042eb4a078a76) (w 0x282e24a85d69413 0x1bd2506c5bf0f4d 0x237c2eb46f58e2e 0x169c4fa82ac941f))) (q (q (w 0x284e1c680229423 0x285645382c51055 0xac2506ca0d0f51 0x17a40004a1784b2) (w 0x16fc2d445e98bd6 0xaac46f85d88bd7 0x286e10f82049433 0x1d9a50ec44b09c5)) (q (w 0xbc250fc2c3058a 0x288e1978a219272 0x28963e382c50f95 0xd3a513c1210969) (w 0x17fc3364a29880a 0x19b61648a0a8bff 0x562279c49509e6 0x14342804a0b815e))))) (q (q (q (q (w 0x28ae33187128a03 0x1762516c4d50bc1 0x7bc1204a2f91aa 0x7f411e4a31835e) (w 0x28d616287909467 0x28de091842d0975 0x11d251cc09102a5 0x12d223ac8d1018e)) (q (w 0x89c11e4a3b8246 0x76411e4a3d8442 0x290612e82ee947f 0x1a6a521c40507dd) (w 0x291633f869b8e1e 0x1a3a523c5bd0bad 0x16fc42b468f8e1e 0x292e29d85d89493))) (q (q (w 0x7b2526c53b0a69 0xaaa527c3830702 0xb244174a51835e 0x29561ae853094a7) (w 0x11f423b837f06c9 0x29661ad847a94af 0x12ea52dc29905c5 0x23ac0e04a5d8856)) (q (w 0x23ae1b083f08383 0x1dca52fc35b069d 0x25bc2ea4a618626 0x298e227834e92df) (w 0xfaa532c06107d9 0xdfc23b4a6786b6 0x29ae1e284b494d3 0x1e42536c39f069d)))) (q (q (q (w 0x47c0ac4a6f80c2 0x23ce479847a94e3 0xaec16482b70fcd 0x29d612e87e694e7) (w 0x1a9253bc1a105c5 0x12342eb4a798e2e 0x29f612c830094f7 0xfc253fc1bf0a65)) (q (w 0x70415c4a8180c2 0x180438985e69507 0x4501867e8c03 0x96c502467f8686) (w 0x2a1614e85ce9407 0xc02543c2730571 0x4143bc4a8984e6 0x143427f4a8b90b2))) (q (q (w 0x2a361bf836289ff 0x13824d3c9a709d9 0x6b226fc4df0696 0xae414a81fb03b6) (w 0x9cc17e8301056a 0x2a462158476951f 0x12d4549c4550b65 0xe941f54a95884a)) (q (w 0x29a6534847c952f 0x173a2f9c5f3033d 0x2a662db847708a2 0x111c1e0821b11d1) (w 0x17942f382cd05a2 0x1c4c197812d025e 0x13b210dc6710c36 0x29ac25d43c191ba))))))) (q (q (q (q (q (q (w 0x2a6e059814894d7 0x140254ec2730b75 0x1c5c3124a9f8a5e 0xbbc4b0814a9543) (w 0x19fa551c30b02d2 0x86a1cac3950732 0x86e0af831b0206 0xe1e1c3837d0a6d)) (q (w 0x5321ccc96105e1 0xcba552c2a9130e 0x25c41974aa78636 0x16061e6858092e3) (w 0x1ab2554c12105f9 0xc02300c4a50c02 0x2aae09084bb0aca 0x13c2556c3830049))) (q (q (w 0x1aba557c4691322 0x12a445f86af9542 0xca42eb4aa18216 0xa7417d432989da) (w 0x23742784ab18526 0xfe455ac14b1567 0x4040a44ab780a6 0x2aee0c189129573)) (q (w 0x2a6c05984891301 0xd3c20f83a6957b 0x2b061b0847c957f 0x902561c4c30951) (w 0x25742764a3f947e 0x1be2563c4a7158b 0x2b2635985a50d86 0xe742fb866f0d21)))) (q (q (q (w 0x9cc3e44acb8002 0x2b3e0c28156959b 0x16d2568c0c300ba 0x4540aa4ad384e6) (w 0x17342be81ac95ab 0x25e64bc86a895af 0x2b663e4830305fd 0x13b256dc9870551)) (q (w 0xab2469c6a711a6 0x1b04361865b0a4a 0x25fc0a64add817a 0x2acc0a44adf88ce) (w 0x2f44c0814895c3 0x2b962a2853295c7 0xfdc2784ae78376 0x2bae0b3874c95d3))) (q (q (w 0x2682576c6bd09d9 0x13b435d8add0e42 0x1a241a149a1817a 0x56c07b874c8d13) (w 0x13b423482bb01b2 0x1c1435e86a50bae 0x130c2f087150e2e 0x16f422884590fc6)) (q (w 0x1c5453c846881b3 0x130c06c85e1015e 0x11da53cc5bd0fc6 0x2bbe2288add81a6) (w 0x16da578c0cd0e99 0x11da577caef04ea 0x2bd62db8af3811e 0x28942ea851d0555))))) (q (q (q (q (w 0x1c5438b87050cae 0x1f1c2b884c30bc2 0x1f8c05785bd0fb6 0x2bde22884770faa) (w 0xaa427688e10ca9 0x23864ab85e68cab 0x1f2c185817d065e 0x1f8c26182770f92)) (q (w 0x12643a682c90ae2 0x2be657b85b70f8e 0x2bca57dc3f309dd 0x1f8457b85b715f2) (w 0x2bbe3ea87d315de 0xfaa57bc9410bc1 0x2bbe57783670b1a 0x2aba57cc5870fb5))) (q (q (w 0x54a57ec0b702fa 0x1b0c3544aff82b6 0x2c062c387ce8d53 0x16da577c7db15de) (w 0x12ec25884550126 0x118c1564aef95de 0x12943e380d90a3e 0x1ab413a808f0ba6)) (q (w 0x1c5c39087050cae 0x130c2f087150e26 0x9642de83930ae2 0x16cc3f187e10b76) (w 0x1f4c3ed87d50abe 0x118e38985e081b3 0x1f4406c89db0fa9 0x147e04984b481b3)))) (q (q (q (w 0x114422a8af301b2 0x2bbc2af85b30b76 0x1b1433d8aa681b3 0x1f2c512876d15df) (w 0x54c0ad818109da 0x197633e865c9607 0x179a582c3f307d5 0x2c1e36086c30e3a)) (q (w 0x24aa584c31305dd 0x11a2585c5d90a3a 0x234c2344b0d8a36 0x6ec15687c6961f) (w 0x6b42a28533035e 0x1c5438b86570afa 0x15c43ec84c30bc2 0x16f423b87d5015e))) (q (q (w 0x16ec12c84510b9a 0x36427e85b30fc6 0x2b5e0d08ad68e2b 0xd443ea89db14f1) (w 0x2b5c0d685450a62 0x15c43e987150fa2 0x16cc3f085cd0fb2 0x2a5238ac0d909fa)) (q (w 0x16ec38a8a798126 0x11ca06cc0d909fa 0x1743c5471586ca 0xd9c1f54ad78e56) (w 0x13bc46e814a9623 0x3642bd834e9627 0x4fc3b640d98fb2 0x56c18180ff0252)))))) (q (q (q (q (q (w 0x2c56214834e8253 0x1bf258bc0bd0291 0xd0c2e586870d72 0x1afc4be84669633) (w 0x2c7604882b49637 0xd0a58fc1bb0a65 0xd8c29846838d06 0xbf2591c53b1643)) (q (w 0x15ec58a4b25853a 0x2c4206cc0d90fb2 0x1294593c3f30726 0x1c2435d86b109d6) (w 0x1a8e35186a70e42 0x3440638aeb0f15 0x2bae2de85e48e43 0x1282594c10b0951))) (q (q (w 0x2cae239847d019a 0x173a343c6870685 0x2cb62d985bb0526 0x2b5a597c8d50ba5) (w 0x1d3256bc16d02fe 0x11fc24a8477018e 0x1db40538a989663 0x40c05782770132)) (q (w 0x52c0a687c901fe 0x2c0a053c7d91242 0x2a3e3ec811d151e 0x68410f85490b35) (w 0x11dc2508a8f03fe 0x18b4053878b01a2 0x2cc427686c50cfa 0xfb402587cb15ae)))) (q (q (q (w 0xe84200856d1622 0x1f843ec834f01b2 0x1db2053c7d50986 0x5dc4a2878b0222) (w 0x18b622e815b02da 0x2c024a2cb010fb5 0x29e3f187db014e 0x2340ff81a71531)) (q (w 0x15b453581230126 0x1f641a783a301b2 0xd0a547c0a70fa6 0x2c445804a45948a) (w 0xe8c25883c9151e 0x1f641a780a70fa6 0x1b0c35940a78fb6 0x1ab645e86ac8d67))) (q (q (w 0x176245ec0bd0551 0x1f1c51282a908c2 0x44c047815288c3 0x26860b689a0951f) (w 0x2bf42b283f31621 0x60409b874d05fe 0x26843c58113151e 0x1f443ed82730f8e)) (q (w 0xbba547c7cf04b2 0x5b408584ed11c6 0xbb447184ea9533 0x15b458881ef07e6) (w 0x30c0888b0295fb 0x2dc0be8b0e9607 0x2c0e581874c961f 0x1e2c13a87c7161e))))) (q (q (q (q (w 0x2a3c3e4830b1532 0x9643e884a309c2 0x2a62547c7d50986 0x1f1c13987c90616) (w 0x268626182591342 0x116a54ccaef09d9 0x29c1a58a8f0112 0x2be43ea89db0f96)) (q (w 0x2a3e2db87e10b66 0x2c0c05b817d0ca9 0x9d43e587c7144a 0x1f5412c87d109c2) (w 0x9cc08287c889c3 0x196c3108461025a 0x1b14361867d0e16 0x5dc276851b0d82))) (q (q (w 0x130c12c876d1392 0x146c51744618f96 0x1d34169817d09da 0x116c04d84610156) (w 0x26843c58a8f09c2 0x1f5426189db0f96 0x1f6c3f080a70696 0x1f8c2db87d10946)) (q (w 0x11861d3856688b7 0x13b456181290bc9 0x130c35f86b10e32 0x175c13a8a248253) (w 0x138609487090e0e 0x16f42d785670726 0x4a459384ea8b5f 0x2c3232ac4c30d7e)))) (q (q (q (w 0xaec51282b5015e 0x1a9c38385d30bae 0x2c042d786550e12 0x11543f187d513b6) (w 0x36422d85bd08b2 0x1f443ed87e1014e 0x1f1c5128b0a88b7 0x196c13a85af8f96)) (q (w 0x13b436086c30e16 0x1e2c568872b02fe 0x127c26187cb1342 0x1f8457c87cf0faa) (w 0x96423f87d10fb6 0x116c22885b70fc6 0xc2c566445b814e 0x1c2c32d832f0b5e))) (q (q (w 0x13b436086c30cf2 0x1d343e582d302fa 0x96457a847f11a2 0x29c1a587d90b6e) (w 0x1f5426187db0fc2 0xb4c578449f88b6 0xfb22d7c7cb144a 0x13b41c983f315ae)) (q (w 0x1c2435f812909d6 0x2cc42d785d70e0e 0x115438a84770f96 0x127c2de845108b2) (w 0x1f8405387d50986 0xcba094c7e308b6 0x127e2ec845b9196 0x272417c8afd0f91)))))))) (q (q (q (q (q (q (q (w 0x12f426c856d0976 0x161c3e788ed074a 0x9643ea89db0f96 0x1f6c05380d90b6e) (w 0x2c0232ac1290fa6 0x29c32a845511da 0x195609487d30fb6 0x2bd2353c8ed0e29)) (q (w 0x19544a288ed089e 0x1b0605381290fa6 0x1b0422884550d4d 0x29c09487d30caa) (w 0xbd411081fe814f 0x276c29d85d28253 0x16ea32ac7e11642 0xfcc27846a794f2))) (q (q (w 0xd2c35383a68d83 0x16ec4ed84e08d4f 0x13863f085b30b7a 0x1384383c36108e5) (w 0x1f8c35383a50fa6 0x16cc228845908aa 0x36427e85670726 0x1792270c7d5014e)) (q (w 0x138459646a79456 0x29e05384fd0fb2 0x52a270c2d312e1 0xb0c19948cb80a6) (w 0x26860ee8024928b 0x24ca497c50f125d 0x144c2e749338a26 0x152628785488b9f)))) (q (q (q (w 0x7d253cc4551509 0x141c2a041f58322 0x172e28585ca8a83 0x17221cec3370739) (w 0x64c13145c98a16 0x9860c9826084c7 0x15e212fc19304bd 0xce420e45798a12)) (q (w 0x106619c8418883b 0x6d220dc3390835 0xcd41ac41b5831e 0x13e60ca84f886b3) (w 0x13ea27bc19509ed 0x31c2bf4195832a 0x15fe1ae89de89f7 0x273a493c193124d))) (q (q (w 0xb4c53949cf8f86 0x29ce19b8aca93bf 0x21cac3370729 0x17dc00045f58bea) (w 0x17b62f680008bef 0x22f7c5ef0001 0x18bc0cf40018be2 0x18be318819e8be3)) (q (w 0x67a318c633033d 0x18dc0cf46338c6a 0x876322821c833f 0xd0a31ac6810685) (w 0x1ba42c443438d0a 0x191637385888c6f 0x1622340c6ed0b11 0x1b942c446858dde))))) (q (q (q (q (w 0x187638b861c8b13 0x1822309c7090c25 0x1bc410e46098de2 0x18563618614843b) (w 0x185a30fc6c30c3d 0x19f431046178cfa 0x19f638786c68c43 0x18ea345c70f0d15)) (q (w 0x1c3c2c4463b8e1e 0x1936388864c8b13 0x18ba2f6c7110bd9 0x1c4431a462f8e22) (w 0x1b0e38086c88c6b 0x17ba363c7010da9 0x1c0431845ef8e02 0x1a0e38086828c63))) (q (q (w 0x18ca000c6eb0001 0x1bac1a146338dd6 0x1a7e35c869e8687 0x1a1a2fac6b90be9) (w 0x19bc32146878d72 0x194e33786528c87 0x13e22fbc66f0bed 0xcec27b44f98676)) (q (w 0x65619d819489ef 0x13da27cc50509f1 0x14140ca44f78a0a 0x140e2868502832b) (w 0x29e2337c1df125d 0x5ac55b46b98a26 0x1b560b38abc8d93 0x1b9624584830d0d)))) (q (q (q (w 0x2c22373c35107d5 0x28ac2f146e9820a 0x1bb6184832e8dd7 0x1bbe29e853f11d1) (w 0xc0417e82210405 0x1942380c0950de3 0x261423346518bea 0x160c3ed47098bae)) (q (w 0x16e620885b88e1f 0x2c5a388c8c90bb1 0x112c54947178206 0x16d422685ba925f) (w 0x2a160a5878a94f3 0x12aa547c3ab07d5 0x2ec2fb46af8d5e 0xc642fc4a93829a))) (q (q (w 0x2af627a8b22956f 0xe4c1cb89690f9d 0x2b2e20885b6872f 0x6bc29b4ad184b2) (w 0x2bc61a88aef8a76 0x2bd613a80cf0569 0x1f2257ec25911dd 0x16ca580c30b0236)) (q (w 0xe542544b038b7a 0x25964b284a6872b 0x2cc25389b508cd 0x1c22584c417091a) (w 0x25942f24709816e 0x17824b2c313020a 0x264c25285a50aa6 0x1c144ad89e50aa7)))))) (q (q (q (q (q (w 0x129a585c5bf0e06 0x2c362f286e90b42 0xc6c4acc9590bc9 0x119a587c5bf0996) (w 0x96448d4b23816e 0x1c2616487089237 0x2b7a2fdc5fb0bad 0x2c9e24680b302c6)) (q (w 0x2af62d28abd0ba5 0x2cce2bc86870dc1 0x1b4c2a04b358432 0x169259cc62f166f) (w 0x2cf62328b3b8a42 0x11da59fc3a5096d 0xed45394b41811a 0x259626589649687))) (q (q (w 0x178a5a2c2590b4d 0xc2c4b84b479326 0x2d2e07f84b69693 0x11da5a6c0ff162d) (w 0x4145864b4f8822 0xb843584b0d8996 0x2b2656484a496a3 0x269a5a9c7d90359)) (q (w 0x291420d4b5582ee 0x2d5e1eb84ea8837 0x26cc4be86bd08ca 0x26442324b598d62) (w 0x12941ea83db09d6 0x75c2a04b5996b2 0x2d7620b8b5896b7 0x52a5afc0cb08ed)))) (q (q (q (w 0x10442524b6187ba 0x159c1c984a496c7 0x2d9605384fd0822 0x1d325b3c17d065d) (w 0x2442394b698c5a 0x15e25b6c47b16d7 0x2dbe2f085e50432 0xe560a580090729)) (q (w 0x14c25b8c6df0af1 0x17925b9c35f0a86 0x1f2c3f185bf0652 0x42c1ca88be8653) (w 0x2d865b08ac2872b 0x9e418f82db16a5 0x1f1c12f82fd056a 0x9643b685f70172))) (q (q (w 0x40c08480af0f92 0x5341ca85a701fe 0x24044ad89e50296 0x1e2c5b7871f0e26) (w 0x13dc564841116be 0x1a2436f864f0d96 0xfd434183430d0e 0x1f5c27483d507b2)) (q (w 0x11fc2c287ab0f9a 0x104459843958b0e 0x13a617e82590b52 0x3fc0898b610f15) (w 0x272418587c909d2 0x27944c985e50606 0x1aec35e890112b6 0x16fc1ca84ef0d8a))))) (q (q (q (q (w 0x1d343e587e30c5a 0x276c249848f092a 0x3340df43958fc2 0x150419f8b6e89d3) (w 0xa042fc86d90dc6 0x174c2eb821903ae 0x264c46485e10bca 0x18b627586bd0d7e)) (q (w 0x169a564c17d16d1 0xad4366825909ee 0xaec51285af0bf2 0x175c10c831503ae) (w 0x23242f085e50ba6 0x1af435f89e51326 0x16fc56484ed0d76 0x2d743e887cb0fc6))) (q (q (w 0x1f5c2c38585072a 0x14c21cac7e10f56 0x130c3f14b538a06 0x2dca1cac39516bb) (w 0x2da606c8b6189fa 0x29a5bac2d90569 0x1f745bbc7df085e 0x2d8457c4b798b0a)) (q (w 0x16143ee8b7916f7 0x2de61ca89db0fbe 0x1f2a5bec5850fb9 0xe545bb4ac99592) (w 0x2df41ca87df16f6 0x2dee27e8b2c96ef 0x1f6406c834715f2 0x2d6420883950fbe)))) (q (q (q (w 0x2df45bc8b770fa2 0x161c27e87da96ff 0xf4c053834508c2 0x2d6420887df0946) (w 0x2ddc3e88b7f16fa 0x13b21cacb79072a 0x13f42b34b599592 0xe565ae839496ef)) (q (w 0x11925aec35f0a6d 0x150c4674b79883a 0x13343f14b7f81b2 0xd1c2188b2c9703) (w 0x13f43ec80d91707 0x2de206cc5850fba 0x2e161eb83f7148a 0x1f641a78425014d))) (q (q (w 0x2ddc1d18b83170f 0x1f743ec84fd01b2 0x45425a40d98b0a 0x174c5ad85d69707) (w 0x1c34481878a96b7 0x12d45ad80ff022a 0x119431a84110da6 0xf5c1ec83f709ce)) (q (w 0x139e25e87cd0fae 0x1044481c1190969 0x2d6a5c5c4651713 0xd4c369c6350da6) (w 0x2e363e687d71716 0x1e2c08a8a390969 0x253c27888db02b6 0x1f2c2738b8d0e16))))))) (q (q (q (q (q (q (w 0x13444ed87d1097a 0x1db43f087df0b7e 0x1f4c06c87e309aa 0x139e1ca85870fb6) (w 0x236c2088b830f15 0x1b4c1b583f7157a 0x1bd435f87030f96 0x139c352897d1306)) (q (w 0x135426885bf0eda 0x1f5c06c87df0fc6 0x12f43f083d30f9a 0x1f4c2c387db13b6) (w 0x1f1a06ccb81072a 0x16a412c82a3056a 0x1692273c2bb015e 0x1c0c4f28abd8832))) (q (q (w 0x266c34d85bf0da6 0x10ac5b080a69703 0x2e0436584f69707 0x23445a04b818d0e) (w 0x1f6425884b50746 0x15ec1d18566971b 0x253c56484f0971f 0x102c2cd4b918e16)) (q (w 0x7fc364821f0e56 0x3fc08a811b0f16 0x15ec1d1856d096e 0x14ec481841f069e) (w 0xdac1fb8b910ba6 0x13442df876d1702 0x1f343eb87d909aa 0x2e0c3ef845d097a)))) (q (q (q (w 0x161c3ed85850fba 0x1f843f184cd0fa6 0x2e325c0c0d9072a 0x1f4c2c287dd085a) (w 0x36424a874d097a 0x3663f08b81072a 0x1b7c382899316dd 0x2e062df86830da6)) (q (w 0x2dbc5ad86c70dbd 0x260c4c987030d8f 0x2e0420984650d4a 0x161c1eb83f707ea) (w 0x2d6a5c0c5bf0b0a 0x18b25c6cb6f067e 0x16142c385bf1702 0x1eac3e687d70fc6))) (q (q (w 0x18b606c87d10fc2 0x2e125c0c4e708cd 0xfdc2c386d3130a 0x17e436c498587ea) (w 0x2d6c10c828103ae 0x17842f285d30bae 0x1a944c189930e06 0x10d45bd841108ca)) (q (w 0xfdc1eb8587130a 0x16d404b85b2930b 0x26145c8c5bd170b 0x1eac3e687d70fb2) (w 0x1f8c27e87d10fc2 0x1f7c06c85850fba 0xe542c387db0c5a 0x75c1b58b38930b))))) (q (q (q (q (w 0x175c32a82190502 0x1f5c2f085e50ba6 0x19563ed87e10f56 0x150c5bb83a3170d) (w 0x2c0a5bfc8cf16fe 0x232423286550822 0x1af435f89831326 0x26143f184eb0d76)) (q (w 0xd4427e87d107a6 0x1f6c2c287dd16fe 0x36431687df0b0e 0x1b1a316c3950fa6) (w 0x1af435f89931192 0xfdc1fa8b590b7e 0x2dbc1a08abc8cab 0x1a7c33e86df09ee))) (q (q (w 0xa040cf85f10c62 0x174c2eb821903ae 0x264c46485e50bc2 0x1aec35e86bf13ca) (w 0x1f5c2df865509d6 0x2e0c3ef845d0f56 0x161c3ed85850fba 0x3643f087e30fa6)) (q (w 0x13b20ebc3950c5a 0xd062f282819282 0x18b6197895109d9 0x1f645bd8347014d) (w 0x2dbc3798abc8cab 0x1b2c370869b09ee 0x1caa363c6871336 0x13bc3c5840d02d6)))) (q (q (q (w 0x7c4a780cb0722 0x169406681bf0df2 0x150c27a847b0a6e 0xfd41a78b7306be) (w 0x104420f86c7075e 0x1f5c3ec854b1662 0x121c249847f0f9a 0x12543a687d3091e)) (q (w 0x1f7c5be85150b7e 0x1a1c3708b6e803f 0x1b865228abc8d8f 0x2cc200fc01f15f1) (w 0x276c06c801f0856 0x1f840eb83950fa6 0xaec4ec401f8fc6 0x6c0f640d98bae))) (q (q (w 0xe5631e81b483af 0x261629c83810a65 0x2d52522cb1b09d9 0xa742e74af98612) (w 0x2ddc1e284609607 0x25540a44b3189fa 0x2dbe13b830096b3 0x2df63e382c90551)) (q (w 0x12da5bfc0a10131 0x24c15a4b83812a 0x7e00f87d4970f 0x12d42db80ff12ed) (w 0x2e5620884649727 0x1c0210dc4cb0435 0xc0c2f24b97812e 0x2e6e4c18b949733)))))) (q (q (q (q (q (w 0xcba5cec2730565 0x13641a74b9f8576 0x18fc0fa4ba189b6 0x2c1c277463f8c62) (w 0x27225d1c4d50626 0x159a580c3311602 0xf244594ba58af6 0x2e0c25848b3889e)) (q (w 0x2ea6185832e974f 0x2aba5d5c30b0661 0xae25d6c1670166 0xe4c2554baf84e2) (w 0x2ece18589a69763 0x5225dac4310b75 0xf241a74bb78162 0x2d2e25e8b4a9773))) (q (q (w 0xa9a5ddc27305f9 0x19f42f84bbd84b2 0xe4c373467d832a 0x2c361898b0c8dcf) (w 0x2efe02e818302a9 0x256c23286e70949 0xd8429846e79306 0x17439081569783)) (q (w 0x59c0bd878b0e56 0xdfc588405d82b6 0x1124476472187d6 0x2f161cf8ba69787) (w 0x29cc346833f06b1 0x129c00880350bee 0xcfe2338465094a 0x12ec07f811f1509)))) (q (q (q (w 0xd4402584650822 0x7fa542c3eb07da 0x3443c54bc7844a 0x92431786469793) (w 0x191e1b08b6c8c5f 0x2f2e4cd868f0739 0x23b25e6c2470bf1 0x2c8a5e7c455089a)) (q (w 0xd45e54b238912 0x1e2c55d872a97a3 0x5dc0b6817f0eda 0x2c043f14abb95ae) (w 0x2f4e5d084b69603 0x2f26057814d1791 0x2f56252841108fa 0x1b1435d890112b6))) (q (q (w 0x23443a6805d09da 0xfbc1c983a10096 0x1f3c3ec836112d2 0xd625ebc47f003e) (w 0x4623384650022 0x2e3219fc417067d 0xd6c5b64b8d8b7e 0x260c4f28b3c97b3)) (q (w 0x2f0e2278bc2967b 0x7c3e78bd70c8d 0x1c1c23f8b8c97af 0x162420886d10dba) (w 0x27944c988c90b4a 0x1aec35e86bf09ea 0xfcc2c984ef1782 0x7c3e7851517ae))))) (q (q (q (q (w 0x1f8c2df8ac90a96 0x169c12c82b48b13 0xaec2d78a250da3 0x23242e985d70a2e) (w 0x13b435d86bf13ca 0x1b761d08ba48b5f 0x1d3436e84fb069d 0x16bc23f849517b2)) (q (w 0x16fc2c487db0a02 0x1f643e98ac90fc6 0x1f7c3ea801f0f9e 0x2f0c38345898fc2) (w 0x1004202834f083e 0x16241d287d912d2 0x7fa2d7c01f0f9e 0x159c2b78225146e))) (q (q (w 0x16242d78501074a 0x1f2a2c4c01f0f9e 0x1c4c19445af9576 0x1b9c194c6bb0e06) (w 0x2b2600f87cf082e 0x2e0e1d28b8311d9 0xd024a0c9410bc9 0x16fc3e58ad71392)) (q (w 0xd745c18ba10fc6 0x1f4c1d283eb07da 0x1f3c3ef87d91592 0x97a564c7d1003e) (w 0x19341858315058a 0x19142f285d70b4e 0x1f2c2b385bf09ea 0x1f4c1d2858d0fc6)))) (q (q (q (w 0x27944c988c9067e 0x1af435f898312b6 0x2b241f984eb0d76 0x1f7c3d587cd0a2a) (w 0x1f4400f87cf0a96 0x16fc59e83288c9b 0x1eae3ed84170fc6 0x48c25d8b9b0651)) (q (w 0x1f7c1f581ff06a2 0x159c2b782250fa2 0xe942b3858d074a 0x193428087ab0fa6) (w 0x1f3c2c487d113b6 0x1f843ef87d5003e 0x11ec274874c8b13 0x2b02274c47f092a))) (q (q (w 0xd3c0df841f01a6 0x191c4b4838b073e 0x26220fc1df0fb2 0x16fc2f2464d814a) (w 0x2e843f189c90f57 0x256c5b14ac98fb2 0x6fc194834b1656 0x25a41cb838b0756)) (q (w 0x77c27487dd0c8e 0x1f841b085391782 0x164c20f87d30faa 0xe5e1b08bc10a72) (w 0x2c2c23384e70bad 0x1f8c4c189e50b7e 0x139e3ee84170652 0x174c585c8d509d9))))))))) (q (q (q (q (q (q (q (q (w 0x14c41f7853b15ae 0x2cf64b184b49657 0x1794564830b1392 0x2aec27686bd1326) (w 0xd441ae84650822 0x1f2c4c185bf1656 0x7c3e783290fc6 0x2c02194c4e70fa6)) (q (w 0x12dc2f285d7064e 0x2b242df83e302fe 0x1f8c3e585310e56 0x23242c98409080a) (w 0x1af435f867b1326 0xca41f984eb0d8a 0x1f444ed84e70fa6 0x1f5400f87cf072e))) (q (q (w 0x1f7c2c485030fc2 0xca62c487dd0e1e 0xaa21cbc0ff0295 0x2f40a644e78b42) (w 0x1cae20b86e68b13 0xfb24e4c27b124d 0xd6c0534abb8726 0x1a1c37e85c89593)) (q (w 0x2c061e28a628dfb 0xd141a3811909c5 0xe9405388ed0976 0x28942eb4b2b8856) (w 0x2bbc2ec4b638b7a 0x9cc3e38a251256 0x1d32577c7cb04b2 0x175c51282d301b2)))) (q (q (q (w 0x3663e585b70b7a 0x1bf25c6c51f0b6d 0x2b72144c289087e 0xa242f04add885e) (w 0x2b2423942898bce 0x10c409184ba9593 0x100e1d084029737 0xe84053846d07d5)) (q (w 0x2e662de8b98974b 0xd3c5ebc449014d 0x13f446786dd06ba 0xe841f54bdb8fb2) (w 0x28a62008a2897bb 0x299a564c42f1591 0x10bc23b4a67880a 0xfbc56b84ec97bf))) (q (q (w 0x119437383510d76 0x1a8e3e587d10d46 0x25a2462c8c50d89 0x10bc5604ad78756) (w 0x1f743878be1818e 0xd141a58ba50942 0x2e9600f87cf0652 0x2da45b08b650fa5)) (q (w 0x2f245604b659656 0x12c5b28ad70856 0x29a5b2c36107de 0x2da63ec834f0842) (w 0xfac025839317a9 0x2da41a3837f11ea 0x1d3402e8b2b0fa6 0x2cae3ea87d911a2))))) (q (q (q (q (w 0x2cac5e4c5830fb9 0x24044ad8b650fb6 0x17427686c50d76 0x1f645d288d10e9a) (w 0x7c3e783290faa 0x34c5be405d88fe 0x13fc12c8ac1015e 0x114432e85b30b6e)) (q (w 0x2da4362874d0842 0x101427588d1069e 0x1f6402e83f30802 0x7c3e783290faa) (w 0x127202ec47f0fc2 0x166a595c3450696 0x90c5b2c5e70ae2 0x2da63e48bab0616))) (q (q (w 0x2a3c29487cb04ee 0x1f8c00f87cf0946 0x2df428f87d296fb 0x11242d985b70caa) (w 0x36228fc451089e 0x1f2c5b4843104ee 0x150c1bf8bdb151e 0x1f3c194851f093a)) (q (w 0x17459587e3003e 0x264c362867b0fc2 0x13b435f88c90d7a 0xcc228fc47f0faa) (w 0x90c3e58bab15b2 0x2cb42af85650b36 0x3fc05383470716 0x1f4c37384a90822)))) (q (q (q (w 0x7c3e787d9074a 0xe4c4ad847f0fc6 0x147c3ed87211792 0x13b436286bb0cf6) (w 0x7c3e783290faa 0x147e02e87d108fe 0x127232ac5af0fa9 0x195428f472197ae)) (q (w 0xbb228fc01f0f9e 0x195618585e70aa2 0x2b6632a82770f91 0x264c2db82590f96) (w 0x114422487dd0bfe 0x127439086c50d7a 0x147c1f9840509d6 0xca43ea847f00ba))) (q (q (w 0x1763f1801f0f9e 0x191c3ed8ac91791 0x2c5228fc01f0f9e 0x29c3ec84fd0dba) (w 0xe9435187d28e43 0x10444ed87211622 0x100458a46a3814e 0x1f3c3ec80a70d46)) (q (w 0xc2c2f240a7803e 0x3642de87c90d47 0x1f2206cc7cb0b6e 0x36412c8aef0caa) (w 0x1f8c3ee87cb01b3 0x264c36285ff0cba 0x13b435f88c90d7a 0x16dc15c8b628e43)))))) (q (q (q (q (q (w 0x2b2412c8ad89593 0x1f1a56cc7cb015e 0x195449587c9153a 0x6bc29785bb04b2) (w 0xd4423487cb15b2 0x19743f187dd0e42 0x1aec4c186c50bfe 0x1afc46486bd1326)) (q (w 0x29b4542472189da 0x104437387d3084a 0x1aec48089830e42 0x1f3c3ec84ed0d8a) (w 0x7c3e785af003e 0x1c3c05389db0fa2 0xfc2536c0a70fba 0x3643ed4aef8726))) (q (q (w 0x36621487cb0b06 0x24ac32a8acd0f8d 0x6bc2978a7904b2 0x11a4232841115b2) (w 0xd3c3e580d906a2 0x1f6400f87cf0802 0x260c36285ff0cba 0x1afc46486bd1326)) (q (w 0x13ac35d85830fb6 0x29c3ee8a6d07e6 0x29e4ed87d10fc6 0x36627e854314a9) (w 0x2f43e48a890f8d 0x289252ac14d123e 0xc2c19782bb15ea 0x29543c58b6f0f92)))) (q (q (q (w 0x104407f8b2d0aca 0xe943e986e70952 0xfbc1f5804b0726 0x1f8c00f87cf0fb2) (w 0xad2373c7cb12b6 0x289613985b71266 0x28940e282771591 0x1194057841116d2)) (q (w 0x1b9c1a8838108d2 0x10141a387e301b2 0x1f2c4c1801f0f9e 0x1c842188a8e81b3) (w 0x1f742c187db06ba 0x24044c988c901b2 0x1aec35e86bf0cf6 0x276c3e884ed0d8a))) (q (q (w 0x147c0538405068a 0x1742d7801f0f9e 0x7c3e783290faa 0x256c19f405d8fc2) (w 0x29e27686bb1306 0x16da06cc64f04bd 0x16aa0e2c2fd1732 0x121c278425f84b2)) (q (w 0x174c1f988d68653 0x14e42a284e8867f 0x27e2274c3611782 0x12f45c1451f86a2) (w 0x17426187d30dcf 0x1c8600f87cf0faa 0x1f8420f85bf067d 0xd845e085390a76))))) (q (q (q (q (w 0x17426187d30e1e 0x1f443ee87e30faa 0x1f8219fc01f0f9e 0x1f4419f870f09d2) (w 0x1f7400f87cf0faa 0x174c1b986d2867f 0x107e35d870309e2 0x13a62eb8b891701)) (q (w 0x52c07f84270969 0xfbc2a1804b069e 0x2e2a3ecc7d90a62 0x2a141cf87d906a2) (w 0x1c2c4a784f107e6 0x13543b684bd09d2 0x7c3e784c30fa6 0x107c4f289830c46))) (q (q (w 0x133426885150b7e 0x1f5c3e687d500ba 0x1c84281833f0fc2 0x1f7438787df0fc6) (w 0x11744ed87e30e42 0x1f543908503067e 0x12d219fc7e30fbe 0xcfc3c58115085a)) (q (w 0x1f4c25e84d50eda 0x1f5402e87e30986 0xb4c5a487c889d3 0x6043e5874d0e02) (w 0x16a4057825902a6 0x107c4c189e508ce 0x1f5c28a87e10b7e 0x104427487d10f9a)))) (q (q (q (w 0x45425b83a5096a 0x7c3e787d3097a 0x1db43ef833f0f16 0x130c26684d109aa) (w 0x1c063ea87e300ba 0x45425b83a51791 0x1f4c25e84d50eda 0x1f3c3ea805d0986)) (q (w 0x276c380470f803e 0x1e2c274870f0fb6 0xcfe3ea87e3067e 0xcfc274c4311205) (w 0x130c3e984d50eda 0x17425e87d50fc6 0x2540468ac080bb 0x1c0623f8646867f))) (q (q (w 0x42387cb2f09e1 0x7640df47218d16 0x1f542d7805c83b3 0x119a00fc01f0f9e) (w 0x105c232405d882e 0x1f262df89708b5f 0x1f3e1f583510b5d 0x45c3e9c27705f9)) (q (w 0x1f6606781528faf 0xaca3edc95f05e1 0x2c455247dd84b2 0x27e626a834093b7) (w 0x289626a81750681 0x17ea52ac2810bc1 0x41425345fb8b7e 0x25662df895894db))))))) (q (q (q (q (q (q (w 0x5f43c680c30e9d 0xbfc3f24a8582da 0x16143f54ac98606 0x130c5d94acd8ff2) (w 0x231646284f095b3 0xa0c04e4b1185a6 0x73c10980df0882 0xcbc198812f025a)) (q (w 0xc24362867b0c42 0x10445af898e813b 0x37e23f895b094e 0x84c1dd84410c71) (w 0x84e097812d039e 0x19c430d832f0662 0x1eb43f4810501be 0x253206fc3710fe6))) (q (q (w 0x5b43b7878d150a 0x2b22141c15b02ee 0x268a220c3311756 0x18e60c0861b8222) (w 0x12f426184b70fdd 0x2a1621884ba9347 0x107254cc4d51531 0x13544d34ac98d3a)) (q (w 0xbb43f24b158636 0x249c4d781ef03fa 0x73c12285710ff6 0xcc42f385c70b7e) (w 0xc6c26a8a25154e 0x7f45b74b2f8fe6 0x16fc3f287fb1693 0xb4c19785d70616)))) (q (q (q (w 0x1dbc08886390e9e 0x17fc4c988c9165e 0x1b1435e86bf0cf6 0xfe41418b2f89e2) (w 0x1fc43ff87fd131e 0x16142c387f90fee 0x16c396894b08ba 0x1ffa5b1c7e70f8e)) (q (w 0x1f9c14187fd165e 0x161c3fb85850ff2 0x1fc402d872d07f2 0x1b1a597c7c71296) (w 0xebc2df84c31286 0x10b41a787fb0fde 0x11dc1af8423085e 0x11fc249848f08f6))) (q (q (w 0x1fdc1fc80d1165e 0x16c2c285870e5a 0x1fa43fa87c71296 0x1ffc5b187ed0fe6) (w 0x1f9c3f882830ffa 0xc2c17e87e48d8f 0xb4c3fe49438606 0x2d8e065874e965f)) (q (w 0x2eaa5b4c1fd0601 0x2d8a5bec4c312a6 0x2d8e3fe898f092a 0x1fc25c0c4fd0add) (w 0xc4c2f34b89898a 0xbc40f7823c9717 0x2e962ff87c71733 0x1f94184824301fe))))) (q (q (q (q (w 0x55c3f381830ede 0x2ece39686c7011a 0x1b1427684950ff9 0x1fbc5c4811d1766) (w 0x1d3c3f8815b023e 0x55c0c1876f030a 0x2ece39686c7011a 0x11fc24484770fd9)) (q (w 0x1fbc3f28b8915f2 0x1fc408f811d012a 0x1dbc0c2874f0fce 0x1b1c04681570306) (w 0x2e925d9cbb30e5a 0x13b457c86c50486 0x2742774af98612 0x2e241848af901be))) (q (q (w 0x1dbc0c687ef0fca 0x1eb4088811f023a 0x19c07f86c70fe6 0x161c3fb40df9766) (w 0x244a5c4c7eb15f3 0x37e3f386c701be 0x2eaa5d2c2f90b6d 0x37c3f848e191c2)) (q (w 0x1dbc0b987e681bf 0x37e5d980df0222 0x12f4261891d0fdd 0x37c0ac80910fe2) (w 0x1a8c3f24bb38d8e 0x37c2db81c50b7a 0x37c4a141c58fce 0x7143fd46a38fce)))) (q (q (q (w 0x264c3fe82d30bf6 0x2ecc35184ed0d7a 0x23c5b1874f0ffe 0x56c0ac80c30122) (w 0x1f9c36380df02aa 0x27ec2cd40df8fe2 0x1254169862c838b 0x1a8e08385f68bf7)) (q (w 0x1b1e1668315065d 0xc5419782850bc9 0xc2c5108baa850b 0x13ec52f847a9287) (w 0x263c24a874f018e 0x297e3fe87f508fe 0x17942df82770ff5 0x264c17f83010606))) (q (q (w 0x3fc4878bb38d7a 0xe4c561810b0fca 0xe943f786bb12b6 0x1ff43ff80df0f1a) (w 0x297e52f84ec921f 0xb2e18282cb065d 0xc025e4c3a11185 0x6b25eac2ff051e)) (q (w 0x16fc2d24bd78fea 0x1ffc26187f097b7 0x1b6416885f897c7 0x17945ad85d70632) (w 0x19ec4c988c90d8e 0x13b436286bd0d7e 0x37c3c687e702da 0x11fc3f987ad0b7e)))))) (q (q (q (q (q (w 0x1fdc46787fb06d6 0x1fe43ff837f0b0e 0x1ff43f8838b0b0a 0xfe446b86d28db3) (w 0x161c26884cd02fe 0x94c3f3872d0fe2 0xdac23f87f30fd2 0x1ff42df86d90f8e)) (q (w 0x1fe446787fb0ffe 0xdfc2c387f70b0a 0x4643b746d38716 0x1fc42af84d51346) (w 0x1fbc369859b0a62 0x1fdc3ff86d917c6 0xe2c2c285870ff2 0x2d4a369c38506fe))) (q (q (w 0x1fe42c187f709d2 0x1fbc3b783eb074a 0xdfc1c584c309aa 0x12f436987eb070a) (w 0x8d40ec46d98ffe 0x166c2af83ea83b3 0x14dc29887eb03b2 0x1fac1c283ef0fee)) (q (w 0x235e1bf838b0da6 0x179c13b82e90fc9 0x264c2db814b0aba 0x1af42e789010db6) (w 0x13b40d386c50d76 0x5ac21887ff13f6 0x166c3c6872d0ae2 0x7644a5805f0726)))) (q (q (q (w 0x23d41f58a8f0096 0x235c3fc85030f8e 0x1fd4298853709ea 0xe2c1a3834508fe) (w 0x1b4c3f5838506fe 0x13b246bc7f70db2 0x1e34396816b121e 0x23d41f5894b00be)) (q (w 0xdfc1a3847f0fea 0x1b6436987eb070a 0x235c3e385830ff2 0x11245c646d38fe2) (w 0x1b66547844f08a2 0x7642cd83c7069e 0x1fd429885370a06 0xfac2c187f70da6))) (q (q (w 0x1fe42c287eb07de 0x12845f0849c91af 0x268c1a586d89347 0x1a241228bcc8db3) (w 0x134426683fd0882 0x52c27688db01fe 0x19ec480894f0d8e 0x174c11b870d0e16)) (q (w 0x1fec28185bf0a72 0x1f9c3f882830db2 0x1fcc3d687e90ffe 0x1e3402586d308fe) (w 0xfbc02f872d1296 0x14ec2c287eb0f8e 0x160c3fb88d70ffa 0x131456344418ff2))))) (q (q (q (q (w 0x235e07f82f08db3 0x11242d9494b896a 0x2e3c1a789a388a2 0x243c52f4a8f89fa) (w 0x1fbc3ff87f10986 0x2d4e22083eb152e 0x1e345a9816b0fe1 0x17c3e34b5381be)) (q (w 0x2d4e1f78b530e5a 0x1f9407f81fd1765 0x1e3448f8bb38296 0x24043fe87c701be) (w 0x1ffc26184ed0d8a 0x2f363f887e70506 0x8f459481fd0fc9 0x256c5e6804b07ba))) (q (q (w 0x1e3426184ed0d76 0x1fc414187ff01be 0x2f863e382530fce 0xa7c26a82bb13e1) (w 0x1f943b78323138a 0x6e408c809317ae 0x8f411f81f903fa 0x2f8e3f382830ffe)) (q (w 0x1aec20f84d109d9 0x2f8c025814b0c46 0x12d43fd80ff0b7e 0x94c5f087ef151e) (w 0x11fc3f987e90fea 0x37c3c684410da6 0x1144229844f086a 0x1f1c2c387f70892)))) (q (q (q (w 0x1fc414187ff0ffa 0xd2c5a987eb0fce 0x12d45e687ee883f 0x1cb402986c901fe) (w 0x2d4c3f587f1083e 0x11fc1a5844f0892 0x107e06f878d0882 0xfac3f580531799)) (q (w 0x11f420884a50726 0x110424e84a1018e 0x1aec4ad86d3083e 0x1e340b584c309da) (w 0x2f6a5a9c47f01be 0x2a3c5c787fb09ea 0x1aec4f28b530fde 0x11fc0b583f909e2))) (q (q (w 0x161c3fb80df0f1a 0x31c23e84110ffa 0x1fac24e87ff0942 0x11043fa834f17ba) (w 0x1fba547c41f0da6 0x1cb45f08b53885a 0x1284063847d151e 0x2f743f5847f093a)) (q (w 0x1fd4369841f069e 0x11f220fc7f10882 0x14c0638bcd16a6 0x37c3c6849d0942) (w 0x1cb41a586d308fe 0x1b22220c41f0816 0x1fbc3c68a8f8216 0x2f8e18587aa96a7)))))))) (q (q (q (q (q (q (q (w 0x12c42078be10fdd 0xf4c20f88b308fe 0x1b4c220834f0892 0x12c1cb4be58fea) (w 0x1fbc11e8901096a 0x236c5f085650d8a 0x103c3f3853102da 0x16642c9878d0fe2)) (q (w 0x22cc1f9847f01be 0x161c3fb83d3083e 0x11041a784490f8e 0xe5e5f287f50da6) (w 0xbfa220c2530479 0x164411e4be583fa 0x268a2c8c1fd1356 0x24143f24be789fa))) (q (q (w 0x163427889ab0d8a 0xfcc02f872d02d6 0xfc43e3804b0fe2 0x243c46d4be98f1a) (w 0xfcc3ff87e70986 0x107c23f87f117d2 0x37c3c683970fd6 0x107c4598b8297d3)) (q (w 0xe5e1cb87eb0fea 0xe5e1cb8be90fdd 0x174a5f4c18901e5 0x14ec3fe8beb8b7e) (w 0x1fdc3fd85030a62 0xbca5f6c7f90b06 0x156e0858b290ab6 0x1f925f7c24d0479)))) (q (q (q (w 0x16dc12c855b04ee 0xd3c224845117da 0x17fc3fa86d30802 0x1afc46487ff0986) (w 0x13c436286bb12b6 0x1024396816b07e6 0x16143f5841f0fe2 0x156e23f83970ff2)) (q (w 0x156c3c683ab1501 0x1fac20087c70946 0x107c1cb87f90b0a 0x47c06181588ab7) (w 0x140c2c9853097db 0x11242ad87ef171a 0x1fac200834f08a2 0x160c3fb86d30b0a))) (q (q (w 0x107c45983970ff2 0x130c27543978fea 0x156e0188a72883f 0x29ce0e78215124d) (w 0x2eac17785e7065e 0x130c142810b0616 0x2fc62ce8a9e971b 0x1f942b3823f171a)) (q (w 0xfb42c8858d0b32 0x243c06f878d0fe6 0x264c36285ff0cf6 0x1f9c14184ed0d7a) (w 0x2eca2c8c7ff0986 0x1e342c8804b1242 0x1b1448087fd01be 0x130c3f3828309da))))) (q (q (q (q (w 0xe5c23f87c70ffe 0x1fbc5e1849c8b23 0x2e3a487c6d30b22 0xe5c48783610a02) (w 0x16443f78bc3069e 0x1cb2487c7f50da6 0xc4c2de88c3144a 0x1dbc3f285b70f8e)) (q (w 0x46409180930ffe 0x12741d2842b14ba 0x1fbc5e1834f121e 0x1b4c23f87f50b22) (w 0x15442f145918fe2 0x8fc50d82409187 0x289614a80f2921f 0x1fec52f85bf1281))) (q (q (w 0xc2c3b785b709aa 0x1f9c08c80930506 0x1f9425a87fd0ffe 0xd3c22884491476) (w 0x1fc436987f5073e 0x113c24e4941974e 0x1fdc1b086d31282 0xe5c2c887f90b06)) (q (w 0x1f9413b85b69283 0x240439589210ff6 0x13b402586c50d76 0x11241d584c307da) (w 0x1ffc3f3828308a2 0x1e343f8849d1656 0x1fb4369847f01be 0x1fe42c187f706c2)))) (q (q (q (w 0x25043f783970b22 0x1fec4c185ae8e57 0x14bc20f85b30d76 0xd442cc823f0ffe) (w 0x1fc4228844907e6 0x1fd41f38401069e 0x1fb43e386d308fe 0x1fe42c187f706c2)) (q (w 0x25043f783970b22 0x250605989ba8b23 0x8fa2c8c5910e55 0x1b243c6472b84a6) (w 0x7f417f80ff0226 0xc0c18d87e50ede 0x1b1433d83311756 0x1cb41fc817f09e2))) (q (q (w 0x26ee12182530fce 0x264c3f784c30bc1 0x13c407f86bd096a 0xa7a52fc3f90d92) (w 0x46409180930646 0x23440dc8bd705be 0x12d42af8b210a66 0x1cb45f087ef0962)) (q (w 0x1fec0b685bf14be 0x15f45f3878d0fce 0x26ec2cd80df0ae2 0x16143fc847f0ffe) (w 0x1fac3e385870fee 0x114c22787fd0b22 0x1b4c1a7844908a2 0x23441b1429f8fea)))))) (q (q (q (q (q (w 0x16fc2eb82d30e9e 0xe5c23f8be70ff6 0x161c3fb85850ff2 0x1fd4369834f0ffa) (w 0x236c46a85910fd6 0x1f9c1f987ff08fe 0x6e4299429f853e 0x297e06f878c8647)) (q (w 0xc2c3e4429f853e 0x277c3fd8167171b 0x37c496878d0fce 0x1f94468846f0e9e) (w 0x14a411d81fd151a 0x1ffc14f89bb0a5a 0x1b4c23f87f5069e 0x1fdc2c287f9072e))) (q (q (w 0x16443f587c70b0e 0x12c5e6429f8ffa 0x14a45c7823f0fde 0x161c3fb859b0a5a) (w 0x16143fc857b0f8e 0x1b4c4dd87fe8da7 0x1b4e2c287f90f8e 0x1f9406f84b116a5)) (q (w 0xf0c20589ab0e5a 0x2cac23686d31166 0x11fc3fa829f0af6 0x1f1c2c287f9072e) (w 0xa7e3f885910fd6 0x12921cbc06107dd 0x11922c8c4ed12ba 0xe9a369c4ab136a)))) (q (q (q (w 0x15bc3e3c569078e 0x25760ef81c2925b 0x8ea4ddc2771769 0x8ac0234b2b8372) (w 0x52a023c13d027e 0xc6c3b54b538206 0x2ed620283ea9767 0x14e429d81af1431)) (q (w 0x113c25a4bcd8a62 0x2fce1e1840e97c3 0x29ac5f0cbe1069d 0x11f423b837f17eb) (w 0x29c60688a7097ef 0xc925fcca210661 0xc2c4f84bfb851e 0x25d64ba833297fb))) (q (q (w 0x12ec25b844b1771 0xfba5ffc37d1773 0x300654089e393c6 0x26c2479c8f307dd) (w 0x10b452b49b181a2 0x301621585ba9807 0x25d2603c1bd056d 0x77c0df49758586)) (q (w 0x28120dfc5310a72 0x5cc1984c098a7e 0x2f1c2b34c0b8612 0x3440a94bc78ade) (w 0x303e1b08538981b 0x2ffe1f88bff07d9 0x16a2608c6f70b51 0x15c42b645a984ba))))) (q (q (q (q (w 0x9741534c138726 0x143c5e0888a982b 0x23cc5604c178a1a 0x23d2475c36111d6) (w 0x14da236c44908da 0xe0423d48f386c2 0x25b41534c198716 0xd7c5fa4c1b8ce2)) (q (w 0x11ea5fac47d08ee 0x128423b4c1d88fe 0x108c2278476983f 0x47c04881589843) (w 0x2aee1f98aba9847 0x309615b808f0565 0x1ce24ffc9ff0bc5 0x2442db4c27830a))) (q (q (w 0x30ae20283669853 0x30b612d830d05d9 0x25c2617c38106cd 0xec5024c318b7a) (w 0xf1c2b7403b8072 0x2f42334c338ad2 0x30de18d877c986b 0x208c3c8816b0e61)) (q (w 0x1e5408087769873 0x13542764c3b900a 0x30fe2be8568987b 0x1902620c0bd1549) (w 0x4841804c438bea 0x1e7c4cf81ac988b 0x31263cf81ac988f 0x6b24ffc9ff0ba9)))) (q (q (q (w 0x31364138c4b83ee 0x24ca627c8270359 0x562628c5b514f2 0x2592629c0c3023a) (w 0x55a4b2c4170b7e 0x175a62acb5f01de 0xabc16e4c579616 0xd8a157c1db051a)) (q (w 0x24c3ec4c59930a 0xe0c29b4c5b8572 0x13f429c4c5d871e 0x318627e853298bf) (w 0x16da631c29505f5 0x76c11d4c65812a 0xd4429c4c6783c2 0x7dc51e82fe98d3))) (q (q (w 0x318e1468c6298d7 0x31b626184c50f11 0x3152637c11d1015 0x12543a44c558192) (w 0x12543ad4c718f0e 0x41436c4c7390ee 0x202c26287708db3 0x31de0888c0c98eb)) (q (w 0x303263cc42f14ad 0x8dc1804c0d823a 0x29c263dc2710572 0x7f4090842d13de) (w 0x31f62df8c5693df 0x21e263fc4c3158d 0x31b6636877b09aa 0x214a640c3f90e89))))))) (q (q (q (q (q (w 0x1bbc4514a499492 0x141c2df85c30f8a 0x321604782fc9907 0xbea469c8d300b9) (w 0x7f449642918522 0x321e0fe856e925b 0x2c82644c5bd1595 0x1434645c3490a1e)) (q (w 0x28e651c89ec991b 0xbf24eecc6d13b9 0x48c25d8c8f812e 0x319663287d29923) (w 0x312260dcc1b0659 0x30fa649c251049a 0x6b42808c9583f2 0x103a64bc27504ce))) (q (q (w 0x8146334c998696 0x7407a4c9b8342 0x327e025823c993b 0x12d2650c40d069d) (w 0x7e43c54ca38236 0x329626187988f17 0x329e1c5837f119d 0x2f42654c1b9178d)) (q (w 0x129425384830916 0x1c4c4c1895b08ca 0x5043b584cb0bc2 0x1e4c21880950f32) (w 0xa7420887970f3a 0x22c5c285bd0b9e 0xf341e787a9165a 0xebc1d08b770ae2)))) (q (q (q (w 0x13f42a5879f0696 0x14ca1e7c7a707a6 0x9dc62485451952 0x13f45bb856f044a) (w 0x1ba44fb85d28907 0x50453f876b0a76 0x7fc09481a10446 0x166a094c78f04b2)) (q (w 0x32546498c490a8a 0x1e42094c5630252 0x14cc32e81af1256 0x31242f085450e3e) (w 0x4a42b48c3f0ae2 0x9643cd84c3090e 0x9dc13a80930f1a 0x1e643d4848307c6))) (q (q (w 0x23b42de85cd08b2 0x24bc53c84290b66 0x1e5c3d383cf069e 0x13f43cf836106ba) (w 0x6e4572412986a2 0x13f462481ff079f 0xe9c1a58b2c83ff 0x29fc1c0836317ea)) (q (w 0x23c0ff81a103f2 0x25c13782750126 0x7fe09484fd0f3e 0x245a1c0c78b1891) (w 0x11820ffc1ff05ca 0x10bc1b183450862 0x13f42b181ff0b76 0x10c41d341ff8252))))) (q (q (q (q (w 0x4a43cf8347165a 0xf8e27e81ff1866 0x24c0478bf506c5 0xd3c53c8129084a) (w 0x1e7c0ff8c3307c6 0x7fc61983a709fa 0x120a0ffc12909fa 0x29e421085b30b9a)) (q (w 0x1e7c2178b2d09fa 0x4a41b181ff09fa 0x7fe24687088253 0x123438482b50f19) (w 0x24404580f90e96 0x2cb44998411012e 0xe0c3cb8b850b7a 0x4a41a3837f06be))) (q (q (w 0x4a627e879f0f4e 0xd3a1f1c34b074d 0x2e142e6857b0a86 0x1e7c11284839892) (w 0x233c27e853903be 0x130c3cd47098252 0x121c3cd478b894a 0x1e2c35888c90ba6)) (q (w 0x10c421787990f2e 0x173459687a90822 0x1e7c5c287a70b7a 0x4a4467853b09fa) (w 0xe043848b770726 0x233c27e853903be 0x30fc24143818252 0x233c29c81df0f3e)))) (w 0x13f41c085690252 0xe061d283ec8253 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741068806),(8,846849518089030855946956030024),(15,174),(29,2028404384167864260245419238465542),(35,66498447071048940483936400),(46,12618090910408166268950),(78,58654213782777646285261737994676838426),(83,1282437145588709876344517400990511179273355296),(108,1801471740409708595),(111,12215115830),(148,1094503917570736158),(202,194621209395299),(207,14905419600110310195234),(218,1324114368224616454),(223,1040455772025569454),(224,8486326530506415726742),(226,8634121175972521050284),(235,70124486732194071539032209),(236,100067437764751),(250,1342130966025822218),(255,4464634531228745654297),(265,212523165492200682788326650029407069528578917757329434),(269,560806112327559904653583697038207839625245),(270,128452353101016640017219596),(303,1666430276136091730),(304,1378164161762459699),(305,1378164162030895155),(320,1715924790516842528),(321,819708462857895969),(322,114859759342597481028821024),(324,517249969341432039186687935647780430217282),(328,846779546430947477),(335,14564114486),(343,12416606375),(357,11806208973589042167833),(367,12416630936),(368,3449203),(401,1044962122311000233),(404,12987052816778589241376),(415,127008023109787),(416,37783211944482009621430304),(417,14794739153262386675778),(428,12027736546106405347334),(448,1058466322915647630),(451,127007620407462),(458,1819510327235371014),(459,936862535235526815),(460,1292566082363932698),(462,12175328513094859710474),(480,1292586425544015904),(487,127008761045161),(497,119861063303371),(513,1058459725644046478),(524,1522266157846528083),(525,282280555275775397087943393346),(526,1522279352254496851),(527,12987070831177367224400),(544,96218677125262),(557,1697892797673570336),(560,8707921672962785788108),(561,1855551773738893404),(566,8412692696942356586638),(570,8412683686993852940441),(591,36573843362462369485094944),(619,2028478672963555933725056765018140),(623,14832844956),(624,36574286084320138514137113),(627,93696068076206599713513494),(628,133605428519069),(633,299616551934913576221182001177),(635,194620672491619),(636,194621209362531),(637,14430150809),(639,15705358563),(640,16242229475),(641,16242262243),(655,113808983597127),(672,1621353597059530792),(676,128108541313192),(681,69293514628534381390676508779802746962),(685,32039412254177977467789318),(693,8670987641972487217325),(700,1639370194860736556),(703,1040450275071565960),(704,1067481769849888940),(708,10551929453568162258958),(712,29319845736440270149992480),(724,13651113095329265180727),(727,12618090910408166268998),(732,1099011914909237331),(740,13724918087124272185396),(741,13724936101522781667380),(743,16443408564),(756,1751936541212622854),(757,13651153631026661179442),(758,1769950939722104838),(759,1787965338231586822),(760,14315123789751604543522),(761,282280554242613596177798856738),(762,1823994135250550790),(763,1842008533760032774),(764,15089887040847405711394),(765,36573585126059736060657689),(766,1932097572630560800),(767,3547451),(768,37782916774058281973399612),(772,3481873),(777,3449113),(778,3514649),(779,3547417),(781,87971601817753),(782,3416349),(783,3514653),(784,3547421),(785,3383583),(789,3514655),(790,29319845722916825407619104),(791,30225064172449968842620944),(792,14647165183078376472610),(793,14794739135668052885538),(794,14499591248083033849922),(795,217710416674894),(796,10671595673),(797,3186983),(799,262473513392650549699564290058),(801,3350827),(802,215511393419342),(803,127008090284239),(805,3186995),(806,7859258829188887683222),(808,1382641371768242182),(809,3350835),(810,940929335145896711482962829362),(812,3449143),(814,3547447),(815,11548112178695171801122),(817,3383611),(818,3416379),(822,13872496542762679066649),(823,15637995687),(829,3547457),(830,282282369181081190045405478946),(831,247613398103517356855681695750),(832,222108463185998),(833,14647165200672710262850),(834,224307486441550),(835,14942313105852063088706),(836,15052993570294320398402),(837,3187015),(839,3187019),(841,3383631),(842,3481935),(845,3187027),(847,3318099),(849,123615100291544634567647238),(851,1418702609883824188),(852,3514711),(854,2842945),(855,1292583126337929242),(857,3514715),(859,1044962122311065775),(860,16443482301),(864,1585381974309797920),(865,3252579),(867,11806479223652350337056),(868,3579064710499651502097),(871,3383655),(872,111832427540413526741770338),(873,27506309415048039130251290),(874,3579060201952221806617),(876,29319808829438023770046493),(877,3383659),(878,129207784562893),(880,503637179181652529255754080857739783372866),(882,122408203798455938494070850),(883,129207314800733),(884,11585118278274758623261),(885,1418702609883955260),(886,11806208973589243494429),(887,20106703344301110340738612848971055138),(888,1053945129088696474),(889,3121523),(890,3416435),(891,3039547),(894,2434178864865468816033824912195636),(896,127008023109721),(899,1040450275608510671),(903,36574286156395326617550880),(904,1896081970556502072),(906,8486475169637500305608),(907,86441553801710807428620317),(912,963220717485135060304172531784),(917,96218408689806),(981,14020088512500852293692),(995,8670987648019868508330),(996,309521584070535900715876286496),(999,846813858651681905616595124311),(1001,133603280773274),(1003,133603280773277),(1004,100616052662426),(1005,1562782060006162458),(1006,101167352037427),(1112,1094495120471548102),(1113,125359158403281),(1114,113813011112078),(1115,2629919),(1116,1445673074652561430),(1117,126454038577241),(1118,11437373169657520209951),(1119,10551947470165694996502),(1120,103366643826839),(1121,14020088509751536091179),(1122,29319698112935438443741216),(1123,1292568830941724704),(1124,3449209),(1125,10551893412126692425745),(1126,837722313356206107),(1127,1094503917638443206),(1128,1026940026482163865),(1129,284755528881373903497283764246),(1130,3088737),(1131,1414215499172503594),(1132,36574286124865180886564896),(1133,12986944725439260139551),(1134,2892063),(1135,3088695),(1136,309517654212968340240143351840),(1137,2892091),(1138,1589803657770385434),(1139,12617998506),(1140,2028448957264014187371642338213922),(1141,8523422700980246069390),(1142,1058466873409683663),(1143,100617260548153),(1144,1094495670428688586),(1145,1044962121573064870),(1146,8412692695292820635790),(1147,133603012305049),(1148,8966158066798841749654),(1149,87971601817742),(1150,1544801200426909752),(1151,1035945575932575886),(1152,3547423),(1153,120960977617053),(1154,15975290227836303171598),(1155,129758144512043),(1156,1058448728514674830),(1157,1094477526137757846),(1158,1094478076094898346),(1159,1053944579131490446),(1160,86441553801713007995387935),(1161,10738720910),(1162,133603280773279),(1164,1035927981598785678),(1165,101167351095319),(1166,120960977617055),(1167,10551947470165694996494),(1168,86441775180659589822799886),(1169,1040440377856114857),(1170,79169199546399),(1171,34458075451054643992690728),(1172,968374535870169230),(1173,11437526296992653131814),(1174,8670987648019868377263),(1175,133605831188693),(1176,11806479192865622130736),(1177,16443408569),(1178,1035953272849572039),(1179,10551974489564368805902),(1180,2629947),(1181,309514328670813196232205615135),(1182,7490080713748104462364),(1183,19647258394216945615552526),(1184,26599578080260235488075790),(1185,37781330205425513064038426),(1186,11806208971389683367961),(1187,52896408282400626865520718),(1188,932341340871843994),(1189,94908794393544593559216170),(1190,87971601817750),(1191,3514721),(1192,2892097),(1193,1445708812874547232),(1194,1292586425543950368),(1195,3121473),(1196,309521584070553915114385702944),(1197,3383643),(1198,128108541165735),(1199,2842939),(1200,2580767),(1201,86322065391674),(1202,37783396492986990186684445),(1203,29319845686888028388589600),(1204,1040449725382910154),(1205,87420771762254),(1206,3383607),(1207,36574286156372784414244886),(1208,36574286084320138514333728),(1209,2629943),(1210,19647073926779507122053142),(1211,1414228693312036890),(1212,2810167),(1213,1292563883072208918),(1214,3449175),(1215,2810143),(1216,1292581477405999126),(1217,3383639),(1218,127008761258150),(1219,2547999),(1220,1292563332980850710),(1221,117659958689849),(1222,1040432131183337622),(1223,117659958714422),(1224,2892119),(1225,3416445),(1226,12214599737),(1227,932341891634380959),(1228,963869287847886934),(1229,14315123807345938333762),(1230,98967590600828),(1231,103366643802285),(1232,109962371203209),(1233,133605831155925),(1234,102815075917977),(1235,29319845722916825407553568),(1236,120411020517526),(1237,1062978718233223343),(1238,932341340804694166),(1239,1094504467595583658),(1240,120410952958111),(1241,3416411),(1242,2842967),(1243,1094503917571162290),(1244,127006881996969),(1245,133605831172283),(1246,1044962120432017583),(1247,1040432130981970062),(1248,126457662914590),(1249,128656686170142),(1250,85766269542459),(1251,8929061886975671803965),(1252,34458075464566542386429992),(1253,1053928081825734717),(1254,19647110820264355939139598),(1255,36269877760486248263516184),(1256,126458200178774),(1257,981870487116439579),(1258,16309330130),(1259,102816686727318),(1260,102816686727321),(1261,16926990841650492131713038),(1262,14631010397),(1263,747680009636225049),(1264,129206173802669),(1265,8634058125027915120782),(1266,3383667),(1267,3039553),(1268,716158662750707862),(1269,968361341596418201),(1270,1053962723422486682),(1271,8080642281020750913695),(1272,37783211921949166198521888),(1273,37783211921949165929889821),(1274,3039543),(1276,37783211944479808718897181),(1277,130307833036972),(1278,102816753819802),(1279,37783396497499936803749944),(1280,19647258443769736931311642),(1281,16616688732438838669006218255830958086),(1282,247607957051759260403119505414),(1283,1693481561117065272),(1284,13872496542212319518776),(1285,87421510336535),(1286,86869271273502),(1287,1400686012351053880),(1288,35063091961344202671177750),(1289,119308287082633),(1290,128649974456375),(1291,828762947891413043),(1292,36573843362457421347078166),(1293,128655344148651),(1294,121510196510876),(1295,83567246254135),(1296,1445688469694529562),(1297,19647258443769736394440730),(1298,57128423418805974448898184),(1299,990912328639144095),(1300,125358554357967),(1301,3121467),(1302,14020088509751603503133),(1303,1589837195895308344),(1304,96216797241383),(1305,1058448728581857422),(1306,711635265403674654),(1307,120410953302203),(1308,8634062628074900676762),(1309,120960977617083),(1310,103915594293390),(1311,96218677321870),(1312,11585073225236054728730),(1313,113812943978638),(1314,29319845722928921511723030),(1315,1693488158186602552),(1316,1089984367642452046),(1317,1693481561116835896),(1318,1040455772025438313),(1319,7416487435123968778406),(1320,1396207697464320022),(1321,35188197744665),(1322,37783211994024354570240032),(1323,1035946125889749142),(1324,972895730905194646),(1325,134702590918808),(1326,1094495120404332698),(1327,12214255646),(1328,702630265642000443),(1329,1026942225639637192),(1330,936862535503962271),(1331,118211393175753),(1332,118211594494102),(1333,120410617782426),(1334,12765561280206010277917),(1335,932341339730214942),(1336,120410952949902),(1337,282283275875256750932985536561),(1338,819718358395478067),(1339,101716906582168),(1340,133605831123122),(1341,13872496542762007986201),(1342,102815746965555),(1344,932356186829086879),(1345,1035928531555958934),(1346,133605361270938),(1347,1094477526070509718),(1348,1094477526070542490),(1349,8043744272225300602907),(1350,119311374598343),(1351,29319808829436374502596625),(1352,1094495120471548054),(1353,8296213655892576140887563882840074),(1354,1094498968963555482),(1355,1058466322915647686),(1356,37782510927659966457446429),(1357,10551929440923711389721),(1358,1094498968359362743),(1359,133056142303399),(1360,27808651491856696322809878),(1361,309504657042854804172140847118),(1362,16926990841650492131688462),(1363,11806479192865420607517),(1364,986391685037965471),(1365,71032767710572707816292511),(1366,109412682498185),(1367,29319698144468883111936022),(1368,134702725243050),(1369,1292586425275514912),(1370,29319698112917294823981070),(1371,1012672734756945604285477224482),(1372,10551803340134145040406),(1373,113808983597131),(1374,916177787583101432530488442964),(1375,68916704768358342830153928),(1376,1040449725517127830),(1377,12765709902292852490266),(1378,1562802403186245664),(1379,29319845736440270149648410),(1380,1801502529151467603),(1381,134156727500883),(1382,128656686366774),(1383,716156463458951310),(1384,134156726722611),(1385,1099011914909311159),(1386,986376289995956366),(1387,70730683825120790760251596),(1388,309514329630174497402702397472),(1389,1292563883072307222),(1390,133605160050871),(1391,26599578134303431016497166),(1392,29319698112917294823981078),(1393,26599578080272879938953242),(1395,127008761110697),(1396,12986944725439193096224),(1397,1711502556964552764),(1398,1873550777474809888),(1399,113812742193227),(1400,127000640020519),(1401,118761685926067),(1402,133603012305055),(1403,1589839395724034140),(1404,126456051654710),(1405,1585381974309830688),(1406,100615380738099),(1407,87421510402081),(1408,1026942225639629000),(1409,16443408573),(1410,113813011087441),(1411,1589839395187032124),(1412,299616249518986732073845473305),(1413,1697910392007360544),(1414,940939013525403965817992208413),(1415,309521584070549411513952895005),(1416,299610809205174961963494801433),(1417,29319845686869884500393998),(1418,37782510927659965920575517),(1419,10551929453568162258970),(1420,2515308503280075497729613917339700),(1421,1589819052812550166),(1422,116010826260658),(1423,1044962122311065769),(1424,8560329705974331457736),(1425,12618009843415447429145),(1426,1103484725191131290),(1427,36573216146123571549315086),(1428,12765561280205473407007),(1429,1040428282691272873),(1430,1094500068944937170),(1431,819690870134980633),(1432,73450951463264434129682638),(1433,269902968788159846498022473772),(1434,269902968788159846498022473789),(1435,1765468785135386664),(1436,259998239548003133278107533346),(1437,13651113095330674655303),(1438,8117553796209854595130),(1439,1058466873409659034),(1440,118761685926043),(1441,32947139645564276338409478),(1442,1666430276203339874),(1443,1878069771875745852),(1444,1094503914618085530),(1445,120410079993883),(1446,10552235715936553009183),(1447,118761685434451),(1448,3039579),(1449,10551947455322220896270),(1450,29319845722916825407553565),(1451,12986944727638820380743),(1452,29319845686869884500394006),(1453,113652309244507546731610184),(1454,1044962121573015718),(1455,972895731106177177),(1456,1094503917571203273),(1457,6715330998190666883126),(1458,114856513089485460734705724),(1459,11806353092076122865689),(1460,1058448728716075162),(1461,118761685827735),(1462,14497276102),(1463,133603213525146),(1464,1783485382936592428),(1465,127008761372873),(1466,824258249557745814),(1467,1094504467595583690),(1468,846853145309220565352855535686),(1469,8966176092744169717970),(1470,309514329630138468605683433504),(1471,7748434238013682426006),(1472,1094503917571096746),(1473,129207382008015),(1474,16376553698),(1475,101167351947414),(1476,126457663111222),(1477,14020088505352482938909),(1478,309521584070535900715809177632),(1479,129207784661197),(1480,16309305461),(1481,777500098112323837167787278395),(1482,1540347076943732806),(1483,128657021952174),(1484,94907170881870340119027738),(1485,133605361270971),(1486,1094477526137757862),(1487,1441253589946695712),(1488,1026942225773822109),(1489,37782916796570231252451357),(1490,9003105598140983894171),(1491,14765744330),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,29319698144468883111927833),(1495,102816619479190),(1496,1558357077607989274),(1497,5829873757557927419934),(1498,113813011112134),(1499,10551785325735635533849),(1500,8412701700842472407194),(1501,1094478076094898330),(1502,1396214294534086694),(1503,932332544577454225),(1504,1044962122311327951),(1505,1058466323519676623),(1506,120960977592525),(1507,1058470170803519662),(1508,1058459725644292241),(1509,2150183031385254387290908018622474),(1510,571996609764109550677930729494),(1511,1103511116020621519),(1513,8412701696994047139994),(1514,102816485294234),(1515,819754099772031030),(1516,118761685901513),(1517,13651153631026661310546),(1518,1058460275534569670),(1519,133605160050838),(1520,68916852369334729294020762),(1521,114852565094406981989965883),(1522,1058449279075868826),(1523,1094503917571219669),(1524,455609692782968003228951773320),(1525,13872514559911175979096),(1526,120407194804366),(1527,96218878656654),(1528,124807925784691),(1529,941365585442832528),(1530,69823878784448976383066262),(1531,8412701704141543784598),(1532,19647258443765338347929626),(1533,103915862720668),(1534,37783211921949166131413024),(1535,8412701699742960402574),(1536,70730204160225930347012238),(1537,1035948325248549014),(1538,1094498968963571890),(1539,1040432681274695830),(1540,20106703344301109676547727708534161414),(1541,11806208973588706598929),(1542,118210050654367),(1543,1040455773166624934),(1544,1418697662014308402),(1545,129204025663563),(1546,11437499272096421175334),(1547,125908511481958),(1548,128107534688406),(1549,19647258430258388293517350),(1550,118210788769881),(1551,7933054830278253674646),(1552,121510465020054),(1553,120410684514446),(1554,12349530278),(1555,725166961449500688),(1556,134156727500951),(1557,1035945576066834631),(1558,11585118260682304167978),(1559,128108541427911),(1560,74051170959814380025741344),(1561,129207784546474),(1562,12617969311018801094687),(1563,702630267789516861),(1564,86871082795041),(1565,7600896314770914394139),(1566,12987070831177165439005),(1567,129207784284330),(1568,26296202859679909463449614),(1569,1346612574749278214),(1570,986391134678106271),(1571,56826413414915290053197854),(1572,810742502202261534),(1573,8412557569709665771688),(1574,6899893027719043416128),(1575,98967590600768),(1576,133605830893746),(1577,102815008759950),(1578,64987511270063823201181838),(1579,36574286124867380446691360),(1580,8523413693231168807078),(1581,824250002012627094),(1582,127007083249801),(1583,1094503917571063974),(1584,1094503917638443174),(1585,102816753819818),(1586,1099011912359174322),(1587,101716571013289),(1588,127008760971335),(1589,842269349196808334),(1590,119857237205085),(1591,87421577068602),(1592,702645111263797276),(1593,981868288160776281),(1594,837755298839748666),(1595,118208238706845),(1596,1094501167718318230),(1597,6899906538516784529551),(1598,309521584070576447957808644128),(1599,37782510941183411468107802),(1600,648584323549241423),(1601,4665253825694714707323395403956268),(1602,103366643630231),(1603,1058470170803527855),(1604,133602609111123),(1605,1040457423172321486),(1606,127008962691278),(1607,116011094728858),(1608,120410080772283),(1610,129207784300717),(1611,71032878431554702776066216),(1612,959381633421082768),(1613,1053944579802652841),(1614,65289410570967669760229521),(1615,96768768688143),(1616,1026937277300441233),(1617,990912328639144093),(1618,8043492053604476100638),(1619,1094503917571219657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120e243848d0eb9 0x120c3b384891109 0x216c24a87588e13 0x1e7624a874a8f17) (w 0x219a48bc0cf18b5 0x220a4fbc7090f16 0x16ea53fc7650912 0x12c11c4ae589fe)) (q (w 0x4a43d2423983de 0x7940ef823e97a3 0xd141d588b483cb 0x2ede0ae8bb698b7) (w 0x324e25e84b513b9 0x8a348c6430d21 0x5fc3cd4ca98706 0x2ac2492c9250e4e))) (q (q (w 0x5dc4b34cab83fa 0x14442c049678612 0x24964928c388b03 0x2fba241c4830f15) (w 0x2754596478b83f2 0x106e19c841a93ab 0x2eb237ec50b0df9 0xcdc5e54b2d8912)) (q (w 0x2c560bb8b14975b 0x1bba51cc11f1471 0x170464146ef8a0e 0x30e613b8c649797) (w 0x30022fdc17d0bf5 0x2f841d34c0180c2 0x276082809c97c3 0x1662f7860700b1)))) (q (q (q (w 0x16d2303c80f0359 0x23f2632ca790b9e 0x12d247ec5af0b7e 0xd8c4674c83897a) (w 0x32be1d28bfe995b 0x1d1a296c52d12b9 0x1dda658c85707f2 0xe9a659c72507f2)) (q (w 0x30ac5404cb58786 0x14442304c2b94ca 0x295a65bc50d069a 0x16f42dc4cb9812e) (w 0x32ee08887d88b73 0x33c65ec2750571 0x316e62d8366997f 0xe4c3694cc19802))) (q (q (w 0x1dca661c3ed06a2 0xd444de4cc582e2 0x16c4894cc78a76 0x332e02f83ee9993) (w 0x1c2666c0c902a5 0xc4c3d5405180a2 0x334644b81ac999f 0x2e1a62ccc590a71)) (q (w 0x2e1e06789ad019e 0x334e43285bf10d1 0x176266ac1fd11cd 0x18c11f4b0b9616) (w 0x33660fc823a99af 0x1f266dc3c713f5 0x19bc1f74cdd80be 0x109c25c4cdf847e))))) (q (q (q (q (w 0x338606682b48973 0x226a671c27318a1 0x6b444b88930b7e 0x339e28681ac99cb) (w 0x21da674c2650359 0x21d2675c7870996 0x1ff2676c7850996 0x10ac2d94cef8b7e)) (q (w 0xd401c812e99e3 0x11f41bf8a628073 0xc0c17d4a6388ee 0xd445264cf384b2) (w 0x33d60468300949b 0xaca67bc0d30569 0x10446414cf9837a 0xadc0dd8ce89907))) (q (q (w 0x1bcc3d54cfb856a 0x129c64485e48de7 0x123405b8a189913 0x3546034a198592) (w 0x33fe12e82a899fb 0x34066318c6719cd 0x16da592cb2515a5 0x30441794b97972e)) (q (w 0x12dc25880ff0822 0x7560ea88e89823 0x6b2474c88f0359 0x4043bd4d03909a) (w 0x341e17086269a0b 0x8ea682c10b1a09 0x1d62684c1af03de 0x1daa685c0bd0162)))) (q (q (q (w 0x1dc2686c1050216 0x2cc3f64d0f8206 0x13aa685cd0b0e9e 0x21f40d64d11892a) (w 0x345644581ac9a27 0x22c25fbc42b17ed 0xaaa68bc37d070a 0x4045db4d19817a)) (q (w 0x262605e89889a37 0x10c418085651539 0x24ca68ec1231736 0x166a68fc5b708a2) (w 0x5941974d218812 0x163c2b44d238586 0xbbc01981f49a4b 0x30a415a4d2785da))) (q (q (w 0x23c6144d2984ea 0x16a620b85a89853 0x9842e486530dfd 0x9cc2db45c984fe) (w 0x34b604b8af29a57 0x29da697c05b0881 0x1f6c2544a77834e 0x39604f80e49a63)) (q (w 0x216c43389f71621 0xf4c1b44b118eb2 0x34824a3c181128e 0x8f41f68cdf0ac6) (w 0x334a66fc40900be 0x34ce12c85bd0b6a 0x91c39a8cdf13a1 0x34d6121881f0a2a)))))) (q (q (q (q (q (w 0x19f269bc06102ad 0x201a33ec5bf0b8e 0x34e6181830b19aa 0x13ba69dc81f10d2) (w 0x67c4a7868707f6 0x27c42f282cd0e3a 0x34f60bf8493091e 0x67c2f189570d8d)) (q (w 0x34f426886871666 0x1cd40bf82450cfa 0x217441a89d119be 0x34ec40f88690f6e) (w 0x124c24788630486 0x19f269ec86710b6 0x34fe2f285e7042a 0x1f4428a8d351a79))) (q (q (w 0x13343434d3d90c6 0x264c0cf8d3f1a83 0x1c1416683fb07fa 0x19f42e989710e1e) (w 0x337c39a817f048a 0x217441a89d10a2e 0x216c43385150f6e 0x90c69d881f10d2)) (q (w 0x34d643187d11a6a 0x34d269fc2d316cd 0x306c3f64d359a7a 0x334c2da825904d2) (w 0x232429185d50b7a 0xb440d6832d0cea 0x13d442f81c70a7e 0x15dc2f34d3d90ce)))) (q (q (q (w 0x654365868709a2 0x124c24785bf0cfa 0x159c1d28858832b 0x178c2f285710986) (w 0xcc43398993032a 0x20d466f873502fe 0x216c43387b710ba 0x218c69d881f10d2)) (q (w 0x34ec69e89d109ea 0x325469a881f0a2a 0x1e5a0cac86309ea 0x2a2c2618b29128e) (w 0x256c1c083ef10b2 0x250c33889d101fe 0x201c0bf83931756 0x8cc0fe87350ace))) (q (q (w 0x94c2c7859903de 0x13d44fb81951a4a 0x21a442d88630a2a 0x12da0cacd35103e) (w 0x130c42c83a50232 0x1cd40bf89a7097a 0x207c58a877919be 0x274469d886910b6)) (q (w 0x21641d289d08aef 0x159c403817f15b2 0x94c2c781fd0e6a 0x13d40ca85771a4a) (w 0x21a442d88630a2a 0x306a0cacd35103e 0x9e4632457784c6 0x15de60d857704b2))))) (q (q (q (q (w 0x1f4233ec315156d 0x332439a4195832a 0x56c0b6817f0f2e 0x44c6428152928f) (w 0x16f45698cd29517 0x1e5c5458778956f 0xc0c0ad816d02ee 0x24c4403832d0666)) (q (w 0x2b4e4a387d09517 0x2eaa0cac5830329 0x13343444ad395a6 0x6f46124c1b89a2) (w 0x34f615d898b1a6b 0x242a6a1cc510565 0x2a766718a9d0122 0x3502574c49315d1))) (q (q (w 0x17143434d4189a2 0x13bc2f385e50772 0x18dc4a38ae91a82 0x216c42e88350fa2) (w 0x264c4a788670616 0x1b0c36586730cf2 0x2b4c6a2c19509ee 0x15da569c80710b6)) (q (w 0x1fb44c58cd30b7e 0x15c40d781bd0bc6 0x15a4692823b10ce 0x218c43084f503fa) (w 0x65427b86cd0ca6 0x264c3e88ad305ca 0x34e43e845778ce6 0x1e5a2bbc8630aee)))) (q (q (q (w 0x5f40b68759134a 0x27643ac465382b6 0xb0416787ed1a8f 0xcc418a83190bf2) (w 0x1edc42e8a8b0576 0x216c56985770ca6 0xb3e0ca84f70d9a 0x18dc2f38ae91a81)) (q (w 0x1f440fe85690ae2 0x218c27a885d106a 0x65427b86c30d96 0x253c339899310ce) (w 0x201c42d86530cf2 0x34ec3e845779a8a 0x15de43185770c6f 0x216c4a38d3d065d))) (q (q (w 0x15dc18588610fa2 0x6f44c54ad3832a 0x7f469d823b065e 0x201c42d86530fa2) (w 0x218c430857715a6 0xb3e1678243032a 0x13d40de82751a85 0x178a2bbc19510c2)) (q (w 0x15642a682ed1a66 0x264c331830b09ea 0xb3c33888670ce6 0x334c13b85b495a7) (w 0x13d42a685e30b7a 0xb3c43386731326 0xd3a699cad3100e 0xebc4c2811b152a))))))) (q (q (q (q (q (q (w 0x129434381af10b2 0x104436584931256 0x13e43f684ed04b2 0x2adc2ee85b50b66) (w 0x16f466985bf0b8a 0x13d442f885d106a 0xc6c3bc819510c2 0x323c65144f98ca6)) (q (w 0x12f426188590236 0x155c2a684f90bc2 0x264c4ad896d10b6 0x219c33c894f0ce6) (w 0x2b4c40382cf0ce2 0x34cc18d87790606 0x15dc4c5832e89f3 0x219c66987d1128e))) (q (q (w 0xaec67c898a8aef 0x178a55bc947065e 0x216c2bb82cf0a9a 0x15de27c88070616) (w 0x1f441768259156d 0x15dc38f85ff0ab2 0x2184403830b10b6 0xb3e27c82cf032a)) (q (w 0x1d6415d89d91315 0x194c2accd3f065e 0xb3c27c886710b6 0x262c1698d4689f3) (w 0x9ac17e45778576 0x2664569c11713b3 0x323e47381f7079e 0x1f440ca886109ea)))) (q (q (q (w 0x13e4181831b0ef2 0x3c0da4195859e 0x6560ca8868859f 0x13e616382bf0bf1) (w 0x2cfa0cac195103d 0x2345b44b3f8236 0x350e1388baf1a67 0x135442c8b3f0ef1)) (q (w 0x239a59fc4bd0986 0x351e1988d458606 0xae26a4c1ef05e5 0x23044854d4b815e) (w 0xcc419983030576 0x10c451d48c184e6 0x350e0de8d429217 0x207c19988c11315))) (q (q (w 0x353602d81549183 0x353e60380c50eb1 0x135442c84e90ef1 0x34a26a8c4bd0986) (w 0x2e726a9c5e50b7a 0x355615d898b037a 0xc6c17e81170ef1 0x17dc60d4d578606)) (q (w 0x211457483429ab3 0x216420c88ed0d3a 0x12f426184d1099a 0x334c2d285e50822) (w 0x65442e883510ca 0x356e433886910b6 0x16d42de8d510bc9 0x26bc0f782ed04b2))))) (q (q (q (q (w 0x21a440f830b10b6 0x357e6a885e69abb 0xc2c42d8d5d0ae2 0x12926aec869103e) (w 0x123c2498d618836 0x2df456c84c30772 0x159c1c983a510b2 0x219c42d885d0ae2)) (q (w 0x21a45d5867112b6 0x2e442f14b7d903e 0xc2c6ae89d116fa 0x19cc4c986710cc6) (w 0x216c4a388691756 0x24fa5bec59d103e 0xbb43cb82591a96 0x8fc0f7804b00c2))) (q (q (w 0x19c4331830b0476 0x216c4a388691756 0x81c6734b91903e 0x124c1dc82d91666) (w 0x13bc6a987590b8a 0x35442fd85e509da 0x219c434885d106a 0x207c42d89470a96)) (q (w 0xa646144d4b836e 0x266413482b30572 0x352c5c88251049a 0x356c5be84fd13a2) (w 0x19cc4c98679129e 0xc2c5d5867113ca 0x207c42d894710d2 0x248454288589723)))) (q (q (q (w 0x1844a1879701fe 0x8fc0f785650096 0x2eac33886230476 0x207c42d894710d2) (w 0x216408587969a97 0x3fc6148431135a 0x354c10789429aa7 0x124c1dc85b71666)) (q (w 0x13b427785bd0b8a 0x26646a8826f0bca 0x20d46a58251049a 0xc2c2a5886710ba) (w 0x19e44a786731326 0x216c4a388691756 0x9440e14d4b903e 0x166c6a88afa9ac7))) (q (q (w 0x358c434885b12ba 0x27442b88b911a96 0x253c6ad8b7d09fa 0x279433989930cf2) (w 0x21a41858bab0ce2 0x357c40f885b128e 0x27944c9894f1ab6 0x2eac33886730cf2)) (q (w 0x216c4a388690616 0x358442c4afb903e 0xee42b68393074a 0x179a5bec85d0ae2) (w 0x123c2498b7d1a76 0x274459f84ed09de 0x216c4a3886710d2 0x264c4a781fd103e)))))) (q (q (q (q (q (w 0x19c4339867912b6 0x216c4a384fd1182 0x167457d8807103e 0x19cc4c98d5e9183) (w 0x15a44c5832b0ae2 0x21a44608a9d1a72 0x7f440f885b128e 0xbea195cafb100e)) (q (w 0x19c418189e5168a 0x350c4c58a8b13e2 0x216c4a38195167e 0x2bec40381fd103e) (w 0x21a4432886719a6 0x3e2460c32b0a02 0x18c1c180a30186 0x242429b8363151a))) (q (q (w 0x24ac6798d5a968b 0x25b44f28993129e 0x2a2c33886730cf2 0x6bc0de87ed1316) (w 0x207c42d894710ce 0xcac57d880703fa 0x2d1458847ed90d2 0x1cd44cc8d0107f2)) (q (w 0x16541298251049a 0x230442287ed0476 0x207c42d89470a02 0xcac57d880703fa) (w 0x23065a386728fdb 0x34e42b483310ae2 0x7f41958cd30fda 0x216c4a38afb100e)))) (q (q (q (w 0xcae433881f10d2 0x27944c9894f1ab5 0x1fb633886730cf2 0x2182195c32b0fa1) (w 0xcac57dc8630b06 0x16dc6a982f09623 0x17942f385bd0aa2 0x207c185885b1aa2)) (q (w 0x96432a4b4590d2 0x21a442d8b451aa2 0x19cc3318993103e 0x251c5d586558ce2) (w 0x207c195886310b6 0x250a5a2c80710d2 0x10442a884b501fe 0x130c2d285e310b2))) (q (q (w 0x25644f28993097a 0x219466986710ce6 0x21144a38b451756 0x201c18585850fa2) (w 0x219c40f885b032a 0x2d16434832b10c6 0x16dc252843110b1 0x16f42b9854f0836)) (q (w 0x17942f3848f0926 0x21746a88d57134e 0x207c329886910ce 0x264c13b859d10b6) (w 0x2a2c338867312b6 0x218c40f885b1aaa 0x2c445a288690656 0x160c431441b8fa2))))) (q (q (q (q (w 0x28ec42c432b8656 0x355c4ac84bd0986 0x207c329886710d2 0x169c208825910b6) (w 0x21945a281950b4a 0x106e20d886719a6 0x1bec33d8d3d1515 0x216c40f88690836)) (q (w 0x1f72195c32b10c2 0x1f4220dc1bd0576 0xff4599432b8656 0x179c27785c50772) (w 0x253c33989930bca 0x354442d47dd8cf2 0x23dc4c5495990d2 0x1f743ac832f0576))) (q (q (w 0x1cd412289590bf6 0x217441a886319be 0x21a4185824310ce 0x256640f885b128e) (w 0xcbc55b82751315 0x25642c188610caa 0x251c43488070616 0x357232ac81f10b6)) (q (w 0x19c433986631326 0x9a44c5495989fa 0x26644ac832f156e 0x218c27e8c95079e) (w 0x195442289d10b0a 0x251c43488070616 0x1956195881f10b6 0x21a440f830b0fd9)))) (q (q (q (w 0xad40db8c9692b3 0x1454545c0c5056e 0x91c12285f90d0a 0x21741e98cdf0e6a) (w 0x218c40f87b710be 0x23c6034b118486 0x1d6458889d1156e 0xcbc69f82bb1316)) (q (w 0x219c43189590d8e 0x251c434830b0656 0x21624acc81f10b6 0x12f426185511296) (w 0x16942f285e30822 0x19cc33189e51326 0xc2c42d81950ce2 0x334c4328869103e))) (q (q (w 0x353c4c5494b90ce 0x252c1978d3f0576 0x219c4ac858310c2 0x216c4a388690616) (w 0x1f444038655103e 0x1cd412287dc8cab 0x217441a8cdf167e 0x194c121886710d2)) (q (w 0x1cd6431885b103e 0x274427e89bb1259 0xaec545898a8fbb 0x17ec1978ab70eb2) (w 0x1f7459f873504ee 0x219c434885f10c6 0x207c32a86530656 0x91c1ff473590b6)))))))) (q (q (q (q (q (q (q (w 0x1a2434185f90d32 0x171410a85730926 0x179c27784ed0b8e 0x253c339899313e2) (w 0x35546a8832f0cf2 0x1cd42c1858510c2 0x21a43db885d106a 0x1954329832b10ce)) (q (w 0x355a195c85b103e 0xcac40f886904ee 0x1562195c6550fa2 0x194c19588630fda) (w 0x219c40f885b0caa 0x1b822acc8630c6e 0x124c26184d113ca 0x1f244f88671091e))) (q (q (w 0x217441a8577065e 0x207c32a8653032a 0x21944338cd310b6 0x1f420cac8690656) (w 0x1de42c18861191e 0x140c0ca83030636 0x195419585590a96 0x24ea0cac81f10d2)) (q (w 0x318c171432b84b2 0x159425d455998ce 0x18de08385e88aef 0x15b2329c63116e1) (w 0x16aa32ac57b0742 0xe8c2b644198832 0x155425446e18af6 0x26cc64445558bce)))) (q (q (q (w 0x12c11f47359326 0x1f460d7892a8eb3 0x19fa3eec0b90bd1 0x9c223800906e2) (w 0x13b427785e50776 0x4bc096814b0292 0x187c315894f0e26 0x1354177866b0cc6)) (q (w 0x2d62013c3130202 0x3ca1ddc10b0986 0xa6c3f6c0f71426 0x18ec2f8485f852a) (w 0x218e64f891e8c77 0x251e33886631481 0xfb24a5c6651481 0x170c2d349598742))) (q (q (w 0x262e365819f09ee 0x17c24ddcd0b0f2d 0x42c39a4a138fba 0x314415a4a8b8986) (w 0x42c4bb8a8a956f 0x2c460fc856c9517 0x2cfe10f82290ad9 0xbb25a2c40b1941)) (q (w 0x10403f49c99392 0x22fc48d82ee80ff 0xcc433886230cc6 0x7a458f491b8216) (w 0x176421f85ca963f 0x2a409f45cb8baa 0xa3c14a82b2968f 0x2df60db8c2496e3))))) (q (q (q (q (w 0x2e463c285bf0f11 0x318e452858510a5 0x98a644c2c50edd 0x130c43b46518ca2) (w 0x17742eb4c8f915e 0xc922eec703065e 0x325e17e83010442 0x43e2f78619021d)) (q (w 0x17be19a833908d5 0x6bc30cc23f003d 0x194264fc2430096 0x91c19946518326) (w 0x2c5a669c2c11943 0x179256dc0bd15b6 0xc6c3bb4cdf8986 0x22a40fe87e299e7))) (q (q (w 0x4a44e047e38b0a 0x260c61a41299386 0x34ee0d789089a73 0xd4c24283f7155d) (w 0x34f64ee85e486a7 0x211a6a5c38f0045 0x13b427884c307f2 0x354626188d29a9f)) (q (w 0x7dc6a9c24b0479 0x287c597874e9aab 0x287c5298752965f 0x342c05b874a94a7) (w 0x16143b14d5788ba 0x8fa6aec7571ab7 0x35861278d5f836e 0xf026b1c08f01f1)))) (q (q (q (w 0x183a1e0c717098a 0x1622060c0c10bda 0x224c0d6460f92fe 0x1d14162872c8e2f) (w 0x1d1c26187369acb 0x329665287a89acf 0x35a626984cf0d11 0x174a6b5c5851079)) (q (w 0x1fba6b6c50b0a0e 0x2cd26b7c859017a 0x2cd62f085e50772 0x306a03fc25500fd) (w 0x13543c242558cfa 0x35ce14981ac9ae3 0x8ba6bac40900fd 0x42c3f2422f8606))) (q (q (w 0x35e6021813c9aef 0x2ae26c80ab0279 0x33826bdc6a31835 0x1c926bec2d904d2) (w 0x17626bfc17702fe 0x31226c0c2c5090e 0x340a6c1c31f063a 0x1e1a6c2c777063a)) (q (w 0xb1442a4c899912 0xb146684d878fd6 0x130c4394bd797ae 0x8ac09e4d899152) (w 0x197c16b43218642 0x104e209867e85af 0x12aa32fc1610ee5 0x6b21cdc1090736)))))) (q (q (q (q (q (w 0x112424e4d8b843e 0x206448f87a8893b 0x363e0b08ab89b1b 0x1d4a1e0c1610781) (w 0x1d2a6c8c16d02ce 0x1d226c9c16d02fa 0x1daa6cac16702c2 0x36566ca874b02e2)) (q (w 0x365e3ab849510a9 0x205a6ccc86f0359 0x12543914d9b892a 0x13bc6cb83f90e8a) (w 0x12544574d9d89da 0x366c3a84d9f8ed2 0x368626a87869b37 0x368e3bb84d510ad))) (q (q (w 0x13c427684c31961 0x36742618d9e9b4b 0x36866d088ae9b4f 0x22fa6d2cda71b49) (w 0x353a6d3c05d12fe 0x36946b3887918e6 0x363443c4d4f9b3a 0x206408588789acf)) (q (w 0x36761e484dc9b1b 0x12826d2c38d0941 0x35c44564da98696 0x214c1fc87429ae3) (w 0x36b61b0847a9b57 0x11dc23e837f0941 0x31d663a88089b5f 0x1dea6d8c1031011)))) (q (q (q (w 0x2b4a6d9cab9117e 0xa846ab4db5863a 0x2c961328b249aaf 0x217a68ec2771a39) (w 0x1424599485f8346 0x2e5e13b8b969667 0x9a329c5090ca5 0x64c501402782c2)) (q (w 0x64e27e85b282c3 0x3262501c1771531 0x8940d64a99868e 0x1ad42ff82ee9933) (w 0x26cc37a85529b6f 0x1e0408288708aa7 0x201c243880a9b73 0x25964b2877c900f))) (q (q (w 0x228a06cc00101b1 0x227a6ddc8a90b06 0x2122452c8a50b06 0x215a6dec87f0b0e) (w 0x13545c84dbf8b0e 0x23fa6e0c5e70bc6 0x2e9a2b1c23d0ac6 0x21a26e1c5e7097a)) (q (w 0x13b2434c887090e 0x160c4084dc58986 0x160c3c14dc79026 0x160c4394dc98f02) (w 0x2c2c4054dcb90e2 0x5743be4b0b902e 0x373e26188709b9b 0xfb26e8cc710ef9))))) (q (q (q (q (w 0x29b26e9c56d0466 0x198c4ad82ef15a2 0x2b4608082ee94db 0x11fc5a74dd58626) (w 0x333e2658cce969f 0x228a6ebc585109d 0x121c6894dbf9b7e 0x23b26ecc99919a2)) (q (w 0x37762088ddb897a 0x21da6efc807102d 0x6bc4874de1898a 0x37961388cf69bc7) (w 0x33da6f3c08d1909 0x34d400f4de984ea 0x189c28d87109bd7 0x37b606989a88e23))) (q (q (w 0x37be6c88d930f21 0x31926f8c17b0e61 0x7045434b25964a 0x34c54141c184e6) (w 0x27143164a8384e2 0x56415d811118da 0x18b606a8061170e 0x337a567c05b159d)) (q (w 0xae26f9c4c30502 0x16c0c64df5812e 0x37e613882fc9bef 0x12dc20884bd1489) (w 0x37c43a94a458976 0x1d4c06689a89be3 0x11fc2438495032a 0x2840c380f29bf7)))) (q (q (q (w 0x121c23b81949bfb 0x197c3c84dff88fe 0x129c21d8bac8cbf 0x9c4180443b8952) (w 0x1aec3604bad83fa 0x12ac1a8895b07de 0x1b0647f83930da6 0x1b4e0bb816d0ed5)) (q (w 0x5b43ca465f8cbe 0x5b43d04e01903a 0x45c32f4e039052 0x2e662ff8b989c0b) (w 0x1b5654d87110da9 0x176400480311811 0x232449088bf0952 0xc1c182890112b6))) (q (q (w 0x17ec36286bb0d7e 0x1c46169810b09da 0xbcc25585a30a4d 0xfbc0f7839306a2) (w 0x327c1f9823d07da 0x253c19984f10486 0x19ec2ff895b0d9e 0x176438687030e16)) (q (w 0x185c07245a38096 0x13c446c86c50b86 0x17dc026801907fe 0x1a2434c86030c1a) (w 0x14f434186350686 0x22fc00485a30a7e 0x1304169810b1242 0xd3a00cc711097e))))))) (q (q (q (q (q (q (w 0x39627d88d117b2 0xb8a1ffc0cf1359 0x2640db829701da 0x10bc6f48add0572) (w 0x1e8a2d1c0d304ea 0x160c41546038b06 0x6c03e46839052 0x1a6611e801e80fb)) (q (w 0x22725ecc48710c9 0x154c2d785a50a42 0x1aec35e898313ca 0x130c2df841709da) (w 0x302657d8dbb114a 0x3026604848715f5 0x31f2703c01f175a 0x31f66dd88a50986))) (q (q (w 0x382619783031bf1 0x13bc446883d1669 0x229426185bf0aa6 0x19e44c9894f1b76) (w 0x10443418e090ce6 0x11fc247849308ee 0x379415d80d318fa 0x154e00f8bad1c0e)) (q (w 0xc040fe84ff1649 0x154c00f8b2584e6 0x7c5d68dca8aa7 0xb4465045538aa6) (w 0x6442a8863e9943 0x35b416882151392 0x232419785e70d8e 0xc2c33d85ff1326)))) (q (q (q (w 0x1b1435e86bf15b2 0x36ec26184ed0d06 0x20126f2c2a1090e 0x1d5a703c8110b0e) (w 0xc2c6f94e098b0e 0x228c706c5bf1c17 0x38367068dba9c1f 0x23242d7851b0ba5)) (q (w 0x13b435d86bf1306 0x205440c85bf0986 0x2072708c4871022 0x382e42b8a491c16) (w 0x42c4f28a0d0b49 0x384e2768ac70d76 0x12ac27883931609 0x189431189b30d76))) (q (q (w 0x42c360804b123e 0xd442908e13194a 0x12c3604521882e 0x130c6528d670216) (w 0x260c48086bb09da 0xffc29085af0d56 0x384424385871c16 0x154c0ca8417003e)) (q (w 0x2c147078828960b 0x154c0ca8e11090e 0x179c1da855a960b 0x22fc05d891f1652) (w 0x1e94480895b1326 0xffc36286bb0d7a 0x130c185885309da 0x227c3e088ad0b0e))))) (q (q (q (q (w 0x121c7088b05105a 0x7c0ca8c090a96 0xaec368455b8aa6 0x1b462e985d70a2e) (w 0x1aec35f89e51192 0x130c2df84ed160b 0x204440a88191c1f 0x383670686829c27)) (q (w 0x22fc00480310181 0x210c6b38b290e22 0x16fc50688310f8a 0x161c70583ff160a) (w 0x2404069845d0542 0x35b435d895b0d8a 0x30627686bf1192 0x3044148be31145))) (q (q (w 0x384c27686bd1326 0x28a44ac40c181a6 0x12c3b484fb01ca 0x226c44c8d670032) (w 0x176200cc8430f8a 0xbbc16983071796 0x12ac07285a10ed2 0x210c44d83930742)) (q (w 0x17e416885d8960b 0xcc25f1c5c31796 0x1a245f18307048a 0xfb402f874707fa) (w 0x210c3e28899160a 0x1aec27886d107e6 0x26cc37a88c90ce2 0x189431386230cca)))) (q (q (q (w 0xffc652810b0032 0x228c41885871c16 0x12fc26284c10986 0x34c7098e0d0182) (w 0x1b4636e80e48183 0x130c2fd88530eca 0x2294456830b0b0e 0x304416889f1126)) (q (w 0x156c06985011c26 0x166a060c553003e 0x204c303824d0afa 0x366c49a858305b2) (w 0x2ff2303c80f1022 0x1a0c582c4c30b7e 0x15ac6274be39b76 0x1d4c40e82d901ca))) (q (q (w 0x32544ce456b904e 0x15ac5828d9f05b2 0x228a2b5c2bb092a 0x15ac2c38829160a) (w 0x15ae15d850117c6 0x19cc126899316c9 0xc2c16c832f0e2e 0x22b43b289350986)) (q (w 0x12542b5882d1126 0xaec069847f08f6 0x33dc0db866f0c0e 0x11ec21180971bea) (w 0x34c060847f1bfe 0x30600f85530ab6 0x1d442de82d314f5 0x11922adc0c51852)))))) (q (q (q (q (q (w 0x175c28d85bd1596 0x156c15a82bb1616 0x1aec35f89831192 0x168c261819509da) (w 0x2004408881904ea 0x15ae1c988fe8ab7 0x256c48f8b290096 0x1b1435d87911202)) (q (w 0x130c40e84ed07fe 0x181e41488310b0e 0x4346f985b9158d 0x36ec6f28d890616) (w 0x34a2086c59d09fe 0x1b142de867b173e 0x130c18584ed1be6 0x16dc05289328b73))) (q (q (w 0x104406288f70132 0x9d43888ac70ed2 0x16e442187c51132 0xb4c36a40a58216) (w 0x1abe357891e8cdf 0x1b042b6804b0726 0x2674208857d03f2 0x28416c82db0132)) (q (w 0x19bc3b480c511ee 0x1ea408580a513ba 0x4342dc885707fe 0x181c0ca85830b0e) (w 0x3042a9855b04ea 0x16e445140a5803e 0x3042ad8607014a 0x6542438553003e)))) (q (q (q (w 0x29600f80c10b46 0x30612881b70475 0x4361338b7d0359 0x3dc07c81870045) (w 0x6dc21983470892 0x28408682b10132 0x1d6c062834113ba 0xc2c3e482bb05a6)) (q (w 0x21bc41088790b7e 0x65424388751012 0x29400f8dcb192a 0xad2219c5010aa6) (w 0x21bc3e482bb021a 0x21e4185887501a6 0x31ca086c8211012 0x3254423810d0da2))) (q (q (w 0x10cc00f8dcb0b0e 0x294438886f0a02 0x23dc3ad410d8aa6 0x1192219c2bb05a6) (w 0x16dc2ec84110a36 0x19d42de89831192 0x10cc19789710ce2 0x121c43c830b04ea)) (q (w 0x20244388821032a 0x10cc2d1801e8867 0x2962a980a5021a 0x4363418bad0f95) (w 0x9c404888ef0f91 0xc0c08684b5114a 0x2292086c0a51bf2 0x43425e83410b7e))))) (q (q (q (q (w 0x4366dd8df90606 0x434219cbad003d 0x11262df8340821b 0x2bea2a9c8a51b76) (w 0x121c23f80a51bda 0x1d92086c433021a 0x65203ec74300fa 0x156e23f84871bda)) (q (w 0x12dc2b884bd14a9 0x20741d286078ace 0x16fc41486830b0e 0x14044168dfb1062) (w 0x1b4604b8b1c8cdf 0x1f2425e82bb096a 0x371c18585530dab 0x1cba2a9cdbb114a))) (q (q (w 0x1b54224493587f2 0x181c1d28e070616 0xa046e146078b7e 0x159c25b8571097a) (w 0xc2c2c38853074a 0x14043038815113e 0x37d2140c66f0aa6 0x12ec2b782370122)) (q (w 0x161c42b83a517fe 0x154c14088a31136 0x43400f866f0a02 0x436052855b014a) (w 0xa061bf838301f1 0x4342a9c4310969 0x11544994607814a 0x19be13a8af50b6e)))) (q (q (q (w 0x213a36ac2431755 0x274252ac51b07be 0x53452a85a308d2 0xe9415a8129015e) (w 0x115427f85d31266 0x19bc2db85bb0b7a 0x24044c188c904ea 0x13b436286bb0d7e)) (q (w 0x156c05284bb097a 0x375c44e466f814a 0x7c218866e93a3 0x296052810d0c0e) (w 0x33da086ca2907d5 0x372c63e8c090576 0x37fa303c0a50126 0x181c337c08d012a))) (q (q (w 0x13543b94607814a 0x27144fc4a559062 0x371c3418dc90b7e 0x48c08c88a51b76) (w 0x181e05286070ab6 0x15bc23e83e90479 0x24b404680951a4a 0x31fa541ca8303fa)) (q (w 0x370443c4acb882e 0xe4c2b883030952 0x7f42b7856911ce 0x1af44ad8993003e) (w 0x45c63684ed0d76 0x2d4a57ac50101fe 0x7f411e86230096 0x1e5c00f82430436))))))))) (q (q (q (q (q (q (q (q (w 0x21743bc811d161e 0x207c43287b7106a 0x121c2498859022e 0x181c5418af510d2) (w 0x112210dc0a50a02 0x48c10d47b7890e 0x29cc5c5421b814a 0x2b643638aa70dd2)) (q (w 0x20b444888ad0f0a 0x105c33d85ff1326 0x13b456386c50d7a 0x2b2c418485998da) (w 0x824493485d905a 0xcbc17782f105a2 0x171c362867b0bfe 0x37cc27684490a16))) (q (q (w 0x29ce56c830b0986 0x119402589050d55 0x105c70585210d82 0x228c45687a90b0e) (w 0x2164088885d14e6 0x14860ca80ff1c22 0x16fc18588ef12e1 0x208443a88791012)) (q (w 0x24c15085210d83 0x1486052821b011a 0x20a44168e0f1061 0xa845398e1290b3) (w 0x13041838bca90bb 0x1c4469f85d70bb2 0x188c3b488c90ce2 0x6b400c82d90c4e)))) (q (q (q (w 0x1ea415d81b7024e 0x18b415a82b9024a 0x22b440c801f192a 0x228c44d87c51086) (w 0x3fc42c885d1132 0xf4c04986070a02 0x254046852114ae 0x23436080a50436)) (q (w 0x19bc10d80a50126 0xc4c2244019814a 0x20c43b98a55024b 0x27e2290c801105a) (w 0x376c1a0462d8636 0x1dc42c389c50eee 0xbc2316c62d0f02 0x9c2ff89270412))) (q (q (w 0x1e9440a86c505a2 0x2c54501883f0f82 0x171c2df831b187a 0x18b6316850b1722) (w 0x12f40f788e509d9 0x215c1d288ed0ade 0x228c40c8587138a 0x47c08c85210c5a)) (q (w 0x156c28080ff012a 0xa84303821b0032 0x161c4284019814a 0x1e8210dc9d10b06) (w 0xa041b345218c06 0x24c0468ab68503 0x156e27f8019014a 0x180e04980950b75))))) (q (q (q (q (w 0x166a303c3e5074d 0x9342be88d907e6 0x6dc1a38ce70a92 0x16f415d82991266) (w 0x16dc15a82b91bfe 0x24c04680950c06 0x29400c855b003e 0x5fc0be87228033)) (q (w 0x156e0ad87d8814b 0x166a316c92f09b9 0xfbc0728563185e 0x39602f84090806) (w 0x209c3418587103a 0x380c6f7892504a6 0x158e00c801f0ab6 0x1e7c29080e51381))) (q (q (w 0x94c6f7856302da 0x642ad801f124a 0x1dcc0ba873081cb 0x55c02d81759afe) (w 0x156e0ad808d0222 0x11022b1c01d06cd 0x7e440e844180be 0x19be62786830b0e)) (q (w 0x31244e0805f1ae9 0x6dc16c866f02da 0x24c04682b9056a 0x37bc492865f1c06) (w 0x640ad80e50ab6 0x5b44134019803e 0x643f040e58f3e 0x19be2c388a08ab7)))) (q (q (q (w 0x156c1ff88550032 0x160c45346c18032 0x19be33788548e23 0x1f66332830b1515) (w 0x2ec242cc58710a9 0x217643388ff082e 0x1c4244dc0d317ed 0x12c42e48e5975a)) (q (w 0x42c31586b31242 0x73c24489ce90bb 0x179c1978ac7042a 0xc2c2618bab050a) (w 0x22bc3d3810b02da 0x205c42e86790e3a 0xa84433841711ca 0x20bc36087a71142))) (q (q (w 0x6443b88ab0ab6 0xcbc57e82ee90bb 0x13b24e7c6790cd6 0x1acc4a784a7169e) (w 0x22bc18584c3139e 0x34c47288170216 0x1e9c0b688a110ba 0x21dc2ad882f0d82)) (q (w 0x6445088590032 0xcbc15d88f690b3 0x1f642dc867313ee 0x168c40b88af0616) (w 0x5b443b8859164a 0x6441786c10f4e 0x2884605455b8ab6 0x16e613989228b47)))))) (q (q (q (q (q (w 0x8fc12081e11895 0x21660698c028d83 0x17aa42ec42d1475 0x1bdc52048e58822) (w 0x274607f8a408def 0x2b024ddcd571375 0x5cc39149f9815e 0x29ce0658ace8e47)) (q (w 0x1c960b781790e49 0x1d22541c0d117bd 0x10c448e47238e46 0xc6c2df89f09597) (w 0x2bf62de89f095eb 0x1f9a391c7250e45 0x42c253472594a6 0x2c2e0298746960b))) (q (q (w 0x3672587c30b0bf5 0x38044244b1d9532 0x22040b6882a964b 0x1e640b6882096a7) (w 0x1e8e5a987a296cb 0x1dcc3a9815d0f21 0x2df60b2874882bb 0x2e7e08283131a61)) (q (w 0x2ec6415817d0ec5 0x2ea25e5c2c91799 0x2c445c4be38cf6 0xd1c26e4bfd9a46) (w 0x5e439c4c03868a 0x20aa052c0a50eba 0x161c41441798b0a 0x5e60bc881c9813)))) (q (q (q (w 0x30be4398585108d 0x1f6463ec6731751 0x232a6abc8491b0e 0x22043a087d90c4a) (w 0x21aa6bac10b0b0a 0xb1463e4d9d96ca 0x22043fc88a70fb2 0x288a63ecd570b0a)) (q (w 0x6f415d823b03de 0x7c10d8c7d1a6a 0x18b2511c10b0616 0x18b659884fd079a) (w 0x11542ff89770b6d 0x179c26e871f0896 0x25de25e8571079a 0x232e1fc89551195))) (q (q (w 0x21c24aacc091039 0x2c12598c8470b0e 0x21223edc10b0fb6 0x2eac6ba86730fb2) (w 0x7c511824304a6 0x2c942c28b529447 0x288e09481791446 0x25dc0f783c50ad9)) (q (w 0x112c18587db09ba 0x18b438a89550822 0x12f4094810b1446 0x21c226eca831806) (w 0x16142c388730c5a 0x22a226ec4dd108e 0x228a38ac8570b0a 0x215c38a862d0b0e))))) (q (q (q (q (w 0x319226ec4dd0fb7 0xaaa439c1ab0a1a 0x2a2a4bbc2c70362 0x2d4e3128a8b8cca) (w 0x288a5bec15f16f9 0x128431684df0c72 0x30bc26e8c03089e 0x1f645764a238c5a)) (q (w 0x18e43ca8b250fb3 0x2bb625e8849103a 0x302622786390941 0x36f44e08e030fb1) (w 0x2bb460489550b0e 0x113c250847f097a 0x137460184df1662 0x96417644dd9446))) (q (q (w 0x5b45628b288fb3 0x137626e87da9447 0x1e6a3edcbb11101 0x197c411877d02be) (w 0x21242c28880958b 0x25ee4bd814895db 0x2ec605080c701e9 0x208a601c2cd0be1)) (q (w 0x223a604c0a51be2 0x29b263ec84d0b0a 0x5bc3b54a6d820a 0x2ecc3d44d578e96) (w 0x5745be8d569767 0x2df6679885682bb 0x204a679c2bb1a69 0x312a6abc8050b0a)))) (q (q (q (w 0x1f4c6ab426d84da 0x137c098813709ba 0x312e26e8d568263 0x9b617f826d05f9) (w 0x45c136831f1b09 0x166a6bac1270a8a 0xc7c2c08d0304a2 0x35d408b87d3063a)) (q (w 0x160663e84df163a 0xccc0a682451425 0x24044c9828519a6 0x42436286bd0cf6) (w 0xfe402988cb09de 0x229c3a087f9058a 0x16146b587bf111a 0x5e40948aed0b02))) (q (q (w 0x4c46258c0d097a 0x1d0606982b88b03 0x284e13988cb837a 0x312c50985810e29) (w 0xbd421785b68b03 0x16144744a139656 0x1ae45098d8511d3 0x1f4c18f831d024e)) (q (w 0x312c2c08253022e 0x394689458189be 0xc7c35c8a13035a 0x94c08b87d3063a) (w 0x312c6068581124a 0x7c61784df0262 0x4c608b8bba81cb 0x86a2c0c11313d5))))))) (q (q (q (q (q (q (w 0x18b470340e581ca 0xcba26ec4dd01ca 0x4cc5b7462d9a8a 0x3940fe84df0fae) (w 0x1b7a072c01f09ba 0x5b43d341338d86 0x90c4ba44dd910a 0x54c6fb81588d87)) (q (w 0x27ae52488548dbf 0x284e42a8585114d 0x1ba66678a2b0dd1 0x28ae1778a2b0f55) (w 0x29261ee83d51625 0x1aec0a583d909dd 0x12a435a895b1202 0x9645004a499492))) (q (q (w 0x6f460382b90576 0x342c4dd878c9403 0x2c4e2658b9e9377 0x2502537ca6f003d) (w 0x4146984b1d82c6 0x2f7e0638bde973f 0x2042625c97f08d5 0x129a63ec7810626)) (q (w 0x8ea667c6251366 0x22fc687495d92ba 0x14c0a64cd38292 0x343e1cf89689a17) (w 0x21d26a2cacf003d 0x3440ab4d6b8986 0x247c45b8ba89aeb 0x370615d8dea9b0b)))) (q (q (q (w 0x8ec62c81f90a05 0x22dc0a54dd78496 0x13ba605c1011816 0x52a6edc3f50982) (w 0x10e433f4de58202 0x1116222867e8873 0x75a33fc42d1581 0x75e0dd854505b6)) (q (w 0x1e126f8c2bb1405 0x5b43d28177129a 0x1e943b280c302b6 0x3f24a6c16d02fa) (w 0x25344164df79166 0x3d44598082929b 0x380608588749bf7 0x55a1e5c3cb0ad9))) (q (q (w 0x25344414e0b811a 0x383616c8716929b 0x92707c1fd147d 0xf0c303438d871a) (w 0x189c32c8d188c0f 0xe141bf8a969c23 0xe160e4867c86ff 0x129254bc48d105d)) (q (w 0x1744104e138986 0x385e1388cf49c2b 0x27b24f1c9e307e1 0x208a70cc1230122) (w 0x34d470dc82f0032 0x387e00c882e9c3b 0x208a710c1fd1231 0x26cc2524e238986))))) (q (q (q (q (w 0x6f429c4e258d4a 0x38a62ca85329c4f 0x7a715cc4b029d 0x40456d4e2d84a2) (w 0x8ec00f4e2f84ba 0x38ce20b84aa9c63 0x7a37bc6f70b51 0xe5c00f4e3583fa)) (q (w 0x38e6030801e9c6f 0x2c5a3c5c78b0359 0x26fc00f4e3b92c2 0x38fe0de801e9c7b) (w 0x7a720c9ad003d 0x94c00f4e438482 0x1d4c05b87e69c8b 0x86410782f09c8f))) (q (q (w 0x1c9659787249c93 0x17e2725c6b7003d 0x42c3574e4d848a 0x393e20b84a68d5f) (w 0x7a728c919003d 0x334c4044e53947a 0x274c5fe4cd39b66 0x36ce41187f10eba)) (q (w 0x11862b383c308c1 0x34625fec16517f9 0x7f43164e5592e6 0x2c841be85309caf) (w 0x39666c3881c9643 0x7d2525c2c91495 0xecc348c39d0d22 0x2c14255820b006e)))) (q (q (q (w 0x17fc35982f305de 0x42c2d586fb0df2 0xece0fc8d528417 0x7a6a9cc07003d) (w 0xe9425d4e5b9cae 0x231e463814a9cbb 0x397e021840b0105 0x17ca730c1c30475)) (q (w 0x1314254427d84fa 0x2ce60e98b389cc7 0x1f421bec37d06c5 0x7641f747d184b2) (w 0x179c2a784a883b3 0x8f408e80629ccb 0xc7c18e81ac9ccf 0x33fc2e885a89cd3))) (q (q (w 0x1ad432e80bd186a 0x105c35882e112fa 0x120424286889cd7 0x39be0478b689cdb) (w 0x168a738c48909e1 0x41473145a38612 0x8441438a049cc7 0xccc07081d10006)) (q (w 0x300a0e8c14d01c6 0xcc41978245048e 0xfec1fe899a8423 0x28160af86ec850f) (w 0xcba0e8c1d1065d 0xc2c69848b99172 0x16bc20b8e249807 0x22a426587829a63)))))) (q (q (q (q (q (w 0x205c16288009c4b 0x20bc0af87869ce7 0x1e944a685889ceb 0x36444114e778ff6) (w 0x39e65b4801e9b23 0xef43294e7b9102 0x39ee2c18e7a9cfb 0x19944c988c305d9)) (q (w 0x39fe1288b2a9187 0x3a06234897919fd 0x25cc5d44e83816e 0x10dc20e4e8599fe) (w 0x2f4a21bc46908d6 0xf7c2344e878746 0x3a2e47588649d13 0x22aa746c305033d))) (q (q (w 0x2f47454e8f858a 0x7d2745c893015e 0x61c64e4e918c82 0x22d61d288b4993b) (w 0x3a4e16180b11399 0x276a74ac0611ced 0x4ea74bc2c302ca 0xb646cc4e99822e)) (q (w 0x99415a4d9985b6 0x12f462b4e9b85b2 0x2f462585889d3b 0x12dc50e84ba9d3f) (w 0x3a8612681ac943b 0x99613280c10476 0x1e6c6c8c1651b21 0x337a751cdef0eba)))) (q (q (q (w 0x207a4abc33112ae 0x3a964168e159c2a 0x1e6a1e5c3c30795 0x30dc4114ea7994a) (w 0x3aa60fe8568986f 0x20643c48de50f51 0x76c4fe81ac9d57 0x3abe4c6801e9d5b)) (q (w 0x11a2758c1bd18b1 0x3ad62448eb3816e 0x382e0308e0b1291 0xfba6a8cd511031) (w 0x337a1e1c3f10786 0xbbc582cb050b42 0x189433289b31326 0x3ade261891f0216))) (q (q (w 0x339c3bb831f0261 0x207415d82db1406 0x3aee71f8b9c9d73 0x215c1398c651d72) (w 0x212442a8845090e 0x3af416c8eba9d7b 0x3aee42a88490032 0x34ac5cac3511729)) (q (w 0x19c42de89231306 0xc7469f89711a06 0x640988303063e 0x280c3bb817d04e6) (w 0x121c75d875705a6 0x215c42a8849108a 0x10ac6514845903a 0x17ec25e84c3108e))))) (q (q (q (q (w 0x280c3bb81310606 0x248e40e849505a6 0xae475c852f1839 0x35f467080cd18ca) (w 0x211400c89230eae 0x9cc424885710aa 0xcbc39a8672908b 0x47470288771b42)) (q (w 0x347418f830301fe 0x13fc673899f175a 0x338c16c82db0382 0x9cc47b80c50576) (w 0x1e1a491c8af105e 0x38142de8da113e6 0x1bc45cb811d022e 0xaec671898d09fa))) (q (q (w 0x20bc13988f7018a 0x121c4918b97915e 0x11fc56e819513ee 0xb8c62b8b96983b) (w 0x6ec15d85bd0532 0xad4636865f1a56 0x45c08e80950572 0x6ee139808d0246)) (q (w 0xaec3a98d931861 0xffc5ce80c51852 0xc0c13981bd131a 0x13f454e4c319776) (w 0x1bc61398c310de2 0xd8421780d308f9 0x1bc45cb8766953b 0x1d9a378cc1d0376)))) (q (q (q (w 0x1bc637880191246 0x27745628afd1a55 0xc0c0308123012a 0x267c51e8b69063e) (w 0x13fc0ed81ad0576 0xae415a81c11d36 0x3141398873156e 0x1bc43ae88871046)) (q (w 0x7040628eae8383 0x70613986f10eba 0x16f4181816512e1 0x33c6148de70f36) (w 0x9cc54e898d13ee 0x1bc644282d301ae 0x1562491c08d1cf5 0x2adc15a84ff03fa))) (q (q (w 0x7c378887f1246 0x70441180d704e6 0x34a475682b88ab3 0x25c42de86f19852) (w 0x2a245dd82210606 0x21cc24a82d30376 0x1bc2491c17d04e6 0x2eec544822104e6)) (q (w 0x37cc48588768de3 0x1bc44cfc5bd0d72 0x21cc0dd8bbb0606 0x5f449188af04e6) (w 0x33c6f78df29247 0x116448580991042 0xa742e786b9089a 0x2eec37883030b7a)))))))) (q (q (q (q (q (q (q (w 0x27dc49188310376 0x35c1398873153a 0x267a0ddc5590382 0x254378444d8606) (w 0x37c415a46f19a56 0x11340988de70f0e 0x2b744fb413184e6 0x21cc378813108fe)) (q (w 0x640be88af04e6 0x35c2ac81bb1c3e 0x13b2098c8450382 0x379c0ac41bb890e) (w 0x9ce2888c988383 0x11363558901029d 0x36422acc4111a71 0x95c0eb46f181ae))) (q (q (w 0x95e0b28e9283af 0x302a31fc1910c7d 0x141c59c484582be 0x248e0308cc090e7) (w 0x104a21cc3390871 0x142c21d44138672 0x267e0fe8c3e8877 0x27a24fdc22d13f5)) (q (w 0x121c62b49e9822a 0x28d651a878c95fb 0xcbc59cc9510375 0x24aa5cbc7910f36) (w 0x327c68c4c0b92e6 0x1d661218758983b 0x315a618c11f17ed 0x4143be4c3f8592)))) (q (q (q (w 0x33066828db09933 0x1dc2585cb0b0f51 0x12f426a84b712c6 0x37343ae49638946) (w 0x28bc6e24d1d9b2a 0xc2c5a98920945f 0x56c09f815c9243 0x1d6c05887ee82bb)) (q (w 0x1da433687fe96a7 0x4fa694c887115e 0xb4c40b43218642 0x355400f4d398ea2) (w 0x211c08588049a7f 0x17f43354d558f2a 0x16ea6bec2f30bfb 0x20ba6c8c42f04ee))) (q (q (w 0x28d43d344dd89ba 0x36c673987e49b2b 0x2ea26e6c4510b9d 0xaec1954df1858a) (w 0xd92195c1ef0e82 0x31c6fe4a4f949e 0x39ce4688bb09bfb 0x38c273dc4c310ad)) (q (w 0x31c04c4e938ac2 0x3ab60e1823e9d37 0x27143b8831b1031 0x39ee73d88469d73) (w 0x2382750c2511d41 0x2e0c41048e18616 0x194a75dc4bd0986 0x2a7470f4ebd8432))))) (q (q (q (q (w 0x321c00f4ebf8e4a 0x15ba761c3a11d83 0x26b2139c56704e6 0xeaa762c01f01a2) (w 0x121c41743ab8946 0xfc41a884691d8f 0x13bc35d89830756 0x56c00f80610986)) (q (w 0xaaa1d5c81f015e 0x1c9426c8ca31bc6 0x33c3f38bed031a 0x19744c184670822) (w 0x3b1c27886c50d76 0x3b1440f83ab1042 0x2bc51484090802 0x1841f98827135a))) (q (q (w 0xeae0ad854b003e 0x328e08a84d90969 0x122475a89911879 0xe5c1a88a71103e) (w 0x1840ad88310756 0xeac65187728757 0x208c3a9882b023e 0xd7452143ab884e)) (q (w 0xeac535834f0d06 0x2fb472e83ff0fce 0x184413811f1292 0xeac0308c228757) (w 0xffe12c898c8757 0xbcc185825d1159 0x9440f64a4385e2 0x33b445641ed8372)))) (q (q (q (w 0x1fdc05e87a094e3 0x208c0b987388f43 0x12d20b9c1750efa 0x5d62158477011a) (w 0x13b427883f71835 0xcc104863e9847 0x1e9a651c2ef05da 0x84a676c74b05a6)) (q (w 0x80c486421386e2 0x92c1278c488407 0xbd463380f2849f 0x270a6f1c08f0112) (w 0x6e42904ec580be 0x2da4762824f047e 0x2b1400d8de3022e 0x33547624de382b6))) (q (q (w 0x76c6fb813e9d8b 0x1e7c11f81170142 0x3b14127801b0102 0x3a8c0ad8ac51bc6) (w 0x93e1de84d683b7 0x2b4a0edc1a303b5 0x311c0ed8ac51b06 0x76e56281db1b06)) (q (w 0x2b9226bc0a11d31 0x2b4e13a842f153a 0x1ba2572c0cd1aa5 0x105c0ff46e984ba) (w 0x354e754801e988f 0x3ee07d829701e9 0xa5e0818d0d0ee1 0x2022686cbe5003d)))))) (q (q (q (q (q (w 0x52214bcd05052e 0x243c00f4ccf999e 0x20bc69187669a0b 0x35de6bb87ee9a47) (w 0x360e3d3848d0e95 0x236a6f1c2d30ee5 0x189c4be846907ae 0x13b246dc6230d76)) (q (w 0xcc419784ef0426 0x188c30e86710d76 0x1d126fbc3090c4a 0x1d2274cc88502fe) (w 0x2344c64de39bc6 0x13f43014ec584ea 0xc245108a049d93 0x108424c84769443))) (q (q (w 0x29e44d18af29d97 0x294c5b34af38842 0x1d4a529c767105e 0x2d9e3a4875d02ee) (w 0x344a0b7c16f0ef9 0x1e6a689c295045a 0x15b2766c7f115b6 0xd3a767c3a50b1e)) (q (w 0x20021bfcbc306fe 0xaac69dc04b1a76 0x240432e8937117e 0x3b4e6e288309da3) (w 0x20bc24a8ed10d8a 0x1f9c05886f10e4a 0xb40874ed18ea6 0x5241558cff0016)))) (q (q (q (w 0x1c34480865d126e 0x20c42df8c3d0bae 0x1bc424a87b11036 0x33fc69d410f8162) (w 0x240432e89370556 0x1b1408746f18162 0x1f9c4178ed10de2 0x1112087c7530e4a)) (q (w 0x43c00f46f186ea 0x12641d0810c821f 0x34ee6d6836111a2 0x53429382a50bb1) (w 0x1afc48086cf1192 0x13b429d86c50d76 0x2994492859b0f22 0x13d400f8bc91ba6))) (q (q (w 0xd440258ebb0dba 0x4341f688310fce 0xe84200882f1c3e 0x11fc46884990af6) (w 0x20744138d3b1052 0x149e35382f0854b 0x24b2353c0c3159d 0x3a840bc823b0a5e)) (q (w 0xc0404b826b08fa 0x26b41808cb9104e 0x5e2367c4a3003e 0x1b3c00f89ad03fa) (w 0x10c408f8e5c8d9f 0x16c00f4cb9903a 0x12b454a89d49a77 0x13f42a9c553150a))))) (q (q (q (q (w 0x32e41e9811f12aa 0x32e672e8954950b 0x14544aa4dd38232 0x14542188dd29d77) (w 0x14542188cb89ba7 0x208c0dd882e9da3 0x2b146f286230d76 0x200475d88ed097a)) (q (w 0x1dcc76884310246 0x2a143c8804b1ba6 0x6e464a8c4e9ba7 0x16ec62c80650526) (w 0x10c47648e5d0326 0x11746e9882909fa 0x3b245fb4293950a 0x209c27e8c05011e))) (q (q (w 0x32e26e9c293103e 0x374c149881f0856 0x20c418983409973 0x23b456284bd1046) (w 0x2a4452b85bd08fe 0x24c04688010b6e 0x32e408c87730246 0xa4c40f842b150a)) (q (w 0x2d2400f42939ba6 0x208c336882e950b 0x189c46485bd0ea6 0x2084400810b029e) (w 0x2a143c8804b0526 0x23c06985b70fce 0x10bc05780d1018e 0x11fc76988229973)))) (q (q (q (w 0x3aee23b81631ba7 0x1cc4768c05f003d 0x53c31186bb1d76 0x42c2178a570096) (w 0x1d4c40082931042 0x16dc22c84a0829f 0x2c43f382750132 0xd6c23b8753029e)) (q (w 0x10bc65c8a5708fa 0x53c1528822829f 0x32e452b83d308ee 0x32e452b8a6f085e) (w 0x374a0a7ca85085e 0x24940a586230d76 0x11dc030805f0f22 0x25404680ff18f2))) (q (q (w 0xa4c410804b029e 0x39fc734414f803e 0x25543e58be503fa 0x2b5449242a5904e) (w 0x352a22cc15b02e6 0x32bc4104a6f83d6 0x52445f804b01fe 0x2a1605e88270b12)) (q (w 0xd3a2d4c5bf0b51 0x12c256acbe7194e 0x10ac2078bf30792 0x2e942b64bf39a2e) (w 0x10941d28bcf1cba 0x9646be4ba58d06 0x16dc07f84bd03de 0x397447684590ada))))))) (q (q (q (q (q (w 0x1a0c14983a5179e 0x208c1f98ba51002 0x23c0ac4459884a 0x159407f879114f2) (w 0x256c11e8ac31652 0x121c20f86bb003e 0xeea5d2c3930986 0x2bc06887911d46)) (q (w 0x208c239847d0932 0x208c5d2881f0842 0x19745de85b6974b 0x5ec27986c50b7a) (w 0x1d4c75f81af1a22 0x7c27d84c3047e 0x386c21088210fce 0xd841f3850108b2))) (q (q (w 0x208c2c6859907e6 0x209c5148831105e 0x387a22cc4090e62 0x12c3f3823f037a) (w 0x1b144808ab5162e 0x2ef6417848709e2 0x1a0c7078a851001 0x1624025823f0386)) (q (w 0x1b144808e1f0fce 0x2a16417848709e2 0xe4c32285750ab9 0x17c429883f109ea) (w 0xd4440e85e90bda 0x13402782bf058e 0x162468c8aaf1a16 0x6f40f787e7017a)))) (q (q (q (w 0x209411f823d035e 0x240441887b11036 0x1aec36d86c50cba 0x17b628a848709e2) (w 0x1f9c4de83e706f9 0x11742f6804b0b12 0x121c27886c51202 0x2a1440e437d87e6)) (q (w 0x24941be88290b0e 0x164c2cc83f30f22 0xdf6398882f1046 0xd9c6158ba51d49) (w 0x121c22e8159015e 0x20041d588211046 0x15ac56145ed9466 0x208434185ed01fe))) (q (q (w 0x209c51484050756 0x256c4c1845d1062 0x20bc24384f10d76 0x1842cc882307e6) (w 0x18e43a9456b92aa 0x1cc4411817302f6 0x34d453a880082f7 0x96415d88211556)) (q (w 0x169c46c8411082e 0x13f441685bf0b4a 0x13c435d89e502f2 0x117459084f5090e) (w 0x15944f145ed87e6 0x29d6030852f1502 0x2bc41686031359 0x14c41a88aaf0b5e))))) (q (w 0x265c410823f14ea 0x260c2f683ab00c2 0xfcc24384f10d76 0xdf40bd856b8ad6) (w 0x20bc41185930b32 0x37d9062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741068806),(8,846849518089030855946956030024),(12,126456119107681),(15,174),(19,2535548817783202240660741470543901),(28,703177750375228977241928114187),(29,2028404384167864260245419238465542),(35,66498447071048940483936400),(40,673463562802440916150167601159),(44,23576488605834182997917702),(46,12618090910408166268950),(62,4908858160339018662918310913572880),(63,7674624745370176069774),(78,58654213782778251633642296189116481565),(82,83572547919905),(83,1282437145588709876344517400990511179273355296),(85,66196547657538609962229900),(96,100617059385513),(108,163425616602537183590800769030),(111,12215115830),(114,1094496220117393614),(125,7969808679346279465096),(134,1026937277166207174),(135,71031107201812666079772703),(146,2535600816706162261670368614023197),(148,133604488495134),(152,133603213631566),(153,2990435),(167,8966176092193540923456),(174,66497856766229733121884193),(176,2028404386284037923462673126735878),(183,702614322790277145),(185,10470162465),(186,1094495670428696791),(188,15705161792),(189,87420838608929),(201,1099011915513651410),(202,1753174),(207,14905419600110310195234),(218,1324114368224616454),(221,12987052816778924843040),(223,1040455772025569454),(224,846779544954421390),(226,8634121175972521050284),(232,239478555724302879372056982676053456799775627191435274),(234,16617053857906804222971016431100248073),(235,1040432130579177617),(236,7674777888649905578151),(237,6899870500373311791134),(242,128104850071694),(246,8560329682881969725576),(250,1342130966025822218),(255,4464634531228745654297),(257,73450877464594764998754476),(261,2332739577330310856690096788619295),(264,7870367244415686452791706793541649),(265,25942769225122153660669548427196984680334556897306),(269,15705358542),(270,128452353101016640017219596),(279,8707655931444491026493),(284,792729752825061391),(295,2211030263823540322784191168659484),(298,20771215915288153484462613428554760226),(299,2398324453952106733582),(303,1666430276136091730),(304,1378164161762459699),(305,1378164162030895155),(306,68915671624574580175487142),(310,73450656103665879947215002),(313,1058470170803470504),(318,282280554353321082217820389410),(320,69521130730622216419066004),(321,819708462857895969),(322,114859759342597481028821024),(323,117269494288329120636485649),(324,517249969341432039186687935647780430217282),(328,846779546430947477),(329,1094503916765306944),(331,8043618172539943247899),(335,14564114486),(338,8670897558981602132032),(343,12416606375),(357,11806208973589042167833),(359,1324114368224616471),(363,2434136759790973803798492227059736),(367,12416630936),(368,3449203),(400,66497783078335928956305556),(401,1044962122311000233),(404,12987052816778589241376),(405,35726755085634031725437986752489283615),(415,127008023109787),(416,37783211944482009621430304),(417,14794739153262386675778),(425,3579060206902842753046),(428,12027736546106405347334),(446,941348539052253248),(447,8670996655769617293516),(448,1058466322915647630),(450,1012672734756945604285275889698),(451,127007620407462),(454,119308287148169),(458,1819510327235371014),(459,936862535235526815),(460,1292566082363932698),(461,12765628834200420605963),(462,12175328513094859710474),(469,986402129592967232),(473,1058442131310518414),(477,309514329630138465305336471574),(480,29319808829440772280672285),(481,113813212414094),(485,129206643695786),(487,127008761045161),(497,119861063303371),(511,1040432130981806131),(513,1058459725644046478),(521,2332724718724998253256490438705158),(524,916177787546131378791089078322),(525,1040432130981044275),(526,1522279352254496851),(527,12987070831177367224400),(537,129205167120538),(539,103375628089504463476801558),(540,247616118444883924500302872582),(541,57491484122092335728539755907505143818),(544,113811198918801),(546,2028471240184721324206693374050310),(548,309521584070576447957808676896),(550,1544751716363321358),(556,8375790198296879358016),(557,1697892797673570336),(560,8707921672962785812686),(561,1855551773738893404),(566,8412692696942356586638),(570,8412683686993852940441),(577,117657945710681),(590,119311374639304),(591,36573843362462369485094944),(604,990912328840593562),(619,6936818032816577257612),(622,10604183585),(623,14832844956),(624,36574286084320138514137113),(627,93696068076206599713513494),(628,133605428519069),(633,299616551934913576221182001177),(635,194620672491619),(636,123617129618052973334986786),(637,14430150809),(639,15705358563),(640,16242229475),(641,16242262243),(655,113808983597127),(656,128658296782878),(659,37783211921946417352228890),(662,128106460790951),(672,1621353597059530792),(676,128108541313192),(681,133605831172250),(682,7708172341677700124820318760296474),(684,15237960912789815353375),(685,1035947773344825441),(689,8486466153638326837385),(693,315816766154158192337048686055885791297568),(699,8670992152169519866010),(700,1639370194860736556),(703,1040450275071565960),(704,968376734893449369),(708,10551929453568162258958),(712,29319845736440270149992480),(721,19647221500734295620403217),(724,916113412467674390415538610231),(727,12618090910408166268998),(732,8966158060200966676649),(740,4427745561524495106099),(741,931043344219167655751412285492),(743,16443408564),(750,8357145076113027251948350610014240),(756,1751936541212622854),(757,13651153631026661179442),(759,188022327369750),(760,14315123789751604543522),(761,282280554242613596177798856738),(762,1823994135250550790),(763,1842008533760032774),(764,15089887040847405711394),(765,4464548965583463874585),(766,1418687215110324256),(767,3547451),(768,37782916774058281973399612),(769,16309305499),(771,119860794843279),(772,3481873),(775,12654858277971051143182),(777,3449113),(778,3514649),(779,3547417),(780,11812520078),(781,87971601817753),(782,3416349),(783,3514653),(784,3547421),(785,3383583),(789,3514655),(790,11806758473767282212896),(791,30225064172449968842620944),(792,14647165183078376472610),(793,14794739135668052885538),(794,14499591248083033849922),(795,117570471193471488694116358),(796,10671595673),(797,10884029392041627942946),(799,32040223802813787805122570),(801,3350827),(802,215511393419342),(803,127008090284239),(805,3186995),(806,7859258829188887683222),(808,34456821090472030252384262),(809,32947139636544433371283490),(810,129206509478058),(812,3449143),(814,3547447),(815,86871888371745),(817,3383611),(818,3416379),(822,13872496542762679066649),(823,15436726392),(829,3547457),(830,123617277192009961460531234),(831,1040451924875927702),(832,222108463185998),(833,15705358400),(834,224307486441550),(835,14942313105852063088706),(836,15052993570294320398402),(837,3187015),(839,3187019),(840,32039412254177978139107338),(841,3383631),(842,3481935),(844,11812552846),(845,3187027),(847,3318099),(849,123615100291544634567647238),(851,96217938993297),(852,3514711),(854,2842945),(855,27506087995559712257204238),(857,3514715),(859,1044962122311065775),(860,16443482301),(864,68915671633582329186009230),(865,53497365842395795596451862),(867,11806479223652350337056),(868,3579064710499651502097),(871,64986662602726898727084096),(872,14161477815),(873,711654509541597217),(874,11806713413031996907552),(876,29319808829438023770046493),(877,3383659),(878,129207784562893),(879,6457076583911337951382),(880,129207314784426),(882,122408203798455938494070850),(883,129207314800733),(884,37783396492986988307603485),(885,1418702609883955260),(886,11806208973589243494429),(887,2454431560583041301546289728946210),(888,16617236411973846406574649498386112518),(889,13688047119174080364604),(890,3416435),(891,287236849089221411937397956634),(894,297140974714950986839901093940),(896,127008023109721),(899,1040450275608510671),(900,10201276503),(903,36574286156395326617550880),(904,15704457319),(906,15705161852),(907,1089970077414260850),(912,963220717485135060304172531784),(913,702645114417717281),(914,12215058489),(917,96218408689806),(922,1032515441575152628765896966170),(928,118209782366374),(940,96218407903247),(965,8670996634326321660046),(974,5829855740962542395422),(976,8486322015906839584791),(977,128653464518689),(981,14020088512500852293692),(987,309521584070576447957741568032),(995,8670987648019868508330),(996,309521584070535900715876286496),(999,846813858651681905616595124311),(1000,11437787561850562945079),(1001,133603280773274),(1003,133603280773277),(1004,1414228693312036906),(1005,128653061865505),(1006,117570471175457090184601610),(1009,102815813828687),(1014,55616786528941771532173456),(1027,963872582959571002),(1058,19647221500728248306376718),(1068,1035948325248549047),(1070,120960977658043),(1071,6973684499365963677840),(1073,708154901664426648692720926751),(1076,117656066662489),(1081,31738066224962816346259490),(1101,8966144560948835704986),(1106,133056612319346),(1112,1094495120471548102),(1113,125359158403281),(1114,1058466322848489614),(1115,2629919),(1116,19647258430245742634549270),(1117,126454038577241),(1118,11437373169657520209951),(1119,10551947470165694996502),(1120,1445724207648178236),(1121,126035128903319903525101618),(1122,29319698112935438443741216),(1123,19647110820264355939172366),(1124,3449209),(1125,1040449723704950959),(1126,837722313356206107),(1127,1094503917638443206),(1128,1026940026482163865),(1129,284755528881373903497283764246),(1130,3088737),(1131,1414215499172503594),(1132,36574286124865180886564896),(1133,710606902247952746125117874198),(1134,2892063),(1135,3088695),(1136,37782916774043986778521632),(1137,2892091),(1138,13651540942794041221170),(1139,12617998506),(1140,1053941280395296847),(1141,8523422700980246069390),(1142,1058466873409683663),(1143,100617260548153),(1144,1094495670428688586),(1145,1044962121573064870),(1146,8412692695292820635790),(1147,133603012305049),(1148,8966158066798841749654),(1149,87971601817742),(1150,309521584070549424160954171448),(1151,1035945575932575886),(1152,3547423),(1153,120960977617053),(1154,15975290227836303171598),(1155,129758144512043),(1156,1058448728514674830),(1157,133605428519099),(1158,1094478076094898346),(1159,1053944579131490446),(1160,86441553801713007995387935),(1161,10738720910),(1162,133603280773279),(1163,100616455323807),(1164,1035927981598785678),(1165,3732416480631746550397719739105311),(1166,120960977617055),(1167,10551947470165694996494),(1168,601676641603635984366515249166),(1169,70730646931632093517963423),(1170,10604380193),(1171,34458075451054643992690728),(1172,968374535870169230),(1173,11437526296992653131814),(1174,8670987648019868377263),(1175,133605831188693),(1176,11806479192865622130736),(1177,16443408569),(1178,6862837367098044964922),(1179,10551974489564368805902),(1180,2629947),(1181,309514328670813196232205615135),(1182,7490080713748104462364),(1183,19647258394216945615552526),(1184,26599578080260235488075790),(1185,37781330205425513064038426),(1186,11806208971389683367961),(1187,11843327642267988451354),(1188,932341340871843994),(1189,15385102504420222361626),(1190,16241279009),(1191,3514721),(1192,2892097),(1193,1445708812874547232),(1194,15436726336),(1195,309520072249192106574746091552),(1196,1058460275534569614),(1197,3383643),(1198,8597218666330316988586),(1199,2842939),(1200,2580767),(1201,66196141946244982651985978),(1202,386275075653531635507761176635),(1203,29319845686888028321480733),(1204,1040449725382910154),(1205,87420771762254),(1206,3383607),(1207,36574286156372784414244886),(1208,36574286084320138514333728),(1209,2629943),(1210,19647073926779507122053142),(1211,11437526317883373985814),(1212,2810167),(1213,16926990787607296603275286),(1214,3449175),(1215,2810143),(1216,1292581477405999126),(1217,3383639),(1218,127008761258150),(1219,2547999),(1220,10588822941716789379103),(1221,549957784193497929607120731413282958934050),(1222,1040432131183337622),(1223,117659958714422),(1224,2892119),(1225,3416445),(1226,12214599737),(1227,932341891634380959),(1228,963869287847886934),(1229,14315123807345938333762),(1230,98967590600828),(1231,1058470169796796589),(1232,109962371203209),(1233,133605831155925),(1234,102815075917977),(1235,29319845722916825407553568),(1236,120411020517526),(1237,1062978718233223343),(1238,932341340804694166),(1239,1094504467595583658),(1240,120410952958111),(1241,3416411),(1242,2842967),(1243,1094503917571162290),(1244,127006881996969),(1245,963870386419859479),(1246,1044962120432017583),(1247,1040432130981970062),(1248,126457662914590),(1249,128656686170142),(1250,85766269542459),(1251,8929061886975671803965),(1252,52174511276858908223245567086349860904),(1253,1053928081825734717),(1254,19647110820264355939139598),(1255,1059731987518848873676346228762),(1256,11585253399457786454071),(1257,981870487116439579),(1258,133605831114962),(1259,102816686727318),(1260,103366643851418),(1261,16926990841650492131713038),(1262,14631010397),(1263,747680009636225049),(1264,129206173802669),(1265,1053962173465280654),(1266,3383667),(1267,3039553),(1268,986375740105891990),(1269,133054732345422),(1270,1053962723422486682),(1271,8080642281020750913695),(1272,37783211921949166198521888),(1273,37783211921949165929889821),(1274,3039543),(1275,14362542169),(1276,1040449725517127703),(1277,130307833036989),(1278,102816753819802),(1279,37783396497499936803749944),(1280,4685689757393953241241532473016346),(1281,4612122915974116999197),(1282,11806208973589243486237),(1283,1693481561117065272),(1284,13872496542212319518776),(1285,87421510336535),(1286,86869271273502),(1287,1400686012351053880),(1288,35063091961344202671177750),(1289,15705161848),(1290,128649974456375),(1291,828762947891413043),(1292,4464580488031405129753),(1293,128655344148651),(1294,986400482137440410),(1295,83567246254135),(1296,19647221536763092773609498),(1297,240188176272918688670088126495),(1298,57128423418805974448898184),(1299,990912328639144095),(1300,125358554357967),(1301,309521584070553912365539541018),(1302,14020088509751603503133),(1303,309521583664748077786442694688),(1304,96216797241383),(1305,1058448728581857422),(1306,819742001720664094),(1307,120410953302203),(1308,1053962723153674399),(1309,120960977617083),(1310,103915594293390),(1311,96218677321870),(1312,11585073225236054728730),(1313,94909605356646480700850202),(1314,542278793642921171429886263318),(1315,1693488158186602552),(1316,29319845736435318991872026),(1317,13873000948669119651865),(1318,1040455769877454919),(1319,69520835582717038609899686),(1320,1396207697464320022),(1321,11806600820294681067575),(1322,85768417288256),(1323,1035946125889749142),(1324,972895730905194646),(1325,134702590918808),(1326,1094495120404332698),(1327,12214255646),(1328,702630265642000443),(1329,8412710711340798935190),(1330,936862535503962271),(1331,118211393175753),(1332,118211594494102),(1333,120410617782426),(1334,1022612225890252600466699935773),(1335,15637545097),(1336,1089990967061004381),(1337,968370137823649937),(1339,12416557208),(1340,133605831123122),(1341,13872496542762007986201),(1342,102815746965555),(1343,1089954680358510679),(1344,932356186829086879),(1345,133605160050847),(1347,1094477526070509718),(1348,1094477526070542490),(1349,1032515439619671655611281924127),(1350,119311374598343),(1351,29319808829436374502596625),(1352,1094495120471548054),(1353,8296213655892576140887563882840074),(1354,1094498968963555482),(1355,48934106431513),(1356,117112015798416),(1357,10551929440923711389721),(1358,1094501717474140343),(1359,133056142303399),(1360,27808651491856696322809878),(1361,309504657042854804172140847118),(1362,16926990841650492131688462),(1363,11806479192865420607517),(1364,986391685037965471),(1366,109412682498185),(1367,29319698144468883111936022),(1368,134702725243050),(1369,1292586425275514912),(1370,29319698112917294823981070),(1371,1094498966547349654),(1372,10551803340134145040406),(1373,113808983597131),(1374,916177787583101432530488442964),(1375,68916704768358342830153928),(1376,1040449725517127830),(1377,12765709902292852490266),(1378,10604478497),(1379,29319845736440270149648410),(1380,1801502529151467603),(1381,133605428519071),(1382,128656686366774),(1383,788217356233130129),(1384,11584825526706189361181),(1385,1094503366741582007),(1386,8966176092744169758924),(1387,70730683825120790760251596),(1388,309514329630174497402702397472),(1389,26296202859679909463449626),(1390,133605160050871),(1391,26599578134303431016497166),(1392,29319698112917294823981078),(1393,26599578080272879938953242),(1394,1040449723772100761),(1395,127008761110697),(1396,12987052816778052313120),(1397,1711502556964552764),(1398,15705161824),(1399,113812742193227),(1400,127000640020519),(1401,133605831139541),(1402,309521584070553915114117136413),(1403,1589839395724034140),(1404,126456051654710),(1405,128658297241686),(1406,36574286124867380379582496),(1407,87421510402081),(1408,1026942225639629000),(1409,16443408573),(1410,517286689366230118061172669833153459150879),(1411,1589839395187032124),(1412,299616249518986732073845473305),(1413,711647914283884559),(1414,940939013525403965817992208413),(1415,37783396411922745173434393),(1416,1062978718233125037),(1417,4612095886679368613917),(1418,4612122915974116933661),(1419,10551929453568162258970),(1420,2515308503280075497729613917339700),(1421,1589819052812550166),(1422,26599578080259685329543182),(1423,1040455771153162409),(1424,8560329705974331482318),(1425,12618009843415447429145),(1426,113260301500449),(1427,36573216146123571549315086),(1428,12765561280205473407007),(1429,1040428282691272873),(1430,3579060207452397232153),(1431,100065759207481),(1432,126458468614234),(1433,32947139672586426409041964),(1434,63140865388218089759925032312006836290),(1435,1765468785135386664),(1436,11843354684208932642848),(1437,13651113095330674655303),(1438,8117553796209854595130),(1439,129206173704365),(1440,118761685926043),(1441,32947139645564276338409478),(1442,125358554357905),(1443,66497856869815823421882521),(1444,1094503914618085530),(1445,120410079993883),(1446,10552235715936553009183),(1447,118207567044691),(1448,3039579),(1449,8043600154838469697559),(1450,29319845722916825407553565),(1451,12986944727638820380743),(1452,29319845686869884500394006),(1453,113652309244507546731610184),(1454,1044962121573015718),(1455,972895731106177177),(1456,1094503917571203273),(1457,6715330998190666883126),(1458,981871586695659553),(1459,85772107784216),(1460,1058448728716075162),(1461,118761685827735),(1462,14497276102),(1463,133603213525146),(1464,103916131229862),(1465,127008761372873),(1466,824258249557745814),(1467,1094504467595583690),(1468,846853145309220565352855535686),(1469,8966176092744169717970),(1470,927827290380312637),(1471,7748434238013682426006),(1472,1094503917571096746),(1473,129207382008015),(1474,16376553698),(1475,932346290217803935),(1476,126457663111222),(1477,14020088505352482938909),(1478,309521584070535900715809177632),(1479,129207784661197),(1480,1089956879851757596),(1481,777500098112323837167787278395),(1482,1540347084392824919),(1483,391225625814816265119904038942),(1484,130872714015405558066536474),(1485,133605361270971),(1486,1094477526137757862),(1487,27808651491857247890653213),(1488,1026942225773822109),(1489,37782916796570231252451357),(1491,14765744330),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,1058448729051619482),(1495,102816619479190),(1496,7969961801733878521992),(1497,711654507394080798),(1498,113813011112134),(1499,10551785325185745502233),(1500,8412701700842472407194),(1501,1094478076094898330),(1502,3570137398576105097157670577889306),(1503,932332544577454225),(1504,1044962122311327951),(1505,1058466323519676623),(1506,120960977592525),(1507,1058470170803519662),(1508,1058459725644292241),(1509,571996609764109550677863374870),(1510,571996609764109550677930729494),(1511,1103511116020621519),(1512,1058472916629209118),(1513,8412701696994047139994),(1514,102816485294234),(1515,6715425585332478287929),(1516,8929187968523784953945),(1517,13651153631026661310546),(1518,1058460275534569670),(1519,133605160050841),(1520,564566249888407863631789228186),(1521,15975443353523980795936),(1522,1058449279075868826),(1523,1094503917571219669),(1524,455609692782968003228951773320),(1525,13872514559911175979096),(1526,120407194804366),(1527,96218878656654),(1528,124807925784691),(1529,8966104026352763650192),(1530,69823878784448976383066262),(1531,8966144560948835467414),(1532,19647258443765338347929626),(1533,103915862720668),(1534,2398346975798534291481),(1535,8412701699742960402574),(1536,8634058125027579388063),(1537,309512818472836928721450778650),(1538,1094498968963571890),(1539,1040432681274695830),(1540,10201727009),(1541,11843354666614263267366),(1542,118210050654367),(1543,1040455773166624934),(1544,544759813427198308464242081834),(1545,129204025663563),(1546,11437499272096421175334),(1547,125908511481958),(1548,128107534688406),(1549,123315045737123898500644930),(1550,93694961005834405492809743),(1551,7933054830278253674646),(1552,121510465020054),(1553,8276094665860160089353458796740640),(1554,12349530278),(1555,725166961449500688),(1556,16376553623),(1558,11585118260682304167978),(1559,128657491869786),(1560,8966144560948835508374),(1561,129207784546474),(1562,12617969311018801094687),(1563,85770296361021),(1564,134156727582907),(1565,7600896314770914394139),(1566,12987070831177165439005),(1567,299616551934913580619228512281),(1568,26296202859679909463449614),(1569,1346612574749278214),(1570,986391134678106271),(1571,36574286205931623916429337),(1572,810742502202261534),(1573,1292580927314640918),(1574,6899893027719043416128),(1575,98967590600768),(1576,133605830893746),(1577,102815008759950),(1578,64987511270063823201181838),(1579,36574286124867380446691360),(1580,1040455773099507878),(1581,70730646931632093518160014),(1582,127007083249801),(1583,1094503917571063974),(1584,1094503917638443174),(1585,133056612122738),(1586,133605830852786),(1587,101716571013289),(1588,127008760971335),(1589,842269349196808334),(1590,119857237205085),(1591,87421577068602),(1592,702645111263797276),(1593,981868288160776281),(1594,981886983817895994),(1595,118208238706845),(1596,1094501167718318230),(1597,6899906538516784529551),(1598,8486340029207381065789),(1599,37782510941183411468107802),(1600,648584323549241423),(1601,120406858768467),(1602,103366643630231),(1603,1058470170803527855),(1604,819740898450939932),(1605,1040457423172321486),(1606,127008962691278),(1607,119854821285981),(1608,120410080772283),(1609,115459191160925),(1610,129207784300717),(1611,842272098311438490),(1612,702614324535320603),(1613,1053944579802652841),(1614,65289410557456870878118033),(1615,3288653839),(1616,11806461178465904492561),(1617,6368939089060312379133258705018920),(1618,981871586695684126),(1619,1094503917571219657),(1620,109412682432649),(1621,1103511113872875695),(1622,73450914556265487358607560),(1623,8670996655768945770638),(1624,927820696397815889),(1625,7600761199081552486428),(1626,119860794867915),(1627,129207985979598),(1629,100616052662429),(1630,133602945056918),(1631,133602945056927),(1632,8043618171432042995739),(1633,4219253764885110406635521900691482),(1634,702614872478982169),(1635,1040432130981437511),(1636,96218006151313),(1637,936862535235526801),(1638,824246703410593945),(1639,27808651527870649867649046),(1640,98967590600824),(1641,86446239720617418101612566),(1642,129205234262191),(1643,7600851288121161269392),(1644,1058442681200779430),(1645,130307833028780),(1646,62871780364736984255660168),(1647,14020088509750865256508),(1648,968375087236792473),(1649,1094498966815842487),(1650,1089970077414260853),(1651,124806650757288),(1652,8412557571359201657000),(1653,981870489063325789),(1654,711652308370792478),(1655,819723859510845494),(1656,1099011914909573335),(1657,127005875363897),(1658,102816283967639),(1659,118209849516210),(1660,1040432681274720431),(1661,69823878640316744065187990),(1662,8523364137141049614495),(1663,11437499272096421175318),(1664,8375664084311025746090),(1665,927840490828922958),(1666,128655344058510),(1667,3039519),(1668,96768767647783),(1669,10551893412126692392977),(1670,129205234262170),(1671,8523382168583667310797),(1673,1067457027952148576),(1674,1035926881885814886),(1676,11437373169657520111647),(1677,10551803352778528759833),(1678,711654513232322591),(1679,1094494020557021362),(1680,1062977069301235857),(1681,11806600820292197998623),(1682,129207784317098),(1683,94911671576630870917136428),(1684,1693453525650997364),(1685,1099011913835569335),(1686,14497276083),(1687,96218677239953),(1688,34760011924706101771714630),(1689,1058448728716075159),(1690,127005942538415),(1691,932341340871843990),(1692,837753097937174585),(1693,10671497359),(1694,14020507366508322521148),(1695,102815948218510),(1696,122408351372412926619615298),(1697,1058472918575931567),(1698,87421443293329),(1699,11806758473767282147360),(1700,1414224295198343194),(1702,788217906391629969),(1703,106393515834328600525152288),(1704,3772812941808055165758188019777558),(1705,129758144512187),(1706,8043708259925788049435),(1707,128656686399546),(1708,2535548817784198423396313034997766),(1709,128653061644312),(1710,128656686120984),(1711,824255500577480846),(1712,824254950418817166),(1713,7969822200590522024072),(1714,819734301381173264),(1715,86446239720618523787264014),(1716,123314123386407213708361757),(1717,8929205985121317691485),(1718,206716307021912),(1719,8043744286519219970071),(1720,1089956879381831773),(1721,1103507265045233832),(1722,118208238706830),(1723,8043618185727237677083),(1724,66498483964537087903039633),(1725,170157800778040553344717702170278820536326),(1727,702640713217089569),(1728,113643491624268673533354039),(1729,711652309981650974),(1730,309512515282083774287235506190),(1731,927841584031473721),(1732,1053962166686457949),(1733,1026919682966642856),(1734,981886981669904411),(1735,10551974491763392094230),(1736,133605831139515),(1737,711652310518341665),(1738,100066161795102),(1739,927825092632322126),(1740,8043613682685285965914),(1741,837753100084912186),(1742,119857371365409),(1743,83571206004825),(1744,85769960824925),(1745,927827291655610446),(1746,119311239938185),(1747,284753715345052498618726211606),(1748,119310770569368),(1749,8929151952371149709393),(1750,1040450275608486038),(1751,968390482211307670),(1752,102266795671609),(1753,539796869009287016404792639519),(1754,12550840477),(1755,1562782060006227994),(1756,8486484144393913065499),(1757,15705358460),(1758,15436726368),(1759,15436726396),(1760,15503646777),(1761,14020511895396717264956),(1762,12987070831177367224352),(1763,128658297012282),(1764,128658296766492),(1765,128658297274458),(1766,16443449524),(1767,8486484127351483146333),(1768,85772108242972),(1770,11585118260681968443421),(1771,599232802376341099175820443793),(1772,963869287847886937),(1773,12986944727088460570656),(1774,1058466322847604819),(1775,117660227149882),(1776,981850695974756381),(1777,702645112874147868),(1778,10551803340134145040398),(1779,12617998487),(1780,133605092688055),(1781,15503655095),(1782,120411020517559),(1783,86871619936289),(1784,96718677800160054364004384),(1785,37783211944481459865616416),(1786,116010759012502),(1787,390660774542806199975480254115423709274138),(1788,103366643867802),(1789,37887480728195765903539943364824760456),(1790,7932928700348474990728),(1791,945838393240854617),(1792,8929205979070312210459),(1793,1035914782559707169),(1794,842260002139545633),(1795,126457663143994),(1796,113259899052056),(1797,113811198836895),(1798,73146838206245638688153714),(1799,1058448728514699406),(1800,10588822942266880737311),(1801,12765709902292852555850),(1802,103371201321300479883870230),(1803,102816619511959),(1804,1053962723153895575),(1806,101167352111168),(1807,126456118911040),(1808,8671005645374336917646),(1809,68725718605888),(1810,1053928081825964123),(1811,1040455772025577647),(1812,127008761061542),(1813,26297162157915291007500302),(1814,1450153),(1815,284752505349182113926925770781),(1816,11812552870),(1817,12765664862997775466522),(1818,15772115115),(1819,114363102445727),(1820,13892837519),(1821,11621840609843316252698),(1822,127005875323022),(1823,15503646887),(1824,113810125045910),(1825,11409866894),(1826,1450129),(1827,819738700904136727),(1828,1414190210337841178),(1829,127558852821175),(1830,1012665177679242374300435759121),(1831,12765664863547799822362),(1832,126456052400270),(1833,12684992654),(1834,11843201539279130247199),(1835,96722736381154319414001696),(1836,113261912113209),(1837,11806974655895244832800),(1838,1058466323049865370),(1839,7563957791726800871560),(1840,8486322025807343861928),(1841,12765583798203610259485),(1842,940939006552453628518105317402),(1843,62266579585166722964086928),(1844,1026924631440031901),(1845,859166961513258265664530341919),(1846,123314123386405015691821122),(1847,1058448728514576535),(1848,12986944724889504055321),(1849,68916704736807853516595336),(1850,85769960300575),(1851,86447125146319662665621518),(1852,129205167079578),(1853,981897974974750798),(1854,32947139713105627036581922),(1855,127005338452137),(1856,284752808613717738307371589654),(1857,284752808613717738307371589657),(1858,309519768837001462063827255318),(1859,71032804604058107328569498),(1860,12617969311018599497743),(1861,599232802117798418224710410263),(1862,1000285777286429109445917474850),(1863,1089933786348986423),(1864,1819512526527094794),(1865,1067482319538225318),(1866,5801368372192018433410412634103822),(1867,2398324455051618361358),(1868,79172890796065),(1869,7933045805483725889684),(1870,66797616168244988608970784),(1871,26297162157928485549760526),(1872,125356406612143),(1873,10604445729),(1874,103372086783084842277404694),(1875,119857371389982),(1876,1062978719843836079),(1877,86445059002895917297958926),(1878,8486322025807343845518),(1879,127005875388566),(1880,8523413693231168676015),(1881,12617969311017995788313),(1882,12618009843414642122777),(1883,2535585955985303143781221217329166),(1884,102265050898493),(1886,32947139636549381710479394),(1888,129207784521915),(1889,1058470171139219643),(1890,1094501715326394523),(1891,53332287348800),(1892,133606435250331),(1893,1094492921246458006),(1894,450657930411919904025178538010),(1895,1058466322848293034),(1896,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c2c985990ad5 0x244a2b5c831105e 0xdf402d856b02b6 0x16fc12e8a108ad7) (w 0x13f4519882d1002 0x13d43f380bd02f2 0x6bc4aa8b21037a 0x15ac3c88593047e)) (q (w 0x11742cc8831105e 0x240a2f6c37d0812 0x15b2508c4271742 0x25540bc8537046e) (w 0x16342f68a110c0e 0x15ac56283630b26 0x102422e8827168a 0x20022f6c37d081a))) (q (q (w 0x20840858179054a 0xa9607f88271422 0x20b408782af1ac5 0x2da422b80750476) (w 0x28cc0fe8b49175a 0x109c1d48be1096a 0x4044108801143a 0x103415287730206)) (q (w 0x3fc2058827168a 0x17b42b58791177a 0x1664411837d0812 0x43c41642a587e6) (w 0x23c0698791136e 0x263408742af81a2 0x2b540498791105a 0x298c4d48bf5123a)))) (q (q (q (w 0x208c4138179055e 0x14bc4ef88d886fb 0xabc416847d0b7e 0x32d40bc856716ee) (w 0x108c3a9895506fa 0x208c2c683f309f6 0xa9440f8831105e 0xdf62058827168a)) (q (w 0xdf424a84fb0ea5 0x20bc4118827168a 0x29521bec2a5103e 0xaba1d4c4bd1206) (w 0x1dcc08c8bf5018e 0xc0c66a88010626 0x13bc35e89930bca 0x16fc4aa842d0752))) (q (q (w 0x5e44138bf3105a 0xfcc411882f1062 0x97446587e6855f 0x20b42df85a704b2) (w 0x1aec4aa89e516ee 0x26ac27a84ef1002 0x208465a84610986 0x20bc4188179055e)) (q (w 0x16341be83f31046 0x30a2157c2a5103e 0x116423e847308a2 0x209c514842115e6) (w 0x1f9c15d8e1c86fb 0x1afc464866d11b2 0x208c417849509e2 0x16fc1be882c8753))))) (q (q (q (q (w 0xfcc27d87530752 0x209c5148831105e 0xabe152881f055e 0x35d20bdc17b1249) (w 0x13ec751437d80b6 0x5ec5a2837d0753 0xa9440f82af02b6 0x7a0bdc01f104e)) (q (w 0xeac00f42a58e56 0x105c08584aa855f 0x22042c1887e86fb 0x115e24384648817) (w 0x1b14452867b1cb5 0x116657e81bb0b7e 0x2184450832910fd 0xae40f48ce888c3))) (q (q (w 0x22fa2b5c50f056e 0x8ba2cccba9116e 0x8be199832f0486 0x3972270c48309c1) (w 0x2d9a2f6c091011a 0x56c562817d199a 0x7c03087768c0f 0x2da45fd8be490c3)) (q (w 0x12f425b8c6c9197 0x26ae635801e9207 0x7a4efc5850eed 0x47456246a78d4e) (w 0x19cc13b873494eb 0x29d607f8a75065e 0x32222a9c6030aa5 0x2b12368c2bb0da2)))) (q (q (q (w 0x2bf4542c15b02a6 0x24430187870efa 0x16d42de842f0ef2 0x27743b986d1012e) (w 0x3ae46f94aab8aa6 0x1df45428773090e 0x1e242e78af30ef2 0x16f413b808f04de)) (q (w 0x1dec55585b30b76 0x16ce3c386030aa6 0x2aae3bb85870f01 0x31c61484511b49) (w 0x2c86217847308fa 0xe3623e80c70719 0x2d260ee80190385 0x15ec20180730b35))) (q (q (w 0x8c27d8409069e 0xe0c556854906ca 0xd941c6847286cb 0x16cc7498d2086cb) (w 0xd3c2bd859a871b 0xe3401084fb1452 0x7ac5908383149e 0x10bc1b281e703c6)) (q (w 0x2d242d984ff0efe 0x161c3bb41eb8f0e 0x2c841b089de86cb 0x16cc0f584fd0f06) (w 0x8fc3b641eb8efa 0x9446548536871b 0x1db4395823f14de 0x1dbc07f8ae28807)))))) (q (q (q (q (q (w 0xc9447b82050fa6 0x6840f38e7f06a2 0x1dac24385370346 0x29bc01180211afe) (w 0x17c030877d0ee6 0x1e1c2c2876d0eee 0x13f43c181eb0ef2 0x2182010c4030b66)) (q (w 0x100e01087810b0e 0x1e603c83ef06c9 0x1e401181e30719 0xd9c3c084031226) (w 0x1622010c1eb0042 0x240432e8333183a 0x121c3be40238cf6 0x1de43c385d700f3))) (q (q (w 0x3140f3802483c7 0x1c34011876f0566 0x30a42de8ac503c6 0x1dac0f58779011e) (w 0x1c32012c7730042 0x1de456281e30046 0x8a0f1c76b0ee6 0x79e3b58773158a)) (q (w 0x79c35580791869 0x1dac3c385b70822 0x7ac0f185bd0ef2 0x2a1464981ba83c7) (w 0x196c4a7877d03cf 0x9640498097117a 0x9465e876f03c6 0x1de43c380210ed6)))) (q (q (q (w 0xc0c53a402183d6 0x9613b88e70602 0x277401281fd0ed9 0x1e24271890b0ef6) (w 0x13fc3b98347068a 0x960108c5d0b66 0x90c039817315b1 0xfbc49e855f0b36)) (q (w 0x1e242c38777176a 0x1df424380250ee2 0xe3c1c483830f0e 0x13fc2a587730f02) (w 0x1de40108c5d0b66 0x1845f6402183d6 0x2dc3b587491802 0x24c0f34025817a))) (q (q (w 0x10442de85b71852 0x253c38184670bae 0xaac32d896d0d52 0x1dbc2c28777004a) (w 0x1de424381af037a 0x13f43c1852f03d6 0x1e1c010877d1692 0x2772010c76d0b66)) (q (w 0x1dca012c4bd174e 0xaec6f188f71912 0x3222010c7870042 0x1e1c15d8de311ee) (w 0x31c45ef819480e7 0x78e3c3847f090e 0x79e21788f908f9 0x181c3bc85bd15f9))))) (q (q (q (q (w 0x2440698c291926 0x1cc13a898d1d8a 0x1dcc3be87870032 0x347c07a40738eda) (w 0x24c043809501e6 0x56c0be8a850e92 0x863b9877d0042 0x12f44ee890b1d71)) (q (w 0x16dc2de8c5712e2 0x1df43c381e3012a 0x3d63b980731912 0x7bc0f5c55d0f05) (w 0x12c417d83930aca 0x27742ef83030db6 0x315c4b88703097a 0x16cc27a87870bae))) (q (q (w 0x1cc64487890efa 0xace2db85bd0ee6 0xd9601186ab1869 0x1df43bd89dd158d) (w 0x1dac1b2877886cf 0x1dbc1b381210856 0x3fc3b980731912 0x8407a43658822)) (q (w 0xd9e0f1877c81eb 0x240c1c9856503d5 0x1b6c4a784ed0bb6 0xcbc4b886710cf2) (w 0xc0417e81ef0606 0x1df42d984f50f0e 0x1dcc0398c890f12 0x13b421889dc83d7)))) (q (q (q (w 0x1dc45d48679129e 0x1e243be836703d6 0x843b980731912 0x78c62b41eb81ea) (w 0x7ac2db8c930b7a 0x32243be878701ea 0x3d6010877300e6 0x19ec19782771d71)) (q (w 0x322464984ed0d8a 0x37fc010877300e6 0x1df42d980f50b62 0x8607a80930f0e) (w 0x19ec2ee40f5811e 0xaca0f5c6ab1306 0xc0c75c82fd06ca 0x1de2159c0f50ee6))) (q (q (w 0x27740f5842b08ce 0x104401080af0f12 0xacc4b885bd0b6e 0x1dcc0398c890f0e) (w 0x19e44a784ed01ea 0x32243be82b3065e 0x1d22039c77300e6 0x1df4562817d0186)) (q (w 0x1ca010c0210ee6 0x863be802103c6 0x27c418182fd1d71 0x2e444ee87730da2) (w 0x10b404a87870f12 0x31c6ff8d2d0042 0x1e1c2438c71032a 0x27942f5407388fe))))))) (q (q (q (q (q (q (w 0x3d6742867108be 0x8a039c0730ef9 0x1e1a0f1c76f1912 0x254542407980f2) (w 0x1e40ca80c708ee 0x1ce6e8807308fe 0x22c64b89fd01ed 0x28c64b4079812a)) (q (w 0x1b7a03cc0790132 0x643be408b819e 0xd96049898d0567 0x22e06787870116) (w 0xd9606783650f0d 0x301c15d8b9111b1 0x56c3be80191966 0x2b3c1b289ad02a6))) (q (q (w 0x33c03987870116 0x5ca045c76d0042 0xd963b6815b1992 0x279425a825911c9) (w 0x12f44ee8aa90242 0x315c1818eb90e06 0x1e245c887c90bae 0x843c2877d06ca)) (q (w 0x22c64480730f0e 0x21740ca408b8ee6 0x372411f81bd03c6 0x19ec1998e570486) (w 0x3ae438684bd13ba 0x2e443e485d718ae 0x843c2877d0f12 0x1dac3b980730f0e)))) (q (q (q (w 0x301c15941e38116 0xaec6f18c89018a 0x1db43b9878703c6 0x240c1f4877683c7) (w 0x3fc62b85850a72 0x1e0c2818dc9046e 0x395c316814b0efa 0x3ae4386867b1202)) (q (w 0x1e245c887c90bae 0x1cc3c380210f0a 0x78c025808b0ed6 0xaca010c7730eda) (w 0x3224612876d037a 0x1dcc3c380210576 0x2ea2010c08b158a 0x3fc57f407392a2))) (q (q (w 0x303c2cb81d88117 0xf420ecc3611782 0x142022c3ad008a 0x12545174015802a) (w 0xd8411b89e280a3 0x265c50941e3981e 0xcc44b982ac8567 0x26b40d7815b015e)) (q (w 0xd9650982411292 0x22821b3c0611425 0xd942c187fd137e 0x1e9c12188a706ce) (w 0x7bc3d3882f0566 0xba417580ff0fc2 0x6f445042b3902e 0x18da174c5830476))))) (q (q (q (q (w 0xbae0a68149009e 0x22aa1b2c4871879 0x29fc27843898592 0xe3e19389c8871b) (w 0x6321d6cdad10c9 0x35ac45643d18e56 0x117e198882c8807 0x2f62258c08f19e9)) (q (w 0xb143b28a03018e 0x324c45587fb0bf6 0xc7467c88ad0f0a 0x23404787df13fa) (w 0x1c5c41683030122 0xf3c64287df03ee 0x1f7c2588503114a 0x23c69944b1811a))) (q (q (w 0x12c644187df0962 0x214a2a4c2c90555 0x17ec3b2455d8b0e 0x284427d830b1926) (w 0x20b4455842d1106 0x224c44f8b73069e 0x15722afcb8f115a 0x157640a855f1cba)) (q (w 0x15722cbce8f0ff5 0x1e922aec865085a 0x2bc06785b1829a 0x198c1768259131a) (w 0x7bc19786710c46 0x8fc11d82bb0096 0x1f7c28081bd1a6a 0x2bc06185b08b67)))) (q (q (q (w 0x140c1e787168b63 0x176e3ef81fd03ee 0x140c1e7824d0e2d 0x25846f245dd8fbe) (w 0x135427745df9baa 0x214c1ec88830c0f 0x253c55c8de51d16 0xbc43fd866b0c56)) (q (w 0x8f411f81ef037a 0x404189815b0fbe 0x12403e81c28da3 0x8fc0338bc90812) (w 0x6243ef823d03f2 0x214c45282a11a36 0x18ac368889f0b0e 0x8f40f782f10cd6))) (q (q (w 0x22b418981010fbe 0x1f63d28785102a 0x1c5c197826711dd 0x1f43fd81b7105a) (w 0x18ac3388ab9015e 0x2294335866303f2 0x8f411f81ef05e2 0x404189815b0fbe)) (q (w 0x22b43c287a50da2 0x94c0c4407d902a 0x1b8a03ec07d0fbe 0x190e0fa85790c86) (w 0x834015803d0aa2 0x220a368c12f0bce 0x19c03146db89aa 0x622124c2090492)))))) (q (q (q (q (q (w 0x18c4324824900be 0xcbc104827b039e 0x19c4178882d0662 0x177c31286230cca) (w 0x40403e804b1bca 0x1f7c44887c10f4a 0x20543c2831302b6 0x1b6c456407d915a)) (q (w 0x264c36842498f0a 0xcc4339861d04f7 0x18c60f7823d0486 0x4bc03584ef1105) (w 0x168c335861f129e 0x1f7c189863105e2 0x220c2fd88aa80d7 0x280a318c1850eca))) (q (q (w 0x21941628649890e 0x220c0c680cb1156 0x22940de87fb0f0a 0x4144d68875195e) (w 0x18c43a1806b01fe 0xc4c0ad88930492 0x18445688150f0a 0x243a035c7df00fa)) (q (w 0x3fc0828875195e 0x90c3a181ef0b46 0x1ac11f872b0482 0x1843c288151126) (w 0xaaa035c07d0fbe 0x1b1432e83898712 0x1ac41645a389de 0x117e121845e80d7)))) (q (q (q (w 0x3fc0828caf10e9 0xf434846319126 0xbc4254820d0056 0x187433289b3025e) (w 0x2ccc0ce86fc8057 0xfdc1fa843f092a 0x13bc61e85e50bce 0xf626a86bb0e26)) (q (w 0x135445585fb1059 0x22aa097c7851106 0x4bc3b2419d892a 0xe3e162838e825f) (w 0x198c1c78679154d 0x253c11e81ef1156 0x90c12282470d76 0x1d0c6d5896709de))) (q (q (w 0x13540978185105a 0x56c3ef88911106 0x3aca097c7850626 0x249c651438f891a) (w 0x22442e38ca1058a 0x259c19788ab048a 0x17fc4c985e5105a 0x13bc36286bd0cf6)) (q (w 0x135402d87431b56 0x318c2a58883025e 0x1e14189807d00d6 0x22b40ad88150fbe) (w 0x1f662181f480d7 0x1e92097c2f11c92 0x1f7c02580610296 0xaec69a859683eb))))) (q (q (q (q (w 0x161c338889f065e 0x1f7c18582f10cc6 0x522348c853105a 0x165a36dc1f51d16) (w 0x165e3ef88a5037a 0x224c2cb8119195d 0x8542a786528dc7 0xa1427785e70762)) (q (w 0xcbc0e78ac30986 0x1e141f986068e93 0x21d42cb86e30702 0x7d4197823f0e92) (w 0x1acc4a786710e26 0xbc433586630c56 0x20b44a1830b0486 0x1f7c3e088830d22))) (q (q (w 0x2dc4324597915a 0x1a4616d8e0c8c0f 0x20545b4828f17c9 0x1e1473488148dc7) (w 0x1d2644981030216 0xbf4452826b0bb5 0x1db63ef8cd505fe 0x1f7c0fe85db1149)) (q (w 0x2cac14787168bb7 0x1de63ef81fd16d2 0x1d943fd8691180d 0x1f7c05780b3017a) (w 0x1f862cb88148f03 0x2632430c4871155 0x31dc43248e5851a 0x23e631c818314fe)))) (q (q (q (w 0x8f44cb804b1ced 0x2ea440a49038fbe 0x24f64a687df1cae 0xb143fd8d350031) (w 0x1f7c416893d0576 0x2546162893c9287 0x1fea4b9c9431155 0x12c415d82c113ae)) (q (w 0x28be0de8bae93af 0xfba527c1bd0031 0x3a52296c23f0a5a 0x36aa53ac7df0096) (w 0x2a161e987df04a6 0x2a065408a9f0add 0x19ec41689c70661 0xe9443a8e630d6a))) (q (q (w 0x1841208a810726 0xb94121894d0fbe 0x13544564aad824e 0x214c542882d12ce) (w 0x2d52556c243155a 0x21944e388610492 0x1844df81d9105a 0x2ab42818c63114a)) (q (w 0xb9412187df024e 0x20b430389748493 0x26fc0d787fb03b2 0x318c45280610482) (w 0x90c4a687df0a06 0x2eac3568ac28c0f 0x21d4416894d115a 0x9045408393074a)))))))) (q (q (q (q (q (q (q (w 0x181c12187df00c2 0x9243c286390eca 0x271e4a6859703de 0x19e44a7819d09e1) (w 0x2a1441688ad1756 0x18e43b289c710a6 0x165c0f782490f0a 0x2f924e3c243129a)) (q (w 0x232a540c31d0226 0x1c5c5408aad823a 0x2a063ef8251049a 0x318c57fc11d1359) (w 0x2a063ef84b11502 0x30c50d86070ec9 0x3fc3ef8c63135a 0x181e5408815138e))) (q (q (w 0x21d44168ad91159 0x3fc121894d1cba 0x181c5408815138e 0x19ec4a2882c8c0f) (w 0x214c54284f10d8a 0x1d944328a7f0c0e 0x24406180d10ff6 0x181e121894d019e)) (q (w 0x13bc01480171ab1 0x253c00a806f00e2 0x2eac33b86790c12 0x18e44168765115a) (w 0x2a1412487430f0a 0x214c025823300ee 0x181c4d6815902a6 0x1f7c448883f0f82)))) (q (q (q (w 0x271c07f8243129a 0x219200aca81102a 0x1b42784017871a 0x196c30a894f01c6) (w 0xb0c43282ab14fe 0x33c3fd80d112ea 0x6bc3b2894d015e 0x1f7c00a8061047e)) (q (w 0x26b45df8743105a 0x165a014c7df0222 0x205401487850c62 0x265c0f7894d03fa) (w 0xa600a87df00c2 0x1b63ef84b115fd 0x25b43388ba91159 0x282c41682c30556))) (q (q (w 0x1b440a859701fe 0xa445281bd0ff6 0x1840f7823f035e 0x544a687df132e) (w 0x23e46d540298eca 0x1b64a684ed09de 0x10442168b2310c9 0x12f42618875096a)) (q (w 0x1d9435586c500da 0x1b633d88ad0052 0xb0c036893d1159 0xa46318765105a) (w 0x16cc58f871680db 0x22b44c6830b051a 0x20b411d81f9019e 0x25343ef81bd1a6a))))) (q (q (q (q (w 0x161c44f8c63002a 0x36ac00b407790a6 0x6bc11f805b01a2 0x2bc4b6894f0556) (w 0x1bb436f86710cf2 0x544a687df0586 0x1fec03687850eca 0x5e416802900ee)) (q (w 0x2b0c09786210071 0x198c4ad80b50d8a 0xf45d185a309de 0x1e1443a8a710626) (w 0x36ac088811f115a 0x8ec69781af0e86 0x5c07f859703de 0x20fc3e080770ff6))) (q (q (w 0x1d9400a894d0fbe 0x5e01488530b0a 0x2cac7338e690dbd 0x335451981fd00b6) (w 0x227c00b88150962 0xa44298c630b0e 0x5e00a87df1126 0x37fc014c2c51405)) (q (w 0x25c3fd88ad1156 0x318c4168b69175a 0x5c31c8785135a 0xe608e87df0962) (w 0x25344cb81ef0b2d 0x1f7c00a8039102a 0x188413d401581fe 0xc4c27786c50d7a)))) (q (q (q (w 0x165c08f88ad14e2 0x2b3c3a180151b56 0x25343ef80ff0186 0x205400b86390f0a) (w 0x1ac0a940158072 0xe400b86390186 0x39c2bf4015802a 0x50409d8ba101d2)) (q (w 0x81405082210446 0x404085878510ea 0x224c25888150b2e 0x229400a87a5129a) (w 0x166a00bc1ef18c6 0x21d45d08543080a 0x894111810b0282 0x205410285970442))) (q (q (w 0xe60f7894d1126 0x28401c8e690ed9 0xf3c00a87a51126 0x1f7c63188a50a06) (w 0x219405e8cce8073 0x1f7c43a81e30206 0x140c00a87a5129a 0xd9201ec8a518c6)) (q (w 0x219405e88611636 0x1354455803d0cfe 0x26445687fb0822 0x176c13580a3131a) (w 0x5c00a87a5129a 0x1e143ef8c63114a 0x4042cb40178072 0xe43c28017102a)))))) (q (q (q (q (q (w 0x7bc00a87a5129a 0xe64308aae802f 0x278c00084a31591 0x29d461a800d009a) (w 0x24044c187fb029a 0xd4436286bb1c4e 0x2cb427884350e86 0x1f041f98a290812)) (q (w 0x25343ef8893107e 0x2cc4528c630a06 0x1aaa01ec0150f4a 0x1c943fd8eb50046) (w 0xfbc0de8351105a 0x1e944a687df047e 0x22943b28c63002a 0x14d452587fa8047))) (q (q (w 0x189c1a888c91c4e 0x12c11b814d1282 0x2cc01e88ab0046 0x543d2894d14fe) (w 0x1f7c45287650a06 0x1fec0578bca8047 0x389c23f88ab0cfe 0x21941b0864703c6)) (q (w 0x140c00b87650046 0x5e3ef8c63114a 0x24dc31386590711 0x8e00a87a50162) (w 0x20b201ec4871565 0x13b2035c8c91b02 0x31c23f867f0806 0x1aec03588650c8e)))) (q (q (q (w 0x1fec4a686270c46 0x1ae29d87df037a 0x247c3a488e71029 0x16c4432867f10ea) (w 0x253403581f51cee 0x22ac1e780150f4a 0x1fec01187650a06 0x6f411e804b035e)) (q (w 0x318c45287df0476 0x121c05e89808047 0x14c443283511206 0x543d280231782) (w 0x22ac11d81bd0ff6 0x140c63188a50fbe 0xe200bc0170047 0x32bc42983df07b2))) (q (q (w 0x28cc40a810b10ea 0x2f458b8e770096 0x1e944a687df1126 0xe63fd8017002a) (w 0x2a7c085855f10e9 0x8fc5198b6d102a 0x25340a681490096 0x1f7c28a80150f4a)) (q (w 0x7bc3f0406b802e 0x51c036c23d1466 0x1e944a687df0096 0x10b443a4077802a) (w 0x25c5b440a38216 0x1dc0a580a3102a 0x1f7c03580af08ee 0x5c00a87a5129a))))) (q (q (q (q (w 0x166a035c03910ca 0xf2c11680778a56 0x7f43bc823b1866 0x28e00b87df19aa) (w 0x42c3c28e8710e9 0x126c05188150202 0x52c49b876511a2 0x543d2894d1126)) (q (w 0xe443287fb002e 0x19ec4a1403980d6 0xf6427886c5115a 0x380436d40a3929a) (w 0x39e4a68893195e 0x39c42980a31155 0xe40258a33102a 0x1e943ef806b08fe))) (q (q (w 0xe63fd8017002a 0x5c035c9731159 0xe601c86230ce2 0x28e311867100d5) (w 0x188c2ae87810299 0xc2c43a86710b66 0x165c456810b127a 0x20b400a87a5129a)) (q (w 0x8fc0258d350576 0x7f440a81f903de 0x5c01c81bd0476 0x6445540398fbe) (w 0x29d42ae40e78072 0x19c46c2862310ea 0x1e944a68951058a 0x20543fd88ad002a)))) (q (q (q (w 0x165a074c8ab0096 0x32bc0f788750216 0x25343ef8893047a 0x214c00b80150f4a) (w 0x50601c889f0b0e 0x20540a080e91059 0x227c2c388530a02 0x3a607380170072)) (q (w 0xb1443284c308b1 0xe94455847d10ea 0x321c04b882d07d2 0x3a42588a3316d2) (w 0x1f7c45680e70ff6 0x214c2808017129a 0x5e01c889f0b0e 0x3fc4a680a303e9))) (q (q (w 0x227c2c38853002e 0x1b43ef4039914a 0x229401c806d929a 0x1b6a01cc01701fe) (w 0x24c4c687fb0146 0x3fc4a687df011a 0x543d28039002e 0x22b44308dc481cf)) (q (w 0x165c40a812310ea 0xcfc432802303de 0x1fec36d86230d76 0x1f7c0468093131a) (w 0xe400b80ff129a 0x8e07380150f4a 0x52a01cc3d715c5 0x318c036804b0146))))))) (q (q (q (q (q (q (w 0x253400b80ff0046 0x75200bc0150f4a 0x10f41df821706f2 0x2ad4037807109de) (w 0x188c35d86290c12 0x275c40a40238296 0x1f044568bab04aa 0x20b41998891107e)) (q (w 0xff44a6845f0486 0x5c3ef82530e86 0x28e16888aa80db 0x90c4a6882d0666) (w 0x17442f040e7802e 0x22b4448883f0512 0x1b427680e71d7a 0xccc01183fd07f6))) (q (q (w 0x264c33886bb08be 0x1f040a586250c46 0x1e944a68891107e 0x20b42a58243002a) (w 0x1c5c13c82530e86 0x5c3ef824d04a2 0x3e45a482d48047 0x19843ee89090a2a)) (q (w 0x17c440a86850152 0xc2c33e87850c66 0x20fc3e0831b0632 0x543d287df1122) (w 0x2bc15d82790a96 0xc74473406d8eca 0x4b404d80f681cf 0x25343c2818909aa)))) (q (q (q (w 0x5c3ef8253002a 0x1f7c0fe80e68137 0x10f42e885c881cf 0xbbc2f385e30546) (w 0x26c0738815025e 0x152c41f87c100da 0x9341288717105a 0xaec23f804d009e)) (q (w 0x19cc4c9861d0cc6 0x52406e8765015e 0x14c03586710c46 0x5c3ef82530e86) (w 0x1e944a680230096 0x20b405188ad002a 0x1f0403e859680db 0xa4203ec94d107e))) (q (q (w 0x39c0c480f710be 0x26e00a87df03fa 0x98428a82a11231 0x42fb864f0d0a) (w 0x1f40f7830705de 0x1f0404d88150b2e 0x1c5c13c854b107e 0x13c025824d04a2)) (q (w 0x1d0c0118053009a 0x2bc331847f04a6 0xccc33886230292 0x90c3ef882d00da) (w 0x543d2894d002e 0x1f40ce876480fb 0x17dc60d84ee80fb 0x1f74249848f050e))))) (q (q (q (q (w 0x1d9434887fb1156 0x52403e88ad033a 0x19c433c8623129e 0x20fc3e0806d0666) (w 0x20b4121894d1122 0x8c026804f049a 0x5c3ef82530e86 0x21d2036c0150f4a)) (q (w 0x13c46e283f30702 0x19ec035407d929a 0x22b4429807d0d8a 0x8c025805300da) (w 0x1e943ef82530e86 0x2cfa011c017002a 0x20540858875074a 0x1e943ef822717ca))) (q (q (w 0x8c07f8017002a 0x32bc1198ece80d7 0x3fc449810b10ea 0x1f7c01180150f4a) (w 0x94438b86e3002e 0x8c07f80170fbe 0xd745da406b80d6 0xde40028d7a80db)) (q (w 0x253c03884f109de 0x19dc33c893f0c12 0x1f044568bab0616 0x90c4a68891107e) (w 0x14c4168a850046 0x5c3ef82530e86 0x1ac42980150f4a 0x94412687170dc6)))) (q (q (q (w 0x5c3ef802301fe 0xc746b889a6800b 0x1774121894d0606 0x5c002882d114a) (w 0x219443089d90047 0x1f7c4fe8c0703b2 0x22942ee8c630a06 0x1ae2588005002e)) (q (w 0x318c23f88610759 0x303a03ec005114a 0x239a04dc8eb046a 0x12c403e80230466) (w 0x13c2011c0170fbe 0x25f435d84690a3e 0x1aa051c6270c46 0x8c051814901fe))) (q (q (w 0x1f404d88650f02 0x25343ef88930962 0x318c28180150f4a 0x5c45285dd034e) (w 0xa1c2784023800a 0x19e44d3894f099a 0xbac4568bab0616 0x224441f87c10146)) (q (w 0x20b46318243129a 0x20543ef82530e86 0x69c3c088610046 0x543d280170bba) (w 0x22b2035c005114a 0x1ac025893f0616 0x543d2894d0f02 0x22942ee81a70486)))))) (q (q (q (q (q (w 0x205400b8005105a 0x389c0ec40158046 0x229400a886506c2 0x5c002850318c6) (w 0x3402002c8830fbe 0xed43214015844e 0x2384254820f006e 0x5e5d5867112b6)) (q (w 0x8ec67c801505f5 0x105c3574015837a 0x58c2f680051042 0xe4c3988063135e) (w 0x12c59f824b0452 0x42c22640238f22 0x18a035c8211d4a 0x12340358e5d04a6))) (q (q (w 0x313c14c882f0b6e 0x1e4440f87530046 0x33c04880d3018a 0x8ec633804b011a) (w 0x350c40081bd137e 0x8e4c680af19f2 0x1d0472e857718b1 0x8c0468091037a)) (q (w 0x2a5c40f407d931a 0x26c4db806a8137 0x2bc6a1880100fa 0x1e4404881bd0e82) (w 0x26340628753019e 0x57445f406b8096 0x1aac5848901097a 0x1e444108ea50216)))) (q (q (q (w 0x1440f8753091a 0x2dc4417819300fa 0x8fc0f081ad0532 0x234062808500d6) (w 0x7e43a080cf0122 0x20040de88270046 0x33e44c680af1a86 0x209c1338ea08047)) (q (w 0x5ec2cd406b8046 0x6b458f81e90ac2 0x34d411d828d03f2 0x6f4413802300d6) (w 0x23f441040238f96 0x208c76388310976 0xd4460783e9103e 0x6f441782bb1c4e))) (q (q (w 0x140c00281791a6a 0x25c04987cb0046 0x1f2c01181bd121e 0xbe4642856a80d7) (w 0x6f403581f705ea 0x1f2c01185030d6e 0x31345b88de680d7 0x8140628a7680fb)) (q (w 0x33e458f807d010b 0x8c281806b131a 0x2c72035c7cb037a 0x207c3a98791091a) (w 0x1cc406980c5019e 0x389c1a8882f04a6 0x8c28181bd0476 0x1f2c03589bf0096))))) (q (q (q (q (w 0x26341468ea080fb 0x1ac11d807d180e 0x1ae3e581bd104e 0x12342ec8cc708d1) (w 0x189c464897d105e 0xaec3a98163029a 0x33e440f80af018a 0x1e4413a8ad3131a)) (q (w 0x1ac01187cb00c2 0x1f4011817880fb 0x1044593407d8e62 0x1d046958791103e) (w 0x20bc3a9890f019e 0x9a414c82d9131a 0x87c69a8251189e 0x6f403e89bf047e))) (q (q (w 0x1cc403580230f96 0x1b0404689fc80fb 0x209c4878b9d150e 0x1f403580230096) (w 0x1f2a03ec7cb037a 0x5e204dc07d04a6 0x1f404d823f00be 0x8e3e581bd0046)) (q (w 0x1dca03eca5b0b6d 0x10ac5c9409b820a 0x112c2db40dd800a 0x342417640e788aa) (w 0x19742ff80e9982a 0x33243a6412d84ba 0x50662f8004825f 0x266a0aec4c31805)))) (q (q (q (w 0x364a0cec4bf0982 0x56c052875d025e 0x7566028004825f 0x1d820eccad502e9) (w 0x2a2c00241e39c12 0x1cb402987ea83d3 0x1d14029885483eb 0x5ae0b5888483f3)) (q (w 0x21da10bc7a70e8a 0x11ac20b875b091a 0x144c6b9421f88d2 0x8a60588750844b) (w 0x2282124c5bb0009 0x351c417424b8e22 0x90c0a586230ce2 0x99e120823b0096))) (q (q (w 0x22bc1c98ceb0951 0x1c9213dc877190e 0x20bc31682bb17d2 0x140409881c303ba) (w 0x188c4d9867104f6 0x12c02f814b0c4a 0x9ea144c7a707a6 0x20bc28083310d5a)) (q (w 0x246411e81310486 0x239c18183d30512 0x1c443d382670a2a 0x21c08b808d01fe) (w 0x1e9c73a811d0246 0x2212133c117023a 0x9ee20b8ccf098a 0x16f445783031a79))))))))) (q (q (q (q (q (q (q (q (w 0x9ec00285b711ce 0x2f458b86251326 0xcfc4c688670ffa 0x21dc73a82671142) (w 0x45c09187a70f0e 0x2540468093023a 0x4743d3426781fe 0x1e9a13dc0ff0292)) (q (w 0xa260258061029a 0x19c4311827b0601 0x90c6688331051e 0x20bc181823d147a) (w 0x6bc53e82ac8523 0x24fc32c82430476 0xa243d3862704ce 0x1ff4148804b00c2))) (q (q (w 0x229a148c82f0606 0x24fc5d6824305d2 0x12c03087a704ce 0x188c13d8b688547) (w 0xcc42c18671114e 0x28f412188a119d2 0xa44151823d137e 0xbfc44b8303105e)) (q (w 0x94411d427b84ce 0x234476187108523 0x2c4433876701f2 0xa8e0448897017a) (w 0x56c0b180f30ecd 0xab432d862b0512 0x96404780890546 0x1843d38c670602)))) (q (q (q (w 0x7740d7805f0e8a 0x2dbc0dc85011142 0x6dc3fe8a3f04ce 0x2f443341638522) (w 0x398473a8ac104f6 0x26b4113831f0f4e 0x23c04b8cd10ffa 0x239c1808bd504e2)) (q (w 0x2c0a0b1c16304ce 0x58c337426788a2 0x3aa465a807684f7 0x8b411d8a1313c2) (w 0x1de0b182ff044e 0x39fc148c27b19a2 0xa8e0fe827b17aa 0xb560fe8e7f04f5))) (q (q (w 0x289c2718a990b35 0x8ec2958063012e 0x28f4116831f0746 0x58c66889e1044e) (w 0xa8c5ea830105fe 0xa8e16a81fd04f6 0x2f547078c6b19a1 0x26242c442d583fa)) (q (w 0x1e9c5fa8e7510ce 0x16c04787fd012e 0x8ec15181af037a 0x89c18f8077133e) (w 0xbfc13d889719a2 0x7f4180825917aa 0x9ec73f82d50096 0x2924442407783fa))))) (q (q (q (q (w 0x21dc4578ceb1cea 0x215407f8123022e 0x4743d381fd02c6 0xf3c450422780ee) (w 0x27b404b8c4484f7 0xb5611383668547 0x12174c2271425 0x31e4002436796de)) (q (w 0x16dc1338de686f3 0x9dc217847308fa 0x2c0c1a581c48713 0xe362dd84ff0a52) (w 0x16d453c8b030fa5 0xe321d6c2770c06 0x5ac74f438d8b5a 0x7dc1c685b70822))) (q (q (w 0x4c43fe835102c6 0x28b20b5c86707a6 0x166c44288af0ae2 0x16f40a586251326) (w 0x30e407f87871cea 0x14a40b587d30fae 0x1d143d383ad09fe 0x13fc6c8416b84ee)) (q (w 0x12c1f3816b06c2 0x8cc02f82d5044e 0x1bf20b5c2e902c6 0x1794240848507f6) (w 0x1aec61e831b09de 0x188c3c38da11326 0x162413c8db50c4a 0x221426e88af035a)))) (q (q (q (w 0x160c45089b9105e 0x225c42081310ffa 0x58c0fb83d30f4e 0x5ac1c488670b3a) (w 0x1d1416a88a70096 0x5ae11382e900be 0xac416d82d90359 0x2cc3fe876704e2)) (q (w 0xe260578897017a 0x219c60785831141 0xb543d388a70712 0xba40b1823703ee) (w 0xe26113816b0a06 0x14e213dc58304f5 0x62403c438d87d2 0x2914734809108fe))) (q (q (w 0x9ac0918c910976 0x105c634846a80f3 0xf2e607886710ee 0x219c002888500f2) (w 0x160c450838d181e 0xb5402f827b035a 0x5ac2818897114e 0x89c0b181f7046e)) (q (w 0xe24144862712fa 0x1c94553407985d2 0x22bc1588787105e 0x12ec4fe8e690122) (w 0x9ac44b81231922 0x25f433880790796 0x1414486270c46 0x6b42c188a1071a)))))) (q (q (q (q (q (w 0x225c453838904f6 0x7dc11b816b0a06 0x85c11382e902c6 0x1e617482d500be) (w 0x16220b5cdff09d9 0x1aec48089831d12 0x399210bc0bd0d8a 0x1d4a113c9b31326)) (q (w 0x854329427b825e 0x42c18582ee8513 0xe3618e8ce68713 0xf2e5bd85cd0325) (w 0x19ba201c30319a9 0x36fc2b885e30b7e 0x1c7400285011d52 0x7c2c2889d0806))) (q (q (w 0x19ba225c3d30b0e 0x2a2412c87f71256 0xf4c11d81af16d2 0x16142c3889d03fa) (w 0x34ac730444d803e 0x25419281a31956 0x7f466a844d022e 0x7c2c28587113a)) (q (w 0x9dc70b88ee889b 0x8ac7308ac5045e 0x11340d0822d063e 0x7f432d867919aa) (w 0x7c2c28587113a 0x1cfa115c1450896 0x90c129833102d2 0x227400f84030456)))) (q (q (q (w 0x8ae33c85850b0e 0x73c12e82bd1945 0xf7c1ec8aae845b 0x1224117c8db029a) (w 0x93466c44038166 0x11364d780048897 0x11664f58e7b18ad 0x1e9a22fc5bd1d39)) (q (w 0x10ac00244738f3a 0x9a613480048857 0x12137c26f0009 0x16dc002448d8b6a) (w 0x13f627e80048963 0x140a13bc2770009 0x108400245038b3a 0x109621280048843))) (q (q (w 0x12214c4290009 0x10bc00244318862 0x9d613a8004885f 0x1228fc9150009) (w 0x1674280452994ba 0x14ae54a80048a03 0x1229ac9d50009 0x2dec002455d950e)) (q (w 0x15fe5b080048abf 0x122cbc8cf0009 0x29e400245a3925e 0x16c645880048b5b) (w 0x122d9cb930009 0x2b7400245b5970a 0x16ee5cd80048b6f 0x122e4c9a30009))))) (q (q (q (q (w 0x13a400245cd97ce 0x176e3e9800489d3 0x122eecc390009 0x31440024607994e) (w 0x18a667180048c3b 0x12318cc650009 0x33c40024633995a 0x19862ce8ce48c87)) (q (w 0x1233ec90d0009 0x34ac0024685973a 0x1ab654880048d23 0x12360cbf70009) (w 0x1cd400246db9852 0x1b8e5c080048dbf 0x12388cab70009 0x23dc00247179216))) (q (q (w 0x4a609480048e6b 0x120c9c1930009 0x226c00247439bd2 0x180e30180048e93) (w 0x12072c0e50009 0x23c4002474d8fae 0x1db653680048ecb 0x12136c26d0009)) (q (w 0x16744f547799506 0x1e1656580048f03 0x375a3ceca890009 0x26dc00247a58b3a) (w 0x1f4e63080048f83 0x123ebcbbb0009 0x2a7400241318262 0x16e62dc80048fbf)))) (q (q (q (w 0x120bac1750009 0x167452142038406 0x1fee56980048fc3 0x1240acd910009) (w 0x30c4002481f9242 0x20fe7648004905b 0x120f3c1e70009 0xa4c002485395aa)) (q (w 0x217e57980048527 0x12430cecb0009 0x154c00248659d8a 0x21d665f80048aa7) (w 0x1aa0a7c14f0009 0x1f4002406b8b3a 0x39e073800480fb 0x120ecc1d90009))) (q (q (w 0xf2c00243ad875a 0xf2e2ce8458800b 0x221222cc06111d5 0x367c443459d9bc2) (w 0x224621589ec9107 0x4dc5358c2109c5 0x3a8411d44e390ba 0x24b465b847d17e2)) (q (w 0x239c60689ad09c6 0x4745ea8301012e 0x112414844e381a2 0x324c23f88a91102) (w 0x86c73f8e6908ee 0x2f54606815b135a 0x3444738303023a 0x25c27182a3111e))))))) (q (q (q (q (q (q (w 0x47406889ad0602 0x6b41e7821a8523 0x47406889ad04d6 0x7f4281888f03ee) (w 0x3ac0c642a38522 0x138e04c813508ee 0x16c60682a305fa 0xa8e08e80d102b2)) (q (w 0x164c73484df0089 0x14cc1e7834f0b16 0x25c17e821b16e6 0x223c28182a30846) (w 0x7dc0fe89ef046e 0x56402d89ad0522 0x138a022c11d01a2 0x11413b85db085e))) (q (q (w 0x3440ac805b181a 0xa6c0564045823a 0x2640758453026a 0xb1457a409988ee) (w 0x361c3c085d4815b 0x1b3c41040eb903a 0x8dc299821a826b 0x10bc04b85030602)) (q (w 0x26417e42918a96 0x25b4338862c8133 0xb5409a892b058a 0x140c29981af046e) (w 0x27b404c825904ee 0x56c4d6829114ae 0x564022854b181a 0x3aa148c11d01a2)))) (q (q (q (w 0xcbc2c286751192 0xc0c17482a1058a 0x10bc04b813505fa 0x30340ad89ad085a) (w 0xa8e29d811d01a2 0xb142c283cb15d9 0x56423b847f05aa 0x47409a854b135a)) (q (w 0x4d413b8098826b 0x152c14882a313da 0x30344d6815b008a 0x37a022c11d01a2) (w 0x114068815918f6 0x15541784045823a 0x26608284cb0626 0x209c068845902f1))) (q (q (w 0x47c2168bf4826b 0x13cc2df85cc8523 0x208c23b87531b5e 0x2c342af42a3905e) (w 0xa8c0c084fb0ee6 0x1af42ff895b1326 0x13b41fc86c50d76 0x207402288011046)) (q (w 0x54c711882708b2 0x56402d87311062 0x20ba151c47708fe 0x13bc35d89e50bd6) (w 0x10bc12e882307f2 0x388c39882a30822 0x2004418815900b6 0x209c22c881d008a))))) (q (q (q (q (w 0x1dcc374882e8547 0x20841518111107e 0x200441888270522 0x4d609a80d1008a) (w 0x5cc151c15b18ed 0x56c068815700b6 0x90c5cc86c485ab 0x33fa174c9a709da)) (q (w 0x21da1e5c67112da 0xbb226fc86b090e 0x26442d744e38dd6 0x131424381bb09e7) (w 0x18b60be812e8aab 0x178a367c3451b51 0x93e2df87ab049e 0x1bae2f182150bf1))) (q (q (w 0x1f9a413c0930961 0xb72141c7f10506 0x96425842dd852a 0x1f9c39281d09127) (w 0x1f9c3928ba883a3 0x336c2cd489b8506 0x17c20483ed0a5a 0x202c6d88afc8a5b)) (q (w 0x3a64417489f902e 0x1dc40bb880a914b 0x176450948a99002 0x7dc73048ab8e1a) (w 0x26c41048ad8342 0x22c664c886a8137 0x1752467c10510ed 0x215440e845b88b6)))) (q (q (q (w 0xb1422d48ef9cb2 0x233e467878691e3 0xa9e15482cf054d 0x208a0b7c17d02dd) (w 0x5be13d816f198a 0x754301808f0d81 0x1fe42c187f6859f 0x23e63fa82ce91ef)) (q (w 0x12d4046829f0d59 0x16f444948fd8856 0x1f94189834105de 0x136c3b787ff0506) (w 0x1e340a480af14c6 0x240421580ff01be 0x1fc427686c50bfe 0x12f423f82830fea))) (q (q (w 0x226c3ff489391fa 0x1f944498a6b11a2 0x13b4362867b0856 0x11fc14187f50fe2) (w 0x742449c8fd097a 0x1d3c0a4814d005a 0xf1436088d1015e 0x1fa43d687f3095e)) (q (w 0x1b1430b89010cf6 0xa0c3fa87f109da 0x1e3447e84bd08fe 0x74644985bb01be) (w 0x10ac38385ed09fd 0x12be0e886ad11f2 0x23e425784fd1711 0x2ae45b1878c8e0f)))))) (q (q (q (q (q (w 0x17941a0871f1202 0x1ab405784bd0506 0x2e843b783130fe2 0x23e427f835f0ffe) (w 0x23f43fa81d10b62 0x9640138a5e8627 0x1f9418985bd0962 0x10ac3f487ad0fe6)) (q (w 0x1ffc3f88ba10ede 0x16c447c84ff06be 0x1c1c47e87f503a2 0x74435687071c32) (w 0x25fc0a541d1895e 0x17dc34d805516f2 0x2ec344899b0d46 0xc4c26687fe8627))) (q (q (w 0x6ec57484f1076e 0xa0c3f487ad0fe6 0xc4e0e881950946 0x14d429d83470c65) (w 0x10440c985bd0ba6 0x1afc4c188c908ca 0x1ff44c783130d76 0xf4c0e8819509fa)) (q (w 0xc4e3f887e515f2 0x64c1128c95037d 0x150c1a784250b5a 0x5042cb81df171e) (w 0xd441ab87f709fa 0x7440ca87f50626 0x33bc36b8b5a83bf 0x1ff43f487f31a82)))) (q (q (q (w 0x36c21a0c8c90627 0xd5e15682ab04ba 0x16ba0ffc5bf03fd 0x256c4be86bb16ae) (w 0x13cc20f44258d62 0x109425283d507b6 0x1bcc2d4441f882e 0x3a612e80e8884b)) (q (w 0x140a20fc4c3083d 0x121c50944af9212 0x105c59144f395da 0x1bce64788848b63) (w 0x47447382370381 0x9444748d028e0f 0x226e162832e9127 0x1d4c418841703fd))) (q (q (w 0x1aac33d889b1042 0x7fe6008351043e 0x140c0308e29047d 0xcbc1818aa891d3) (w 0x25b43548671043e 0x56c39282ab0cb6 0x5541358c53015e 0x20bc08e8cd102b2)) (q (w 0x6bc1a880610ffa 0xe5a10fc8e90372 0x140c10f85310b26 0xe5e08e8bd4843f) (w 0x28cc7078d2519ce 0x87e030821f03fa 0xeaa2c9c0cf145d 0x25b40ff86711136))))) (q (q (q (q (w 0x37c0e082ab0606 0x314c39288e9035e 0x39bc0578e0b02b6 0x87c030811d02b2) (w 0x322a0e0c593032a 0x31620ffc1ad19ce 0xeae0fe821f8a06 0x323408e8bd51d41)) (q (w 0x281a2c9c23b0382 0xeac2c948e98b7e 0x132c4ef43ab8382 0x6b22c9c7151c4a) (w 0x6e411b8c8d072e 0x1c921cbc1c10756 0x13cc3e443ab98a6 0x284c18181790e2a))) (q (q (w 0xbdc0aa815b0756 0x5e21d5ca33047a 0x386461748f9955a 0x19cc4c987ab0b26) (w 0x2da450987150662 0xa3c1d5824311f2 0x56c0ac8303063a 0x7040ca811d02aa)) (q (w 0x6b4270875e8757 0x164e627866119a2 0x383c0dc8893047d 0xeac19281810b26) (w 0xc0c08e815502b6 0x140c29943ab8382 0x7fc70781b903ca 0x2aa461741e58382)))) (q (q (q (w 0x169c2d28259082e 0x175c1bb887283ff 0x19ec381832d01d6 0x15340ff86fb13ca) (w 0x1c542df81790aea 0x161472c87b51426 0x153627985d681d7 0x164e2f187191192)) (q (w 0x16fc2c28e5901d6 0x284a075ca130e2a 0x15322c9c7150b26 0x15e22a6ca130b7e) (w 0x7fc10a84f70266 0x1c0c33d89e5065a 0x16fc1de854d0e1a 0x122c43941339426))) (q (q (w 0xcb42eb85d5042a 0x1c7c38c867b1192 0x28542c981330f56 0x16fc07587f90f7e) (w 0x1454509871502f2 0x1c1c48440eb84f2 0x70407581e48267 0x3ae1d58133032a)) (q (w 0x23242358a4d0ba9 0xccc33886751306 0x30e061872483cb 0x104420b89ed185d) (w 0x140c0ad815103ca 0x272c2c28b7c82a3 0x30c057815083cb 0x794089815902aa)))))))) (q (q (q (q (q (w 0x284c38a81790b7e 0x654383823f0486 0x7041d580eb0266 0x12bc75840c3872e) (w 0x7041cb80c3037a 0xfe427840c3803e 0x3ae4530883081d7 0x4ce6a9888e8227)) (q (w 0x226a0a8c949003d 0x14342da41e59672 0x160c09941ff8a26 0x3052099c5110a1a) (w 0x4cc68a439792da 0x6bc68c43ab8d6e 0x25b429989991892 0x19c44458bc10382))) (q (q (w 0x5fc19981331126 0x143c12182530e7a 0x6a40d581a5189e 0x14442868ea910fa) (w 0x4cc60b8dd88383 0x1cf4207817f11b2 0x694627834d0692 0xfcc43e81a90356)) (q (w 0x16144264133912e 0x166c33081330812 0x6a40d2850f0382 0x1434754888f0356) (w 0x313c1508bd70a22 0x4ce0d481ab034a 0x143409983ab0fe9 0x6ac0d481a50a1e)))) (q (q (q (w 0x144c28685b5003e 0x1e7c0c089488267 0x3fc085877f0ebe 0x130c0ae8b9f0bf6) (w 0x7bc1c983a510de 0x223c426856904e6 0x144428685830b0e 0x694627830b10fa)) (q (w 0x4cc40781a90356 0x6ac0d481a5133a 0xbb20aec01f112e 0x230c332888f120e) (w 0x198412e8c150cae 0x1adc3fa8bd703fe 0x222c29981af003e 0x1444287850d02ba))) (q (q (w 0x313c099880f0616 0x6ac0d481a5133a 0x57643488ae8267 0x44e0898eb91001) (w 0x23d2087c10f0f21 0x696099846f0932 0x17542ec85bf02b9 0x6ae1d18ba68353)) (q (w 0x23420e0c133069d 0x4cc23a41ff8266 0xd260998abe84e7 0x157a1a6c13311e9) (w 0x4cc0d6434f8266 0xeae09988b2835b 0x23aa207c1331741 0x4cc5dc446f8266))))) (q (q (q (q (w 0x12be0998bfe88eb 0x11b2286c13317e9 0x4cc514446d8266 0x14460998b008a1f) (w 0x33ea289c13314c5 0x4cc360454d8266 0x15e60998bd28abf 0x1d22086c1330219)) (q (w 0x4cc13645938266 0x1b06099878a84db 0x37ea383c1331689 0x4cc734473d8266) (w 0x1d7e0998d8a8e93 0x3a82132c13304c9 0x4cc657477f8266 0x1e7e099882c8f17))) (q (q (w 0x28423fac13310a5 0x4cc1bf480f8266 0x76609981d886ff 0x1162002c1330009) (w 0x4cc14844598266 0x20b60998e728523 0x1872099c133059d 0x2dc2a442cf851a)) (q (w 0x213621889ec8a93 0x2f450288b71571 0x1bc4071485382be 0x2f6a378c3b701c2) (w 0x1162437c3390676 0x1614419445981a2 0x222e323883490fb 0x25408e8e0502d5)))) (q (q (w 0x25243c9488f811a 0xc0c44d815b02da 0x1aec40d888f0bb6 0x129435a895b0cf6) (w 0xce419b88370986 0x1ae635c84b0911f 0x48c38b84310bb6 0x210c4208839111e)) (q (w 0x223e43e8277003e 0x175c23f84871115 0x16fc43789e50e06 0x210441c8843058a) (w 0x222e447887d1036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741068806),(2,1058472920119418994),(8,846849518089030855946956030024),(10,69823841746828046554751146),(11,20771337597365770280435595472101703706),(12,126456119107681),(15,174),(16,1277980),(17,15503646784),(18,13557268573),(19,2535548817783202240660741470543901),(20,37783396411920546150146077),(21,567608602161276519391595796357003050434577),(28,217903744039531901117022855194),(29,2028404384167864260245419238465542),(30,10588976087196347531296),(34,118210050777247),(35,66498447071048940483936400),(40,309521583664748077784295014425),(44,23576488605834182997917702),(46,12618090910408166268950),(53,127005874872384),(54,127007486197961),(57,13023964301730452537376),(59,1058448728514576504),(60,102816082419832),(62,7748465774756885626994),(63,7674624745370176069774),(66,8633913997743868960919),(69,87421241008155),(76,940939013525403961419945697309),(77,981870484969185307),(78,58654213782778251633642296189116481565),(81,710640149700285549333606301718),(82,83572547919905),(83,1282437145588709876344517400990511179273355296),(85,66196547657538609962229900),(86,309521584070553915114050027549),(96,100617059385513),(97,8523359635189951357043),(108,163425616602537183590800769030),(110,777500097263769103972054827067),(111,12215115830),(114,995415378846400626),(115,121510330515570),(116,6369444191570174390306302847287351),(117,12986944725439192760337),(122,3579439765654531617179110517549393493321203744),(125,7969808679346279465096),(134,116562125734086),(135,71031107228854606017339456),(137,12483526717),(146,2535600816706162261670368614023197),(148,113260301795358),(150,1072109273214080734491128037431),(151,83567246057496),(152,102816619053134),(153,124259512541298),(154,69823398970913880206139424),(160,1058472919313989746),(167,8671005660764881961024),(168,113810192195738),(174,14362312793),(176,2028404386284037923462673126735878),(177,932347938948333688),(181,106393220434204796455190560),(183,10470228001),(185,10470162465),(186,990912329042026610),(188,15705161792),(189,1712192),(201,1099007517198532722),(202,1753174),(206,117269494288334069109948482),(207,14905419600110310195234),(210,8006855315719552426126),(212,13872915380278011953208),(213,129207382008013),(214,12081004712),(218,1324114368224616454),(221,12987052816778924843040),(223,1040455772025569454),(224,14228750536),(226,8634121175972521050284),(232,986406528108871734),(234,1017933926738837618),(235,1040432130579177617),(236,71032915289033846801662066),(237,6899870500373311791134),(239,4766908530817115286564888622915607),(241,126457662865432),(242,299610809352780439751368302624),(243,1040449723704721522),(244,1032479775902164654429017956383),(245,849264650346164774728439889952),(246,8560329682881969725576),(250,7600878292668978028559),(252,927820696128839695),(255,119311441690777),(257,70729097265501268822294642),(261,2332739577330310856690096788619295),(264,7870367244415686452791706793541649),(265,25942769225122153660669548427196984680334556897306),(267,106690950599804599530684447),(269,15705358542),(270,128452353101016640017219596),(271,8634116675671562698867),(274,134702188298408),(275,126035128862779262621941786),(276,6862873374452841963543),(277,15791448857819310727199),(278,52174531574135881825911143057186021425),(279,240186967199484584104573526038),(284,792729752825061391),(292,124258908258418),(293,15705358456),(295,4237311749011185027091816076414821594164592668),(298,20771215915288153484462613428554760226),(299,2398324453952106733582),(303,1666430276136091730),(304,1378164161762459699),(305,1378164162030895155),(306,6899906540717217235110),(307,16443449533),(308,100617462112370),(310,6936818041063652671602),(311,12148170866),(313,968389382297403545),(314,12282388594),(315,12550824050),(317,10200817688),(318,282280554353321082217820389410),(320,69521130730622216419066004),(321,12214255649),(322,114859759342597481028821024),(323,117269494288329120636485649),(324,32947139636544433706827810),(328,1040451924875534486),(329,1058466318552809536),(331,8043618172539943247899),(335,14564114486),(337,118208171581473),(338,11141259406),(339,93702598165047054264844328),(343,120410416078912),(345,8633913962000344662043),(357,11806208973589042167833),(359,124257230561394),(362,118209245339681),(363,2434136759790973803798492227059736),(366,103916265455784),(367,12416630936),(368,3449203),(372,29079742750146929419105613692732178458),(373,7890565457472423925014783756255249),(393,62477407509958680832727770880264437814),(400,66497783078335928956305556),(401,1044962122311000233),(404,12987052816778589241376),(405,35726755085634031725437986752489283615),(415,127008023109787),(416,69954314986248832617811685594341376054),(417,14794739153262386675778),(420,7933050324479871901896),(422,977397681265098894),(423,1058472920253874290),(425,3579060206902842753046),(427,93698614028647538784256022),(428,12027736546106405347334),(434,106390084357094681826557981),(435,102815746965618),(444,1035946125620854898),(446,104576326557677776622018591),(447,1058466323519627468),(448,1058466322915647630),(450,1012672734756945604285275889698),(451,127007620407462),(452,94905288935630121780789279),(454,8375673092609590755485),(455,12618117929805699014681),(458,1819510327235371014),(459,15237528551280588808230),(460,1292566082363932698),(461,12765628834200420605963),(462,12175328513094859710474),(468,118211795468321),(469,14832836817),(470,15168135282),(473,1058442131310518414),(477,309514329630138465305336471574),(480,29319808829440772280672285),(481,113813212414094),(485,11843327641718031310870),(487,127008761045161),(488,6457108111857642832014),(497,119861063303371),(511,1040432130981806131),(513,29319661214943689786515481),(517,15705358432),(519,121510733349021),(521,2332724718724998253256490438705158),(524,916177787546131378791089078322),(525,1040432130981044275),(526,1522279352254496851),(527,37783175050993312446734415),(528,118211795902578),(530,2535600816705977789725482202652727),(532,14295916658),(533,120410953375858),(535,14430134386),(536,14698569842),(537,129205167120538),(539,103375628089504463476801558),(540,247616118444883924500302872582),(541,57491484122092335728539755907505143818),(544,113811198918801),(546,2028471240184721324206693374050310),(548,309521584070576447957808676896),(549,129204361732262),(550,1062978720179241074),(555,12618117935304398225478),(556,1040449725315539103),(557,36574286156377732552261664),(559,74054860457265503704383520),(560,12987543773460409483296),(561,1855551773738893404),(566,977399330801049742),(567,1040449725315334286),(569,711652310518538270),(570,986403230916870298),(577,117657945710681),(582,134155586650226),(590,119311374639304),(591,36573843362462369485094944),(599,986402131404865678),(600,134154512908402),(604,990912328840593562),(619,6936818032816577257612),(622,10604183585),(623,119852807954519),(624,529884280459922632698105167897),(625,37783211994004011390222378),(627,93696068076206599713513494),(628,120960977182834),(633,128656685604951),(635,194620672491619),(636,123617129618052973334986786),(637,14430150809),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(646,8523382168583801094294),(647,14228791503),(648,121510599155912),(649,995413729243398294),(655,103366643671154),(656,128658296782878),(659,37783211921946417352228890),(660,986406529451376754),(661,1017933926604423282),(662,70729798219254223424815249),(666,124259042738290),(672,1621353597059530792),(676,11437526309087280939033),(678,8523238036351483216022),(681,15168397426),(682,299616249703454172813558284317),(684,15237960912789815353375),(685,1035947773344825441),(686,842273746773524594),(687,986406526230118514),(689,8486466153638326837385),(693,8597025012095827361942),(699,8670992152169519866010),(700,986399382491603098),(703,1058472920455127154),(704,968376734893449369),(708,10551929453568162258958),(712,29319845736440270149992480),(713,986406528176308338),(715,1058473471284658290),(716,309512515282083774287235506198),(718,119854821253149),(721,124259646742642),(724,916113412467674390415538610231),(726,124259109585010),(727,12618090910408166268998),(728,103367400765086945107173401),(729,777500097263769101223275757627),(730,16376414322),(731,118761685704818),(732,8523287577596651708530),(733,120410080764018),(740,124259378307186),(741,931043344219167655751412285492),(742,1058472920589443186),(743,16443408564),(749,103366643630194),(750,134153036587122),(751,37781108803955435071840270),(756,1751936541212622854),(757,13651153631026661179442),(758,129207314800791),(759,188022327369750),(760,14315123789751604543522),(761,282280554242613596177798856738),(762,1823994135250550790),(763,1842008533760032774),(764,15089887040847405711394),(765,4464548965583463874585),(766,1418687215110324256),(767,3547451),(768,37782916774058281973399612),(769,15167873138),(771,1058472920589344882),(772,3481873),(775,12654858277971051143182),(777,3449113),(778,3514649),(779,3547417),(780,11812520078),(781,87971601817753),(782,124257230536818),(783,3514653),(784,3547421),(785,3383583),(788,1017916332539568242),(789,3514655),(790,83569393803297),(791,30225064172449968842620944),(792,124256894992498),(793,71032952232058840738758770),(794,14499591248083033849922),(795,117570471193471488694116358),(796,10671595673),(797,10884029392041627942946),(799,32040223802813787805122570),(801,1099002568590942322),(802,215511393419342),(803,127008090284239),(804,37783396411919996394340381),(805,3186995),(806,7859258829188887683222),(808,34456821090472030252384262),(809,32947139636544433371283490),(810,129206509478058),(812,3449143),(814,3547447),(815,86871888371745),(816,810742502201925747),(817,3383611),(818,3416379),(822,13872496542762679066649),(823,15436726392),(829,3547457),(830,846779546565165170),(831,1040451924875927702),(832,222108463185998),(833,15705358400),(834,842274297670320242),(835,14942313105852063088706),(836,15052993570294320398402),(837,3187015),(839,3187019),(840,1098993770350174322),(841,3383631),(842,3481935),(844,11812552846),(845,3187027),(847,3318099),(849,123615100291544634567647238),(851,10671562897),(852,3514711),(854,986407080079573106),(855,27506087995559712257204238),(857,3514715),(859,1044962122311065775),(860,995410979054829682),(864,1058444880223993998),(865,53497365842395795596451862),(867,11806479223652350337056),(868,3579064710499651502097),(871,14564303000),(872,63144090313623758366330402801736433681),(873,711654509541597217),(874,11806713413031996907552),(876,29319808829438023770046493),(877,16375799922),(878,129207784562893),(879,1032495794575179479632694444058),(880,129207314784426),(881,1058472919582457970),(882,122408203798455938494070850),(883,129207314800733),(884,37783396492986988307603485),(885,67964488909673283996701188193312374818),(886,11806208973589243494429),(887,2454431560583041301546289728946210),(888,25577393817150391245302906748612852971103158616070),(889,14630715485),(890,3416435),(891,287236849089221411937397956634),(894,297140974714950986839901093940),(896,127008023109721),(899,14228791441),(900,10201276503),(903,36574286156395326617550880),(904,1017914133046280306),(906,15705161852),(907,120960977428594),(912,963220717485135060304172531784),(913,702645114417717281),(914,12215058489),(917,96218408689806),(922,101167351930994),(926,4482848325663525781442146834940040),(928,118209782366374),(929,118209849516146),(932,103916399558813),(934,103366643654770),(940,96218407903247),(943,98967926169768),(946,990912328974811250),(950,1022612221130992629449635618845),(956,118761685508210),(959,12081045679),(960,113257550340174),(962,120960977199218),(965,1058466322848104590),(974,842273747041992818),(975,986406526565662834),(976,8486322015906839584791),(977,128653464518689),(978,571992983282041853086264336499),(981,14020088512500852293692),(987,309521584070576447957741568032),(992,1058472920119394418),(995,8670987648019868508330),(996,309521584070535900715876286496),(999,846813858651681905616595124311),(1000,11437787561850562945079),(1001,1058473471284396146),(1003,846779546565034098),(1004,1414228693312036906),(1005,128653061865505),(1006,117570471175457090184601610),(1007,1040449725315604594),(1008,94904919883651758474739738),(1009,102815813828687),(1014,55616786528941771532173456),(1018,1058472920589369458),(1021,1053960524197716082),(1027,963872582959571002),(1031,120410819068061),(1034,124259243876466),(1039,309519467786282299260091490318),(1043,134154512719986),(1046,7933018773990558343304),(1055,129208119681138),(1058,19647221500728248306376718),(1062,1053962723153625202),(1065,26296534919090934823247901),(1068,1035948325248549047),(1070,120960977658043),(1071,124259244089458),(1072,968391028141899890),(1073,708154901664426648692720926751),(1074,1040432130981847154),(1076,117656066662489),(1079,1666400589724934211),(1081,31738066224962816346259490),(1082,100616455315570),(1086,13825302595),(1089,10201563225),(1093,1040434325440978999),(1096,8634062633025789968498),(1101,11806461178467179749408),(1103,56221765749391227049426976),(1106,9664659489),(1108,102265050841121),(1109,15939040835254534996024),(1110,8486344547104082747565),(1112,981870487116668955),(1114,1058466322848489614),(1115,2629919),(1116,19647258430245742634549270),(1117,126454038577241),(1118,11437373169657520209951),(1119,10551947470165694996502),(1120,1445724207648178236),(1121,126035128903319903525101618),(1122,29319698112935438443741216),(1123,19647110820264355939172366),(1124,3449209),(1125,8670811983992618975386),(1126,837722313356206107),(1127,981870488727281691),(1129,284755528881373903497283764246),(1130,3088737),(1131,1414215499172503594),(1132,36574286124865180886564896),(1133,710606902247952746125117874198),(1134,2892063),(1135,3088695),(1136,37782916774043986778521632),(1137,2892091),(1138,8523229028602338467990),(1139,12617998506),(1140,13873000950870357991480),(1142,1058466873409683663),(1143,62266394847470969388761120),(1144,36574286156377732552253472),(1145,1044962121573064870),(1147,128658296979510),(1149,87971601817742),(1151,1035945575932575886),(1152,3547423),(1154,15975290227836303171598),(1159,1053944579131490446),(1160,86441553801713007995387935),(1161,10738720910),(1163,100616455323807),(1164,1035927981598785678),(1165,3732416480631746550397719739105311),(1166,120960977617055),(1167,10551947470165694996494),(1169,70730646931632093517963423),(1170,10604380193),(1171,34458075451054643992690728),(1172,968374535870169230),(1173,11437526296992653131814),(1174,8670987648019868377263),(1176,11806479192865622130736),(1177,16443408569),(1178,6862837367098044964922),(1179,10551974489564368805902),(1180,2629947),(1181,309514328670813196232205615135),(1183,19647258394216945615552526),(1187,11843327642267988451354),(1188,932341340871843994),(1189,15385102504420222361626),(1191,3514721),(1193,1445708812874547232),(1194,15436726336),(1195,309520072249192106574746091552),(1196,1058460275534569614),(1197,3383643),(1198,8597218666330316988586),(1199,2842939),(1200,2580767),(1201,66196141946244982651985978),(1202,386275075653531635507761176635),(1203,29319845686888028321480733),(1204,1040449725382910154),(1205,87420771762254),(1206,3383607),(1207,36574286156372784414244886),(1208,36574286084320138514333728),(1210,19647073926779507122053142),(1211,11437526317883373985814),(1212,2810167),(1213,16926990787607296603275286),(1214,3449175),(1217,3383639),(1218,127008761258150),(1219,2547999),(1221,549957784193497929607120731413282958934050),(1222,1040432131183337622),(1223,117659958714422),(1224,2892119),(1225,3416445),(1226,12214599737),(1227,932341891634380959),(1229,14315123807345938333762),(1230,98967590600828),(1232,109962371203209),(1234,102815075917977),(1235,29319845722916825407553568),(1236,120411020517526),(1237,102815948292238),(1238,932341340804694166),(1240,120410952958111),(1241,3416411),(1242,2842967),(1244,127006881996969),(1245,963870386419859479),(1246,1044962120432017583),(1247,1040432130981970062),(1248,126457662914590),(1249,128656686170142),(1250,85766269542459),(1252,52174511276858908223245567086349860904),(1254,19647110820264355939139598),(1255,1059731987518848873676346228762),(1256,11585253399457786454071),(1257,981870487116439579),(1261,16926990841650492131713038),(1262,14631010397),(1265,1053962173465280654),(1266,3383667),(1267,3039553),(1268,986375740105891990),(1270,1053962723422486682),(1272,37783211921949166198521888),(1273,37783211921949165929889821),(1274,3039543),(1275,14362542169),(1276,1040449725517127703),(1277,130307833036989),(1278,102816753819802),(1279,37783396497499936803749944),(1280,4685689757393953241241532473016346),(1281,4612122915974116999197),(1284,13872496542212319518776),(1286,86869271273502),(1287,1400686012351053880),(1289,15705161848),(1290,128649974456375),(1291,828762947891413043),(1292,4464580488031405129753),(1294,986400482137440410),(1295,83567246254135),(1296,19647221536763092773609498),(1297,240188176272918688670088126495),(1298,57128423418805974448898184),(1301,309521584070553912365539541018),(1304,96216797241383),(1305,1058448728581857422),(1306,819742001720664094),(1307,120410953302203),(1308,1053962723153674399),(1309,120960977617083),(1311,96218677321870),(1312,11585073225236054728730),(1314,542278793642921171429886263318),(1315,1693488158186602552),(1316,29319845736435318991872026),(1319,824254950284402785),(1320,1396207697464320022),(1321,11806600820294681067575),(1322,85768417288256),(1323,1035946125889749142),(1324,972895730905194646),(1330,936862535503962271),(1331,118211393175753),(1332,118211594494102),(1333,120410617782426),(1335,15637545097),(1337,968370137823649937),(1339,12416557208),(1341,13872496542762007986201),(1350,119311374598343),(1351,29319808829436374502596625),(1353,8296213655892576140887563882840074),(1356,117112015798416),(1357,10551929440923711389721),(1360,27808651491856696322809878),(1361,309504657042854804172140847118),(1362,16926990841650492131688462),(1365,126457662898204),(1367,29319698144468883111936022),(1368,134702725243050),(1370,29319698112917294823981070),(1372,10551803340134145040406),(1373,113808983597131),(1374,916177787583101432530488442964),(1376,1040449725517127830),(1377,12765709902292852490266),(1378,10604478497),(1379,29319845736440270149648410),(1382,128656686366774),(1384,11584825526706189361181),(1387,70730683825120790760251596),(1388,309514329630174497402702397472),(1389,26296202859679909463449626),(1391,26599578134303431016497166),(1392,29319698112917294823981078),(1393,26599578080272879938953242),(1394,1040449723772100761),(1395,127008761110697),(1396,12987052816778052313120),(1397,1711502556964552764),(1398,15705161824),(1399,113812742193227),(1400,127000640020519),(1403,1589839395724034140),(1404,126456051654710),(1405,128658297241686),(1406,36574286124867380379582496),(1409,16443408573),(1410,517286689366230118061172669833153459150879),(1411,1589839395187032124),(1413,711647914283884559),(1415,37783396411922745173434393),(1416,1062978718233125037),(1417,4612095886679368613917),(1418,4612122915974116933661),(1419,10551929453568162258970),(1420,2515308503280075497729613917339700),(1426,113260301500449),(1428,12765561280205473407007),(1431,100065759207481),(1432,126458468614234),(1433,32947139672586426409041964),(1434,63140865388218089759925032312006836290),(1435,1765468785135386664),(1437,13651113095330674655303),(1438,8117553796209854595130),(1440,118761685926043),(1441,32947139645564276338409478),(1443,66497856869815823421882521),(1444,1035919732711039073),(1445,120410079993883),(1446,10552235715936553009183),(1447,118207567044691),(1448,3039579),(1449,8043600154838469697559),(1452,29319845686869884500394006),(1454,1044962121573015718),(1455,972895731106177177),(1458,981871586695659553),(1461,118761685827735),(1464,103916131229862),(1465,127008761372873),(1466,824258249557745814),(1468,846853145309220565352855535686),(1470,927827290380312637),(1471,7748434238013682426006),(1473,129207382008015),(1475,932346290217803935),(1476,126457663111222),(1477,14020088505352482938909),(1478,309521584070535900715809177632),(1479,129207784661197),(1482,1540347084392824919),(1483,391225625814816265119904038942),(1489,37782916796570231252451357),(1491,14765744330),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,1058448729051619482),(1496,7969961801733878521992),(1497,711654507394080798),(1498,113813011112134),(1499,10551785325185745502233),(1504,1044962122311327951),(1505,1058466323519676623),(1506,120960977592525),(1507,1058470170803519662),(1508,1058459725644292241),(1510,571996609764109550677930729494),(1511,1103511116020621519),(1512,1058472916629209118),(1514,102816485294234),(1518,1058460275534569670),(1521,15975443353523980795936),(1525,13872514559911175979096),(1526,120407194804366),(1527,96218878656654),(1528,124807925784691),(1532,19647258443765338347929626),(1534,2398346975798534291481),(1539,1040432681274695830),(1540,10201727009),(1541,11843354666614263267366),(1543,1040455773166624934),(1544,544759813427198308464242081834),(1545,129204025663563),(1546,11437499272096421175334),(1548,128107534688406),(1549,123315045737123898500644930),(1551,7933054830278253674646),(1553,8276094665860160089353458796740640),(1554,12349530278),(1555,725166961449500688),(1558,11585118260682304167978),(1559,128657491869786),(1562,12617969311018801094687),(1563,85770296361021),(1565,7600896314770914394139),(1567,299616551934913580619228512281),(1568,26296202859679909463449614),(1571,36574286205931623916429337),(1573,1292580927314640918),(1578,64987511270063823201181838),(1579,36574286124867380446691360),(1580,1040455773099507878),(1581,70730646931632093518160014),(1587,101716571013289),(1589,842269349196808334),(1591,87421577068602),(1593,981868288160776281),(1594,981886983817895994),(1595,118208238706845),(1598,8486340029207381065789),(1599,37782510941183411468107802),(1600,648584323549241423),(1601,120406858768467),(1604,819740898450939932),(1607,119854821285981),(1608,120410080772283),(1609,115459191160925),(1610,129207784300717),(1613,1053944579802652841),(1614,65289410557456870878118033),(1615,3288653839),(1616,11806461178465904492561),(1617,6368939089060312379133258705018920),(1618,981871586695684126),(1620,109412682432649),(1624,927820696397815889),(1629,100616052662429),(1632,8043618171432042995739),(1633,4219253764885110406635521900691482),(1637,936862535235526801),(1640,98967590600824),(1641,86446239720617418101612566),(1642,129205234262191),(1643,7600851288121161269392),(1646,62871780364736984255660168),(1647,14020088509750865256508),(1648,968375087236792473),(1651,124806650757288),(1654,711652308370792478),(1655,819723859510845494),(1657,127005875363897),(1659,118209849516210),(1660,1040432681274720431),(1662,8523364137141049614495),(1663,11437499272096421175318),(1664,8375664084311025746090),(1666,128655344058510),(1667,3039519),(1668,96768767647783),(1669,10551893412126692392977),(1670,129205234262170),(1671,8523382168583667310797),(1673,1067457027952148576),(1676,11437373169657520111647),(1678,711654513232322591),(1681,11806600820292197998623),(1683,94911671576630870917136428),(1684,1693453525650997364),(1686,14497276083),(1688,34760011924706101771714630),(1690,127005942538415),(1691,932341340871843990),(1692,837753097937174585),(1693,10671497359),(1695,102815948218510),(1696,122408351372412926619615298),(1698,87421443293329),(1700,1414224295198343194),(1702,788217906391629969),(1703,106393515834328600525152288),(1704,3772812941808055165758188019777558),(1705,129758144512187),(1706,8043708259925788049435),(1707,128656686399546),(1709,128653061644312),(1710,128656686120984),(1711,824255500577480846),(1712,824254950418817166),(1714,819734301381173264),(1715,86446239720618523787264014),(1716,123314123386407213708361757),(1718,206716307021912),(1719,8043744286519219970071),(1723,8043618185727237677083),(1724,66498483964537087903039633),(1727,702640713217089569),(1728,113643491624268673533354039),(1729,711652309981650974),(1730,309512515282083774287235506190),(1732,1053962166686457949),(1734,981886981669904411),(1735,10551974491763392094230),(1738,100066161795102),(1739,927825092632322126),(1740,8043613682685285965914),(1741,837753100084912186),(1742,119857371365409),(1743,83571206004825),(1744,85769960824925),(1745,927827291655610446),(1747,284753715345052498618726211606),(1751,968390482211307670),(1752,102266795671609),(1753,539796869009287016404792639519),(1754,12550840477),(1755,1562782060006227994),(1756,8486484144393913065499),(1757,15705358460),(1758,15436726368),(1759,15436726396),(1760,15503646777),(1761,14020511895396717264956),(1762,12987070831177367224352),(1763,128658297012282),(1764,128658296766492),(1765,128658297274458),(1766,16443449524),(1767,8486484127351483146333),(1773,12986944727088460570656),(1774,1058466322847604819),(1775,117660227149882),(1778,10551803340134145040398),(1779,12617998487),(1781,15503655095),(1782,120411020517559),(1783,86871619936289),(1784,96718677800160054364004384),(1785,37783211944481459865616416),(1786,116010759012502),(1787,390660774542806199975480254115423709274138),(1788,103366643867802),(1790,7932928700348474990728),(1791,945838393240854617),(1793,1035914782559707169),(1795,126457663143994),(1797,113811198836895),(1799,1058448728514699406),(1800,10588822942266880737311),(1801,12765709902292852555850),(1802,103371201321300479883870230),(1807,126456118911040),(1808,8671005645374336917646),(1811,1040455772025577647),(1812,127008761061542),(1813,26297162157915291007500302),(1814,1450153),(1815,284752505349182113926925770781),(1816,11812552870),(1817,12765664862997775466522),(1818,15772115115),(1819,114363102445727),(1820,13892837519),(1821,11621840609843316252698),(1822,127005875323022),(1823,15503646887),(1824,113810125045910),(1825,11409866894),(1826,1450129),(1827,819738700904136727),(1828,1414190210337841178),(1829,127558852821175),(1830,1012665177679242374300435759121),(1831,12765664863547799822362),(1832,126456052400270),(1833,12684992654),(1834,11843201539279130247199),(1835,96722736381154319414001696),(1836,113261912113209),(1837,11806974655895244832800),(1838,1058466323049865370),(1839,7563957791726800871560),(1845,859166961513258265664530341919),(1846,123314123386405015691821122),(1848,12986944724889504055321),(1852,129205167079578),(1853,981897974974750798),(1854,32947139713105627036581922),(1855,127005338452137),(1856,284752808613717738307371589654),(1857,284752808613717738307371589657),(1858,309519768837001462063827255318),(1862,1000285777286429109445917474850),(1864,1819512526527094794),(1867,2398324455051618361358),(1869,7933045805483725889684),(1871,26297162157928485549760526),(1873,10604445729),(1875,119857371389982),(1877,86445059002895917297958926),(1878,8486322025807343845518),(1879,127005875388566),(1880,8523413693231168676015),(1882,12618009843414642122777),(1883,2535585955985303143781221217329166),(1888,129207784521915),(1894,450657930411919904025178538010),(1896,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60452083090ee9 0x1844d6815701fe 0x2f405b87930eaa 0x17fc35485ef015e) (w 0x9742d586fb0df2 0x2102447c3390676 0x20e441b86d9090e 0x56c0c0811f0eea)) (q (w 0x2dc4d681570eaa 0x1844018339015e 0x1b6643e888b003e 0x3fc255811f106d) (w 0x1dd2449c339066e 0x21040c082c50dda 0x25240ad88031036 0x294244bc87d003e))) (q (q (w 0x225c3aa890f0586 0x19ec32e89b31126 0x1b642f786ab0d4a 0x7c40d854b00c2) (w 0x22f236cc87d1116 0xb9c197489385ce 0x22f441c816d162e 0xb1442042e79036)) (q (w 0x19ec480865d05ce 0xb9e05e85ef0d56 0x200c40d86d90f26 0x1abc41b46d99116) (w 0xf0c0b68d0f0096 0xcdc0ff88390802 0x225e32383610672 0x21cc46485d91081)))) (q (q (q (w 0x1ccc12d82450c4e 0x17c74b8257126e 0x145419e87b30096 0xb0c323847f003e) (w 0x1b6441a88970eaa 0x206c43e888b1006 0x404023877484af 0x1024570818b01fe)) (q (w 0xfbc227845307e6 0x20e412b834d0786 0x514323847f06c2 0x225c3aa81650162) (w 0x222c40186d9106a 0x1e4a023c81b10fa 0x1b6441a804708b2 0x3352023c87d003e))) (q (q (w 0xf3c11241658e92 0x13f40c987c1192a 0x2ea4401418b8856 0x384c41b42259cae) (w 0x256c4f2886f0316 0x210c16282250ce2 0xce419b881b1082 0x62e41c8047107a)) (q (w 0x210212bc16d1035 0x200c421881b1be2 0x19ec39982531466 0x3a7c355804b00a6) (w 0x62c41a80bd0bde 0xce419a883904ae 0x20d212bc047107a 0xb9e40d864705ce))))) (q (q (q (q (w 0xcf627e86dd0fe9 0xe941a6cbc30219 0x82c41a883706c2 0xb9c19e825d111e) (w 0x11c41e83390676 0x82e40d82571066 0x200c0fe8e7f02c9 0x596023883d0416)) (q (w 0x12c74f818b1069 0x20f419c83351466 0x225c41a418b808e 0x2ff423f875515c6) (w 0x200c08082e70612 0x5943ba815f0316 0x95c41983351036 0x21bc4f3822482bf))) (q (q (w 0x2104421844d058a 0x11c41e81fd0b1e 0x206c129873302d2 0x82c401415f82be) (w 0x11540ec415f82be 0x15fc5c786430382 0xd841a6416589fa 0x1f320b4c3a50c8e)) (q (w 0x1f44246415f82be 0x175c29d85bd0fa6 0x260c32e87031b02 0xb1424384650d56) (w 0xcd440d88411072 0x11c41e84fd0672 0x1143e6418b906a 0x7660af87930316)))) (q (q (q (w 0x7bc6f8808b05e1 0x1134065867b0bfe 0x12942b887550d6a 0xc2c26186010bf6) (w 0x206c42088391086 0x57c3c98339066e 0x20f427e8133106e 0x62c0ec8803008e)) (q (w 0x1f3416a82248117 0x1c0c2eb8487106a 0x16fc37d89e50cf6 0x20e442182c510de) (w 0x1e4c045881b1082 0x11e023883d02be 0x200c3c985810ee9 0x20d460a816d02ee))) (q (q (w 0x121c28e8755044a 0x1754336883d0f9a 0x197438185830bae 0x16fc37d89e50cf6) (w 0x1de2045c2c510de 0xcdc709415f88fe 0x17b4356418b8672 0x19c44ad818b106e)) (q (w 0x161c3e68833044a 0x5b442188391036 0x206c23f815f0f26 0x299c207415f9072) (w 0x76621583a511da 0x18b43c98a730e65 0x130c2c8816d02fe 0x1f3441981d9106e)))))) (q (q (q (q (q (w 0x57c50187750b0e 0x20e440d8339066e 0x160c41e415f9086 0x34da105c83b02be) (w 0x8943c980af02b6 0x1f344198d190556 0x160c41e85870a3a 0x19ec32e87031b02)) (q (w 0x121c23286ab1306 0xb14045820b106a 0x206c42088391086 0x11c41d8339066a) (w 0x15bc07f8d48808f 0x115a045c3a508ea 0x3972105c339066a 0xb5641f82578862))) (q (q (w 0x26b4048808f0f81 0x1d54169815e85cf 0xe8c41d81ff1082 0x1d9440d816502ea) (w 0x34c0f3885882bf 0x1fa40af81758ff6 0x5d43f4415f808e 0x149c4214175808e)) (q (w 0x16f4370830903de 0x144c07f88030eea 0x48c08c81750962 0x12f413a80d30b26) (w 0x11c3f4881b02be 0x3244f4415f8856 0x5dc0be87750eaa 0x5d602387e91036)))) (q (q (q (w 0x82c1a6c9910375 0x12f40ba88410787 0x57c41a88390f0a 0x113e2be8b1082eb) (w 0x113c2b780c119cd 0x206c0f5884288a7 0xf0e10583c3090e 0x115602380190fd1)) (q (w 0x5b41e182bb1a6a 0x5d43c9815f106a 0x11c3f4881b1072 0x8fa0afc8410f9a) (w 0x9a40d6417584a2 0x34d464a8ae70c3a 0x161441e87cd09fa 0x115e41980470fd2))) (q (q (w 0x20e40c589b50415 0x21040af88371086 0x115e22b8647106a 0x18c223ac2690e21) (w 0xd3c048847504ea 0x11c3f484fd0b9a 0x173c2da447588ae 0x802246c4570b92)) (q (w 0x9a430e898d0a9a 0x14d4048848d034e 0x115c02387e90b92 0xa542a6448d88ea) (w 0x69c4c682010406 0x80c100453584d2 0x11444998b031a6a 0x9a429a80910962))))) (q (q (q (q (w 0x219409d41a7834e 0x88c11080ef01da 0x2c4c67382e30eea 0x20dc19b88031936) (w 0x11c3f481ef02be 0x1574048869081db 0x7c0de8d3501da 0x1fa424681a71b9a)) (q (w 0x11d44218457008e 0x69e680862881db 0x19c44ad818b1071 0x9340d388031262) (w 0x34d411d82bb0486 0x11c3f4881b037a 0x1f34421815f106e 0x12f427540ed81da))) (q (q (w 0x3b422a884082bf 0x1843e640ed9072 0xaec5f188028317 0x33f402286971086) (w 0xfe441d87cd07c2 0x1ccc0c588330b0e 0x54c025815b0306 0xcd406a81111252)) (q (w 0x11c3f4881b066e 0x245c0ad83c2834f 0x6f461282bb1082 0x1fa42c3883b0f9a) (w 0x1f32100c835008e 0x1fa408880cf135a 0x69c1008833008e 0x60c6a641a79072)))) (q (q (q (w 0x62e0c5846e8403 0x1fa43e680cf1319 0xb641e84203808e 0x293c42042238562) (w 0x55c0d388390446 0x1fa43e680cf00c2 0x88e2c38833008e 0x88c36082511abd)) (q (w 0x20f441987cd00c2 0x11c3f485830b0e 0x88c101883a8447 0x20d410588408407) (w 0x1fa406a818a8417 0xaec112418b808e 0x1f3460382239086 0x62c4198585107a))) (q (q (w 0x1fa440d820b01aa 0x22c401418b808e 0x20dc09088b50702 0x1844d680ff0956) (w 0x20f441987cd019e 0x20ec28085830b0e 0x17fc35486b30316 0x16ac37d86f90cf6)) (q (w 0x1dd40bb820304b2 0xce419d8337034e 0x3b402387e91036 0xc2456840619072) (w 0x20e400c88408117 0x12d20c5c0470fd2 0x25a20d3c3a30692 0x33e2101c6470756))))))) (q (q (q (q (q (q (w 0x1a9415d86f504be 0x210441a820b0786 0x140c2c28833181e 0x3b419c833b0a96) (w 0x206c030879302da 0x62c3e681bd1072 0x1fa2112c0470fd2 0x88c0c580471a6a)) (q (w 0x206c030879302da 0x89441e87cd1072 0x9642d586fb0cf6 0x3b607683390676) (w 0x240419987590299 0x34c10542238cf6 0x2bc15d82230d56 0x5b4076898d19f2))) (q (q (w 0x20e440d80610f26 0x1f3402387e9037a 0x2bc1ff40478316 0x3b60918bac80c3) (w 0xd740c5c3a10381 0x89611b801e8417 0x97e02a81090295 0x9b20bac1b902e9)) (q (w 0xb640d64335871a 0x175c2e18872866f 0x12b428943398bb2 0x31ac5ea81ac8677) (w 0x14a20fec1fd1c1e 0x108c3264349874a 0xe661cc8148871b 0xc0c443874d186d)))) (q (q (q (w 0xf0e08583988757 0xf462618af71b89 0x11c26084bf1631 0x191c1c58bc087ff) (w 0x108e069867e8717 0x13f4217885f069d 0x208c63f882088ab 0x49626a812488af)) (q (w 0x6860d082510389 0x2c5c02580ff03f9 0x261c0a441c58b12 0x30645ae44758552) (w 0xc7c0fd88e6891b 0x23b41e4838083f7 0x1ab41bc84ff06fe 0x254049808d03aa))) (q (q (w 0xcbc0e789c883ab 0xf2633d85ff0662 0xa1e02382eb050d 0x39e2256c8dd0375) (w 0x283c45e44eb84ee 0x6f41f4890e8a27 0xd1c40745299c4e 0x6ac21381c08a6b)) (q (w 0x22a0d5c40f096a 0x11a22a6cd8f12c2 0x15f61eb83d90c1e 0x10441eb815f0969) (w 0x1bb20afc46708d2 0x382c00f43cb8796 0x16060de88748aff 0x2ea22c7c0950961))))) (q (q (q (q (w 0x16222c9c4c312a6 0x18922dac89b116e 0x9fc1ff45c9844e 0x1aec2eb84ed1b8a) (w 0x189c311836d1192 0x2c5c5718ae115b6 0xdcc1ff45cd817a 0x17642768dc504fe)) (q (w 0x188c46486bb0bae 0x52457084750c4e 0x17be02386e48b9f 0x17d2000c0470001) (w 0x11c2fb45f5808e 0x183e0238a928bef 0x1a1a1a1c0470685 0x11c4cd461d808e))) (q (q (w 0x18c602386888c5b 0x17a231ac0470c69 0x11c37e45e9808e 0x29e02380a68c87) (w 0xea326c0470d45 0x11c377403b808e 0x1a260238b328d0f 0x306a34bc0471a81)) (q (w 0x11c01346a3808e 0x1aa602387dc804f 0x18da0b0c04702c1 0x11c6b44637808e) (w 0x1b660238b348d5b 0x1112328c0470ca1 0x11c7364445808e 0x16602380588dc3)))) (q (q (q (w 0x308a109c0470425 0x11c6fb46e5808e 0x36602380d88ddf 0x952175c04705d5) (w 0x11c0ce4255808e 0x93e023824e833b 0x7a023c0470de1 0x19c41974045808a)) (q (w 0x1bd612c82a88de3 0x16f436284b10cba 0x38409584ec8dfb 0x189c31186130d76) (w 0xb0c0588bfd176e 0x51468e412b82da 0x1c460938cc08c27 0x79a14bc145052d))) (q (q (w 0x59c20141e781a6 0x184e3098db28807 0x1cce05e8c4b162d 0x1e9a3a4c4d513e1) (w 0x3a7a3aacd95172e 0x1542fb47598822 0x1e1621584b48eeb 0x1e4e50485e90c59)) (q (w 0x221c3d9c16d1061 0x13ec0e047c18f52 0x1f46519801e8f9b 0x139e16284e70bad) (w 0x20643c481171bf1 0xc0c4188307062e 0x32c40bf88c4862f 0x17c39547dd80ce)))))) (q (q (q (q (q (w 0x1fd600f87e9837a 0xcbc17782bb142d 0x189431186650ce2 0xcc17748038296) (w 0x251c198403385da 0x2bc237819485df 0x20ce017863e9037 0x20d61888e490bcd)) (q (w 0x253c2338c8309d9 0x20de33886791306 0xdd400184c10889 0x38c07084ed09e2) (w 0xb432d8615129e 0x59c4ed82a908ea 0x424023402d8162 0x24dc27684f10006))) (q (q (w 0x18ac4a780e30292 0xe05881670c2a 0x42426085a1158d 0x192c2f4834304c6) (w 0x111c04f860b0c1a 0x38c070837b000e 0x1942003c27f02ce 0x2c26083730f26)) (q (w 0x24dc27684f10212 0x185c31186c50292 0xaac13f80070c22 0x1c2c32d866d0bb2) (w 0x59c058802d0006 0x35c6044003892a 0x56c02d88fa800f 0x3a8c0b88021000e)))) (q (q (q (w 0x15fa003c01f01ae 0x265c3bb402d82b6 0x7a023c01f0b0a 0x56c30d405b825a) (w 0x1c13d8173124a 0x1c353827a813f 0x5b43c74007813e 0x1ecc3d440d79002)) (q (w 0x59e27d8dee825b 0x2d9408c840f0971 0x5d402f8b25083e 0x65409687d3090e) (w 0xd1c0b381b90a8a 0x4b6492865f09ba 0x17c0b3c5871649 0x4b60968e03124a))) (q (q (w 0x6c040840902cd 0x9440ad8def124a 0x14d41d3812c82cf 0x197c00d8e5f00be) (w 0x56c6f7892504a2 0x5d40b38e02825b 0x15841e7412d825a 0xe4407e836918ce)) (q (w 0x3f612885470b36 0x2a344dc85871c05 0x20402f8b2501fa 0x28441687070382) (w 0x197c00d8e5f025a 0x56c12889251bde 0xbc44af8e4e81fb 0x59e10a83c8825b))))) (q (q (q (q (w 0x14ec2df8bc10e29 0x25b438185d90bae 0x34414841718a06 0x7b60f6801e84a3) (w 0x11d2131c5190b4d 0x161c6e7427b8162 0x9ea13fce7b1b7e 0x2394603427b8592)) (q (w 0x24ac51882f28523 0x9ee12e827a86d3 0xdee52089391135 0x97c57486a90339) (w 0x1f1444c862b129e 0x3424179419d8986 0x97e32d866b1256 0x205c6cd8c3f0ea1))) (q (q (w 0xf64354814c8723 0x253c6ed84ef0c5a 0x21cc2ea43a78c56 0xe9c33c870b0666) (w 0xf26345862c874f 0x1116410810b1001 0x3972223c4c30f55 0x12c225cc42d0232)) (q (w 0x7a146c299051a 0x69432340e981d2 0x32c6a241a588de 0x11be21788268533) (w 0x14662538b510bd5 0x202a29ace0310fd 0x7843af40d781ae 0x20b2120c23f0482)))) (q (q (q (w 0x136c2078547803a 0x4fc14783208b43 0x2842168e9b0b42 0x24945628ea302b6) (w 0x26c2147cac50232 0x5ca147c28f02b6 0xa66151816f0532 0x2c92151c5850f45)) (q (w 0x1c1c49245a18b0a 0xa641d4460b8532 0x72c16b43a98c16 0x1660d980588397) (w 0x1f320d9c441003d 0x33844ca42d79792 0xb5c3d144418576 0x14d44928583003e))) (q (q (w 0xd142a342d78532 0x24940ad8ac505ae 0xb5e14c8ea30532 0xa6459285870a69) (w 0x31c1bc42d785ae 0x70404a8d788a8f 0x31c05084fb08ee 0x16142b687a28c17)) (q (w 0x4ec14a81ad0442 0x11dc07b801b012a 0x284063815b1762 0x192306c299164a) (w 0x3c4041807b04a6 0x159c3d1406582b6 0x27942d3858509ea 0x166c29d85d30e06)))))))) (q (q (q (q (q (q (q (w 0xa0c12e825308fe 0x16fc1018b25180e 0x19400f84dd0f82 0xf1410180e50c1a) (w 0x70406b8043079a 0x31c1d48299051e 0x3272032c2d709f6 0x20fc151407b8936)) (q (w 0x15ec3d140e5964a 0x2faa078cb250b0a 0x94c2cd87c10a76 0xa0c52086671192) (w 0x394078801f131a 0xcfc18180d709ba 0x50c23f80ff0126 0x194021860b027a))) (q (q (w 0xa640ad807b0382 0xb5c27d80c70752 0x2b1414c89250142 0x19614c8ea30532) (w 0x1ee054831d0275 0x135a072c35b0381 0x1940ad8041063e 0x3c64928ac51d46)) (q (w 0x6c6fe81e10e79 0x28403d813d035a 0x1940ad8117018e 0x3c44928ac51d46) (w 0x6b4135838c80f7 0x28464e801b0382 0x7fc4168117018e 0x2494078807b0086)))) (q (q (q (w 0x1940ad8ea3158a 0x10e0ed801e8037 0x6e03280450035 0x11f2032c18318ed) (w 0x1e0a03dc47b08da 0x1e8c3ed81770c36 0xbc2078c15b1056 0x17d4748413d8da2)) (q (w 0x5de0638ac08287 0xab40dd830d0395 0x196435d8a41106a 0x189c31186651326) (w 0x2f458b8adb0c4a 0xd44740418384ba 0x72e1f984e507de 0x1b84234836d09e1))) (q (q (w 0xab20edc4d10d46 0x188c4b685890016 0x16fc57e41e1817a 0x10b406884768407) (w 0xa664a78e70851f 0xa8e3c2845f0db5 0x2bf216bc6f50961 0xaa21c6c4ed0dfa)) (q (w 0xfec31743a98cba 0xab612e82ac878b 0x208443c8b1510d5 0x93400f43cd8ef6) (w 0x7de0fb801e88bf 0x16a2236c26d003d 0x21da26bc9111a0e 0x1dc00f405d80ba))))) (q (q (q (q (w 0x43e087882280ef 0x36fa272c4c318ad 0x1e9a2bdc27f161e 0x100e41788550806) (w 0x33fc1eb82990cb5 0x1cc6e242999d06 0x15ee2bd8e0680e7 0x2862201c40310cd)) (q (w 0xffa292c51b0a4a 0x35b453d828b06ea 0x38407184ed1b8a 0x260c30b86bb0e06) (w 0x2dc75a8aaf0d56 0xa2e0e2801e81c3 0x7c72b88b70389 0x7f60fe801e838b))) (q (q (w 0x9b619a831f04d9 0x7a19ace570f1d 0x2cec2d745a9836e 0x130c20b85bf014e) (w 0x371435d89e51306 0x5341ec84f08b5f 0x119a305c8db042e 0x232432c897d09ce)) (q (w 0x183667c801e89cf 0x20220dcc1b9003d 0x104456f46119aa2 0x192e148801e8c2f) (w 0x18b232fceb1003d 0x202a336cb790d36 0x2fbc00f46118c22 0x1bd6466886a8da3)))) (q (q (q (w 0x1f9a116c3270459 0xc1c10843278046 0x2ec2fa85e9033e 0x19ec4808ca1029a) (w 0x1b2427881070d8a 0x1fcc0fa872d07f2 0x200237ec7eb0f5a 0x2f46ef88050c16)) (q (w 0x85c2be83288e7b 0x18466ef86108afb 0x38544be84e700b9 0xb6c668405d92fa) (w 0x176446f8c148ebf 0x2f4156477b8a76 0x377c20f8818855b 0x107e0ca8809100a))) (q (q (w 0x1fe23c9c0bd1b4d 0x14843d080bd0b06 0x93612688ac8f43 0xcd237bc5bf0ded) (w 0x90460343359be2 0x377c1e888188483 0x1aea3d9c80b1012 0x24421c6c38d0ab2)) (q (w 0x156626184ad895a 0x10e22e6c2c50b99 0xaac278836d0026 0x25b44a78469186a) (w 0x19e40f584d1020e 0x37c40f288b90ce2 0x1fb2009c2c50616 0x9d44c647cd8312)))))) (q (q (q (q (q (w 0x1ff2042c0850fa7 0x1f9c3f2898f0dfa 0x2a8c3a246fd832a 0x4a3edc8170f4e) (w 0x2f4305884b0f6a 0x5e45098acd1aae 0x6ea305c12909e6 0x77c3f54827960e)) (q (w 0x121c00941df817a 0xfe401e8d0a8027 0x18ee31d82a6807b 0x1622115c22b12a9) (w 0xa44120482d9c22 0x11541b14241837a 0x13f40de8e27130a 0x22bc1858a409073))) (q (q (w 0x280241dc82f0ffa 0xa5c669883d815e 0x210e03182409083 0x1d04696847f18ad) (w 0x16fc2618d350576 0x202c40b841f1032 0x37fa20fc1bd07a6 0x1bcc524485f9bea)) (q (w 0x33442f4867910a 0x353c547886910bf 0x219c1e988870e8e 0x106c1c4486f8216) (w 0x22fc31286650b32 0xce43a088688837 0xccc179830704b2 0x8ec15d81ef065e)))) (q (q (q (w 0x21bc57482531a6a 0x1aec20d88870f8a 0x188c33288c90ce2 0x145445f86250c4e) (w 0x42c43381bd00d6 0x18ba437c01f083e 0x22640e388c700ce 0x12c15d80630f8a)) (q (w 0xc2c1838305035a 0x28041488241180e 0x514225886f015e 0x42c0de806b07a6) (w 0x2922437c01f083e 0x21bc43ecaed1b12 0x16141e9841f0216 0x123c1d3441f803e))) (q (q (w 0xc5418c81090926 0x130c4f88a4918ae 0x1f946d888190b7e 0x20343d78801102e) (w 0x18ea1d3c5151016 0x196c1998c150392 0xc1c182819d0cf2 0x974162837b08ea)) (q (w 0x130c3e288990ffe 0xdea0cec10b1492 0x221c3f8886f8616 0x29220cec10b033a) (w 0x208c418888b8986 0x42c433819d111f 0x67628a841f074e 0x75c69a87a5066d))))) (q (q (q (q (w 0xf6c7154337837a 0x2f473584ab07ba 0x105c08583370506 0x249475180d709ba) (w 0x5140ce801b032a 0x106a0cec01f07a6 0xe9e085830b107a 0x8c41c8d570e2a)) (q (w 0x1cf40ca43db803e 0x1f9422a83dd9016 0x6741ed85851026 0x222c3ff441b87a6) (w 0x2c42e7441f8fe2 0x12ae44c8d9f0ed2 0x221c2e7845510d1 0x11540ca45cf9132))) (q (q (w 0x173a3d2c0bd0e7b 0xb1408587a50b32 0x16141e9887c8b9f 0x20f42e7888e907b) (w 0x106c0858867083e 0xf6e1e9819d07b6 0x34d411d88390109 0x3ea042c253037a)) (q (w 0xd3c19181ad0122 0xd1c3038543003a 0x3da07dc4fd192a 0x2a4167849d0122) (w 0x18cc2a281ad000a 0x1e8c27e8c9501f6 0x2b1400d815b1d46 0x5140ce83db124a)))) (q (q (q (w 0x2a600f858507a6 0x1d6c63982d30f91 0x366469a40fb90ee 0x93c0938840833b) (w 0x125c24886231326 0x2ea44b886710ce6 0x6743ad80fb05a6 0x112c43c85bf0616)) (q (w 0x21dc404886d037a 0x1934351824e81f7 0xddc21e89930e22 0x27c433980b906f6) (w 0x3a1418588f112e2 0xb1443c85bf1be2 0x21b43dc80fb0fde 0x3672093c8771012))) (q (q (w 0x4c39e419d828a 0x21e441c87ef0f4a 0x21dc0ce812710d6 0x21b44048821185e) (w 0xf4c00f80a90f72 0x49e1d3801e8153 0x37c442b42cf915e 0x207440288550fd6)) (q (w 0x215442f8d968647 0xfcc4be87ce87b7 0x1abc55a86270726 0x106e20b810b123e) (w 0x121c12e82c51d99 0x330c1f7441f931e 0x32841838e8c8923 0x19ec2f485f50422))))))) (q (q (q (q (q (q (w 0xca439686c5009a 0x12c24883f30812 0x1fcc3d680bb0836 0x107c3c98da70fe2) (w 0x84620b810b028a 0xc2c1d3837b0fd5 0x355442a8857003e 0x107e0a2881d100a)) (q (w 0xb440ff83af0ca5 0x86462b83151a72 0x202c1e884c31be6 0x205c3d7864708fe) (w 0x130c05342198a96 0x6543d7880b1bbe 0x16fc28a854b0432 0x153c69840a7902e))) (q (q (w 0x1ecc1a881950986 0x389c607880b1bbe 0x140c409801f037a 0x205c40c85bf014e) (w 0x29e054841f1002 0x267210cc2cf105d 0xe9c22580d30522 0x7c1b081bd1372)) (q (w 0x90400f40d380d6 0x369c02580af0483 0x221a167c4870836 0x6541678823024e) (w 0x12c20d40d381a6 0x221c0ae8195047e 0xe9c35b8c0f0b2a 0x140c00f806b037a)))) (q (q (q (w 0x107c053821901a6 0x139440540a78152 0x34e40b864708fe 0x34c0ca80bd0c21) (w 0x1f946d888190b7e 0x29c054841f102e 0x2444025881a81a7 0x19ac315891f117e)) (q (w 0x86608587fd1076 0x12640ff850f17b9 0x1d4a167c769047f 0x9ec167886f047e) (w 0x8fe3238361053e 0x8443f384d71061 0x5c44954211832a 0x24143864171858a))) (q (q (w 0x16fc0d285d30096 0x14ec0b888310ea6 0x9ec6078bc1035e 0x11fc14f850304ba) (w 0x8641088647047e 0x107c05380d30216 0x121c57140a78152 0x34e45387f91102)) (q (w 0x49e40e812710ad 0x21441138e7b1091 0xc8c2cc86730f4a 0xc2c09387eb1cb2) (w 0x20744028d5510ae 0x49e05380a9028a 0x1f4a0b8c0a70fbe 0x8460de8223015e))))) (q (q (q (q (w 0x8664058ddf1b89 0x34d415d82110d8a 0x20040b8801f1032 0x66c59b423f814e) (w 0x13041fe83ff0c6a 0x17642768329097e 0x22bc0ae88870bae 0x1d1c362870d1132)) (q (w 0x8c15d83a70422 0x65428a87e91a6a 0x49c11f8171003e 0xf1c2cd4171814e) (w 0x90c29d850f021a 0xccc2ec849903fe 0xc33d88c90ea2 0x371450186c50d7e))) (q (q (w 0x202c3d7880d08fe 0x205c40c87e51b62 0x10440bb419b9002 0x1b3c1c9804b0d5e) (w 0x191c56b896907de 0x1664443417786c2 0x1c9456080af15c2 0x100428781ff0842)) (q (w 0xcf423f817707e6 0x2d6211fc10b0c8e 0x130c20883f313f2 0x11fc411845702ee) (w 0x8fc418810b0c8e 0x191c1b0833d0336 0x5de0b88127014e 0x22f46c081d30be5)))) (q (q (q (w 0x197446483190666 0x1afc0f285c70cf6 0x8642618afd0d8a 0x1ebc40681951016) (w 0x1f946d8819b902e 0x5c405388011032 0x8dc2c5844c847f 0x5060a0859707de)) (q (w 0x10a400283cf0359 0x5041ae81c104f7 0x50627e86dd192a 0x32540a0827b0a1d) (w 0x17343ff414189fa 0x9ee44c815d110e 0x9ec6c28ac31329 0x18944d98b290de6))) (q (q (w 0xfac0258393123e 0x22ba167c10b07de 0x1724488427b84f6 0xe9e08587fd0de6) (w 0x130c6e282270d79 0x89e085898f0fe2 0xb141d7c0bd0b31 0x9ec18583a7044e)) (q (w 0x42c167835101a6 0x20bc2ac882281a7 0x65406987e71062 0x5dc0a0823f02e2) (w 0x1fe2069c0a7024e 0xeec4ca4227844e 0xc2c11380bd0b32 0x2b82113c10b04f6)))))) (q (q (q (q (q (w 0x20bc41180bd090e 0x34c1f982270fce 0x65411f810b0282 0x5c409380a702ee) (w 0xaec3e440a7803e 0x303c0ca84df1a6a 0xc2c0de80fb0a06 0x7c43b880910f2)) (q (w 0x1a6c20e801081a7 0xff4266862d0d16 0x137c19481bb07f6 0x65443b886d10d6) (w 0x84435586c50fbe 0x1fa469a87370576 0x211c06988790a2a 0x29c41080a9003e))) (q (q (w 0x11fc0d7877a81a7 0x3ee3238c0f1782 0x3a143e487011add 0x2a442388790616) (w 0x34c3f782c51012 0x49e053882110ee 0xfbc1e382350b35 0x23cc1f98ad712d2)) (q (w 0x21ac29d801f09e2 0xd8423f833d0bb2 0x4c43541718c8e 0x253c0b881951ade) (w 0x37c433a86791192 0x1fbc162812710f2 0x2024410887701a6 0x29c3dc886d108e)))) (q (q (q (w 0x51459240a78152 0x5143fa892481a7 0x49e05480a701a6 0x1f0437a830b0ded) (w 0x6540a280d709ba 0xa0c0ce816d0036 0x38aa0b8c0a7024e 0xfb41f5804b06a2)) (q (w 0x20bc7358e330726 0x105c0b884451002 0x2a40698409033a 0xa0c05e8145124a) (w 0x29c00d8195024e 0x16b4137832082e3 0x20fc050820b0b46 0x13f40a081bf178e))) (q (q (w 0x94c03f852c8283 0x50400f817780be 0x2b14204815b1d46 0x2a40698171024e) (w 0x29e0538145124a 0x377a054c40902ed 0x652093c47f0c8e 0x50623f84870c8e)) (q (w 0x26320b8c4350415 0x17e43704177818a 0x17c0de890e833b 0x22ba0dfc925003e) (w 0x6f469a823b0656 0x1344277420b84a6 0x2ac383421187ea 0x1fe0c3804100fe))))) (q (q (q (q (w 0x18bc14881c71339 0x1f1444c8305015e 0xccc1978223062e 0x34d422582bb1752) (w 0x2ae33d8067037a 0x37d44648dff0bad 0x273419980af0cea 0x11fc6f68dde844f)) (q (w 0x2bc6fa8b3c846b 0x44c38684bd0446 0x8d43e485d718ae 0x20642df8d350576) (w 0x205c405801f037a 0xcba111c0a70946 0xc2c311867119e6 0x21543a288af1a16))) (q (q (w 0x33444184f0846b 0xf431181950d76 0x221c3a38cb11a16 0x1a8a01ec0af10ae) (w 0x1cec0a48ae90c9a 0x188c4a784ef0e52 0x19e41ec805700a6 0xc2c5d5893f0ce2)) (q (w 0x2340488576847f 0x24fc35b804b137e 0xc2c66b82430b2a 0x210c0578235007a) (w 0x29c00f8145037a 0x100c3b3403d8446 0x514442820b066e 0x12ec2b28ae68417)))) (q (q (q (w 0x3fc1488df50cc2 0x27344638227015e 0x11fc6f64227837a 0xc1443983390352) (w 0x1841764235860e 0x19c43118663029a 0x8d41134061865e 0x215c44387c515d2)) (q (w 0x7bc10580610616 0x34d411d804b0576 0x112c39586c50e1a 0x14540de80ab04a6) (w 0xf601e8223014e 0x39f2055c4f71579 0x19c42f185e50d8e 0x82e31286231326))) (q (q (w 0x258a01ec03d003d 0xd4427783e10726 0x19e423d8693129e 0x273419980af0ce2) (w 0x13bc46a85d48447 0x124c18a825510e6 0x1a5c36b422791b2 0x23c44f882358a82)) (q (w 0x88c1228247044e 0x23641ee847f0926 0x29c28a88190b7e 0x1f9440b87af101a) (w 0x20141fc80531b62 0x88e01e872f1016 0xfa113c0b90be9 0x1bc1088605041a))))))))) (q (q (q (q (q (q (q (q (w 0x18244a786a905da 0x19dc33c81070cc6 0x2eac3ed893f0ce2 0x9741fc88450616) (w 0x1ff43a281f9115e 0x13ba01fc1450f86 0x253c318806f077e 0x124c247864d0c12)) (q (w 0x1f7405c86770cf2 0xb1446389cd0666 0x1f1444c87471962 0x1b2c055406f8ffe) (w 0x18740cb869d0c1e 0x142434483430c62 0x8445748107099a 0x253c0a587ab0bc6))) (q (q (w 0x19e431189e51326 0x16fc5d586710ce6 0x8fa037c06f0616 0x7d4585886f028e) (w 0xfe0a2803f00de 0x1a043318033044d 0x19c412e8e850616 0xc8c3f58e5910ae)) (q (w 0x128c28a803f0f6a 0x1aa4175403f814e 0xaf433585f10c56 0x1be1238245045a) (w 0x24ec0cbc0b90285 0x1f6c083806f1d0a 0x7e4457825d048a 0x22543e187fd0e8a)))) (q (q (q (w 0x27d4153406f828a 0x26a20fcc63d1316 0x17d408386c908fe 0x65405780b903f2) (w 0x9141238c41154a 0x22643a3825d058a 0x83628a87ff0f8a 0x1bf44c782cd0f91)) (q (w 0x82c68580af1352 0xa7c3968245048e 0xf42a580a70f5a 0x82e2df82230616) (w 0x644104869703f1 0x27c428381d306ee 0xb14478893b0f92 0xc2c2df820b04ba))) (q (q (w 0x1bc0538515041a 0x152c01e8223007e 0x21bc0a38e848417 0x82c0fa8b0b058a) (w 0x88c01f806f028a 0x89a0a3c54b007a 0x21bc7428681020e 0x1ed43f58e5910ae)) (q (w 0x145401f806f028e 0xfe111803d0a96 0x10f41bb8993049d 0x27c4478806f8ce6) (w 0x9746f885df0f92 0x2654029830b0b7e 0x212439c88870fe2 0x88c01f887b110a))))) (q (q (q (q (w 0xfe01e80a70946 0x18b4365869b0155 0x844574848f0c3a 0x2794464894f0bae) (w 0x19c433a867908ba 0x128c28a833307ba 0x202c402880d014e 0x1432029c8170b7e)) (q (w 0x8d20a3c0ff085a 0x27c4478849303a6 0x13ba0fac5bf0f92 0xf642fb820b8d46) (w 0x2ba40a3814b00aa 0x189c35f80af0172 0x7242ea88c912de 0x2034033862f03a6))) (q (q (w 0x206418c83150f5e 0x16fc02983dd03ea 0x1f946d8880b1032 0x14544068805102e) (w 0xfc01e80a70a96 0xfdc1aa83e080a7 0x1b2c2fa869700ae 0x10441c985ab09ee)) (q (w 0x152c25e84b5096e 0x83c1fb8688828f 0x179447084ef087e 0xbb41088147134e) (w 0x1a4c4f28993129e 0x19e407f81070cc6 0x2eac17786710ce6 0x836185825d0a96)))) (q (q (q (w 0x1c4c10a81470bcd 0x198c317869505c2 0x8b415e86690cce 0xc2c12e854b039e) (w 0x65a0a3c10701fe 0x51c49d8e850412 0x83412e854b020e 0x133427b8418828f)) (q (w 0x17dc27786cd0d42 0x2c5c02a805707b2 0x18ac4a782e10296 0x51c41d866b0cce) (w 0x1f0c44a854b0946 0x21543fe825d115e 0x1b2c34e80aa828f 0xc4c34b8343090e))) (q (q (w 0x1eac1088ae9099a 0x27944c988c9129e 0x19c433986750cf2 0x82a055c5bf0fe6) (w 0x65e02b83d90c9a 0x6544c783130375 0x65c0a680af1352 0x253c46482f115d2)) (q (w 0x1c7438c89010bfe 0x85410485e30e3e 0x2eac5d481cf0c5e 0xc2c2df80ab0d8e) (w 0x1fcc3d6829f0ffe 0x2ae2a584a30a2a 0x1f820d3c1a70af1 0x69c07f88c70472)))))) (q (q (q (q (q (w 0x6543c4848d081e 0x22f404581af015e 0x25b4331892b19fe 0xb1412e83330ce2) (w 0x267425e8b468117 0x12c1ec807f09de 0x103c0d3407f830e 0x2a94057847b06be)) (q (w 0x6a423f8d9f00fe 0x253c3818ae90672 0x72460a865b12da 0xc1431781c703a6) (w 0x19c28a8303060e 0x22643e282c504ba 0x1fe080878901fe 0x72410485f503f1))) (q (q (w 0x24ac67f82ed001e 0x226c338896d0cc6 0x152c28a810700fe 0x22643e282c504ba) (w 0x1f8402a814280ff 0x195c31586650296 0x18bc0e48c150cb6 0x11d418383050172)) (q (w 0x2264045807f06f6 0x94c033854b0f8a 0x156162825d003e 0x141c03fc5f70d45) (w 0x41c0c880b90926 0x3a143e488f113e2 0xc2c2df886f1276 0x97416280550117)))) (q (q (q (w 0x19c02981470156 0x1454053803d007e 0x124c268843880ab 0x27c408380b90bd6) (w 0x21bc74289e50f92 0x215c338825d0616 0xc8c3f58e590f02 0x51c02a884b0f6a)) (q (w 0xfc02980670a2a 0x1ba01fc0a7007a 0x1f2447889f10202 0xc2c2df886f1be2) (w 0x221444387f1132a 0xf4029803f10f6 0x65201ec0a70946 0xfe42a848707b6))) (q (q (w 0x1f92029c839003d 0x29c0b2805307ba 0x185c1a74055807a 0x3fc31b852b0176) (w 0xf4029406789fa 0x253c0cb8b1680df 0x24fc33886790c46 0x2ae18583531756)) (q (w 0xaf437086430dd5 0x1aec1978211039e 0x189431189930ce2 0x260c21b41438902) (w 0x193435d81478d42 0x2c5c02b83df032e 0x2ac1178143029a 0x1f0c3fe88af0616))))) (q (q (q (q (w 0x8ba055c353112a 0x1bc0ef80ab090e 0x29c2518165032a 0x51a037c055007a) (w 0x19c402b83df0c9a 0x77c6f885b51172 0x7c41c87f1132a 0x59444381950616)) (q (w 0x15401e80a70946 0x15603788850f76 0xdcc1db83c90021 0x176419481bb0822) (w 0x260c464894f0326 0x19d433c85bd0b8a 0x14545d489710ce2 0x3962008c4870616))) (q (q (w 0x215c0ca801100a6 0x201442580a702ca 0xf402a884910aa 0x37d40498e5c8023) (w 0x112201ec1bd131a 0x2e0c25e840f0226 0x1562078ba680a7 0xf600f85ed0079)) (q (w 0x20ea02bc011014e 0x1e1c2bc80ff1c76 0x9740ca80bd0a9a 0x205c3fe888502d2) (w 0x29c1d2806d00ae 0x189c5a6406f8022 0x65405e84e7148a 0xe9409387e502d2)))) (q (q (q (w 0xb1407f8ada8157 0x44c3ff857904ba 0x7943ff41438616 0x50c0a3c4870892) (w 0x5a40ca8ba7097a 0xe9403680570156 0x1be0378011014e 0x2ae44380bd1d09)) (q (w 0x1fc44ca8169032a 0x29c008806f1016 0x2f4273405780ae 0x4402b82d480df) (w 0x19741ab4011814e 0x169c05781af0df6 0xd7c27a847b0a6e 0x103c2a1849b16e6))) (q (q (w 0x20c42df80270ee6 0x1f9c12e88250f62 0x20bc0538ba71002 0x3fc01c8ae0804f) (w 0x65424380bd148a 0x1ac3f3810f004e 0x208c41780a7028a 0x26a2013c011103a)) (q (w 0x15e0ff8039818e 0x65424380bd0af9 0x1ac3f3810f00ae 0x29c0a280270746) (w 0x4440e8823105e 0x18b40338ae2804f 0x84426683d707b2 0xd4c10b81bb0652))))))) (q (q (q (q (q (q (w 0x121c01187e703be 0x9c0b28831032a 0x200441287b1014e 0x4440e8823105e) (w 0x20c42438052804f 0xe940b4806d032a 0x29c0138823105e 0x20fc25740538022)) (q (w 0x9c1d280530526 0xd3a008c0a70022 0xcdc00f40278862 0x6c4928ea300a7) (w 0x17ba02bc011028a 0x175c10481f9077a 0x74c3d582ed0bc6 0x6a418585bf1262))) (q (q (w 0x264c33887030f82 0x22f432b896d0cca 0x15c141899504ba 0x35c0ca854b0a2a) (w 0x21ec3dd801b09ba 0x15e008814502da 0x1541ae840707d5 0x29c02b8067874a)) (q (w 0x5140088925158a 0x2b1426c802680af 0x51456280a709d2 0x15e02b80278022) (w 0x1c744c1894f02bd 0x166c2b885e10e26 0x2f43e5811904a6 0x150c206806b0506)))) (q (q (q (w 0x12f420788310b7e 0x208c2438145124a 0x1b640e801b032a 0x4fc048801d1449) (w 0x28425a81ab0642 0x2494751815b0232 0x20bc0a28ac500da 0x19c053801100ae)) (q (w 0x444928ac5014e 0x37d2008c027028a 0x2bc55c401d88e2 0x40426a8a010dde) (w 0x85434440278616 0x178c1088ae9099a 0x264c4a78bab0f56 0x1c34382870b0cf6))) (q (q (w 0x1d8a02bc5bf0616 0xaec1698c07018a 0x14ec2c280570baa 0x15e2df85030d6e) (w 0x1c1467c82591185 0xfc5c685d30576 0xc2c2df805710a2 0x1adc0de853b0e2a)) (q (w 0x7c6ab8a130a06 0x22343df807e807f 0xb14045871480af 0x355c01f8acd04ba) (w 0xfe0088a1315da 0xfc033c5a10f45 0x1b9201fc011028a 0x8445748631091e))))) (q (q (q (q (w 0x4401f817880db 0xa7c16280fa807f 0x328412a407f8c8e 0x2bf438683fd0cf6) (w 0xaec2e9870f0f92 0x14ec40c8c250b7e 0x1fa435b81bd0e5e 0x205c4058127003e)) (q (w 0x22e281880d0f5e 0x22bc01380550f0d 0x7c713852906ba 0x22c44a87c3110a) (w 0x9e2818423032a 0x12c48080551d55 0x14ec0d4890f0e1a 0x1adc0de852906ba))) (q (q (w 0x140c0a284231c4e 0x22c6e08b8d003e 0x9c2118195090e 0x27fc2a8806080ab) (w 0xaec18585bf0096 0x34d429d8887121e 0x22043ea86b7037a 0x654045802700aa)) (q (w 0x22ba013c5030846 0x2bc06387251d0a 0xab202ac7fd0cfe 0x25b40f085f5072a) (w 0xcc41778671020e 0x15d40ce406184ba 0x1b1427785e70772 0x14b43a2408b8e3e)))) (q (q (q (w 0x43e1218207048a 0x1aec0ed808b09d9 0x189c311890112fa 0x17e42f8862f05d6) (w 0x229c3e18895021e 0xb04457830b017a 0x184087c7fd057a 0xc2c3fe87c30582)) (q (w 0x2f44578e85115e 0x1ff400f8055032a 0x9c28a8817110a 0x1560538011007e) (w 0xd840ff82291799 0x76a030cd0f0c8e 0x65405e8d19070a 0x19744a7833300c2))) (q (q (w 0x1c2c1f981eb0cf6 0x175c46c8c570e1a 0x36c440c85bf0f92 0x1ebc40581270fca) (w 0xfc0138503101a 0x18602a80a70022 0x17d46c780091bc9 0x7c40f98623033e)) (q (w 0x4041988bf90ce2 0x6ec0e583288013 0x1bc62086bf0096 0xfba037c25d017a) (w 0x3e40e0804b0706 0x1044048842715be 0xdbc1a0413f896a 0xca4557870f0d7e)))))) (q (q (q (q (q (w 0x16fc14f813f07e6 0x1dbc0508119097a 0x14c209fc487024a 0x29bc28181a11952) (w 0x1014407850e8287 0x3e407b81870286 0x1454050813f015e 0x1dbc1858147053e)) (q (w 0x2f1424387ff024a 0x7c1858147097a 0x2cbc4ca82c50ffe 0x18403f81950576) (w 0xfc02a80a7004e 0x1ffa07bc0110a06 0x1be2438b8d00de 0x3dc03780ab0fe1))) (q (q (w 0x154030807f032a 0x4401f80270a06 0x2a400f4027814e 0x56c01f81bf00ab) (w 0x440a28925158a 0xfcc6874027804e 0x31c392406183fe 0x1f9c41780fb0cfe)) (q (w 0xc3c27c86ac80ff 0x199435d8a410376 0x2b84312862306da 0x4047178d8f15c6) (w 0x18da055c0bd090e 0x13b40c186bb03c2 0x203c0e040f784ba 0x17c407b86a306d6)))) (q (q (q (w 0xb1c243831109f2 0x2ac3b982c9057e 0x104a07bc7b1104a 0x11a4083800d06e6) (w 0x2c5c2c48329186a 0x1af435284d10ba6 0x230c22487050c4a 0x16fc05e848704ba)) (q (w 0xd440258758801b 0x136c08683ed0966 0x3dc1a5839f0802 0x20bc05587730232) (w 0x144c3f387b1104a 0x121c41885bf001a 0x1f9c12e807f032a 0x29c01f850300d6))) (q (q (w 0x20bc40088250f62 0x9c41180111056 0x24940358054801b 0x514006815b158a) (w 0x360138011007e 0x284a013c085003d 0x5dc03e403f8022 0x34d464d843104ea)) (q (w 0x44053806b803e 0x1843b3407d801a 0x11fc080812b15c2 0x19ec69140618c8e) (w 0x103c276849b0d8a 0xc2c274847f097a 0x2bc0308787115e 0x205c323842b1582))))) (q (q (q (q (w 0x2b7a030c7fd014e 0x13c34f86e1083a 0x18bc0b0819f0bf2 0x7cc00484d3099e) (w 0x96c37782c103e2 0x15346c788530732 0x2605e81010612 0x12c416810f127d)) (q (w 0x101429b83ef035e 0x1ff405e835d0a86 0x13a203fc8af0616 0x1e1c00f807f081e) (w 0x128c03081950012 0x229c40b87c3112a 0xfc05387fd0022 0x51426e888500fa))) (q (q (w 0x446ab4009801a 0x18600681e6807f 0x12f44de8b950b65 0x253c45581bb0a76) (w 0x19ec2de86631306 0x2ea44b886710cf2 0x34d415d87150616 0x440538487003e)) (q (w 0x1840ca803f001a 0x19c0088aed0012 0x532030c011028a 0x1fe0cb864d0172) (w 0x22e40a580b90ee9 0x22343df806d00fe 0xc2c162858515d2 0x19e44a786710c46)))) (q (q (q (w 0x1544510406d9be2 0x1ddc61d8da31716 0x464448407f828a 0x264c036885100fe) (w 0xb1438a8df10ce6 0x182c38a406d83a2 0x51401f806d032a 0x240068011014e)) (q (w 0x19c0088aed00c2 0x59a01fc011028a 0x209c4d386c50aa2 0x1dba030c30b0376) (w 0x18425e84d509d2 0x1fe44c787ff032a 0x1860e887e50fe6 0x11fc560833f0545))) (q (q (w 0x6ea033c6470856 0x1b605e8487071a 0x2f445c84e90225 0x3fc21884b480ff) (w 0x1b425e82c500fe 0x1841628067032a 0x2403e803f0022 0xb5a030c0a7001a)) (q (w 0x2b042eb80af0b7a 0x1b6323842b08fe 0xd640e6848b0bb1 0x1a8431e8437036a) (w 0x41c32685f50d1a 0x16d458b8d190016 0x23240368195017a 0x19d4311896d1306)))))))) (q (q (q (q (q (w 0x221c1858df10ce2 0x202c3dd87f1132a 0xf4c251851500c2 0x34004807d007e) (w 0x2a43ea4009814e 0x5144928ac502b6 0xfc03e800902da 0x440bc40098022)) (q (w 0x1c94033400b8012 0xd84215847d018e 0x20bc411807d0016 0xfe00480a7001a) (w 0xd441f78405081d 0x363c234804b0ee6 0x1aec4808983029a 0x121c25e81bb0d8a))) (q (q (w 0x13b42748a5480c3 0x3fc58b86230d76 0x2f42188061096a 0x3401f8195090e) (w 0x1f9c411882f1002 0x29c005800900fa 0x2b1402a89248013 0x1f4005800902b6)) (q (w 0x7a004c011028a 0x90c12f400b9086 0x3648f88c70c56 0x24ac17981b11065) (w 0x3201fc96d0cc6 0xda2006c10b058a 0x178a030c96d0cc6 0x328c2cf80678512)))) (q (q (q (w 0x6457c832280db 0x27c438f82c50cf6 0xc2c33785bf0f56 0x36f203ece071b7e) (w 0xb140fa407f8032 0x22243de87f7041a 0x24aa042c30b0b0e 0x19c412e851d12da)) (q (w 0xc8c42787eb11de 0x1f413f807f010a 0x19bc6de85bf0616 0x2160048e071b7e) (w 0x24c0968cf70329 0x90c11e855b03de 0xc2c5d48bab0576 0x264c5828388814f))) (q (q (w 0x19c4339866312b6 0xec421d40a98616 0x13bc66f803106e2 0x253c3898b291b8a) (w 0x20ec33586630d66 0x3adc02580a9014e 0x2443b8c8f0216 0x205c457830b07a6)) (q (w 0xac42ff87d88063 0x23fc2f382370e3e 0x2e9c2f68ded097a 0xe941858ba90576) (w 0x2d2c2f340a783de 0x19cc331899305e2 0x1c4c6e140ab8ce2 0x29c3fe822d0cc6))))) (q (q (q (w 0x7bc0558ba91756 0xdfc2b3856f0ae2 0x7c0188b8f074a 0x225440b88af0616) (w 0xc62a580090a02 0x1ebc0ca8ddf0b5d 0xaac0578dfe81ef 0x12942ea84110a3a)) (q (w 0x1afc32e895b1192 0x13bc1da86c50d76 0x123c2f086d90d12 0x3e62618c570926) (w 0x175429f83c50d0d 0x1c644a788c909de 0x315c24780f90e3a 0x1b6427740f98986))) (q (q (w 0x19cc33c8993129e 0x123c24980f90666 0x27c462b83150632 0x130c00c87e51b62) (w 0x20442df87af101a 0x7ac6ee846681f3 0x6546ef80bd113e 0x1dc207dcdb10fca)) (w 0x3ec25c8963015a 0x20241d280190fca 0x2440c85bf01f2 0x3ee04280310a96))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363152390),(1,164713282907300581937537245383196120678425),(2,1058472920119418994),(3,10671104033),(4,15503671327),(5,8523323604192969539728),(6,29079316804681810943363550983938629646),(8,129208119935007),(9,1393961288191071237026515345867653634431639574),(10,69823841746828046554751146),(11,20771337597365770280435595472101703706),(12,126456119107681),(13,1761313),(14,968389931717550246),(15,174),(16,1277980),(17,15503646784),(18,13557268573),(19,8523323605843914662002),(20,37783396411920546150146077),(21,567608602161276519391595796357003050434577),(22,13892837409),(24,4766878820253885045686647029760031),(25,1414163272303001611),(28,120411020517529),(29,247603725368623709387250311174),(30,1058472920723611831),(31,37726360352985282092158227359738377946732460982287),(33,842260001467932702),(34,14429937823),(35,6494019613304059420700),(40,309521583664748077784295014425),(41,69823362217050521348481139),(42,8634008571685232681105),(43,579393721228567569736902197254),(44,255039224175588329084416024586),(45,130872713745144500380434487),(46,1042411407431183614644270325782),(48,8377068488243220769338017951662106),(50,118208171581585),(51,63140865388218088874337183991538712610),(53,8634116678418999730290),(54,284378441922686213146725676652897691689300662679830562),(55,281784042201897472154331647214967740170271),(57,309514329630174497402702463008),(59,129205166882936),(60,102816082419832),(61,968387732626915470),(62,569514684613691842565683814432),(63,126457663119481),(66,71031992798650589321101343),(69,39461938150166757315176349699717342854711643226144),(76,940939013525403961419945697309),(77,981870484969185307),(78,58654213782778251633642296189116481565),(79,9664471073),(81,710640149700285549333606301718),(82,83572547919905),(83,239473896630477252832902041103453504445301874628190240),(84,6510963002542203947807878729392159),(85,794823701362885652542287994922),(86,309521584070553915114050027549),(96,100617059385513),(97,8523359635189951357043),(105,113254932422687),(107,102265185058849),(108,17531416866987304116371462),(110,777500097263769103972054827067),(111,12215115830),(112,164715609056293214608402239853931062886425),(114,968390482010407111),(115,121510330515570),(116,777520042916010807289908232247),(117,12986944725439192760337),(118,1058466321506164911),(120,128649974784033),(122,3579439765654531617179110517549393493321203744),(123,291312613170826140725188003059089172545568),(124,313090684653766202386843977934721465663520),(125,581888037757928831314284511263),(126,8670757937497615638561),(137,12483526717),(146,309521584070576445756839034909),(147,1040445325859037242),(148,113260301795358),(149,240186966387719739778397323289),(150,284754017687187867269845041178),(151,83567246057496),(152,102816619053134),(153,124259512541298),(154,69823398970913880206139424),(158,517281375679174862666744349348436142931985),(160,1040445321497026649),(163,3691698164114307475834812584394784),(167,8671005660764881961024),(168,113810192195738),(174,14362312793),(177,932347938948333688),(181,106393220434204796455190560),(183,10470228001),(184,8671010159970490048597),(185,10470162465),(186,127005338443918),(188,15705161792),(189,1712192),(197,1058462474557808840),(202,1753174),(205,291312613170808802309570281373792888684575),(207,14905419600110310195234),(208,8634121175972521042089),(210,1040449725315358862),(214,12081004712),(217,13892927633),(220,15503532199),(221,12987052816778924843040),(223,70730683775565250262450209),(224,14228750536),(226,581888338956221946707763789855),(229,281777395940179522902717084389051325669398),(232,986406528108871734),(234,8486488680432690905202),(235,1040432130579177617),(236,8670956121173276205170),(237,67797768039999964398932169738355474454),(239,4766908536861892264854642502131735),(241,126457662865432),(242,299610809352780439751368302624),(244,1032479775902164654429017956383),(245,849264650346164774728439889952),(246,1044962119492378760),(251,12550774955),(253,129205167038621),(254,129205166882958),(255,119311441690777),(256,788217356501598353),(257,309521584070576447957741535264),(265,3166841946426044148029137236295895989476368410),(268,106393368170289171337265184),(269,15705358542),(270,128452353101016640017219596),(271,8634116675671562698867),(274,11476983951),(277,15791448868271919063071),(278,6368961373795884011951493940174897),(288,127005875159182),(292,124258908258418),(293,15705358456),(294,1035930730847658157),(296,127008291610783),(299,1058466322848104562),(303,8681307118151712408278467210526746),(304,1378164161762459699),(305,111829918476949987696984103),(306,6899906540717217235110),(307,16443449533),(308,100617462112370),(310,68613440133636077340803186),(311,12148170866),(313,968389382297403545),(314,12282388594),(315,12550824050),(317,35560540592837951690526592687690473498),(318,282280554353321082217820389410),(319,1035947774887862365),(320,69521130730622216419066004),(321,12214255649),(322,114859759342597481028821024),(323,389299645075102643614248539636182877913105),(324,32947139636544433706827810),(325,86446866914381592246091807),(326,115461137539186),(327,120411020517535),(329,1058466318552809536),(331,981886983817388059),(332,156546007458148055864755836975851614969878),(338,11141259406),(339,93702598165047054264844328),(343,120410416078912),(345,8633913962000344662043),(357,11806208973589042167833),(366,103916265455784),(367,12416630936),(368,3449203),(371,71032915230462858631528562),(372,29079742750146929419105613692732178458),(375,284745856294081232413839851546),(401,11806844050964147191840),(403,15502671926),(404,12987052816778589241376),(410,435600479280990322611738818990461361061918),(413,8154447287109207810198),(415,127008023109787),(420,8670956121173276180594),(422,12655011423452152913952),(434,106390084357094681826557981),(435,102815746965618),(444,1035946125620854898),(445,299616248522722925113529073690),(446,104576326557677776622018591),(447,1058466323519627468),(448,1058466322915647630),(451,127007620407462),(452,94905288935630121780789279),(453,1040455773166624969),(455,12618117929805699014681),(456,460559638075388343017011601440),(459,15237528551280588808230),(460,18136064199188913963876374),(461,12765628834200420605963),(462,12175328513094859710474),(468,1950089428668399638),(469,102811988394045),(470,15168135282),(471,2535526531840143661294372874616863),(473,1058442131310518414),(477,309514329630138465305336471574),(480,29319808829440772280672285),(481,27505276271257128777539606),(485,284745856257174233466464870422),(486,981870486714253360),(487,127008761045161),(488,37783211994024354503131168),(497,119861063303371),(517,15705358432),(530,2535600816705977789725482202652727),(533,120410953375858),(535,14430134386),(536,14698569842),(537,129205167120538),(540,247616118444883924500302872582),(544,968371786687971385),(546,981886977643372571),(547,114852565094406982325723196),(548,309521584070576447957808676896),(549,129204361732262),(551,129206173687981),(553,8670879542385613070506),(554,129208120172658),(556,1040449725315539103),(557,36574286156377732552261664),(559,1450157),(560,12987543773460409483296),(561,1855551773738893404),(566,846779545558401138),(567,134154848264306),(569,711652310518538270),(577,117657945710681),(591,36573843362462369485094944),(597,206912284576319093672379643636234299105306),(598,2454411750218125035474440857845791),(600,134154512908402),(604,1058466323385409693),(623,119852807954519),(624,529884280459922632698105167897),(625,37783211994004011390222378),(628,120960977182834),(629,129205166882930),(633,128656685604951),(637,14430150809),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(647,14228791503),(648,121510599155912),(652,309521584070553929409513275418),(655,103366643671154),(656,128658296782878),(658,4464575984432851640345),(659,37783211921946417352228890),(662,70729798219254223424815249),(666,126454441230369),(675,1035946125620879474),(676,11437526309087280939033),(681,15168397426),(682,299616249703454172813558284317),(685,1035947773344825441),(686,842273746773524594),(687,986406526230118514),(689,8486466153638326837385),(693,8597025012095827361942),(700,986399382491603098),(701,569518312129340218169608380441),(703,13892845727),(704,1040432130981879922),(708,10551929453568162258958),(711,134152365236338),(712,29319845736440270149992480),(713,309514329630138468605683499040),(716,309512515282083774287235506198),(718,119854821253149),(724,12282306727),(728,103367400765086945107173401),(729,777500097263769101223275757627),(730,299607786041985620508739362830),(731,118761685704818),(732,8523287577596651708530),(733,120410080764018),(741,931043344219167655751412285492),(749,103366643630194),(750,134153036587122),(757,13651153631026661179442),(760,14315123789751604543522),(762,222653386407942),(763,224852409663494),(764,15089887040847405711394),(765,4464548965583463874585),(766,1418687215110324256),(767,3547451),(768,37782916774058281973399612),(769,15167873138),(772,3481873),(774,127005942538418),(777,65893172486485231494725663),(778,3514649),(780,11812520078),(781,87971601817753),(782,1824012830304206920),(783,3514653),(784,3547421),(785,3383583),(788,1017916332539568242),(789,3514655),(790,1747451636638908488),(791,30225064172449968842620944),(794,1769969634775760968),(796,10671595673),(797,51509653890049997393332488773183012898),(799,32040223802813787805122570),(801,36272091640008665385730100),(802,215511393419342),(803,127008090284239),(804,37783396411919996394340381),(805,127005875413142),(806,15089702383366206349318),(808,4206118886174890213382),(809,32947139636544433371283490),(810,129206509478058),(812,3449143),(814,3547447),(815,1040455773099507895),(817,3383611),(818,3416379),(822,56826809262115181792102282274938617926),(823,15436726392),(829,3547457),(830,846779546565165170),(833,15705358400),(834,842274297670320242),(835,299613227610234533879222730786),(836,4021867635813772754988),(839,3187019),(840,1098993770350174322),(844,11812552846),(845,3187027),(849,15053106169082507141192),(851,10671562897),(852,14351814606019314769930),(857,3514715),(860,995410979054829682),(864,1058444880223993998),(865,53497365842395795596451862),(867,11806479223652350337056),(872,11611226254),(873,711654509541597217),(874,11806713413031996907552),(877,16375799922),(879,1032495794575179479632694444058),(880,15052993577442018517068),(881,1058472919582457970),(882,1010265462141132823407404638240),(883,129207314800733),(884,37783396492986988307603485),(886,11806208973589243494429),(887,47688082829932397421023843468236267546),(888,1855518784631537696),(889,14630715485),(890,981886979790856219),(899,14228791441),(900,10201276503),(904,981886975428763675),(906,15705161852),(907,120960977428594),(912,963220717485135060304172531784),(913,702645114417717281),(914,12215058489),(917,96218408689806),(921,26297162157928485549760538),(922,101167351930994),(928,118209782366374),(929,118209849516146),(932,309520072249075010235386822685),(934,103366643654770),(938,55011954377971918168129566),(943,6826119564971933376632),(946,990912328974811250),(950,1022612221130992629449635618845),(956,118761685508210),(959,12081045679),(962,990912328974418034),(965,1058466322848104590),(974,842273747041992818),(975,986406526565662834),(976,8634112154476527411223),(981,14020088512500852293692),(987,309521584070576447957741568032),(992,10604216353),(995,8670987648019868508330),(996,309521584070535900715876286496),(998,455612715171317528545010548880),(1000,129205167063182),(1003,846779546565034098),(1006,510068776465049429567603081233),(1007,1040449725315604594),(1008,94904919883651758474739738),(1009,102815813828687),(1014,55616786528941771532173456),(1021,1053960524197716082),(1025,30409457654975815814022800758880288782),(1027,963872582959571002),(1034,124259243876466),(1039,309519467786282299260091490318),(1043,309521583812322030925807845408),(1046,26296202859673312393682958),(1049,32040223802813787805122575),(1050,114859537981668596111482906),(1051,794823699591872109683300106262),(1053,11585374999400195514394),(1055,129208119681138),(1062,1053962723153625202),(1068,1035948325248549047),(1070,120960977658043),(1072,968391028141899890),(1073,708154901664426648692720926751),(1074,1040432130981847154),(1079,309521584070432314625576140826),(1081,31738066224962816346259490),(1082,100616455315570),(1097,767549120744280908782603853851),(1101,11806461178467179749408),(1106,9664659489),(1108,102265050841121),(1109,15939040835254534996024),(1112,981870487116668955),(1116,19647258430245742634549270),(1117,126454038577241),(1119,10551947470165694996502),(1120,1445724207648178236),(1121,126035128903319903525101618),(1123,19647110820264355939172366),(1124,3449209),(1125,8670811983992618975386),(1127,981870488727281691),(1129,284755528881373903497283764246),(1131,1414215499172503594),(1132,36574286124865180886564896),(1134,2892063),(1137,2892091),(1139,12617998506),(1140,13873000950870357991480),(1144,36574286156377732552253472),(1147,128658296979510),(1151,1035945575932575886),(1152,3547423),(1160,86441553801713007995387935),(1161,10738720910),(1163,100616455323807),(1164,1035927981598785678),(1165,3732416480631746550397719739105311),(1166,120960977617055),(1167,10551947470165694996494),(1169,70730646931632093517963423),(1170,10604380193),(1171,34458075451054643992690728),(1172,968374535870169230),(1173,11437526296992653131814),(1174,8670987648019868377263),(1177,16443408569),(1178,6862837367098044964922),(1180,2629947),(1189,15385102504420222361626),(1191,3514721),(1194,15436726336),(1195,309520072249192106574746091552),(1196,1058460275534569614),(1197,3383643),(1198,8597218666330316988586),(1201,66196141946244982651985978),(1202,386275075653531635507761176635),(1203,29319845686888028321480733),(1205,87420771762254),(1206,3383607),(1208,36574286084320138514333728),(1210,19647073926779507122053142),(1211,11437526317883373985814),(1212,2810167),(1213,16926990787607296603275286),(1214,3449175),(1217,3383639),(1223,117659958714422),(1225,3416445),(1226,12214599737),(1232,109962371203209),(1234,102815075917977),(1237,102815948292238),(1241,3416411),(1244,127006881996969),(1245,963870386419859479),(1248,126457662914590),(1249,128656686170142),(1250,85766269542459),(1255,1059731987518848873676346228762),(1256,11585253399457786454071),(1257,981870487116439579),(1262,14631010397),(1265,1053962173465280654),(1266,3383667),(1268,986375740105891990),(1270,1053962723422486682),(1272,37783211921949166198521888),(1273,37783211921949165929889821),(1275,14362542169),(1277,130307833036989),(1278,102816753819802),(1281,4612122915974116999197),(1286,86869271273502),(1289,15705161848),(1290,128649974456375),(1292,4464580488031405129753),(1294,986400482137440410),(1295,83567246254135),(1297,240188176272918688670088126495),(1301,309521584070553912365539541018),(1306,819742001720664094),(1307,120410953302203),(1308,1053962723153674399),(1309,120960977617083),(1311,96218677321870),(1312,11585073225236054728730),(1314,542278793642921171429886263318),(1315,1693488158186602552),(1316,29319845736435318991872026),(1319,824254950284402785),(1320,1396207697464320022),(1321,11806600820294681067575),(1322,85768417288256),(1323,1035946125889749142),(1324,972895730905194646),(1330,936862535503962271),(1331,118211393175753),(1332,118211594494102),(1333,120410617782426),(1339,12416557208),(1356,117112015798416),(1357,10551929440923711389721),(1360,27808651491856696322809878),(1365,126457662898204),(1368,134702725243050),(1373,113808983597131),(1376,1040449725517127830),(1377,12765709902292852490266),(1378,10604478497),(1382,128656686366774),(1388,309514329630174497402702397472),(1394,1040449723772100761),(1395,127008761110697),(1397,1711502556964552764),(1398,15705161824),(1399,113812742193227),(1400,127000640020519),(1404,126456051654710),(1405,128658297241686),(1406,36574286124867380379582496),(1409,16443408573),(1419,10551929453568162258970),(1428,12765561280205473407007),(1432,126458468614234),(1440,118761685926043),(1441,32947139645564276338409478),(1444,1035919732711039073),(1447,118207567044691),(1449,8043600154838469697559),(1452,29319845686869884500394006),(1455,972895731106177177),(1461,118761685827735),(1464,103916131229862),(1466,824258249557745814),(1468,846853145309220565352855535686),(1470,927827290380312637),(1471,7748434238013682426006),(1473,129207382008015),(1475,932346290217803935),(1476,126457663111222),(1478,309521584070535900715809177632),(1479,129207784661197),(1489,37782916796570231252451357),(1492,11806479192865622130720),(1493,11806479192865622065184),(1497,711654507394080798),(1498,113813011112134),(1507,1058470170803519662),(1511,1103511116020621519),(1512,1058472916629209118),(1514,102816485294234),(1526,120407194804366),(1527,96218878656654),(1528,124807925784691),(1534,2398346975798534291481),(1540,10201727009),(1541,11843354666614263267366),(1543,1040455773166624934),(1544,544759813427198308464242081834),(1545,129204025663563),(1546,11437499272096421175334),(1551,7933054830278253674646),(1555,725166961449500688),(1558,11585118260682304167978),(1559,128657491869786),(1571,36574286205931623916429337),(1578,64987511270063823201181838),(1579,36574286124867380446691360),(1580,1040455773099507878),(1581,70730646931632093518160014),(1591,87421577068602),(1594,981886983817895994),(1595,118208238706845),(1598,8486340029207381065789),(1600,648584323549241423),(1604,819740898450939932),(1608,120410080772283),(1609,115459191160925),(1610,129207784300717),(1615,3288653839),(1617,6368939089060312379133258705018920),(1618,981871586695684126),(1620,109412682432649),(1624,927820696397815889),(1629,100616052662429),(1637,936862535235526801),(1642,129205234262191),(1643,7600851288121161269392),(1646,62871780364736984255660168),(1647,14020088509750865256508),(1651,124806650757288),(1654,711652308370792478),(1655,819723859510845494),(1659,118209849516210),(1662,8523364137141049614495),(1663,11437499272096421175318),(1664,8375664084311025746090),(1666,128655344058510),(1670,129205234262170),(1673,1067457027952148576),(1683,94911671576630870917136428),(1684,1693453525650997364),(1686,14497276083),(1693,10671497359),(1695,102815948218510),(1698,87421443293329),(1702,788217906391629969),(1703,106393515834328600525152288),(1705,129758144512187),(1707,128656686399546),(1709,128653061644312),(1710,128656686120984),(1712,824254950418817166),(1714,819734301381173264),(1715,86446239720618523787264014),(1719,8043744286519219970071),(1723,8043618185727237677083),(1727,702640713217089569),(1728,113643491624268673533354039),(1729,711652309981650974),(1730,309512515282083774287235506190),(1732,1053962166686457949),(1734,981886981669904411),(1738,100066161795102),(1739,927825092632322126),(1741,837753100084912186),(1743,83571206004825),(1744,85769960824925),(1751,968390482211307670),(1752,102266795671609),(1754,12550840477),(1755,1562782060006227994),(1756,8486484144393913065499),(1757,15705358460),(1758,15436726368),(1759,15436726396),(1760,15503646777),(1762,12987070831177367224352),(1763,128658297012282),(1764,128658296766492),(1765,128658297274458),(1766,16443449524),(1775,117660227149882),(1779,12617998487),(1781,15503655095),(1784,96718677800160054364004384),(1785,37783211944481459865616416),(1786,116010759012502),(1791,945838393240854617),(1793,1035914782559707169),(1795,126457663143994),(1807,126456118911040),(1808,8671005645374336917646),(1812,127008761061542),(1814,1450153),(1816,11812552870),(1818,15772115115),(1819,114363102445727),(1820,13892837519),(1822,127005875323022),(1823,15503646887),(1824,113810125045910),(1825,11409866894),(1826,1450129),(1827,819738700904136727),(1828,1414190210337841178),(1829,127558852821175),(1830,1012665177679242374300435759121),(1831,12765664863547799822362),(1832,126456052400270),(1833,12684992654),(1834,11843201539279130247199),(1836,113261912113209),(1837,11806974655895244832800),(1838,1058466323049865370),(1848,12986944724889504055321),(1852,129205167079578),(1853,981897974974750798),(1855,127005338452137),(1858,309519768837001462063827255318),(1871,26297162157928485549760526),(1873,10604445729),(1875,119857371389982),(1878,8486322025807343845518),(1879,127005875388566),(1882,12618009843414642122777),(1883,2535585955985303143781221217329166),(1888,129207784521915),(1896,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19640068c9f1255 0x15bc0f787e10cce 0x724419400d84ba 0x17fc48f892b0fc2) (w 0xc1412e89010cba 0x32086c37b060e 0x43435a8b290726 0x19c2006c01f0a96)) (q (w 0xb144638333007e 0x1d1c02f8eac807f 0x18740cf81c7048e 0x12fc34385d90926) (w 0x434006870d0982 0xc14183803f0486 0x1ffc12e82c506f6 0x22643e2801f0032))) (q (q (w 0x140443c88a31b1a 0x214018854b0012 0xb4431f400d81f6 0x1fcc01782090d8e) (w 0x21bc29380a913e2 0x42c2618eb712ae 0xe5a01fc30b0b7e 0x37c447886710a3a)) (q (w 0x16fc43887ef058a 0x3400c803f0616 0x214018854b0012 0x3fc1bd400d81f6) (w 0x10b425c8e5d0226 0xfe162806f032a 0x15e44138a670329 0x3fc25b8a1d097a)))) (q (q (q (w 0x178c38f85ff05e2 0xfc3ff8cef0616 0x15bc2b8801903de 0x345c783a50ace) (w 0x24280803101f6 0x90c431400d810a 0x1c7c0f780171202 0xc2c2df87ab0a4e)) (q (w 0x1c4c0334031803e 0x96448d83890cc6 0xaec18587bb0882 0xb4c3ae82d1059a) (w 0xc2c48d403f910a 0x12c11b880280cf 0x1692037c56f07e2 0x17fc170871300da))) (q (q (w 0x1b635a86b112b6 0x1b41be839300dd 0x19c06280a10502 0x1d7401f8195082e) (w 0xaec16682d305a2 0x21ec3dd80850a02 0x2774264830b0b7e 0x7c43787f10062)) (q (w 0x221c004886b0dea 0x152c006880b110a 0x392429e8688807f 0x264c46485e30baa) (w 0x19c433986750cc6 0x1324263803f1752 0x152c43586f50062 0x221c18588850b7e))))) (q (q (q (q (w 0x24006887f1016 0x2ea405389948063 0xdfc2b881ef0156 0x2e3c1d285670ade) (w 0x221c185801f0062 0x1404042800d1016 0x246dd800d8012 0x24006824a8063)) (q (w 0x2e44618056807f 0x27c4339810706ee 0x21bc4788b8d1d0a 0x23dc12e82c51be2) (w 0xc2c01f85bf0032 0x240068dc70062 0x36004800d0816 0x20c2018c8c1065d))) (q (q (w 0x1334343403f801a 0xd4474f819480af 0x387c5da8a670fce 0x1dcc208804b0af2) (w 0x40472e878b074a 0x255440080ff088a 0x19e00680090d06 0x178405c802f1685)) (q (w 0x5240a582f31586 0x24042ff86b30e26 0x130c37d86f913ca 0xdc163863e805f) (w 0xbcc56185d5006f 0x189c33289b31192 0x7bc48c406d8c4a 0x178438f85ff05e6)))) (q (q (q (w 0xdc561406f8986 0x17fc4ad8c1505e6 0xc3436286bb0cba 0x130c12e8a2b0622) (w 0xee41b88688806f 0x1bc01b84ef09da 0x145c036814b0096 0x105401785a70a46)) (q (w 0x28ac28c830d0622 0x130c00c87e704ba 0x16fc40088250f62 0x20a400f85870b06) (w 0x12f43318462805f 0x1f9c12e8c1105e6 0x159c0f785710032 0xbc41083a50ade))) (q (q (w 0x16fc400850100ce 0x1a0c4aa882f007e 0x344118009001a 0xbe0d8892a801b) (w 0x1d446cd812b0005 0xde40b87af101a 0xfe2fc86ff0b95 0x6b2033c26916e9)) (q (w 0x1b600f83b31ac2 0x2212037c6e70375 0xc2c45f862503d2 0x371423f85b6810b) (w 0x21dc44281e90d7a 0x2dfa050c8170616 0x29e21780c71a5a 0x2a64bb827d0551)))))) (q (q (q (q (q (w 0x1aa4328802f0be1 0xbe08480a90172 0x2ae28585090bc5 0x29a063c0191015) (w 0x3ee4a78dc508fe 0xcbc3638319005d 0x1d42017c6790cb6 0x1ebc406800301f6)) (q (w 0x205c40580c70fca 0x1c44017894f0432 0x1ebc4068809052e 0x205c40880c70fca) (w 0x381c07f825701fe 0x196405440039b8e 0x52445c86270632 0x129c5a78dc4805f))) (q (q (w 0x189431189b30d76 0xd6c0c540a98986 0x52c025807b07da 0x2bc430850f0152) (w 0x1ebc4068037005e 0x1f940cd880b102e 0x20440638db10006 0x206440b8e071b8e)) (q (w 0x11ba017c009001a 0x258c01bc9f10b7a 0x20640ec83490226 0x237403740fb874a) (w 0x202c07d8195162e 0x36c4001802f1012 0x371c40c80c70fca 0x3400488171c0e)))) (q (q (q (w 0xb1457c8e588007 0x31e00c8886805f 0x2bc03d886101c9 0x5146b381490096) (w 0x147401f40fb9b1a 0x1964464897b12ee 0x12c46ff8a46807f 0x96401f80af085e)) (q (w 0x19c4199824304be 0x189c311862b1192 0x7c16287c51132 0xfe18383051146) (w 0x12c1d0840107d9 0x3ee0a28d6701f6 0x3ec311803f0de1 0x31c3ff82c51b1a))) (q (q (w 0x65201fcdbf1b76 0x221c255803f04f6 0x1ffc16288791b1a 0x3400188af018e) (w 0x3fc41b403f8012 0x12c377814a818f 0x3fc25e81d5110e 0x7641a487650f12)) (q (w 0x3ee1d287c51132 0xb1444d8893162d 0x240432e80190ffe 0x221c03786c50cf6) (w 0x36fc6dd80fb032a 0x3400488af007e 0x19cc191403f8006 0x34185801903d2))))) (q (q (q (q (w 0x2cc40858a490cde 0xfc004827f0006 0x70207dc0091b7a 0x21841f9810192b2) (w 0x1ec52984ef06b6 0x2bc33986bd0096 0x2140f4881f0ffa 0xc01f830b0142)) (q (w 0x21643b800d01f6 0x2a6c15d87350ecd 0x7a433986251752 0x28643b810b0616) (w 0x8241d886530bcd 0x264c16082bd002e 0x16641e18b591542 0x1ff448880bd0c4a))) (q (q (w 0x42c04281950142 0x1f0c43b88850de6 0xc01f830b001a 0xa340d640178a96) (w 0x7bc21780c117de 0x19c4025866305e2 0x1d0c15d8ba91b0a 0xc2c00c886b0dea)) (q (w 0x149c104862e810b 0x371427785d100d2 0x7a433986bd1756 0x1fcc3d684c3103e) (w 0xb141668d770fde 0x13ba034c30b05a2 0x124c24786a3050e 0x13c28e864d093e)))) (q (q (q (w 0x25b4311814d0556 0x2ac33c894f0ce2 0xc2c5d486731326 0x7fc52c81c08143) (w 0xaac05080588213 0x19c44b68623029a 0x127a02cc1071752 0x5ac6ff86a30a7a)) (q (w 0x2bc05c864d085e 0x19e44a783d300b2 0x1ee443889930156 0x2ea433981e90fde) (w 0x39202cc30b00d2 0x7bc430807b0caa 0xbc40578b530096 0x7a402c88b90296))) (q (q (w 0x19c433986230cc6 0x16618580691752 0x21841ad850f0201 0x2bc3ae807b00d3) (w 0x36142cc8bfd0096 0x21ac37a87f1132a 0xc2c00b808500b2 0x24001803f003e)) (q (w 0x19ca02cc00d01f6 0x6447b8df103d2 0x1641258dcb0816 0xfc185800d0012) (w 0x1cd43ae40598006 0x1b02042c2bb05a6 0xbc403381ef0182 0x2bc05986630eba))))))) (q (q (q (q (q (q (w 0x36142cc86710096 0x21ac37a80851752 0xa22042c30b0032 0x2b644138a23076a) (w 0xb343f787ad0986 0x121c18582d1058a 0x1fbc6b780128143 0x28403987b910da)) (q (w 0x26541d74013890e 0x214009886b0fe2 0x7c006854b002e 0x6540048003007e) (w 0x79447b401380b2 0x372c20584c30032 0x1640ca80130496 0xc01f830b0012))) (q (q (w 0x39c4998cf68027 0xd243b2809308de 0x2344e74017874a 0x16607f81490c56) (w 0xadc13481b70359 0x19c3af4085856a 0x2bc0598767010a 0x113c00b819500b2)) (q (w 0x52a050c257074a 0x368437781d50096 0x1f0c44a81d90f0e 0x17e40ed40b981fe) (w 0x2eac2b882090bce 0x25f433886bb0ada 0xb0415e81ef1326 0xe6431286270c46)))) (q (q (q (w 0x65405e8b171172 0x3fc05087fd0172 0x22141d2801f04ae 0x22543e1824b0cde) (w 0x12f457540a18616 0x3fc12c87850962 0x2e621588b90552 0x74405c80af14ad)) (q (w 0x19c44b6830b0856 0x2e65d486731326 0x121c063c0c71171 0x2ea405c819503be) (w 0xc2c6de807f005e 0xc01f80130142 0x3972017c009001a 0x2e6057809100b2))) (q (q (w 0x534072c04b0f15 0xb6c0d6405980b2 0x164059875d00ce 0xaec5d486710c46) (w 0x5c0ca80b9010a 0xe94227830b0032 0xb1425e8036802f 0xe941a481d10eca)) (q (w 0x52407f8a44806f 0x408382f080b3 0x984493864f0412 0x2eac65180590176) (w 0x1b1433d89010bfe 0x1fcc3d6898f00de 0xb4416282cd132a 0x61d2854b0616))))) (q (q (q (q (w 0x2c5c2c480ff01c9 0x188c4a7806f0fe2 0x45d486710cf2 0xbc00b8037032a) (w 0xfc00980a10616 0x7c004800d0006 0x121c3d080c68003 0x4cc6f882c5032a)) (q (w 0x13fc205801911ee 0x240a280a10002 0x4c001803f0616 0xe4188001801a) (w 0x130c1dd8abb1541 0x1ec03487528027 0x53c00980af0162 0x4c25681948027))) (q (q (w 0x130c4aa80190fce 0xc41188211002 0x340008009105e 0xe00480010d06) (w 0xe945e7846f11fd 0xe0428782930f16 0x400689550526 0x434180030012)) (q (w 0x158c66540018012 0x94c204805f0102 0x3a8c4928dbd003e 0x6c0ad8009028a) (w 0x179a001c00102da 0x208a006c4a91826 0x94c39580811692 0x2494204801f00be)))) (q (q (q (w 0x56c001882f12aa 0x60a280090002 0xe048808f0491 0x422004c0f11101) (w 0x7041ad81ff16d6 0x5e0d785488027 0x17c2188501178d 0xbe1d28e5d0f16)) (q (w 0x3201fc5490eb5 0x31f46dc82f103de 0x492006c8711022 0x39ec0dd4059890e) (w 0x191c45d405f90aa 0x299400f406788fe 0x206164829880d3 0x3052042c3f30bf9))) (q (q (w 0x22bc16485d90a3a 0x1b1432e87691146 0x21e2050c6bf1192 0x7a059c7690b62) (w 0x2dc04040b98d82 0x2063b488af10ae 0x1752033c06713ed 0x9742df8c1504c6)) (q (w 0x396119801e818f 0x7a073c231003d 0x26e400f40f1947e 0x406496801e81f7) (w 0x7a083cc95003d 0x337400f4109970e 0x436491801e8217 0x7a087ccfd003d)))))) (q (q (q (q (q (w 0xf3c00f412b9a02 0x306060801e827f 0x7a0a1c95d003d 0x335400f41459a9a) (w 0x57e73f801e829f 0x7a0b0c265003d 0x219400f41658efe 0x5a6465801e82cf)) (q (w 0x7a00ac015003d 0x58c00f407980f2 0x5ae225801e82c7 0x7a0b6ca4f003d) (w 0x93400f417785d2 0x62e296801e8307 0x7a09ac135003d 0xb9c00f419188b2))) (q (q (w 0x65e229801e8327 0x7a076c0ed003d 0x9b400f417582ea 0x676710801e8337) (w 0x7a0d0c1a1003d 0x80400f41a78b02 0x6ae19a801e8353 0x7a07ec0fd003d)) (q (w 0x18400f41b199ae 0x18600d8194803f 0x16e02d870d0bad 0x6d61c78af10a91) (w 0x159c0f7857109c5 0x1820dbc3a50ade 0x1e6475389f1084a 0x27020dec7a90616)))) (q (q (q (w 0x140450681bd036e 0x1e3c3d4830b04ba 0x1e9c1508d950f22 0x1bc0ca41c78002) (w 0x2ea433c894f006e 0x1e3c1858d950f4e 0xba01bc0010f22 0xdc36989250232)) (q (w 0xbe00087910f36 0x1dac72480ff014d 0x179c3b683b90d12 0x16f43cb86631326) (w 0x19cc23f848f0926 0x1cc4f887550ce2 0x36542a58ba90b26 0x1e9c2fd874b0f32))) (q (q (w 0xde3c8879b0616 0x3f476881c30549 0xbc7538037124a 0x43c787a90f36) (w 0x415081c71382 0xde0c0857e805f 0x29e05780ff1c81 0x65207eccff003e)) (q (w 0x70e23f81198ef2 0x4bc353861b1afd 0x1ba097c15b02fa 0x218400941c7929e) (w 0x1c9424a8c568027 0x1ba43b981810ea6 0x72626182a10b7e 0x394403485650c05))))) (q (q (q (q (w 0x38e40688e4102f6 0x26c089802a82f7 0x351401b87310ee6 0x15241558753015e) (w 0xf4c40085d90a3a 0x1cc20e6c2af1042 0x1dcc04d8113027a 0x7343928037030a)) (q (w 0x19742ff89931192 0x1b1435e86bf0c42 0x5ec0ca84870376 0xabc41084c30392) (w 0xbc2a582a10afe 0x200441888231052 0xfec343409b92aa 0x1d1c2e084f10bb2))) (q (q (w 0xdc0328d291b3e 0xc1c18286bb0e06 0x3fc1bd801f0226 0xb1415080d11c82) (w 0x206412e87c51c72 0xf2c053837a803f 0x29e1628789138a 0x2dc73881cb0375)) (q (w 0x29c01b87690142 0xb1400f819502ba 0x7e45188191c72 0x27144ee847f02ed) (w 0x3fc088811f0ef2 0x28671c80d11c82 0x79433c81c713b9 0xb143c489c50dda)))) (q (q (q (w 0x38e408a878a827b 0x21e429280e082f7 0x4f401b876902f6 0x7c050819502ba) (w 0x26c16288191146 0x47c3c5401f805e 0x38e42a580f91012 0x280c088802081f3)) (q (w 0x1de4068847f1c82 0x14428d80e0827b 0xdc0bd87511012 0x6544038a030ee2) (w 0xb1440880f9027a 0x14600f802f0136 0x31c0db8cdf10e1 0x386280825d0b7e))) (q (q (w 0x21c401b851d007d 0x3604037807313ba 0x4f40ca848703ca 0x264c464894f01c2) (w 0x19d433c896d13ca 0x37c418586710ce6 0xb14017801f00a2 0xfe6df801f8136)) (q (w 0x124c3de800f0871 0x305401985eb09a2 0x1f45c68e85018e 0x198c4b682c504ba) (w 0x19d4464867113ca 0x37c433989930156 0x3442af40518616 0x151c3ab406f823e)))))))) (q (q (q (q (q (q (q (w 0x1cfa063c06f0af6 0x13bc00683f900ca 0x31c2c3806f04fe 0x146c1eb884e801b) (w 0xdcc316869b16f2 0x360403984d1099a 0x65424381bb0652 0x253c0558051001a)) (q (w 0x260c4ad89931192 0x19cc33a86790cc6 0xfc6f8830b0ce2 0x26c00f8e07058a) (w 0x260c336400d805e 0x7944b886710886 0x235a00fc2c51136 0x3944720803f83de))) (q (q (w 0xfc728405181a2 0xac613403f8f16 0x1df44ee88b10afe 0x21ac405854b006e) (w 0x152428e849e80df 0xfc037875d0906 0x161c4b58051032a 0x19cc4b686631b7a)) (q (w 0x221c6f8830b0ce2 0xb14006880b10fe 0x3601782a10136 0xbc0ad857f12a9) (w 0x34017812f001a 0x1be30d817280a3 0x51204dc15b0d4e 0x2940b780c78222)))) (q (q (q (w 0x144411815b0136 0x20ea006c02f001a 0x198c720813d01fe 0xc2c19786710cde) (w 0x146068882f115e 0x187c4a7821309dd 0x368441d82ef0cd6 0x390401b80ff0f0e)) (q (w 0x1f0c23f81190cde 0x344457830b112a 0x4bc0ca8051143e 0xa840178817110a) (w 0x5da052c00d105e 0x390401b80ff1b42 0x287c052866f1c72 0xc2c0ca80d100a2))) (q (q (w 0x221409788af102e 0xa84017800d105e 0x1a24467883480a3 0x120438483b9006e) (w 0x164c6e285e706e2 0x38e401f88770de6 0x19bc3318993129e 0xcbc33886730cf2)) (q (w 0x22bc18588850a96 0xe942c68566814b 0xfa068ce390702 0x1b8201fc381010a) (w 0x19cc1fd8bab1c9a 0x233c04e802b09de 0x6143a2803f10ee 0xdc3c38da10afe))))) (q (q (q (q (w 0xa8433785871c72 0x22543e188850a96 0xae457830b1142 0x36840bb803f119d) (w 0xac3378e39006e 0x29450f82c1057a 0xbc150812f00a2 0x22bc40b830b110a)) (q (w 0x169a006c00d105e 0x3902015c50b0a0a 0x19c4057866313a2 0xbe1858ba91d0a) (w 0x1cbc01fc1110351 0x202c40088a902fe 0x216009876880a3 0x12c04ec35115dd))) (q (q (w 0x256c0a6846b094a 0x1b1435d89011306 0xe4c2b88600814b 0xea2070c56f0ad2) (w 0x1da435582c3016e 0x122446940b38166 0x1dcc01b87531c8e 0x466157879081f3)) (q (w 0xcb2097c18118ed 0x7bc12182ed1272 0x6f209ece430c32 0x11ca0a2c7a7141a) (w 0x5145c6847f0072 0xa843d38a350f52 0x1ea201cc79b0f22 0x5762438145971a)))) (q (q (q (w 0x28d40ae80390329 0x1e6c3c882a10f4e 0x2834185805a8073 0x24942438e450f52) (w 0x28d43cd803900c2 0xe63c882a10f4e 0x190415381991a4d 0x1e3a02dc5f50c7a)) (q (w 0xe600680110072 0xfe44048b831009 0xe4446c84bd0986 0x194397812f1b36) (w 0xa846d888171016 0x20140d4893480c3 0x130c4048b83022a 0x377c57e88d9097a))) (q (q (w 0x205c4058061032a 0x1dc2030c2a11b62 0x16fc03081130e92 0x205c4008db11032) (w 0x391a030c2a11016 0x1c3432e8cff0c72 0x6542df84870bae 0x45615081351062)) (q (w 0xa8408a86390e49 0x1640ca4115905e 0x4543b981351062 0x184006882f1046) (w 0x197431d41158072 0x1f743628245048e 0x1d1c44c87c51a9e 0x170c46c415d9b3e)))))) (q (q (q (q (q (w 0x367c0c88cb102ba 0x353a0aec2c50a2a 0x37c40178679129e 0xb1412e825102ba) (w 0x10e42f5415d825e 0x198c4f283bd0066 0xc44f88497016a 0xc2c5c68e850ce2)) (q (w 0x21ec4438df10b7e 0x4bc0ae875d0f76 0x196162825d00ca 0x18e4040817b0165) (w 0xb1412e8487171a 0x37c407a8b8c8103 0x1940ca8081110e 0x16a032c2c504ba))) (q (q (w 0x33fc019818f001e 0x19c44b68663182a 0xb1403281131136 0x97400685150a96) (w 0x16e08a803900c2 0x1b9403880db0ecd 0x17dc02583f90302 0x3fc09e874502a6)) (q (w 0x6bc00782431c8a 0x305407480331076 0x25b43318609129e 0x19c433b8679015e) (w 0xbc5d48e8510aa 0x22543e1825d0542 0x287a007c8af0616 0x3202007c00f0c72)))) (q (q (q (w 0x253c07484ef1c8a 0x19c433c896d0cc6 0x1960178ba910aa 0x259c27788e30459) (w 0x38dc0b8863480e3 0xff442a864500d2 0x1c41f983fb07f2 0x19450f86a70e8a)) (q (w 0x1e1c18488af1b42 0x16c44a8885001e 0x14542a58061022a 0x208a007c039001a) (w 0x31c6044007800e 0x5ba02dc15b0136 0x16c030c1730d4e 0x1b8a007c039001e))) (q (q (w 0x2440ac82250f8e 0x6b40c9800518b2 0x4fc22a883f0aa6 0x2f44002c4fd020e) (w 0x36007800d0022 0x3902007c9790555 0x14406b4011823e 0x14621882488073)) (q (w 0x302202dc0011419 0x19669d815b00de 0x55c0578a511a09 0x1a60ad800d00ca) (w 0x2fb2037ce391a09 0x2742c840719c72 0x202463a84170aaa 0x6943b8819500e2))))) (q (q (q (q (w 0x38e401c880b006e 0x6bc36186988103 0x26e0068d05040a 0x3f204ec30710e5) (w 0x38e4162825d12da 0xc246db8e4e8167 0x1e1c2ce8877119e 0x3ad205ac03700e2)) (q (w 0x202c3a880b7001e 0x1484162802e801f 0x1a0c6dd80010496 0xbe006821b1b8e) (w 0x27c70186a70ec1 0x102c341858302fa 0xbe006802f0012 0xb1450f86a71149))) (q (q (w 0x14f400f406980d2 0x360424384d10a36 0x128c099819503ca 0x2324205802f09fe) (w 0x19cc4c980ab0cea 0x14842bf815b1be2 0xc2c125821b0002 0x346dd86831b8e)) (q (w 0x37140dd81c2813f 0x227404f8dcb1b12 0x19e44a7840b005e 0x14842bf815b1be2) (w 0x1a0c6dd821b0002 0x27e006824b1b8e 0x7c063c3511c6d 0x121c1f984d106e6)))) (q (q (q (w 0x65423081e51b02 0xbc27f84a30266 0x253c33a88c90816 0x19cc4c980ab0cf2) (w 0x14842bf815b1be2 0xc2c125821b0002 0x346dd86831b8e 0x372200fc09f0b06)) (q (w 0x371404c80670302 0x27c2c1801f1b96 0x198c4ad8993129e 0x37c433886730cf2) (w 0x14842bf815b0816 0x1a0c6dd80010496 0x7e006821b1b8e 0x20840ca84c301f1))) (q (q (w 0x50408c8135024a 0x20c441787911046 0x34150880102f2 0xe3a017c001003e) (w 0x1d440f583f3018e 0x16fc62b88d9032a 0x1e3c09381910102 0x206440b8db11016)) (q (w 0x400f82a11aae 0x72a040c02f001a 0xca40dd8769016e 0x2cc0ca80370d76) (w 0x6440538e39058a 0x221c38a88af0f52 0xacc4748532813f 0x305452082ed035e))))))) (q (q (q (q (q (q (w 0x19d44b686631192 0x400f8ba90ce2 0xc2c12e800d0a06 0xb140c88a12814f) (w 0x7c15080a71b2a 0x10e2053c00d0002 0x17ac01883bd0916 0xacc2df87ab171a)) (q (w 0xbb4019802b031e 0x27944c98c151482 0x19cc05f896d0cc6 0x345d48e850ce2) (w 0xae185825d0002 0xb1450f80b51425 0x29c0ca802b1b2a 0x7c00682a1013e))) (q (q (w 0x20412e802f0002 0x1e00387908057 0x56c38a857f0f81 0x1544e1402f801a) (w 0xce0ad8925158a 0x55432b80ff1295 0xc2c019806900ca 0x56c01c8007005e)) (q (w 0x400682a10056 0x1d4c00b8d04800f 0x264c04c8773006e 0x1af432e85ff12b6) (w 0x6546e286c50d76 0x46471c81351042 0x20bc3c888230282 0x200441581791062)))) (q (q (q (w 0x5e000801f001a 0x346ab8191003d 0x19c436388728057 0x28644ba896d06de) (w 0x6bc1038549001e 0x65405b8d050136 0x1dc401b87510056 0x1e3c0938e391406)) (q (w 0x206440b8db11016 0x3415087af1aae 0x5c000801f0a2a 0xae0508886801f) (w 0x44c0f2807113b9 0x3438a88870c72 0xb2c1ba809c805f 0x19c407183291136))) (q (q (w 0x196c4b68615129e 0xb142a48a1912ea 0x6bc0374039816e 0x65401787690072) (w 0x22bc3d481410056 0x343e288870e2a 0x1c000801f0a2a 0x13a2015c00f002e)) (q (w 0x1e643b584ed097a 0x19e40398a03129e 0x1e6c4e18ba90282 0x341508d950f4e) (w 0xac0038001003e 0xe72017c017001e 0x129401a854f07aa 0x18b4208868f094e))))) (q (q (q (q (w 0x123c24983b916be 0x37142c985e708fe 0x32c3cf8c2f0986 0x365a01ac30b0156) (w 0xe650984951ab6 0x30bc2de84bd01b9 0xe4039897109da 0x256c4c9894f006a)) (q (w 0x19c433986790cc6 0x2bb450982c51be2 0x30b201ac30b0322 0x179c1fd86430aa2) (w 0x1d146d084ef13e2 0x121c2408485114e 0x264c33886630616 0x2ea433c894f0ce6))) (q (q (w 0xe450180208073 0x15cc1fd8ba28073 0x17e41228baa80d3 0xc2c04586e10cf6) (w 0x5dc5f688ce80e3 0x1f0c6d0806900e2 0x28546448d65112a 0xe416282bd0582)) (q (w 0xc2c15080370d4e 0x443ad40399c72 0xd442348eb5015e 0x253c27883f31c6e) (w 0x1cc33886791306 0xe439289f71752 0x3c0158035032a 0x3400f8007002e)))) (q (q (q (w 0x21aa01cc02f0542 0xdc3be809917da 0x176201bc8811c72 0xdc4fb875d036a) (w 0x260c4ad89931192 0x19cc33a896d0cc6 0x26544428ba90ce2 0xbc01a81950072)) (q (w 0x1c00b800f0056 0xde150800d003e 0x119431683d70e41 0x16cc194841106e6) (w 0x16f4331894f1156 0x13342688c2f0a16 0x19e433d84bd03d6 0x79403989710ce2))) (q (q (w 0x284c27982c51be2 0xd40ca803715da 0x3c015830b005e 0x1c28a800d002e) (w 0x1944894007803e 0xa84003815b0066 0x1e6a003c001001a 0x1c3c687a70032)) (q (w 0x1c06f400d8002 0x5e0678240801f 0x55a008c0cf0021 0xae032801f819e) (w 0x3b4403682d91bd5 0x56c01589251d46 0xae0038283037e 0x278a00fce39003d)))))) (q (q (q (q (q (w 0x38e400b402f98b6 0xce0f780e0802f 0x37c00380010f19 0x10240854035800e) (w 0x29dc0c680491c8a 0x13ec08882b91342 0x390400f81090126 0x33c03d835b0382)) (q (w 0x3dc40c401f9c72 0xde40b880b1012 0x2214443896510d5 0x105c019812c8073) (w 0xe400c88af10ee 0x3fc088811313ba 0xdc0ca80cf1c82 0x152c280800d01a2))) (q (q (w 0x307a019c3d3006a 0xd6c04a834b18aa 0xcc03d801f0212 0x340678e411c72) (w 0x5dc205401f806a 0x11dc08989dd08fe 0x3fc6e380950222 0xbc06a89290d06)) (q (w 0x38e401a801f0022 0x1fec017401f801a 0xa342d480b8805f 0x3904084809510ea) (w 0xba019ce39019e 0x3471c80330022 0xf4008c035003e 0x3a9c4f8401f806a)))) (q (q (q (w 0x7c6e087a90616 0x4011878f00b6 0xd400b80350022 0xaec22d40178022) (w 0x1ea402d8deb0616 0x140c725853b0046 0x1e9c0088035002e 0x341471c80010f1e)) (q (w 0xd40088e3f002e 0x7e0198bd0802f 0x3146c18dc50f35 0x1ea43cc82751d5e) (w 0x1ea45d48679129e 0x37ac15d80230f1e 0x7c03587df032a 0x4401a80170002))) (q (q (w 0x38fc000801f00de 0x4601a8011002e 0x5e008802d0019 0x56c00b857f0055) (w 0x5e42c80118022 0x10404980890275 0xb640d682210e82 0x39146f58e3100a6)) (q (w 0x75c3d3801102da 0x1e6c00380010f1a 0x440138001001a 0x1c000878d001a) (w 0x1e6c2398144803f 0x1e3c3d38011004e 0x43c6879119da 0x7e00f800d000e))))) (q (q (q (q (w 0x1e9c0088145004d 0x33b43c780070f1a 0x11cc00680010f22 0x400f81870f36) (w 0x8e5d487a8803f 0x1e3400880cd0015 0x1b543d4400b800e 0xca4362867b0362)) (q (w 0x1e6c1fc800b032a 0x1e543c8878f0f4e 0x38fc00f87270022 0x3400380010f1a) (w 0x1e44011878e8017 0x1e6c23980ea8047 0x33b40118679129e 0x443ca87910016))) (q (q (w 0x2e000801f0e4e 0x27cc0ca82bb15c9 0x16c09284d5090e 0x1e9c00881290f52) (w 0x1dac00687910f1e 0x1c000878d0016 0x280a00fc0010f36 0x33b43cd87a908e6)) (q (w 0x2c3b58791003e 0x14c013400b8002 0x3a8c00689250022 0x6c00380010f1a) (w 0x1c19340018016 0x255403e8dbc8017 0x164555400d93ba 0x381c3378dbd1b7e)))) (q (q (q (w 0x4400b89e9032a 0x32ea00dc00f0192 0x4400d800d0302 0x16fc270400d801e) (w 0x19bc6df81e30616 0x5c00889551c0e 0x1f2006c00d001e 0x344aa8dbd04fe)) (q (w 0x302006c0010022 0x197c67384bb0aca 0x94408f864b1bea 0x4008816b019e) (w 0x3bc17140179c7e 0x192c48b828f0037 0x2b9c32f80d5021e 0x3c71f80170a06))) (q (q (w 0x5e00680010022 0xc24262810502ed 0x1fbc3a7876f092a 0x38fc3f287f10ffa) (w 0x34ec353803f054a 0x2e0058001000e 0x2a641c38daf06c5 0xb6c57385610b36)) (q (w 0x59406080fb0a8a 0x33c3258df5035a 0x4008816b1bd6 0x6c48b401f9c7e) (w 0x43c00e84770c96 0x2b9c29c865f01aa 0x3c71f801f0a06 0x400880170016))))))))) (q (q (q (q (q (q (q (w 0x32ec141400b801a 0x1e0ad8001000e 0x2c00380610001 0xd403f866e800f) (w 0xd94418400b8022 0x69a006c82f1046 0x401a800b000e 0x16ea003c2e50003)) (q (w 0x3b042808001074a 0x27b2005c001074a 0x3e0008301012e 0x2008c26b0001) (w 0x38d40004017863a 0x7613b80008037 0x200fc1230001 0x48400040238236))) (q (q (w 0xae17c8000804f 0x2016c11d0001 0xbec000402f822e 0xd617f80008067) (w 0x201bc2fd0001 0x7dc00040398602 0xfe17a8000807b 0x2020c31f0001)) (q (w 0x2694000404985ee 0x1662ae800080a7 0x202dcab10001 0xd9c00040619476) (w 0x1a6473800080cb 0x2035c00718dd 0x1774000406d8202 0x1c64d5800080df)))) (q (q (q (w 0x2039c9fd0001 0x19f4000407b8c52 0x1fe342800080fb 0x2040cc910001) (w 0x4ac00040898d22 0x2666da80008127 0x204dc7170001 0x34fc000409d8fc6)) (q (w 0x2862198000813f 0x2053c74d0001 0x1e7400040ab88da 0x2d60a780008167) (w 0x205bcd0d0001 0x354c00040b99cf2 0x3163eb8000817f 0x2063cde70001))) (q (q (w 0x217400040c99cb6 0x33609880008197 0x2067c7d10001 0x58400040d184e2) (w 0x10e021800081ab 0x206bc5b90001 0x15ac00040db902a 0x38e275800081bb)) (q (w 0x2003c00701b1 0x1dc00040d982d2 0x3a61d6800080ef 0x200ac0150001) (w 0x1e400040eb97aa 0x3be0b1800080f3 0x207ac1830001 0x11400040f78bb6))))) (q (q (q (q (w 0x30e0618000808b 0x2076c0ed0001 0x28dc00040f98336 0x4060ce800081fb) (w 0x2082c1fd0001 0xa2c00041098756 0x43e0fd80008217 0x2088c51f0001)) (q (w 0x8ac0004113838a 0x3c607881ac8003 0x2bea038c0eb00e2 0x27c424384bd0196) (w 0x36ec16285bf0f92 0x6c47b86830496 0x6c20580370606 0x135416289f2822b))) (q (q (w 0x36ec6e486830b7e 0x8c20588f70496 0x14400d8115022f 0x80a028c01b09fe) (w 0x23dc1258dbb058a 0x65404b8061097a 0x29ac19d86830816 0x23c04b808100c2)) (q (w 0x6c028803f0056 0xe201fc051003a 0x4dc0414051803e 0x362040c3250272) (w 0x774040870709b2 0x5940d680611c62 0x2dc0758063012e 0x14400f8061820a)))) (q (q (q (w 0x206005803f01ea 0xcc43f38b170f21 0x142041c67b1202 0xf940d04051803a) (w 0x3c425d8a6b0286 0xe404b8165035a 0x45c07a800f01d6 0x14404080f1807e)) (q (w 0x18405c403f807e 0x6c0058ac50046 0x39140c5400b81ea 0x242c185348047) (w 0x102a005c03f0016 0x3b401fc24b0032 0x402005c00b00a3 0xca030c14b0096))) (q (q (w 0x34b401b4081803a 0x186054806081db 0x53407f804b0209 0x134402b40a98292) (w 0x264c46485e10baa 0x19cc33a8319062a 0x16fc16280c90062 0x1ee443888791042)) (q (w 0xfa408240578fde 0x12a420880ff08f2 0x9ca08ac393094a 0x41405c83e9012e) (w 0x7fc08a89dd005e 0x2a405780b10ed2 0x19c40ca862312b6 0x20c416280c90226)))))) (q (q (q (q (q (w 0x45208bc01b0caa 0x24044ad80a9015e 0x121c38f8713032a 0x130c1e885e108fe) (w 0x45c3ff41158b7e 0x15bc2b88057022a 0x6c07785010ad2 0x2bc0098b5280af)) (q (w 0x19c40ca86230152 0x208416280c90226 0x45600d86550fde 0x2a405780b10109) (w 0xb1406486710c46 0x23403040859062 0x3fc077808500c3 0x20c2042c01b00ca))) (q (q (w 0x188c35d8dc504f6 0x2140ca84870216 0x45403280ff0caa 0x2c00d80ef00ae) (w 0x19407f8060810b 0x12c72840618036 0x6ec36289010296 0x1ffc2618061032a)) (q (w 0x19407f8115010a 0x6c077800b00ae 0x1e4433d81aa80af 0x15c42f0871f1b2a) (w 0x3bc2808569141a 0x1863d4878d0036 0x104423f8b410329 0x253c2538dc50376)))) (q (q (q (w 0x6ac338867912b6 0x19407f8d950f22 0x1e6465287a900c2 0x6c07780570f1a) (w 0x131c34340578016 0x23242f085d50992 0x19d418c83151326 0x208c06480310ce6)) (q (w 0x15a42df8571132a 0x221c3dd887f0a02 0xc600d80ef10d6 0x2bc05880130eb9) (w 0x19c40ca86230152 0x265441180c90226 0x1fc400d86550062 0x4e00580570f36))) (q (q (w 0x6c00981b31249 0xc6280806c8027 0x188c05480af06f1 0x255416280c90ce2) (w 0x402f40578cde 0x42c311862b0d76 0x2e240188057032a 0x36f400580131382)) (q (w 0xbc07140018026 0x4c0188001158a 0x2640d640018016 0x11fc01780ec8027) (w 0x315c6e48afb0606 0xb140568afd13e2 0x36ec2df84c30d06 0x2c000824b1b96))))) (q (q (q (q (w 0x2bea02bc00111ee 0x92c27f848701b6 0x226c18180a680bf 0x280c3628dc90cf6) (w 0x17c1628dcb1b8a 0x2c1258dbb0d06 0x447b80570002 0x8c49280010816)) (q (w 0x410d800101ea 0x1b400c80ee8003 0x105c42d40578036 0x221c4ee8cf701c2) (w 0xcc18180c11a26 0x405080d1005e 0x21ac28080bf0036 0x2c28080570016))) (q (q (w 0xf8c0cb40338002 0xad404482951266 0x1f41e9808d012a 0xcc06682750166) (w 0x2e000800b0036 0xfa00cc0190495 0x16aa000c0010016 0xe6c25280070aae)) (q (w 0x27944c980bb050a 0x1af4052867b12b6 0x1e20b86c50d76 0x24740a9813701b1) (w 0x2e405b8097011e 0x3c4005c027020e 0x28e2019c0010a02 0x2c019815b02a2)))) (q (q (q (w 0x2e0008501004e 0xc60188e390201 0x86c019c0450219 0x2e000800b0062) (w 0x38c27f80031c81 0x86c000800b004e 0x4005802701c6 0x401680e28007)) (q (w 0xc019800b8016 0xe005821b0002 0x15c00c400b80a2 0x661e980cd0a02) (w 0x6403581050815 0xb42ad40199c72 0x400580191b7a 0x2ecc3c840018006))) (q (q (w 0x26c21886b88007 0x3f428880ca8017 0xd9200cc6470716 0x20c43b988230d76) (w 0x9e2c485b50c46 0xfa401380250ea9 0x186429c804b00f2 0x208c52a87b6804b)) (q (w 0xb1472a40319062 0x28a019c0311136 0x162416089010116 0xcba01fc0bd105a) (w 0x87438d40519caa 0x67c2ba82450bce 0x17d402882c10076 0x1d1401f804f009a))))))) (q (q (q (q (q (q (w 0x20bc45788a71b42 0xcc44a87c3110a 0x1e9c32487a88077 0xec3cd87911b2a) (w 0x8401281af044a 0x26413c802303de 0x6c281813f035a 0x1122012c303007a)) (q (w 0x1dbc4c787f109aa 0x38a201dc7fd0ffe 0xea01fc00101ce 0x4fc0d68099004a) (w 0xc0c01e801b0a06 0x6401f8025832a 0xfe000801b0a06 0xd84607822513c5))) (q (q (w 0x274c45c404d8036 0x27740188147058a 0x40c399404f817a 0x13c43b8787082e) (w 0x1d5407289e306a2 0x2644ee803b004a 0xc0c01e813f035a 0x6c281804d032a)) (q (w 0x960008037007e 0x9201fc4df0799 0x409f81ad0022 0x9600d8503007a) (w 0x316450981af0065 0xc0c4e1803b0a06 0x140c09f81ad002e 0x10b40ca803d0036)))) (q (q (q (w 0x6c012800113da 0x5e405687148067 0x844ee8a13159a 0xdc019801700a3) (w 0x140c012813f035a 0x9601e80010036 0x2bb461784470e29 0x5e444d86731326)) (q (w 0x6b2019ca13159a 0x4281813f0022 0x4600d8025007a 0x44562813f0025) (w 0x400d803d0a06 0xc42da87548023 0x2b14649803b032a 0x5ac083852f08fa))) (q (q (w 0x23c18181ad021e 0x2dc075804b012e 0x57c03b81050172 0xea009c0110002) (w 0x27c2012c195009e 0x1ea4506876b0996 0x13e3c88d950f32 0x1d5201cc0110071)) (q (w 0x65425e803b004e 0x12c00c84b50082 0x3bc1818097035a 0x3c01a80eb00e2) (w 0x14200cc50302be 0x10402780251582 0x25c0d68079011e 0xd407580710606))))) (q (q (q (q (w 0x1a00cc01902be 0x263c3f88dc50986 0xe2003c7ad032a 0x4c00880010032) (w 0x1542c280d28023 0x2456289250086 0x4c008800982b6 0x191c13384b08023)) (q (w 0xd342334013885e 0x1fb44dd80670c26 0x62425886db0822 0x3e414e829b13ba) (w 0x3a401e81ad05ba 0x209a00cc1950606 0x1ffc3f787f10986 0x2c0c25884111d3e))) (q (q (w 0x6842cd834b0ae2 0x3ec025835107ce 0x640ba85451c5a 0xf400d80230a2a) (w 0x2c00981950606 0x3cc03383c08033 0x32a401081890db6 0xb7407c829d0536)) (q (w 0x22140ba81ad13c6 0x6403c87fd10ee 0xf400d80230a2a 0x2c009819501d2) (w 0x6475387548033 0xc0c00981950016 0x400880f7003a 0x4400d884d0017)))) (q (q (q (w 0xa7421784b08027 0x166c03a81ec8033 0xd2c27d89fb05be 0x18c21784b11606) (w 0x6b40ba85451c5a 0xdc01e80010032 0x2bb200cc01b0022 0x5e45668a1303ca)) (q (w 0x27ec2cd402393ba 0xd8c1a283870073 0x6e42a28e2d01f6 0x6540118017035a) (w 0xdc18180130032 0x2c01e801b0002 0x4400d801d0012 0x2e605889a8013))) (q (q (w 0x26008800900c9 0x393c26f4011803e 0x1894313805d1366 0x1f9a009cb17017a) (w 0x1fe43ff87ef000e 0x1e0ca89dd0026 0x277400380030ea9 0x40268195005e)) (q (w 0x6c281800901fe 0xc6c04e40038022 0xbc0bc802116fa 0x4400d80090066) (w 0xbc56240038006 0xe0048003000f 0x340dd81091135 0x2c5c31186710d76)))))) (q (q (q (q (q (w 0x1fc418d8df2801b 0x1ffc3f787e7131e 0x21dc18d86de8027 0x34312882f115e) (w 0x27cc3d4400d962e 0x4c00687911b2a 0x844ee81950b7a 0x29c00f833f00de)) (q (w 0x24015804901fe 0xa200cc0010006 0x5e438a8aed09e6 0x29a011cacd1426) (w 0xa600180090092 0x2b3457682c518ad 0xa9403c89dd02f2 0x24cc25081a30f9a))) (q (q (w 0x114423f8dcd0a5e 0x29a423b847d0b7a 0x180c04a808700de 0x240248029011a) (w 0x400180190036 0x8c010402b8022 0x6401581950052 0x29c56240198036)) (q (w 0x2402480030032 0x6619f80008007 0xa6046809508f9 0xc0c012c025009d) (w 0x6401780b50057 0xc00480ef003e 0x38c472280628033 0x1b40148bf11c86)))) (q (q (q (w 0xc0c01280788053 0xa401780b5019e 0x2400180190022 0xfc4ee8e4e804b) (w 0x1ad418180828067 0x94121803300d2 0x3fc0178029032a 0xc00480190022)) (q (w 0x7c01580688033 0xc19f802f01de 0x142012c0090002 0x640128011005e) (w 0x4600480070012 0x4a00cc83f0001 0x12c43aa800d0b7a 0xc0c0ca802113ba))) (q (q (w 0x20419f802f012a 0x407f801f003a 0x3600480030022 0x16f40ca80270025) (w 0x14bc258847d1386 0x23404a80210606 0x12c03c8603003a 0x38c434c802f00d2)) (q (w 0x440008019003e 0x3600680090006 0x6b4137805b0b1d 0x40af800d08be) (w 0x1c00480030022 0x2c0c36d40038012 0x6b406b8363068e 0x1fc02c80c500e6))))) (q (q (q (q (w 0x1d0401e80cd07a6 0x31a003ce3f04ea 0x14cc0d680dd16e2 0x6c01e850315ce) (w 0x2600080031c7e 0x117c30680931c51 0x38fc0048e3101aa 0x1a004c0010006)) (q (w 0x37ac03d801502ce 0x4001800904ea 0x38e472980348007 0x260488e40800f) (w 0x27a006c02d0005 0x2c01840119a76 0x43c06f830304b2 0x6bc0ca80690172))) (q (q (w 0x30c01e845f1c62 0x11c3c1400b808a 0x357402980230302 0x1c5461785bf188e) (w 0x654005800f159a 0x117c3688079000e 0x2e02280c3007a 0x10405c872302f1)) (q (w 0x54c0298035011e 0x44003800b02b6 0x4061803d001a 0x442003c003008a) (w 0xd8c1a283870072 0x151471680fb1c72 0xf40d681b902ea 0x40038005008a)))) (q (q (w 0xb4032400b8006 0x2e00380030016 0xa7425880090045 0x2ac00b802104de) (w 0x2c02281950346 0xc0008007000a 0x87a002c003005a 0x3471e80a11c72)) (w 0xc02280c3007a 0x69c00080051c7e 0x8003000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h69 h73 h95 h97 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z4050 u96 96),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R Z1071 u81 81),(R u120 Z2040 120),Z3341⟩,⟨⟨Z404,(R Z4136 u112 112),Z404,Z404⟩,(R u18 Z1299 18),Z2224,Z3633⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3854⟩,⟨Z804,(R u98 Z1828 98),(R Z2804 u126 126),Z3955⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4069 u96 96),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1107 82),Z2093,Z3458⟩,⟨⟨(R u73 Z486 73),(R Z4156 u124 124),(R u73 Z486 73),(R u73 Z486 73)⟩,Z1341,(R (R Z2275 u112 112) u124 124),Z3706⟩,⟨Z660,(R (R Z1548 u96 96) u126 126),(R u55 Z2606 55),Z3881⟩,⟨(R u82 Z906 82),Z1881,Z2922,Z3975⟩⟩,⟨⟨⟨Z287,(R Z4099 u124 124),Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3524⟩,⟨(R Z536 u9 9),Z1399,Z2331,Z3762⟩,⟨Z722,(R u34 Z1723 34),(R Z2670 u56 56),Z3913⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1924 34),Z2968,Z4011⟩⟩,⟨⟨⟨Z346,Z4118,Z346,Z346⟩,(R Z1259 u9 9),Z2179,Z3585⟩,⟨Z588,(R (R Z1445 u96 96) u124 124),(R (R Z2379 u112 112) u126 126),Z3816⟩,⟨Z781,Z1789,Z2733,Z3934⟩,⟨(R u82 Z1007 82),(R Z1980 u47 47),(R (R Z3198 u61 61) u64 64),(R (R Z4032 u23 23) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u120 Z2047 120),Z3395⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4141,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u18 Z1306 18),Z2230,Z3641⟩,⟨Z633,Z1503,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1838 98),(R (R u55 (R Z2829 u23 23) 55) u56 56),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4073 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1115 82),(R u73 Z2100 73),Z3464⟩,⟨⟨Z497,(R Z4161 u126 126),Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z674,Z1618,Z2623,Z3898⟩,⟨(R u82 Z912 82),(R (R Z1901 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4105 u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1205 u23 23) u56 56),(R u98 Z2145 98),Z3547⟩,⟨Z544,Z1404,Z2337,Z3769⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1737 98),(R Z2697 u124 124),Z3918⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z2989,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z363,(R Z4123 u126 126),Z363,Z363⟩,Z1265,(R (R Z2195 u47 47) u59 59),Z3594⟩,⟨Z598,Z1455,Z2453,Z3821⟩,⟨Z785,(R (R Z1798 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R u82 Z1011 82),Z1997,Z3317,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2064,Z3432⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4147,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u82 Z1322 82),Z2239,Z3670⟩,⟨(R u73 Z645 73),Z1509,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,(R u120 Z2901 120),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4078 u96 96) u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R u73 Z2109 73),Z3489⟩,⟨Z518,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3737⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),(R Z3903 u96 96)⟩,⟨Z926,(R u34 Z1906 34),Z2958,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z307,Z4109,Z307,Z307⟩,(R u120 Z1215 120),(R u98 Z2157 98),Z3560⟩,⟨(R u73 Z551 73),Z1412,Z2343,Z3793⟩,⟨Z751,Z1746,(R u55 Z2704 55),Z3924⟩,⟨(R u18 Z982 18),Z1955,Z3087,(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z378,Z4127,Z378,Z378⟩,(R u73 Z1273 73),Z2211,Z3614⟩,⟨Z611,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨Z790,(R u34 Z1810 34),Z2753,Z3945⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z3323,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4064 u126 126),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1094 18),(R Z2086 u9 9),Z3445⟩,⟨⟨(R u73 Z455 73),(R Z4151 u126 126),(R u73 Z455 73),(R u73 Z455 73)⟩,(R u82 Z1329 82),Z2253,Z3691⟩,⟨(R u73 Z651 73),Z1515,Z2598,Z3876⟩,⟨(R u18 Z890 18),Z1867,(R u128 (R u120 Z2905 120) 128),Z3971⟩⟩,⟨⟨⟨Z249,(R Z4085 u112 112),Z249,Z249⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3496⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3756⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z950,(R u34 Z1917 34),(R Z2963 u125 125),Z3997⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4114,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,(R u98 Z2163 98),Z3575⟩,⟨Z571,Z1423,Z2362,Z3800⟩,⟨(R (R Z776 u95 95) u111 111),Z1769,(R u55 Z2713 55),Z3929⟩,⟨(R u82 Z997 82),(R u55 Z1968 55),(R (R Z3096 u59 59) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z397,(R Z4132 u126 126),Z397,Z397⟩,Z1288,(R Z2220 u123 123),Z3618⟩,⟨Z615,Z1490,Z2512,Z3840⟩,⟨Z794,(R u34 Z1814 34),(R Z2776 u56 56),Z3950⟩,⟨Z1053,Z2020,Z3328,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4051,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1072 u69 69) u81 81),Z2041,Z3352⟩,⟨⟨Z405,(R Z4138 u112 112),Z405,Z405⟩,(R u18 Z1302 18),Z2226,Z3635⟩,⟨Z622,Z1500,(R (R Z2539 u81 81) u97 97),Z3858⟩,⟨Z805,(R u98 Z1829 98),(R u63 (R u55 Z2817 55) 63),Z3956⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z4070 u96 96) u112 112),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1108 82),(R u73 Z2094 73),Z3460⟩,⟨⟨(R u73 Z488 73),(R Z4157 u126 126),(R u73 Z488 73),(R u73 Z488 73)⟩,Z1344,Z2276,Z3716⟩,⟨(R u73 Z663 73),(R (R Z1550 u96 96) u126 126),(R u55 Z2607 55),Z3895⟩,⟨(R u82 Z907 82),Z1886,Z2932,Z3976⟩⟩,⟨⟨⟨Z288,(R Z4101 u126 126),Z288,Z288⟩,Z1182,(R u34 Z2134 34),Z3525⟩,⟨(R u73 Z539 73),Z1400,Z2332,Z3763⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R u120 Z2679 120),Z3915⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1932 98),Z2969,(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4119,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1260 u9 9),Z2185,Z3589⟩,⟨Z590,(R (R Z1446 u96 96) u124 124),(R (R Z2381 u112 112) u126 126),Z3817⟩,⟨Z782,(R (R Z1794 u67 67) u97 97),Z2736,Z3935⟩,⟨(R u82 Z1008 82),Z1985,(R (R Z3199 u61 61) u64 64),(R (R Z4033 u23 23) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4056 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R u120 Z2053 120),Z3412⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4142,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u18 Z1308 18),Z2231,Z3642⟩,⟨Z634,Z1504,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1839 98),(R u128 (R u120 Z2896 120) 128),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4074 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1119 82),Z2102,Z3465⟩,⟨⟨Z498,(R Z4165 u124 124),Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z690,(R Z1627 u31 31),Z2624,(R Z3900 u23 23)⟩,⟨(R u82 Z914 82),(R (R Z1903 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,Z1211,(R u98 Z2148 98),Z3553⟩,⟨Z545,Z1406,Z2339,Z3773⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1739 98),Z2700,Z3919⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z2990,(R (R Z4019 u23 23) u96 96)⟩⟩,⟨⟨⟨Z369,(R Z4124 u112 112),Z369,Z369⟩,(R u73 Z1267 73),(R (R Z2196 u47 47) u59 59),Z3595⟩,⟨Z604,Z1464,(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨Z786,Z1799,(R Z2749 u119 119),Z3940⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z3318,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),Z2067,Z3434⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4148,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u82 Z1323 82),Z2240,Z3680⟩,⟨Z647,Z1510,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R u128 (R u120 Z2902 120) 128),Z3967⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R Z2111 u97 97),Z3491⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3739⟩,⟨Z707,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3904⟩,⟨Z937,(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨Z309,Z4111,Z309,Z309⟩,(R u120 Z1218 120),(R u98 Z2158 98),Z3561⟩,⟨(R u73 Z554 73),Z1413,Z2344,Z3794⟩,⟨(R (R Z773 u95 95) u111 111),Z1751,Z2706,(R Z3925 u96 96)⟩,⟨(R u18 Z983 18),Z1958,(R (R Z3092 u59 59) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z385,Z4128,Z385,Z385⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R Z2461 u64 64),Z3833⟩,⟨Z791,(R u34 Z1811 34),Z2761,(R Z3946 u96 96)⟩,⟨Z1043,Z2011,Z3324,Z4042⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4065 u96 96),Z184,Z184⟩,(R u18 Z1095 18),(R Z2088 u9 9),Z3451⟩,⟨⟨Z459,(R Z4152 u126 126),Z459,Z459⟩,(R u82 Z1331 82),Z2258,Z3697⟩,⟨Z654,Z1516,(R u55 Z2600 55),Z3877⟩,⟨(R u18 Z891 18),Z1872,(R u120 (R Z2908 u119 119) 120),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3498⟩,⟨Z530,Z1394,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2647,Z3910⟩,⟨Z952,(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z334,(R Z4115 u112 112),Z334,Z334⟩,Z1236,Z2166,Z3578⟩,⟨Z574,Z1428,Z2364,Z3801⟩,⟨Z777,Z1777,(R u55 Z2716 55),Z3930⟩,⟨(R u82 Z998 82),(R u55 Z1970 55),Z3194,(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z401,(R Z4133 u112 112),Z401,Z401⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),Z2513,Z3841⟩,⟨Z795,(R u34 Z1815 34),(R u120 Z2782 120),Z3951⟩,⟨Z1058,Z2026,Z3333,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z4053,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1074 u69 69) u81 81),(R u120 Z2043 120),Z3372⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z4139 u112 112) u124 124),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u18 Z1303 18),Z2228,Z3637⟩,⟨Z628,Z1501,(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z808,(R u98 Z1836 98),(R u63 (R u55 Z2820 55) 63),Z3958⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4071 u96 96),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1109 82),Z2096,Z3462⟩,⟨⟨(R u73 Z489 73),Z4159,(R u73 Z489 73),(R u73 Z489 73)⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨(R Z668 u69 69),(R (R Z1552 u96 96) u126 126),(R u55 Z2613 55),Z3896⟩,⟨(R u82 Z909 82),Z1892,(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4103,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1196,(R u34 Z2135 34),Z3531⟩,⟨(R u73 Z541 73),Z1401,Z2333,Z3764⟩,⟨Z724,(R u98 Z1735 98),(R u120 Z2680 120),(R Z3916 u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1936 98),Z2977,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4121,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1262,(R (R Z2191 u47 47) u59 59),Z3591⟩,⟨Z591,Z1447,Z2446,Z3818⟩,⟨Z783,(R (R Z1795 u67 67) u97 97),Z2745,Z3937⟩,⟨(R u82 Z1009 82),Z1988,(R (R Z3200 u61 61) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4057,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),(R u120 Z2056 120),Z3417⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z4143,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u82 Z1316 82),Z2233,Z3651⟩,⟨Z638,Z1507,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1840 98),(R u128 (R u120 Z2899 120) 128),Z3964⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4076 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),(R u73 Z2103 73),Z3467⟩,⟨⟨(R Z511 u66 66),(R Z4166 u126 126),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2307,Z3733⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),Z2630,Z3901⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1904 u69 69) u97 97),Z2946,Z3983⟩⟩,⟨⟨⟨Z302,Z4107,Z302,Z302⟩,(R u120 Z1212 120),(R u98 Z2151 98),Z3555⟩,⟨Z548,Z1407,Z2341,Z3774⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1740 98),(R u55 Z2701 55),(R Z3922 u23 23)⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z3001,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z372,Z4125,Z372,Z372⟩,Z1268,Z2198,Z3596⟩,⟨Z607,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3824⟩,⟨Z787,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),(R Z3943 u23 23)⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),Z3319,Z4039⟩⟩⟩,⟨⟨⟨⟨Z146,Z4062,Z146,Z146⟩,(R u18 Z1089 18),Z2070,Z3437⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4149 u124 124),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u82 Z1325 82),Z2242,Z3684⟩,⟨Z648,Z1513,Z2594,Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R u128 (R u120 Z2903 120) 128),Z3969⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z2117,Z3493⟩,⟨Z520,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z709,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3907⟩,⟨(R Z940 u23 23),(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z315,(R Z4112 u124 124),Z315,Z315⟩,(R u120 Z1224 120),(R u98 Z2160 98),Z3572⟩,⟨Z557,Z1418,Z2345,Z3795⟩,⟨(R (R Z774 u95 95) u111 111),Z1753,Z2710,Z3926⟩,⟨(R u18 Z984 18),(R u55 Z1961 55),(R (R Z3093 u59 59) u64 64),(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨Z386,Z4130,Z386,Z386⟩,(R u73 Z1277 73),(R Z2218 u111 111),Z3616⟩,⟨Z613,Z1478,Z2488,Z3835⟩,⟨Z792,(R u34 Z1812 34),Z2762,Z3947⟩,⟨(R Z1046 u23 23),Z2013,Z3325,Z4043⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4067 u96 96),Z185,Z185⟩,Z1100,(R Z2089 u9 9),Z3452⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4153,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u82 Z1332 82),(R (R Z2270 u112 112) u124 124),Z3703⟩,⟨(R u73 Z656 73),Z1532,(R u55 Z2601 55),Z3878⟩,⟨(R u18 Z894 18),Z1875,Z2912,Z3973⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3505⟩,⟨Z531,Z1395,Z2329,Z3759⟩,⟨Z719,(R u34 Z1714 34),Z2655,Z3911⟩,⟨Z961,(R u34 Z1922 34),Z2965,Z4005⟩⟩,⟨⟨⟨Z335,Z4116,Z335,Z335⟩,Z1248,Z2170,Z3579⟩,⟨Z575,(R (R Z1442 u96 96) u124 124),(R (R Z2376 u112 112) u126 126),Z3810⟩,⟨Z778,Z1778,(R Z2725 u61 61),(R Z3931 u112 112)⟩,⟨(R u82 Z999 82),(R u55 Z1974 55),Z3196,(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z402,(R Z4134 u112 112),Z402,Z402⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),Z2525,Z3848⟩,⟨Z796,(R u98 Z1826 98),(R u120 Z2783 120),(R Z3952 u112 112)⟩,⟨Z1064,Z2029,Z3337,(R Z4048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2044,Z3385⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z4140 u112 112) u126 126),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u18 Z1305 18),Z2229,Z3639⟩,⟨Z632,Z1502,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z814,(R u98 Z1837 98),(R u63 (R u55 Z2823 55) 63),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4072 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1113 82),(R u73 Z2097 73),Z3463⟩,⟨⟨(R u73 Z491 73),(R Z4160 u124 124),(R u73 Z491 73),(R u73 Z491 73)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z671,Z1617,(R Z2618 u59 59),Z3897⟩,⟨(R u82 Z910 82),(R (R Z1900 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4104,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1199,(R u34 Z2137 34),Z3546⟩,⟨(R u73 Z542 73),Z1403,Z2335,Z3765⟩,⟨Z735,(R u98 Z1736 98),(R u120 Z2692 120),(R Z3917 u126 126)⟩,⟨Z970,(R u98 Z1937 98),Z2978,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z353,(R Z4122 u124 124),Z353,Z353⟩,(R u73 Z1264 73),(R (R Z2193 u47 47) u59 59),Z3593⟩,⟨Z596,Z1453,Z2450,Z3820⟩,⟨Z784,(R (R Z1796 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R u82 Z1010 82),Z1991,(R (R Z3201 u61 61) u64 64),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R Z2059 u112 112),Z3424⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4144,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u82 Z1319 82),Z2235,Z3661⟩,⟨(R Z643 u9 9),Z1508,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u128 (R u120 Z2900 120) 128),Z3965⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4077 u96 96) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u73 Z2106 73),Z3488⟩,⟨⟨Z512,(R (R Z4167 u124 124) u126 126),Z512,Z512⟩,Z1369,Z2311,Z3735⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2636,Z3902⟩,⟨Z917,Z1905,Z2947,Z3985⟩⟩,⟨⟨⟨Z305,Z4108,Z305,Z305⟩,Z1214,(R u98 Z2154 98),Z3559⟩,⟨(R u73 Z550 73),Z1411,Z2342,Z3784⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2703 55),Z3923⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R Z3017 u124 124) u126 126),(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z377,Z4126,Z377,Z377⟩,(R u73 Z1271 73),Z2205,Z3613⟩,⟨Z610,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3825⟩,⟨Z789,(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3321,Z4040⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4063 u124 124),Z159,Z159⟩,(R u18 Z1093 18),Z2076,Z3439⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4150 u124 124),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u82 Z1328 82),Z2243,Z3688⟩,⟨(R u73 Z650 73),Z1514,(R u55 Z2595 55),Z3875⟩,⟨(R u18 Z886 18),Z1866,(R u120 Z2904 120),Z3970⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,(R u34 Z2119 34),Z3495⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z948,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z318,(R Z4113 u126 126),Z318,Z318⟩,(R u120 Z1227 120),(R u98 Z2161 98),Z3574⟩,⟨Z565,Z1420,Z2351,Z3799⟩,⟨(R (R Z775 u95 95) u111 111),Z1763,(R u55 Z2712 55),Z3928⟩,⟨(R u18 Z985 18),(R u55 Z1964 55),(R (R Z3094 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z387,(R Z4131 u124 124),Z387,Z387⟩,(R u73 Z1280 73),(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z614,Z1481,Z2511,Z3837⟩,⟨Z793,(R u34 Z1813 34),Z2773,Z3949⟩,⟨Z1051,Z2016,Z3327,Z4044⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4068 u96 96),Z187,Z187⟩,(R u82 Z1103 82),Z2091,Z3456⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4155,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1337,(R (R Z2274 u112 112) u124 124),Z3704⟩,⟨(R u73 Z657 73),Z1534,Z2604,Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,Z2921,Z3974⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4097,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3521⟩,⟨Z532,Z1398,Z2330,Z3760⟩,⟨Z720,(R u34 Z1719 34),Z2656,Z3912⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1923 34),Z2966,Z4007⟩⟩,⟨⟨⟨Z336,Z4117,Z336,Z336⟩,(R Z1256 u9 9),Z2174,Z3582⟩,⟨Z581,(R (R Z1443 u96 96) u124 124),(R (R Z2378 u112 112) u126 126),Z3813⟩,⟨Z780,Z1780,Z2732,Z3933⟩,⟨(R u82 Z1000 82),(R u55 Z1977 55),Z3197,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z403,(R Z4135 u112 112),Z403,Z403⟩,(R u18 Z1297 18),Z2223,Z3632⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3849⟩,⟨Z797,(R u98 Z1827 98),Z2789,Z3954⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2034 u56 56),Z3339,(R Z4049 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
