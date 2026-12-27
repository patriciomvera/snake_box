import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2547540 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 114912858284177) (lf 141838208024582) (lf 141838208024582)) (node (lf 1253401) (lf 139103322218709) (lf 1253401) (lf 1253401)) (node (lf 725166411895472272) (lf 16376463576) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1414163272302936090) (lf 131951059927056) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 110511187435657) (lf 14564368595) (lf 110511187435657) (lf 110511187435657)) (node (lf 102814874558603) (lf 123709823844560) (lf 102814874558603) (lf 102814874558603)) (node (lf 15637881001) (lf 3408159) (lf 15637881001) (lf 15637881001)) (node (lf 1135011022429913260) (lf 1523770) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 25840603766799) (lf 1843417) (lf 25840603766799) (lf 25840603766799)) (node (lf 121506572181645) (lf 1630361895557480490) (lf 121506572181645) (lf 121506572181645)) (node (lf 1360113478899384334) (lf 3408207) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 14564335817) (lf 128657893703776) (lf 14564335817) (lf 14564335817))) (node (node (lf 6493974569610265067656) (lf 120960977551514) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 53328528793629) (lf 1085497268139327664) (lf 53328528793629) (lf 53328528793629)) (node (lf 12550824083) (lf 3457387) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132620))) (node (node (node (lf 9799024774) (lf 123709085556881) (lf 9799024774) (lf 9799024774)) (node (lf 972878685320454280) (lf 139103053717661) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1482925) (lf 1711436585663037532) (lf 1482925) (lf 1482925)) (node (lf 103366643761306) (lf 113260167282716) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1138699) (lf 14832836821) (lf 1138699) (lf 1138699)) (node (lf 120407194820755) (lf 1013430876934635680) (lf 120407194820755) (lf 120407194820755)) (node (lf 102815948431499) (lf 3309861) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745097) (lf 1835104) (lf 1745097) (lf 1745097))) (node (node (lf 25840603750407) (lf 1777817) (lf 25840603750407) (lf 25840603750407)) (node (lf 8117414157133615939724) (lf 139104127639757) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450033) (lf 3359067) (lf 1450033) (lf 1450033)) (lf 1663051)) (node (node (lf 3422740499) (lf 53332555816989) (lf 3422740499) (lf 3422740499)) (node (lf 18143888220177) (lf 16376414386) (lf 18143888220177) (lf 18143888220177)) (node (lf 12416622741) (lf 3506545) (lf 12416622741) (lf 12416622741)) (lf 1504246261309030414))) (node (node (node (lf 11208351879) (lf 185823102918674) (lf 11208351879) (lf 11208351879)) (node (lf 50031738724379) (lf 9298167940976811344028) (lf 50031738724379) (lf 50031738724379)) (node (lf 11745435815) (lf 139104597409980) (lf 11745435815) (lf 11745435815)) (node (lf 68723570860077) (lf 138548935098396) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 11476787339) (lf 1769682) (lf 11476787339) (lf 11476787339)) (node (lf 120409073868939) (lf 860199) (lf 120409073868939) (lf 120409073868939)) (node (lf 12684992683) (lf 3506479) (lf 12684992683) (lf 12684992683)) (node (lf 13893181639) (lf 119860592590926) (lf 13893181639) (lf 13893181639))) (node (node (lf 87420906365063) (lf 1558296054712647754) (lf 87420906365063) (lf 87420906365063)) (node (lf 1288047087694594062) (lf 1974447) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 132503030800529) (lf 3539291) (lf 132503030800529) (lf 132503030800529)) (lf 129207314784459)) (node (node (lf 14161240211) (lf 123709890977997) (lf 14161240211) (lf 14161240211)) (node (lf 88521357631633) (lf 2072821) (lf 88521357631633) (lf 88521357631633)) (node (lf 1458342) (lf 3391869) (lf 1458342) (lf 1458342)) (lf 62128917192783))) (node (node (node (lf 84122371432583) (lf 14698569875) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815008792731) (lf 1585320401323098192) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524455) (lf 3482023) (lf 12416524455) (lf 12416524455)) (node (lf 139100906021037) (lf 123155906297886) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 86321394720907) (lf 15101272277) (lf 86321394720907) (lf 86321394720907)) (node (lf 8043618172539877081226) (lf 16175145129) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15906349229) (lf 3506491) (lf 15906349229) (lf 15906349229)) (node (lf 14027399367) (lf 123159932829786) (lf 14027399367) (lf 14027399367))) (node (node (lf 96217938911367) (lf 121510733439179) (lf 96217938911367) (lf 96217938911367)) (node (lf 10671571086) (lf 131957100495022) (lf 10671571086) (lf 10671571086)) (node (lf 1482931) (lf 3490145) (lf 1482931) (lf 1482931)) (lf 15906480331)) (node (node (lf 99516339658901) (lf 121510733455517) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521223381137) (lf 16980549813) (lf 88521223381137) (lf 88521223381137)) (node (lf 12416622745) (lf 1179664) (lf 12416622745) (lf 12416622745)) (lf 62128917192721)))) (node (node (node (node (lf 1138823) (lf 123709085573265) (lf 1138823) (lf 1138823)) (node (lf 119309428007049) (lf 123709890928797) (lf 119309428007049) (lf 119309428007049)) (node (lf 1008894837821505688) (lf 16376332472) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1414162721943142426) (lf 1245208) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 900812294115631238) (lf 14832804051) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 120407060603019) (lf 123709823844512) (lf 120407060603019) (lf 120407060603019)) (node (lf 1400875) (lf 3473695) (lf 1400875) (lf 1400875)) (node (lf 1135011022027194524) (lf 128655343566906) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 43432789811215) (lf 15101272217) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936696433977169445004) (lf 15772442795) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1360112928808026126) (lf 3457359) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14027399305) (lf 131956428636256) (lf 14027399305) (lf 14027399305))) (node (node (lf 7674566190327676371080) (lf 120410617757850) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 18144022437905) (lf 16443531475) (lf 18144022437905) (lf 18144022437905)) (node (lf 12416622771) (lf 3375473) (lf 12416622771) (lf 12416622771)) (lf 1695823))) (node (node (node (lf 9597689991) (lf 132506252353737) (lf 9597689991) (lf 9597689991)) (node (lf 7969822190145161560200) (lf 139103053652125) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12081004712) (lf 1711436585662906428) (lf 12081004712) (lf 12081004712)) (node (lf 102816283967642) (lf 119857237147676) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11476770955) (lf 16443449557) (lf 11476770955) (lf 11476770955)) (node (lf 102815008776331) (lf 1859683) (lf 102815008776331) (lf 102815008776331)) (node (lf 129205167038635) (lf 3359023) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745101) (lf 1917034) (lf 1745101) (lf 1745101))) (node (node (lf 43433863667727) (lf 123709622493337) (lf 43433863667727) (lf 43433863667727)) (node (lf 8117414157133615890572) (lf 139104396091597) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62125695688745) (lf 3391835) (lf 62125695688745) (lf 62125695688745)) (lf 58829979623499)) (node (node (lf 5570224147) (lf 68725718605853) (lf 5570224147) (lf 5570224147)) (node (lf 53328528777241) (lf 16376283314) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058197) (lf 3539313) (lf 12685058197) (lf 12685058197)) (lf 1504245711217672206))) (node (node (node (lf 13355835527) (lf 1745107) (lf 13355835527) (lf 13355835527)) (node (lf 50031738740763) (lf 9298167940976811278492) (lf 50031738740763) (lf 50031738740763)) (node (lf 11342766215) (lf 139104597278908) (lf 11342766215) (lf 11342766215)) (node (lf 68723570860061) (lf 1294366) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13624270987) (lf 1769670) (lf 13624270987) (lf 13624270987)) (node (lf 6862900449933387776138) (lf 811079) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685025453) (lf 3522863) (lf 12685025453) (lf 12685025453)) (node (lf 13490512007) (lf 123159127523406) (lf 13490512007) (lf 13490512007))) (node (node (lf 113810124972175) (lf 1558296054712647706) (lf 113810124972175) (lf 113810124972175)) (node (lf 10738720922) (lf 1925327) (lf 10738720922) (lf 10738720922)) (node (lf 1466419) (lf 3318163) (lf 1466419) (lf 1466419)) (lf 120410282221707)) (node (node (lf 14161436819) (lf 139103322218715) (lf 14161436819) (lf 14161436819)) (node (lf 123705863954589) (lf 2007253) (lf 123705863954589) (lf 123705863954589)) (node (lf 1515701) (lf 3416479) (lf 1515701) (lf 1515701)) (lf 53331750412305))) (node (node (node (lf 110510650499207) (lf 1728659) (lf 110510650499207) (lf 110510650499207)) (node (lf 120407194837147) (lf 1585320401323098144) (lf 120407194837147) (lf 120407194837147)) (node (lf 11342766217) (lf 3514795) (lf 11342766217) (lf 11342766217)) (node (lf 139100906021021) (lf 128653464518686) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 95118293082253) (lf 1777877) (lf 95118293082253) (lf 95118293082253)) (node (lf 103914654638235) (lf 131957033337000) (lf 103914654638235) (lf 103914654638235)) (node (lf 1433647) (lf 3522875) (lf 1433647) (lf 1433647)) (node (lf 14564270279) (lf 128657491050586) (lf 14564270279) (lf 14564270279))) (node (node (lf 113810124955783) (lf 120960977617098) (lf 113810124955783) (lf 113810124955783)) (node (lf 1318945) (lf 1657386792527921232) (lf 1318945) (lf 1318945)) (node (lf 12550824083) (lf 3514795) (lf 12550824083) (lf 12550824083)) (lf 14832771277)) (node (node (lf 117108525703317) (lf 139103053766861) (lf 117108525703317) (lf 117108525703317)) (node (lf 123705863938201) (lf 16980549845) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 113259361976336) (lf 1531963) (lf 1531963)) (lf 123709085573325)))) (node (node (node (node (lf 1204359) (lf 132505178595473) (lf 1204359) (lf 1204359)) (node (lf 972865490711117960) (lf 139103322218701) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1008894837687255184) (lf 15571026104) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 103366643826858) (lf 86871887822876) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 900812294652502150) (lf 16443416787) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 120409073885339) (lf 123709823778976) (lf 120409073885339) (lf 120409073885339)) (node (lf 58827831894059) (lf 3522847) (lf 58827831894059) (lf 58827831894059)) (node (lf 178126521466952) (lf 1687630) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 43433863553039) (lf 1777865) (lf 43433863553039) (lf 43433863553039)) (node (lf 8117288054694580748428) (lf 1062978719843958954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96218744414351) (lf 3490127) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638143177) (lf 138553498501216) (lf 15638143177) (lf 15638143177))) (node (node (lf 7674638256168252850316) (lf 1810525) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 53328528793625) (lf 16443400371) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058227) (lf 3408241) (lf 12685058227) (lf 12685058227)) (lf 1504246261309063238))) (node (node (node (lf 11208302727) (lf 123709085524113) (lf 11208302727) (lf 11208302727)) (node (lf 1269787) (lf 9298167940976811344076) (lf 1269787) (lf 1269787)) (node (lf 3154452519) (lf 1711436585126035516) (lf 3154452519) (lf 3154452519)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349))) (node (node (lf 13624254603) (lf 14564352199) (lf 13624254603) (lf 13624254603)) (node (lf 120407194820747) (lf 1917155) (lf 120407194820747) (lf 120407194820747)) (node (lf 102816082649227) (lf 3408175) (lf 102816082649227) (lf 102816082649227)) (node (lf 14228750536) (lf 1966192) (lf 14228750536) (lf 14228750536))) (node (node (lf 87420906365067) (lf 123709622395033) (lf 87420906365067) (lf 87420906365067)) (node (lf 1302559) (lf 1974507) (lf 1302559) (lf 1302559)) (node (lf 62125695688721) (lf 3473755) (lf 62125695688721) (lf 62125695688721)) (lf 58829979639883)) (node (node (lf 5570453523) (lf 68725987057693) (lf 5570453523) (lf 5570453523)) (node (lf 53328528777233) (lf 15168323762) (lf 53328528777233) (lf 53328528777233)) (node (lf 1507506) (lf 3187075) (lf 1507506) (lf 1507506)) (lf 936862535504150670))) (node (node (node (lf 13356032135) (lf 14295916691) (lf 13356032135) (lf 13356032135)) (node (lf 87421711769747) (lf 9298154428528259072156) (lf 87421711769747) (lf 87421711769747)) (node (lf 11745419399) (lf 3162371) (lf 11745419399) (lf 11745419399)) (node (lf 103916399665309) (lf 113260301500446) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 11476885643) (lf 1720518) (lf 11476885643) (lf 11476885643)) (node (lf 8043492070650799079562) (lf 581671) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15906250925) (lf 3359035) (lf 15906250925) (lf 15906250925)) (node (lf 13893165191) (lf 131955220676686) (lf 13893165191) (lf 13893165191))) (node (node (lf 96217938911371) (lf 1558296054712582170) (lf 96217938911371) (lf 96217938911371)) (node (lf 87971601793166) (lf 1925295) (lf 87971601793166) (lf 87971601793166)) (node (lf 12550840499) (lf 3375457) (lf 12550840499) (lf 12550840499)) (lf 120410416439435)) (node (node (lf 945853788618653843) (lf 123709890977949) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 123705863954585) (lf 2007221) (lf 123705863954585) (lf 123705863954585)) (node (lf 1515689) (lf 3383707) (lf 1515689) (lf 1515689)) (lf 62127843434513))) (node (node (node (lf 110511187370119) (lf 14698569875) (lf 110511187370119) (lf 110511187370119)) (node (lf 102814874558611) (lf 1585320401323032608) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416589993) (lf 3547567) (lf 12416589993) (lf 12416589993)) (node (lf 139100905906333) (lf 138549069316126) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 112710479126669) (lf 14564368537) (lf 112710479126669) (lf 112710479126669)) (node (lf 121506840682651) (lf 1925227) (lf 121506840682651) (lf 121506840682651)) (node (lf 1360113478899417126) (lf 3178821) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 15638012103) (lf 131956025983066) (lf 15638012103) (lf 15638012103))) (node (node (lf 97316510998665) (lf 990912328639266970) (lf 97316510998665) (lf 97316510998665)) (node (lf 18144022470681) (lf 1657386792527724592) (lf 18144022470681) (lf 18144022470681)) (node (lf 1532083) (lf 3539297) (lf 1532083) (lf 1532083)) (lf 15906611405)) (node (node (lf 954862087250813074) (lf 121510733389981) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 123705863938193) (lf 16443449529) (lf 123705863938193) (lf 123705863938193)) (node (lf 1414163272303001642) (lf 123154966773776) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 114912858316945)))) (node (node (node (node (lf 1204363) (lf 132506252353741) (lf 1204363) (lf 1204363)) (node (lf 972878685320454292) (lf 123709890863261) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 160532187676712) (lf 2072701) (lf 160532187676712) (lf 160532187676712)) (node (lf 103366643826842) (lf 1277980) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 900812294652559497) (lf 14295916693) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102815008776339) (lf 123709555343520) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816082665643) (lf 3178789) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679561) (lf 1785946) (lf 1679561) (lf 1679561))) (node (node (lf 25840603750411) (lf 14564270233) (lf 25840603750411) (lf 25840603750411)) (node (lf 8117414157133615939732) (lf 68727060930667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 792729753094504590) (lf 3162451) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8560262142083443769480) (lf 138554169589866) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 7674638256168252833928) (lf 68725987057755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 53328528793617) (lf 16376414418) (lf 53328528793617) (lf 53328528793617)) (node (lf 12685090997) (lf 3482023) (lf 12685090997) (lf 12685090997)) (lf 1504246261309063182))) (node (node (node (lf 13355786375) (lf 1728595) (lf 13355786375) (lf 13355786375)) (node (lf 32437673631771) (lf 8265136760400524181660) (lf 32437673631771) (lf 32437673631771)) (node (lf 3154436103) (lf 139104597410012) (lf 3154436103) (lf 3154436103)) (node (lf 68723570860085) (lf 128653330300956) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10403045515) (lf 14497235142) (lf 10403045515) (lf 10403045515)) (node (lf 120409073901723) (lf 860231) (lf 120409073901723) (lf 120409073901723)) (node (lf 129205167022219) (lf 3457327) (lf 129205167022219) (lf 129205167022219)) (node (lf 1630279) (lf 2064508) (lf 1630279) (lf 1630279))) (node (node (lf 113809185431691) (lf 1794139) (lf 113809185431691) (lf 113809185431691)) (node (lf 1288047087694594070) (lf 1974479) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 132503030833297) (lf 3490139) (lf 132503030833297) (lf 132503030833297)) (lf 113813212455051)) (node (node (lf 12013756563) (lf 123709890978005) (lf 12013756563) (lf 12013756563)) (node (lf 53328528744465) (lf 2007157) (lf 53328528744465) (lf 53328528744465)) (node (lf 1507494) (lf 3375485) (lf 1507494) (lf 1507494)) (lf 1712209))) (node (node (node (lf 891803995215036551) (lf 1794259) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 87421711769739) (lf 9298167940976408625308) (lf 87421711769739) (lf 87421711769739)) (node (lf 95668787273862) (lf 3293443) (lf 95668787273862) (lf 95668787273862)) (node (lf 103916399599773) (lf 119857371365406) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 13624369291) (lf 1777753) (lf 13624369291) (lf 13624369291)) (node (lf 8043618171440365453450) (lf 7584161865) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12684992653) (lf 3391803) (lf 12684992653) (lf 12684992653)) (node (lf 113263121064070) (lf 138552290541646) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 113810124955787) (lf 1558295504352788506) (lf 113810124955787) (lf 113810124955787)) (node (lf 10738720910) (lf 1695919) (lf 10738720910) (lf 10738720910)) (node (lf 12148170899) (lf 3408225) (lf 12148170899) (lf 12148170899)) (lf 14832738507)) (node (node (lf 86321931657363) (lf 139103053766869) (lf 86321931657363) (lf 86321931657363)) (node (lf 123705863954577) (lf 16980549845) (lf 123705863954577) (lf 123705863954577)) (node (lf 1515673) (lf 86871082516496) (lf 1515673) (lf 1515673)) (lf 62128917192777))) (node (node (node (lf 92919001391241) (lf 5973385299) (lf 92919001391241) (lf 92919001391241)) (node (lf 120407060603027) (lf 1585320401054597152) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416524425) (lf 3359007) (lf 12416524425) (lf 12416524425)) (node (lf 851282596235411612) (lf 1425454) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 1171471) (lf 15101272265) (lf 1171471) (lf 1171471)) (node (lf 121508719730843) (lf 1630362445917470762) (lf 121508719730843) (lf 121508719730843)) (node (lf 1360113478899417102) (lf 3359055) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 13490512009) (lf 138553095848026) (lf 13490512009) (lf 13490512009))) (node (node (lf 114910844559497) (lf 120960977617050) (lf 114910844559497) (lf 114910844559497)) (node (lf 18144022470673) (lf 1657386792259289136) (lf 18144022470673) (lf 18144022470673)) (node (lf 1466515) (lf 3359083) (lf 1466515) (lf 1466515)) (lf 14832738445)) (node (node (lf 954862087519248530) (lf 139103053766813) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 123705863905425) (lf 15638143161) (lf 123705863905425) (lf 123705863905425)) (node (lf 1414163272303001626) (lf 128652524994576) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 123709085573321)))))
set_option maxRecDepth 65536 in
private def p2547540 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a1e4c217045d 0x6b21e5c379029a 0xdd418f43cd8382 0xf3e04980ce863f) (w 0xcaa1e8c2470359 0xc7c1aa432b86ea 0xcd61ba833487a7 0x4640b643d586aa)) (q (w 0x7f410081ac87af 0x80618e832483fb 0x342192c32b06c5 0x58400443d98126) (w 0xf6e07b80d682c3 0x8ca006c00d0049 0xbaa0e0c1b90382 0xdcc1ab43dd85e2))) (q (q (w 0xd6c1ac43df86e2 0xd0e1b3834287c3 0xd121f1c20b054d 0x7a41a2c33106b6) (w 0xf4c14e43e58282 0x27c051800887a7 0xd261ba834887cf 0xc6c19c43e986aa)) (q (w 0xcde1b983368637 0x2218dc31b069d 0xdba1a7c09d0142 0xa040d643eb8692) (w 0x8f41e84281850a 0xc6618c832e850b 0xe9416bc2d7073d 0xf460fd81ac865f)))) (q (q (q (w 0x6b2199c31d0665 0xdcc1b843ed84f6 0xfbe0bb816c86e3 0x34a06ac05501a9) (w 0xbc418143f1814e 0xfd6018818a87e7 0xba21fbc05501b1 0xdd419f43f985e2)) (q (w 0xd2a1fdc355067f 0xd0c19143fd86e6 0x85610a823087ff 0x9ac1dc4401847a) (w 0xd7a1dcc38d078a 0x4940c0435f86ea 0xc403043758326 0x4840e3402b8056))) (q (q (w 0x58c0b38186838f 0xc9c1b68314878b 0x50a18ac1070002 0xdc41b24143824a) (w 0xc7618e833a864f 0x35a19dc33506dd 0x9dc1f6436580b6 0xd9c1b0427784b6)) (q (w 0xc96192813e87db 0xcf619e836d068d 0x6da1a3c2c70619 0x8d4118836d8376) (w 0x8fc0d882328807 0x101e10b8262880b 0x45a16ec2c705b9 0x9c40d643d787ae))))) (q (q (q (q (w 0x102e0c983868813 0x6b2206c0150469 0x8fc0d6440f8452 0x4cc0cf423f8472) (w 0x104e0da82348823 0xe8220ac071016d 0x88c0d64417824a 0x9be13784088833)) (q (w 0xc0418181210575 0x7fe0ff83d08813 0xab21e8c3d702e1 0x88c151441b85aa) (w 0x82c0d6441d8462 0x107e0ae81708417 0x108615381db0545 0xa4a211c15d0315))) (q (q (w 0xa7a0d5c2910356 0xd6c1b4429183f2 0xd6e10b82308527 0xc0a1b4c2850465) (w 0x97a090c3010242 0xbb2212c26303ae 0xdcc190442782ba 0x10a6120823086e7)) (q (w 0x6b21a5c3730695 0x82a1b9c24d0496 0xd9c1a64207840e 0x2c012420b86c2) (w 0x952005c06700ca 0xfa414d402584ce 0xa4c1ac436184a6 0xd660ae82e88527)))) (q (q (q (w 0x7de15b81f705b5 0x108a15bc1f105b5 0x64c0bf42db825e 0x10ae120840886cf) (w 0xba2216c2410541 0xc3a217c2f502b2 0xbf40b6443185e2 0x10d604981828867)) (q (w 0x96a21bc01900c5 0x9520e8c1d104e2 0xfec14e42718126 0xcf40d2443983ce) (w 0xcf611c8230834b 0x35a1eac3d502fd 0x10aa21dc0d3005e 0x541e8443d85ca))) (q (q (w 0x3221fc23302e2 0xc5c000400d8236 0x41e19481068003 0xd02000c3530001) (w 0x2441b3411b87fa 0xca600283d0862f 0x108c0c381310345 0xba411282ec86a7)) (q (w 0xd9e1ff80d0844b 0x24418683eb04a9 0xa921ffc19304d6 0x1106143820901fa) (w 0x54c221c20f05d5 0xd9e1b381e6888b 0x5b2223c005016d 0xfac129444982be)))))) (q (q (q (q (q (w 0xd0c0f5444b8616 0x113e02880d6889b 0x8c207ac0f501ad 0x1cc1944451841e) (w 0x6960d2821080e7 0x6b2108c1cd04a1 0x942144c2890516 0xb1c184428b841e)) (q (w 0xbdc10982e68653 0x56417c82e885ef 0x9f413c81ac82b3 0xa741ef830c85f3) (w 0xc3a1efc26d0326 0x8ec0d642cb8596 0x76c1e6430f848a 0x27c12f43cd8452))) (q (q (w 0x11560ad817088a7 0x10fa219c43305d1 0x4ac0c2443f82ba 0x874176412b82ba) (w 0x7740ec825a88af 0x9ee13d843083b3 0x76610b81d9061d 0x9ea0c3c15d030d)) (q (w 0x8ca0ecc30f03b2 0xbec20441bd837a 0x13c004427b8352 0x11660d4828e85f7) (w 0x107a22dc21b0461 0x10221ebc15d07ae 0x11761788301037a 0x114a0ebc1d70831)))) (q (q (q (w 0x7641ad4419843a 0x114e18d818083b3 0x8ba12cc259045d 0x94a117c2170362) (w 0x6d4119445f8122 0x11860c9830c836b 0x118e14382830359 0x886115822105cd)) (q (w 0x8ae14d83e904a1 0x35c1f4c0130465 0x20c08f802688cb 0xdd419d8346804f) (w 0x49419240838326 0x85c176432585ba 0x43c086831486eb 0xc440ee828e821b))) (q (q (w 0x9b4041410f8626 0x6f60e281bc8107 0x8d4118801306d9 0xa9c14181fe838b) (w 0xd661788358862b 0xdb6022804b06ed 0xdb41ca804106f5 0xb7e0fa82de86db)) (q (w 0xea41c980e706f1 0xe94025839281cf 0x119e02c80d686ef 0x22234c11502e1) (w 0x2202ac05500b2 0x21202cc0a70156 0x7e41da401d803a 0x9a41c843b583e6))))) (q (q (q (q (w 0x914013439184ce 0xb9a00bc233002e 0x79a013c23105fa 0x7340f242fd867e) (w 0x11ae0e681e683cb 0x100a236c09501a5 0x11341a6446f8436 0x22226c251035e)) (q (w 0x362026c04d00a2 0x9b41df40138026 0xab2028c3910716 0x108414a4391859a) (w 0xbbc22144218546 0x69c0d482948887 0x14602883b888e3 0xee6104820d0359))) (q (q (w 0xa72130c0a304c1 0x84042447383e2 0x2ce01b80b288eb 0x95223bc2070541) (w 0x49415f4479839a 0x11ee1338396857f 0xbb223ec0370171 0x70c011447f855a)) (q (w 0x120602c80d88047 0x111a241c1f1053d 0x7341ff44478006 0x121604d83a687ff) (w 0x22075c0eb070d 0xeca243c16f022a 0x95a1bec37d03ea 0x7341604257839a)))) (q (q (q (w 0x82e10582c08913 0x42a143c287047d 0xc9c16e415582aa 0x65c0aa42c1868e) (w 0x6120c4c18b0312 0x5540b6418582ba 0x6ec20741558226 0x5ba0ddc231046a)) (q (w 0x110c18543278022 0x5d4085440f84a6 0x23c1c5444382e6 0xe3a1c5c0d107b2) (w 0x5f40bf8125011e 0x23e1c58321066e 0x5f604880930709 0x4fe09f834503cd))) (q (q (w 0x85c21281bb04bd 0xd1602581ea8377 0xafa1c2c3cb0759 0x114c12a42bf858e) (w 0x24c02080d084ab 0xe2e133829c8083 0x112a008c011083d 0x103a212c20f05de)) (q (w 0xe2a207c37107fa 0xee4153438b83f2 0x7ee0fd83728897 0x117a150c1ff0541) (w 0x92c1dc437384d2 0xc4a125c2a3054a 0xa1c153431385e2 0x11c0004453854a))))))) (q (q (q (q (q (q (w 0x73413840018092 0x12607880d2808f 0x5ba245c03b00c9 0xf62088c1750222) (w 0x57c22b448d8096 0x123e11f82a288af 0x92a248c2b10281 0x7c41c0424b81fe)) (q (w 0xde21bdc3b506f6 0xada1c0c3a5008a 0xe7215bc4730526 0x99414e439d88f6) (w 0x53e0a7848a876b 0x53a23dc03b0191 0xf4062414f840a 0x6760ce847a840b))) (q (q (w 0x9e613c807b0189 0x18a23dc003036d 0x7341c7448b8072 0x5e417a8302871f) (w 0x68409b80c482f3 0x3860708386826f 0xe1a181c1250869 0x82c138426984d2)) (q (w 0xfac184420b824a 0xe6c020837e8613 0x1740f040418746 0x1041dd405d80be) (w 0x17e07283828083 0x5bc11a80150805 0xd540f982fc81cb 0x50415a81e883c3)))) (q (q (q (w 0xdac1b18333067e 0x36216fc14d05be 0x45c0018327016e 0x1124072816f042e) (w 0xe00180b6822f 0x35a17ec3470779 0x15c06c4327809a 0xd1e09d838480af)) (q (w 0xc920f3c1f303cd 0x111422f432583ea 0xdae19a834902fe 0x85c0e8823f0461) (w 0xc960a6832483a3 0x8241dc823f0839 0xe1602f839286ff 0xe8e1c180ef06f1))) (q (q (w 0x22070c0e10725 0x9a41d340a98152 0xef613f825e84d3 0xeac1d382570749) (w 0xabc15883e484af 0x46c0f242b185be 0x57c03982ec8237 0x2a605680a887cb)) (q (w 0x1be037807105d9 0xde21f5c0db01a5 0x15a076c38701da 0x4b40c540ad815a) (w 0xbce179842a883b 0x10d60af821b05d9 0xfd2222c2270109 0xfd6240815d0156))))) (q (q (q (q (w 0x8be11f822f0359 0x1fa192c0450649 0x1fe042808902d2 0xefa08dc11b08f1) (w 0xede1e383b708f2 0xedc12982fd0775 0xffa17ec37107fa 0xeac1d283af058e)) (q (w 0xdc61d68387074e 0xd2c1dbc09304a5 0xfa40db43bb879e 0x46a1dfc0d90466) (w 0x5f412a411b8126 0x3741c943c7839a 0x95206ec3870706 0x9560e680910326))) (q (q (w 0xe9c1d580470725 0x11e14d83550692 0xf3e23180f307c5 0x9521f1c2d1073d) (w 0xe9c1d58387024a 0xb441cf83a504ca 0xf3e16683cf075e 0xf8c1e3c125078d)) (q (w 0xe941d583870326 0xebc1d38265079e 0xd2c13843ff859a 0xeac0e6839307b2) (w 0x3f41d283a706da 0xb44153839f01b6 0xb341418265040e 0xa32103c3ff079e)))) (q (q (q (w 0xa72138c1a70352 0x7860f9804503c2 0xde40f9c0f1064d 0x116c0d5826503c2) (w 0x7341d482d1073e 0xa2a141c3a70756 0x79c1a0823107fa 0xc9c1bc41e7808a)) (q (w 0xa0c06d81e70517 0xe9c1d583a9039a 0x116c13282d1073e 0x79e16683a5040e) (w 0xddc10582b303d5 0xd341a182d1073e 0xeac04981cd08f2 0x79c1d282650726))) (q (q (w 0x6da0f3c2cd074e 0x8cc23883bf0006 0x6dc05e84648007 0x11ca0f5c233077e) (w 0x6e4153420786ae 0xc119846301e6 0xa9a105c17b08b6 0x11441db42838382)) (q (w 0xbbc185836f0692 0x10a42128408851b 0xa76132847102fa 0xe4c0de828d0601) (w 0x79c132829d08c6 0xc2423c428d8416 0x36c141429d858e 0x80416a839f091a)))))) (q (q (q (q (q (w 0x24c1d2825306a2 0xeac118820f0726 0x6f418082ef053a 0xe4c1c3809308c6) (w 0xa340c983a5075a 0x64e0f382650416 0x64c0d5827103d5 0xfbc02f847283d7)) (q (w 0xb941db834906aa 0xeb41188265041e 0xe4c20483a903ce 0x64c13881eb074a) (w 0xe7a0c9c3a703ce 0xfa421b41e785aa 0x64e0c983ae83d7 0x9c072420b8482))) (q (q (w 0x36c077828a84e3 0x10d4138820f0456 0xea41c183ab039a 0x82c12482ad074a) (w 0xe9c1328193046e 0xea41c280468457 0x8ac1328237074a 0x11e0c982490416)) (q (w 0x35a115c46d064d 0x502141c0d9017a 0x86c15a804d0796 0xa0c01f81c503d2) (w 0xeb40f882d5073e 0xd54199833f059a 0x8dc132829b06ba 0x8ac1bc404d8326)))) (q (q (q (w 0xe0c02680db01de 0x9241d281ab0752 0x1360c9820b008e 0xe9c1c9848d03cd) (w 0xe1414d835d0402 0x11c02683a50752 0x82c11b82650492 0x104418840478326)) (q (w 0x3fc153404d85c2 0x6cc1b440ef841a 0x2dc23d823281ff 0xdcc1c44141877e) (w 0xea20c9c3b30762 0x1dc04240e181c2 0x82e0d38458838b 0xf520a0c45b0281))) (q (q (w 0x6f4140422b82a6 0xe6a140c2f10602 0x23c1cb8395078e 0xe7c099800b06da) (w 0x5dc168819f0206 0x58c0ed81df031a 0xba4147810f02a6 0x994156840905ee)) (q (w 0x504178812107e6 0x5ec02382810416 0x5ec105814101c2 0xa22005c0470502) (w 0xc04005808f837a 0x1022005c04705e2 0xbc4140820b059a 0x58e1d183a88283))))) (q (q (q (q (w 0xc04005808f0281 0x60a005c04705e2 0x80418e8041024a 0x5ec0be825306a2) (w 0x54c15683f88083 0x11e41a8831d02fe 0xecc1e0838d0122 0x19c020408f8482)) (q (w 0x45c00680e10206 0x4cc168839f02de 0x1340cf82ff0572 0xb9c0a98165041e) (w 0x5ec13282ad07f2 0xbc408782450492 0x77c0ee81db008e 0x2c1208229051e))) (q (q (w 0xe940f883ac801b 0x64a026c2990083 0x83c22f8251071e 0xd541a482ad05ce) (w 0x23c11b800d009a 0xbc4114810f031a 0x994023800b0482 0x23e048836a801b)) (q (w 0x11c144800d074d 0xea2006c00b048a 0x23c1c341038482 0x40c166804d06aa) (w 0xe9c0c682f1046e 0x341788229021e 0x2c1208265008e 0x11c00582450512)))) (q (q (q (w 0x36111833c8017 0x9041d082d1087d 0x22023c1ab0016 0x11a40db404d87ea) (w 0xb9416c82410466 0x11c421482410812 0xa047c0470356 0x2d41a94003887e)) (q (w 0x2c00183a1025e 0xb9417182c505aa 0x774023840905ea 0x3410d81d7052a) (w 0x6ac120808f0852 0x83c226400388e2 0x22006c2310466 0x6140c38035013a))) (q (q (w 0x11e00583a0806b 0x10fa047c15d0865 0x11c05ac15d0866 0x362081c2ad05a2) (w 0x4b400440998132 0xd405f818b021f 0x10d416c815d08d2 0xc08183a1055a)) (q (w 0x7d4158400b8016 0x61405f8422806b 0xc21f808f0586 0xe023800b05aa) (w 0x4aa005c00508dd 0x110c0b6408f8332 0xd640ae82ad011e 0x312001c003008e)))))))) (q (q (q (q (q (q (q (w 0x55c0b640478072 0x40e10f81a4817f 0x62208bc04b03d1 0x1cc201412b814a) (w 0xf340454073800a 0x13c245408b818a 0x5061338472825f 0x97a077c24d01dd)) (q (w 0xea2059c25b0166 0x3e423a405f80be 0xe1402f839882af 0x110407e848e80bf) (w 0x4ec16c417b88c6 0x60e1ce839882fb 0x6261bd837d0785 0x42a0c9c1cd06cd))) (q (q (w 0x107a08cc119078a 0x4c408c4015802a 0x5b40b881870846 0xb4c1d2411982ba) (w 0xcba05ac0b5055a 0x36205ac0b50276 0x5d40b7405b80b6 0xef407041318226)) (q (w 0xe4c06f837882db 0xbc417340df870e 0x12604a804882eb 0x3fa04ac26b04a9) (w 0x6a417940ff834e 0x6660fa82de830f 0x662029c05307b5 0x2c420e4199808a)))) (q (q (q (w 0x69616383de8163 0x2e209bc137018d 0x4e408540b9805e 0x3820d5c3130862) (w 0x10c20dec0db0192 0x71209cc3130272 0x3b41d441d7850a 0x114c106817a81db)) (q (w 0xc3419d818082f7 0x57c10d847e8303 0x2240b4808483b7 0x486178812082d3) (w 0x42a0eec4070005 0xc4c1f9812102ce 0x84c11e82308243 0x77e1fd81e482cf))) (q (q (w 0x4e41898359033d 0x3bc137419f82b2 0x48609c812081df 0xe403e816b0191) (w 0xd9402f407d800e 0x16c1c9413981b6 0x6d202dc08d0126 0x4c40d5416b8482)) (q (w 0xd841328267075e 0xb4c156842f00b6 0x2d410b83a1074e 0x8dc0b583a903c6) (w 0x16e209820f036a 0x16c09c82490369 0xa441d6405b82d6 0xa9a09cc3a906f2))))) (q (q (q (q (w 0x90c06f80db06fe 0xa8a0b5c0e101ba 0x6220dac2a503f6 0xa9a0c4c1ef085a) (w 0x84c11841e58482 0x11b20fac23b03d3 0x3f40bd41fb81e6 0x724132843881fb)) (q (w 0x96a0bdc26304be 0xc7c0e48355076a 0x5ec04680d106ce 0x35604b80d482f7) (w 0xe1a02cc0590231 0x7a423b40918122 0xa0f4c2410393 0x7a612081e906b6))) (q (q (w 0xd6a055c0ab01a5 0x9cc12f42018482 0x8361b883a08417 0xeaa077c0ef0495) (w 0xe9c1c983a10606 0x87e08a841e8427 0x62a026c0a7009a 0x3640ad8455028a)) (q (w 0xfdc026821f0012 0x25c1fb404d809a 0xe9404a8386814f 0x4cc0d040958756) (w 0x56e18a82a2828b 0x7240c5c2750005 0x90c15141a18482 0x24604883a68393)))) (q (q (q (w 0x3ae1c180eb0751 0x5b210fc01100b1 0x102c1d7416d8416 0x88e18384850417) (w 0x39a114c2430461 0x7f40f6423b85f6 0xa9c02f41ed809e 0xdc062423d81b6)) (q (w 0x3e4023402d805a 0x11e10583a0806f 0xb606d802d01c1 0xeb41d081a5075d) (w 0x3e61c383a90756 0x7e416e82930715 0x5cc0aa816e834b 0x73c18741098212))) (q (q (w 0x484165830e82ab 0x4c408541cf85e2 0x3c406b41098212 0x122201fc03f0702) (w 0xd0c1f683450566 0xea2078c1cd069a 0x24c04a80250342 0x5d41d741318726)) (q (w 0x83c15681250262 0x24c12782bd04ae 0xee421641318726 0xc941d4837903f3) (w 0x5d40fa83af004a 0xc098820f075a 0xe4c04980f104ae 0xaf4156824f03c6)))))) (q (q (q (q (q (w 0x5f2078c1cd024a 0x73a098c2bd03c6 0x93c0f181cf8006 0x9240b141f58262) (w 0xde413381e1001a 0x68401f81f30752 0x3609d81e300e6 0x25201fc04903e5)) (q (w 0x4c40fa83af001a 0x73409282bd03c6 0x44c20f400d81e2 0x6540cb834f0216) (w 0x6c40054049830a 0xe4a039c21b046a 0x2561c1837901c6 0x21a071c4350011))) (q (q (w 0x90c07d81c5023e 0x4ec1e8408780ee 0x44e126846281e3 0x6d208fc2d303b5) (w 0x3ee07d815b0226 0x108a089c21b00e9 0x3340b540498092 0x4960ea8406819b)) (q (w 0x4c60d481a7045d 0xab40988175052d 0x2cc0d381a905a6 0x49410b80070146) (w 0x4c605681e3016a 0xcd41b7830b075d 0xbbc0a983a102fe 0xb4c15682e705da)))) (q (q (q (w 0x1c0598265011a 0x4c413b8047015a 0x78c05a821703aa 0xeaa056c1250146) (w 0x54c20740b3882e 0x4c60f8817a824b 0xf620adc2c7056d 0xe820bdc26707a6)) (q (w 0x5a2049c3a70126 0x111411841698032 0x91c00e407f80fe 0x35c12483e8803b) (w 0x3a41c3417f81b6 0x36c22740e986f2 0x35c12083e8832f 0x5fc0cb816301b6))) (q (q (w 0x5fe07e809482c7 0x6b408581b3038d 0x18a01dc03d0076 0x36c0f5403d87d2) (w 0xaa407f8462832f 0x58c06d819701ce 0x118c00d803c81ff 0x3fc02f80950552)) (q (w 0x8f200dc16301b6 0x30400e403d82c6 0xea00ec2a908c6 0x5a4044808500f6) (w 0xf400e80e70032 0x6e0b180db0036 0x37406f801900fd 0x58c00280db0036))))) (q (q (q (q (w 0x5fc06e401b8492 0x6c01dc05f003b 0x118c151401b82c6 0x25407380df0486) (w 0x6c0e1816301b6 0xee411c8232807b 0x3c01e801900be 0x72007c01b02c6)) (q (w 0x62c151401982c6 0x21400d807b03fe 0x3c06d80190486 0x36c00c824300fe) (w 0x17a002c00f000a 0x17c007808902ee 0x9240b1800501b6 0x160b1800500be))) (q (q (w 0x3e10c809f04b9 0x1400782610011 0x28c0ee400f81c2 0x3840028009015a) (w 0xa140ab4019801e 0x9f400c807705f2 0x39c070805f001e 0x27c0b683ae801f)) (q (w 0x22200cc0e10432 0x42c0108061023a 0x1ec0ce8285035a 0x28c01981d300f2) (w 0x2413f8039005a 0x1406d8019075e 0x3c07380e100be 0x32403c81448033)))) (q (q (q (w 0x96400dc039006e 0x8403180610372 0x74c13c8285035a 0x17c06d80390066) (w 0x7618380e701c2 0x9f417c802103ad 0x31c0b28136805b 0x1dc10c8075005a)) (q (w 0x1406d801d0012 0xc1c07380e100be 0x384007801907ce 0x36c0e4400f800a) (w 0x3c0bf800f04ea 0x37407780de8033 0xfaa007c00f0032 0x3e00780050152))) (q (q (w 0x2dc03882490461 0x36c06980eb001e 0x6400383268033 0x22003c0db01da) (w 0x6600280db08da 0x6406d809701a5 0x118a003c0070033 0xe0a00ec2a30382)) (q (w 0xbc20a402d81d2 0xb411480f501a6 0x1c00780db0032 0x36c00182a48033) (w 0x36c193402d80a6 0x82411f83b9042a 0x64003800f005a 0x1c07e816a800f))))))) (q (q (q (q (q (q (w 0x71404380228033 0x8e121800501b6 0x37c12180db0039 0x660038019012a) (w 0xb60dc8005036d 0x1c00c824900bd 0xbe0a3839e8033 0x6601680190465)) (q (w 0x39c02f816703f9 0x37a016c019000e 0xb4101809501f6 0x118a00cc0070032) (w 0x1f4062402d880a 0xaec0bb83048067 0x7c010810b029e 0x17c06d804f025e))) (q (q (w 0x2201bc0e701c2 0xc0bc803708b6 0x79402f8249000a 0x1c4102403781b6) (w 0x1dc2008231035a 0x1ec02e81ac807b 0x42c065847d026a 0x7c01081450036)) (q (w 0x8ec01c812f00ca 0x38402f80db0012 0x1cc01e402181ce 0x18c05c801a807b) (w 0x8cc0db81bf00ce 0xf400480210072 0x1401b812102f2 0x92407380e1001e)))) (q (q (q (w 0x36c00c81e500be 0x2940dd4007800e 0x44a007c00701c2 0x240b0809d00ee) (w 0x38402f8007000a 0x38405082da8033 0x38200dc0070032 0x30a010c0070092)) (q (w 0xeba01bc079032a 0x6340cd81830582 0x73409f81bd0096 0x1ec0fe83a50006) (w 0x4740f783ad0116 0xac031814902a2 0xc41cf810b003e 0xe9c0918129025a))) (q (q (w 0xdc00d83ab001e 0x6405080e70072 0x36c003805f01c2 0x1004225400f8042) (w 0x14004824301b6 0x8c1534019801e 0x90c00c80df0012 0xec007800501b6)) (q (w 0x8e414380328033 0x89c1dc401b8072 0xa00fc2a9018a 0x7c2318275080a) (w 0x28401c801b0462 0x36c04080dd012a 0x6600c800f000e 0xe4c06680fd001d))))) (q (q (q (q (w 0x90c00e82a68037 0x641c1801b01be 0x1a007c0db001e 0x6600780db0156) (w 0x1c00783f10011 0x1600c800501b6 0xe7a003c2c90861 0x12341d2400f824e)) (q (w 0x8dc1ad4019874e 0x5cc05f401b8906 0x1c1878120803b 0x7e08881aa800f) (w 0x1242010c14d0349 0x8e0cc814d008a 0xae163826d08c1 0xe7a018c115073d))) (q (q (w 0x1541cf40338836 0xe6243839e806f 0xf9201dc13b07ad 0x2c41cf403d8276) (w 0x13e06a839e808b 0xe7a029c10f073d 0x29c1cf404d809a 0x176233839e80ab)) (q (w 0xe7a030c111073d 0x764001401f803e 0x7640e74007800e 0x196110827a80c7) (w 0xab402d80ad01c5 0xf8409c406785a6 0x8b40aa833903da 0x54c22e8213046e)))) (q (q (q (w 0xb5c0ba83f900ca 0xb4c0ed8009055a 0x52c083407180b6 0x4340a1813d0002) (w 0xedc18d82128003 0xe9c1d0806b00d2 0x1b419b821280d3 0x1a406783bb0642)) (q (w 0x1a61d380930742 0xa6c0fb81cb0205 0xf841b18253004a 0xcb4198832b07fa) (w 0x6440c780690002 0xebc16382670302 0x76c004802900e2 0x2cc1d48093074e))) (q (q (w 0x16c1d083ad0756 0x6169806705ae 0x1174116815503d9 0xe4a012c17500ca) (w 0x99420c40018002 0xdbc0158329070e 0xebc17782bf06be 0x87415583dd05d6)) (q (w 0x2b4004815f08ae 0x1014215402980b6 0x11c0c0402b85e2 0x61c1508265005a) (w 0xebc04982c70482 0xe841d683ab0166 0xb4c000802b05ae 0xb3c002839300ce)))))) (q (q (q (q (q (w 0x92404b81048003 0x117402b843b004a 0x416b803d0012 0x20c1c3402580b6) (w 0xde402b803f011a 0xe9c010811f0012 0xeac1d483af0052 0x416b83a1075a)) (q (w 0xb4c156802500b6 0x10f40784001859e 0xb5c02d84050852 0x600282cf0002) (w 0x85c0984007800e 0xebc0bd83a70043 0xea40208377000e 0xe841d68393074a))) (q (q (w 0xe9a012c00103ce 0x41d280930326 0x764001801e8053 0x5ba00fc00102b2) (w 0x28c0048031004e 0x400582170376 0x56c157811a8057 0x3e401583a704ce)) (q (w 0x104156801f075e 0xeb41d283a90756 0xe4c00080250742 0xddc0108028803f) (w 0xe941d483ab0082 0x7c0008025075a 0x6bc0ef401f8726 0xebc00b83ab0716)))) (q (q (q (w 0xc4c1d3803103ce 0x26c1bc80090072 0xfc02a80bd0176 0xdc06b80d9074a) (w 0x3e200bc0010016 0xdca010c1d903ce 0x11cc10783550692 0xe9c22382690806)) (q (w 0x36400b83870042 0xe8400f800b006e 0x5e0008041074a 0x85c0728033004d) (w 0x5c411584828043 0x103411b808d0446 0xd6c0dd83af0806 0xe8412781d9042e))) (q (q (w 0xc5a012c001074a 0xe1c0488047024a 0xc740118379007e 0x11cc1ae83570666) (w 0xeac00383af04ce 0xe9401283a7001a 0x5c000801f0742 0x82003c3a9075a)) (q (w 0xc0fc40178002 0x10c014401f830e 0xe4c1d283790756 0xc00f81890002) (w 0x5c00381e70002 0x13c02e80088043 0x67a012c0f303f6 0x9e0f382ad0006))))) (q (q (q (q (w 0x10b411981c1036d 0x832014c2410006 0x840008025004e 0x5e00381e7002e) (w 0xe4a010c201000d 0x6600083a10032 0xc6400f802306f1 0xeb41d280190646)) (q (w 0x8400b8001000e 0xde41c08034802f 0xa8c07984468033 0x8cc00180290026) (w 0x1c000824106b6 0xf8c001c005002e 0xe4410b8270800f 0xe9a009c0030002))) (q (q (w 0xeac0038013001a 0xb3400083a1074a 0xe05780018006 0x2003c15d0001) (w 0x109c000400d801e 0x4e20f8000801f 0x200bc3590001 0xec0004021830a)) (q (w 0x9e04c8000804b 0x2014c4230001 0x2d4000402b8256 0xce0228000805b) (w 0x201ac1190001 0x5400040118022 0xde02c8000802b 0x201cc08f0001)))) (q (q (q (w 0x134000403b80a6 0xfe10f8000807b 0x2021c1090001 0x7408540018092) (w 0x18400680430076 0xc4008802e803b 0x68c004c0090266 0x115c010842f0066)) (q (w 0x740158007002e 0x5e0f382ad00c2 0x3600680430075 0x63402882fd040d) (w 0xa40108001011a 0x3c005820f001a 0x5c0f382ad07f2 0xeb401681e3000e))) (q (q (w 0x2e00283a907c6 0x82006c01d0051 0x40421040098012 0xcc12083ef003e) (w 0x1bc16b81a30012 0x10bc1fc82250002 0x340f382ad0042 0xf8c003801d0016)) (q (w 0x10c0124001807a 0xd2004c0010072 0x402580d1011a 0x5041d3400b805a) (w 0xd5416683ad0036 0xe4c1d4800b063e 0x17c00483af005a 0xde40e8801e8013))))))))) (q (q (q (w 0x2c19183190046 0x40168393075a 0x260028009059a 0x6bc11b83c9074d) (w 0x408b829f08d6 0x340318040801b 0xd0c01680010096 0x2c18f83550646)) (q (w 0x17c00483a90756 0x99c108400d8726 0x3c1ba820f074e 0xeac156802d000e) (w 0x341d780090752 0x17c005832107fa 0x7a40be400b8726 0x2c004800d8002))) (q (q (w 0x8dc1b083a68013 0x234001820f04d2 0x5420680270466 0xdc00980350022) (w 0xe1d48009000a 0x35c07b83470031 0xe9416683ad007e 0x24001800d0002)) (w 0x40f1802c8003 0x400383ee8003 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2547540 : (runProg 5 (evenMask 217) (s2547540,get4 s2547540 0) p2547540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h59 h75 h95 h96 h97 h111 h115 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z4035 u27 27) u32 32) u96 96)
  have u107 := (R (R (R Z4068 u32 32) u43 43) u96 96)
  have u121 := (R (R (R Z4076 u32 32) u57 57) u96 96)
  have u124 := (R (R (R Z4077 u32 32) u60 60) u96 96)
  have good : Claims4 f s2547540 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2044,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z565,Z2367,Z565,Z565⟩,⟨(R Z824 u96 96),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z824 u96 96),(R Z824 u96 96)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3914,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z185,(R u98 Z2145 98),Z185,Z185⟩,⟨Z652,(R (R Z2482 u111 111) u128 128),Z652,Z652⟩,⟨(R u82 Z1011 82),Z3462,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1548 u96 96),(R (R Z4050 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨Z308,(R u124 (R u107 Z2255 107) 124),Z308,Z308⟩,⟨Z715,(R (R Z2726 u55 55) u61 61),Z715,Z715⟩,⟨(R (R Z1154 u31 31) u55 55),Z3682,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u98 Z1836 98),Z4136,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z400,(R (R Z2326 u111 111) u125 125),Z400,Z400⟩,⟨Z781,(R Z2911 u128 128),Z781,Z781⟩,⟨(R u121 Z1280 121),Z3806,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z1955⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2052,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z616 u75 75),Z2374,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u82 Z910 82),(R (R Z3198 u61 61) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3949,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z194,(R u98 Z2154 98),Z194,Z194⟩,⟨Z657,(R Z2487 u128 128),Z657,Z657⟩,⟨Z1057,Z3495,Z1057,Z1057⟩,⟨(R u98 Z1736 98),(R (R Z4070 u32 32) u96 96),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z317,(R u124 (R u107 Z2259 107) 124),Z317,Z317⟩,⟨Z721,Z2787,Z721,Z721⟩,⟨Z1182,Z3733,Z1182,Z1182⟩,Z1852⟩,⟨⟨(R u1 Z420 1),Z2333,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z788,(R (R (R u121 Z2960 121) u123 123) u125 125),Z788,Z788⟩,⟨(R u82 Z1328 82),Z3831,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2088 u33 33) u43 43) u57 57),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z628,Z2378,Z628,Z628⟩,⟨(R u91 Z948 91),(R (R Z3225 u125 125) u128 128),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1509,Z3960,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z664,(R u59 (R u51 Z2603 51) 59),Z664,Z664⟩,⟨(R u82 Z1107 82),Z3542,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u107 Z1777 107),Z4104,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩,⟨⟨Z331,(R (R Z2297 u47 47) u61 61),Z331,Z331⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u119 Z2841 119) 127),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1227,Z3741,Z1227,Z1227⟩,Z1886⟩,⟨⟨(R u65 Z450 65),Z2357,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z805,(R u124 (R u121 Z2992 121) 124),Z805,Z805⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z3874,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,Z2019⟩⟩,⟨⟨⟨Z172,(R u107 Z2103 107),Z172,Z172⟩,⟨Z647,(R (R Z2456 u47 47) u64 64),Z647,Z647⟩,⟨(R u82 Z998 82),Z3335,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1535,Z3972,Z1535,Z1535⟩⟩,⟨⟨Z275,(R u107 Z2250 107),Z275,Z275⟩,⟨Z670,(R u124 Z2691 124),Z670,Z670⟩,⟨(R u82 Z1120 82),Z3595,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1826 98),Z4124,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z343,Z2307,Z343,Z343⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u119 (R Z2855 u115 115) 119),(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3762,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u98 Z1937 98)⟩,⟨⟨Z497,Z2362,Z497,Z497⟩,⟨Z814,(R u121 Z2998 121),Z814,Z814⟩,⟨(R u124 Z1436 124),(R (R Z3903 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z611,Z2368,Z611,Z611⟩,⟨(R Z826 u96 96),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z826 u96 96),(R Z826 u96 96)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3925 u32 32) u96 96),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z2148 98),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z653,(R (R Z2484 u111 111) u128 128),Z653,Z653⟩,⟨Z1023,Z3464,Z1023,Z1023⟩,⟨(R Z1552 u96 96),Z4060,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨Z309,(R u107 Z2256 107),Z309,Z309⟩,⟨Z718,(R u119 Z2739 119),Z718,Z718⟩,⟨(R (R Z1155 u31 31) u55 55),Z3684,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u98 Z1838 98),Z4137,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z401,(R (R Z2328 u111 111) u125 125),Z401,Z401⟩,⟨Z782,(R u121 Z2946 121),Z782,Z782⟩,⟨(R u82 Z1316 82),Z3826,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1958⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2054,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z617,Z2375,Z617,Z617⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3200 u61 61) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3951,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z2157 98),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z658,Z2488,Z658,Z658⟩,⟨Z1058,Z3536,Z1058,Z1058⟩,⟨(R u98 Z1739 98),(R (R Z4074 u32 32) u96 96),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z320,Z2262,Z320,Z320⟩,⟨Z723,Z2793,Z723,Z723⟩,⟨Z1189,Z3735,Z1189,Z1189⟩,Z1860⟩,⟨⟨(R u1 Z421 1),Z2339,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z790,(R (R (R u121 Z2961 121) u123 123) u125 125),Z790,Z790⟩,⟨(R u82 Z1331 82),Z3832,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u121 (R u107 Z2093 107) 121),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z634,Z2379,Z634,Z634⟩,⟨(R u91 Z951 91),(R (R Z3226 u125 125) u128 128),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1510,(R (R Z3966 u32 32) u96 96),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z665,(R u59 (R u51 Z2608 51) 59),Z665,Z665⟩,⟨(R u82 Z1113 82),Z3543,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u107 Z1781 107),Z4105,(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩,⟨⟨Z335,(R (R Z2299 u47 47) u61 61),Z335,Z335⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u127 (R u119 Z2846 119) 127),(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨Z1235,Z3756,Z1235,Z1235⟩,Z1887⟩,⟨⟨(R u65 Z452 65),Z2358,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z807,(R u124 (R u121 Z2994 121) 124),Z807,Z807⟩,⟨(R u124 (R u91 Z1424 91) 124),Z3875,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,Z2020⟩⟩,⟨⟨⟨Z174,(R u121 (R u107 Z2106 107) 121),Z174,Z174⟩,⟨Z648,(R (R Z2458 u47 47) u64 64),Z648,Z648⟩,⟨(R u82 Z999 82),Z3337,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1536,Z3976,Z1536,Z1536⟩⟩,⟨⟨Z287,(R u124 (R u107 Z2252 107) 124),Z287,Z287⟩,⟨Z700,(R (R Z2696 u114 114) u115 115),Z700,Z700⟩,⟨Z1129,Z3596,Z1129,Z1129⟩,⟨(R u98 Z1827 98),Z4128,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z344,(R (R Z2323 u111 111) u125 125),Z344,Z344⟩,⟨Z777,(R (R Z2880 u55 55) u64 64),Z777,Z777⟩,⟨(R u91 Z1273 91),Z3763,(R u91 Z1273 91),(R u91 Z1273 91)⟩,(R u98 Z1942 98)⟩,⟨⟨Z498,Z2363,Z498,Z498⟩,⟨Z816,(R u124 Z3003 124),Z816,Z816⟩,⟨Z1447,Z3906,Z1447,Z1447⟩,Z2039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u75 75),Z2369,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R Z829 u96 96),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3940,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z2151 98),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z654,(R (R Z2485 u111 111) u128 128),Z654,Z654⟩,⟨Z1038,Z3467,Z1038,Z1038⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z4067 u32 32) u96 96),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z310,(R u124 (R u107 Z2257 107) 124),Z310,Z310⟩,⟨Z719,(R Z2751 u125 125),Z719,Z719⟩,⟨Z1167,Z3686,Z1167,Z1167⟩,⟨(R u98 Z1839 98),Z4140,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z403,Z2329,Z403,Z403⟩,⟨Z784,(R u121 Z2948 121),Z784,Z784⟩,⟨(R u82 Z1319 82),Z3827,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2055,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z618,Z2376,Z618,Z618⟩,⟨(R u51 Z924 51),(R (R Z3201 u61 61) u64 64),(R u51 Z924 51),(R u51 Z924 51)⟩,⟨Z1500,Z3952,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z227 65),(R u107 Z2198 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z659,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z659,Z659⟩,⟨Z1063,Z3538,Z1063,Z1063⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4075 u32 32) u96 96),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z328,Z2267,Z328,Z328⟩,⟨Z724,(R u127 (R u119 Z2834 119) 127),Z724,Z724⟩,⟨Z1192,Z3738,Z1192,Z1192⟩,Z1866⟩,⟨⟨(R u1 Z426 1),Z2345,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z792,(R (R (R u121 Z2964 121) u123 123) u125 125),Z792,Z792⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z3866,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,(R Z2006 u111 111)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u107 Z2094 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z645,Z2380,Z645,Z645⟩,⟨(R u91 Z960 91),Z3317,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1532,Z3969,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z666,(R u59 (R u51 Z2614 51) 59),Z666,Z666⟩,⟨(R u82 Z1115 82),Z3589,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u107 Z1790 107),Z4110,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩,⟨⟨Z340,(R (R Z2300 u47 47) u61 61),Z340,Z340⟩,⟨(R (R Z774 u95 95) u111 111),(R u127 (R u119 Z2847 119) 127),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u91 Z1262 91),Z3758,(R u91 Z1262 91),(R u91 Z1262 91)⟩,Z1893⟩,⟨⟨(R Z455 u75 75),Z2359,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z810,(R u124 (R u121 Z2995 121) 124),Z810,Z810⟩,⟨(R u124 (R u91 Z1429 91) 124),Z3881,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,Z2021⟩⟩,⟨⟨⟨Z176,(R u121 Z2109 121),Z176,Z176⟩,⟨Z650,(R (R Z2459 u47 47) u64 64),Z650,Z650⟩,⟨(R u82 Z1007 82),Z3339,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1546,Z3980,Z1546,Z1546⟩⟩,⟨⟨Z288,(R u107 Z2253 107),Z288,Z288⟩,⟨Z701,Z2700,Z701,Z701⟩,⟨(R (R Z1151 u31 31) u55 55),Z3632,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u98 Z1828 98),Z4129,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z391,(R Z2324 u111 111),Z391,Z391⟩,⟨Z778,(R (R Z2883 u55 55) u64 64),Z778,Z778⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3764,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u98 Z1948 98)⟩,⟨⟨(R Z509 u66 66),Z2364,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z818,(R u124 Z3113 124),Z818,Z818⟩,⟨(R (R Z1469 u31 31) u61 61),Z3909,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2051,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z614 u75 75),Z2370,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3177,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3946 u32 32) u96 96),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z2152 98),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z656,(R (R Z2486 u111 111) u128 128),Z656,Z656⟩,⟨Z1051,Z3488,Z1051,Z1051⟩,⟨(R u98 Z1735 98),(R (R Z4069 u32 32) u96 96),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z314,(R u107 Z2258 107),Z314,Z314⟩,⟨Z720,Z2755,Z720,Z720⟩,⟨(R Z1176 u95 95),Z3697,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1850,Z4161,Z1850,Z1850⟩⟩,⟨⟨Z405,Z2332,Z405,Z405⟩,⟨Z786,(R (R (R u121 Z2959 121) u123 123) u125 125),Z786,Z786⟩,⟨(R u82 Z1325 82),Z3830,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z621,Z2377,Z621,Z621⟩,⟨(R u51 Z936 51),(R (R Z3224 u125 125) u128 128),(R u51 Z936 51),(R u51 Z936 51)⟩,⟨Z1507,Z3956,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z660,(R u59 (R u51 Z2602 51) 59),Z660,Z660⟩,⟨Z1069,Z3540,Z1069,Z1069⟩,⟨Z1746,(R (R Z4078 u32 32) u96 96),Z1746,Z1746⟩⟩,⟨⟨Z330,Z2276,Z330,Z330⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u119 Z2840 119) 127),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1224,Z3739,Z1224,Z1224⟩,Z1882⟩,⟨⟨(R u65 Z449 65),Z2356,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z795,Z2965,Z795,Z795⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z3873,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,Z2011⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u121 (R u107 Z2102 107) 121),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z646,Z2381,Z646,Z646⟩,⟨(R (R Z966 u81 81) u115 115),Z3325,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z1534,Z3971,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z238 65),Z2223,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z669,(R u51 Z2653 51),Z669,Z669⟩,⟨(R u82 Z1119 82),Z3591,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1795 u97 97) u115 115),Z4113,(R (R Z1795 u97 97) u115 115),(R (R Z1795 u97 97) u115 115)⟩⟩,⟨⟨Z341,(R (R Z2302 u47 47) u61 61),Z341,Z341⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u127 (R u119 Z2852 119) 127),(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨(R u91 Z1264 91),Z3759,(R u91 Z1264 91),(R u91 Z1264 91)⟩,(R u98 Z1936 98)⟩,⟨⟨Z486,Z2361,Z486,Z486⟩,⟨Z812,(R u121 Z2997 121),Z812,Z812⟩,⟨(R u124 (R u91 Z1430 91) 124),Z3897,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,Z2028⟩⟩,⟨⟨⟨Z184,(R u34 Z2119 34),Z184,Z184⟩,⟨Z651,(R (R Z2460 u47 47) u64 64),Z651,Z651⟩,⟨(R u82 Z1010 82),Z3460,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1547 u96 96),(R (R Z4019 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z300,(R u107 Z2254 107),Z300,Z300⟩,⟨Z707,(R (R Z2722 u55 55) u61 61),Z707,Z707⟩,⟨(R (R Z1153 u31 31) u55 55),Z3680,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u98 Z1829 98),Z4132,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z398,(R (R Z2325 u111 111) u125 125),Z398,Z398⟩,⟨Z779,(R (R Z2884 u55 55) u64 64),Z779,Z779⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3801,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u98 Z1949 98)⟩,⟨⟨(R Z510 u66 66),Z2365,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z821,(R u124 Z3117 124),Z821,Z821⟩,⟨(R (R Z1470 u31 31) u61 61),Z3913,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2042⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2547540 ok2547540)
