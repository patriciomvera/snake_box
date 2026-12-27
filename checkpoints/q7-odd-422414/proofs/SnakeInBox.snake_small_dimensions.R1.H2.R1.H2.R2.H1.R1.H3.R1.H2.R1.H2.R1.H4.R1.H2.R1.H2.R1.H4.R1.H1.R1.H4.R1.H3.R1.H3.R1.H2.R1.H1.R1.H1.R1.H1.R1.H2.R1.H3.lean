import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 10469531676) (lf 548875) (lf 548875)) (lf 15637749927) (lf 7315496973) (lf 68727597867123)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 1080961229026328720) (lf 133605361361107) (lf 3482023)) (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 94300641405253634983526424) (lf 2072733) (lf 3162439)) (node (lf 88521357582479) (lf 1679561) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 12322848423038629232654) (lf 139104933028053)) (node (node (lf 97317584773257) (lf 12483076154) (lf 97317584773257) (lf 97317584773257)) (lf 133603213631667) (lf 2007253) (lf 3440927)) (node (lf 828750302635278484) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 10805829785) (lf 127008023060679) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 1006739467) (lf 12483584058) (lf 1006739467) (lf 1006739467)) (lf 7315234829) (lf 12396716465226405969936) (lf 16712106168)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 118211594469526) (lf 3244331)) (node (lf 50031738740763) (lf 68723570860061) (lf 128108608643271) (lf 3260771)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1135039063399170220) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 16644333688) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 16174948497) (lf 8658067569)) (node (node (lf 47830433718291) (lf 136353804124246) (lf 47830433718291) (lf 47830433718291)) (lf 12416639143) (lf 14698569883) (lf 3506491)) (node (lf 10478020867438799962124) (lf 102266796621982) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 127004935774343) (lf 120410416455883) (lf 1085497268139327664) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 10469810204) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 13758980237) (lf 68727329415221)) (node (node (lf 113811198697611) (lf 119858981978166) (lf 113811198697611) (lf 113811198697611)) (lf 63225610018867) (lf 133605092909203) (lf 3244301)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 6376087639) (lf 3342667)) (node (lf 1318945) (lf 1630279) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 936862535504150670) (lf 1117027414004367540)) (node (node (lf 7674638256168252850316) (lf 133053390143546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929061901273685835922) (lf 48934106587159) (lf 3178789)) (node (lf 17044376608787) (lf 12550824107) (lf 133056612294818) (lf 3539287)) (node (lf 10805813393) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3506559))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 14027448521) (lf 2072701)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3277107)) (node (lf 120407060603027) (lf 8389107757) (lf 127558852821158) (lf 3408231)) (node (lf 1417385) (lf 14027399305) (lf 62129722499121) (lf 128652524994576))) (node (node (node (lf 918828892453707914) (lf 12483674170) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702993) (lf 63227757764691) (lf 1056881)) (node (node (lf 47832447000599) (lf 128657491050586) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 1794253) (lf 3375425)) (node (lf 18144022454295) (lf 1441184869865881632) (lf 132506789404841) (lf 3375473)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 1666395641519816786) (lf 10201374744)))) (node (node (node (node (lf 89070240874630) (lf 133051376877596) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 15906480269) (lf 112434676543674628493180980)) (node (node (lf 6420178585566483398790) (lf 131953610063926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225610002451) (lf 1744981) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 133057014022256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116994424628641944) (lf 6376054815) (lf 3457359)) (node (lf 18144022437905) (lf 56630687948871) (lf 129758144512170) (lf 3219847))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 1712209) (lf 66528306077785)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 12617996333166656798742) (lf 3309861)) (node (lf 32437539397651) (lf 1548349) (lf 958565) (lf 3440987)) (node (lf 352291) (lf 1035941177416278150) (lf 132507057873101) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 14027448465) (lf 1711438235534524476)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 30239992635415) (lf 1794139) (lf 3424567)) (node (lf 120409073868947) (lf 1135011022429913244) (lf 1908841) (lf 3539303)) (node (lf 1368103) (lf 50033081294923) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 17043571204103) (lf 14631157850) (lf 17043571204103) (lf 17043571204103)) (lf 7583703057) (lf 63227757748243) (lf 3227907)) (node (node (lf 30238650327047) (lf 138553095848026) (lf 30238650327047) (lf 30238650327047)) (lf 3825655833) (lf 14698586269) (lf 3506497)) (node (lf 17044242358287) (lf 1441222253261226016) (lf 136905372803241) (lf 3359091)) (node (lf 3825541159) (lf 129207314768011) (lf 134706483716307) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 10994736873683535806474) (lf 43435743043599) (lf 136905641320629)) (node (node (lf 26939175854093) (lf 12482797626) (lf 26939175854093) (lf 26939175854093)) (lf 92487031319405306755432466) (lf 5973385237) (lf 3490077)) (node (node (lf 48929945346069) (lf 138554706460786) (lf 48929945346069) (lf 48929945346069)) (lf 33539064422427) (lf 1859683) (lf 3162451)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 1941613) (lf 3441021))) (node (node (node (lf 756688309946753158) (lf 1425571) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 62127843418129) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 118211594469526) (lf 3227943)) (node (lf 32437673615379) (lf 8389107771) (lf 1612345848116297798) (lf 3318163)) (node (lf 1400995) (lf 7047028807) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 132505178579089) (lf 139104597409980)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146124410372118) (lf 1558297154224209946) (lf 3359035)) (node (lf 8043618172539944263826) (lf 1532063) (lf 66527500755017) (lf 3342697)) (node (lf 10846928731713944436742) (lf 58829174300683) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 43432789794823) (lf 16107552880) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 84023517546404981246148614) (lf 16241279077) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639449) (lf 2072789) (lf 3195205)) (node (lf 10551960966121102950414) (lf 680003) (lf 1117020816129196200) (lf 3506547)) (node (lf 7046897705) (lf 1679437) (lf 134156727763122) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 14027432139) (lf 66528306159701)) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026295952) (lf 133604958691475) (lf 3514795)) (node (node (lf 118207768879239) (lf 133056342933606) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 16980287645) (lf 3211591)) (node (lf 10805829783) (lf 1745097) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 9597689991) (lf 113260301500446) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 114912858300615) (lf 139104933028021)) (node (node (lf 6493974569610265067656) (lf 126456320278586) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 1745045) (lf 3473695)) (node (lf 828746454143238280) (lf 1414163272302936090) (lf 133606435250403) (lf 3424599)) (node (lf 10805829777) (lf 118210990497927) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 1812062219) (lf 13825064995) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 14027448525) (lf 136905574121656)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 66526426882133) (lf 3309867)) (node (lf 50031738707987) (lf 4094074909) (lf 128108608643239) (lf 3309923)) (node (lf 1384611) (lf 15638012103) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 16912449571) (lf 95117487743115) (lf 95117487743115)) (lf 11745419407) (lf 8855378520966094717072) (lf 1056893)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 12416639127) (lf 14698504347) (lf 3522875)) (node (lf 10805813403) (lf 4094107697) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 127005875364007) (lf 129206509478091) (lf 1990771) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 1712333) (lf 68727597867093)) (node (node (lf 113810124955783) (lf 12214640694) (lf 113810124955783) (lf 113810124955783)) (lf 63225878454323) (lf 133605361344659) (lf 3244303)) (node (node (lf 118208171532423) (lf 133056611369066) (lf 118208171532423) (lf 118208171532423)) (lf 136901614182553) (lf 6376087631) (lf 3359055)) (node (lf 18144022470681) (lf 47834058006599) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 8633859947400709554314) (lf 114363102478478) (lf 1135041812513849524)) (node (node (lf 7674638256168252850312) (lf 136351925076026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 47834326425623) (lf 3195173)) (node (lf 17044376608779) (lf 12550824091) (lf 827491) (lf 3178841)) (node (lf 10805780625) (lf 127007486173319) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 132505178595529) (lf 68727329366077)) (node (node (lf 14161436819) (lf 128656685744206) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 66526426865689) (lf 3309875)) (node (lf 120407060603019) (lf 8389107741) (lf 1044962122311188646) (lf 3424615)) (node (lf 1482921) (lf 15638012041) (lf 13577380161132188991568) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 1425475) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703085) (lf 63228026200147) (lf 3162371)) (node (node (lf 30238650327059) (lf 131956025983066) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 2072795) (lf 3408193)) (node (lf 18144022454287) (lf 1441222253529727024) (lf 136904835915977) (lf 3408241)) (node (lf 8486322021408760414342) (lf 129207314800843) (lf 1666395641519816754) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1695823) (lf 112434676557187076642734132)) (node (node (lf 7600842271574581174410) (lf 133053121708086) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 63225878437907) (lf 5973385299) (lf 3244315)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 6375989279) (lf 3490127)) (node (lf 2214846489) (lf 47834057990151) (lf 129758144315562) (lf 3375485))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 62127843434573) (lf 13872528070710125199448)) (node (node (lf 3422740499) (lf 14630469699) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 12617996332616565440534) (lf 3326245)) (node (lf 50029725442067) (lf 4094124085) (lf 1892455) (lf 3473755)) (node (lf 417827) (lf 1035945575462789254) (lf 132507057873069) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 132505178595473) (lf 1711438235534458940)) (node (node (lf 10182981059645284720658) (lf 138552290541646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1396146674501828646) (lf 50033349713947) (lf 3506487)) (node (lf 120409073868939) (lf 1135011022429847708) (lf 66528037642343) (lf 3211625)) (node (lf 30239321546759) (lf 58829174317131) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 43431850270727) (lf 1425509) (lf 43431850270727) (lf 43431850270727)) (lf 11216124826914660876304) (lf 63228026183699) (lf 3260675)) (node (node (lf 47830836371463) (lf 15435874405) (lf 47830836371463) (lf 47830836371463)) (lf 8120639543) (lf 16980336845) (lf 3522881)) (node (lf 52228882915351) (lf 11806492700915523780640) (lf 132506789159081) (lf 3391859)) (node (lf 7046766631) (lf 1053962173398221003) (lf 134706483716275) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 11678236702) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 12322848423588720623686) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 113262180548666) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602945179827) (lf 7852433429) (lf 3522845)) (node (node (lf 101715631349911) (lf 138555109113976) (lf 101715631349911) (lf 101715631349911)) (lf 32439015923739) (lf 63229100089443) (lf 3277139)) (node (lf 2214830097) (lf 118211393167559) (lf 68727060930667) (lf 3473789))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702989) (lf 62127843385361) (lf 136905641238713)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 14430126230) (lf 3309863)) (node (lf 50029859659795) (lf 33539064504349) (lf 1612345848116297766) (lf 3514795)) (node (lf 1466531) (lf 5973352521) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 16241279011) (lf 13624500363) (lf 13624500363)) (lf 11879702695) (lf 16174948553) (lf 1056863)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639155) (lf 1558295504352788506) (lf 3391803)) (node (lf 8043618172539944263818) (lf 1499311) (lf 66527500754985) (lf 3359083)) (node (lf 10847144904496058220550) (lf 58829979607051) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 9961593089371192508422) (lf 16241770610) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030833297) (lf 120410953392339) (lf 3350935)) (node (node (lf 87421443301523) (lf 16643981413) (lf 87421443301523) (lf 87421443301523)) (lf 8120639541) (lf 1745053) (lf 3227973)) (node (lf 10551960965571011592206) (lf 811075) (lf 1117024664621220008) (lf 3539315)) (node (lf 89464347826477860678582280) (lf 5436448843) (lf 1099011914909499570) (lf 11678220316))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 1679563) (lf 66528306159669)) (node (node (lf 113811198713999) (lf 113261912113206) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 133605361377491) (lf 3547567)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 16980222109) (lf 3244363)) (node (lf 10805829775) (lf 1745101) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 114912858300559) (lf 136905641074869)) (node (node (lf 7674566190327676371080) (lf 128655343566906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213598867) (lf 1761367) (lf 3490079)) (node (lf 828750302635278472) (lf 1414162721943142426) (lf 128658297348258) (lf 3473751)) (node (lf 88521223381137) (lf 127007083520135) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 132505178595533) (lf 16712007864)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 48934106603545) (lf 3211569)) (node (lf 50031738707979) (lf 8389107765) (lf 128108608413863) (lf 3342691)) (node (lf 1417379) (lf 13490512009) (lf 62129722695761) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 1728595) (lf 8658034801)) (node (node (lf 30238650343447) (lf 14630559834) (lf 30238650343447) (lf 30238650343447)) (lf 12282388631) (lf 120410617757850) (lf 3277117)) (node (lf 12684894365) (lf 4094107681) (lf 136905372803303) (lf 3342701)) (node (lf 127005338427527) (lf 113813212455051) (lf 64329148555347) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 15906513101) (lf 68727597867061)) (node (node (lf 113811198697607) (lf 126456051843126) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 981902380739747986) (lf 3375377)) (node (node (lf 118209782210711) (lf 136355146301546) (lf 118209782210711) (lf 118209782210711)) (lf 833265998702641304) (lf 6376087583) (lf 3408207)) (node (lf 18144022470673) (lf 56630151028807) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 8633913990596238000266) (lf 114363102445710) (lf 1135043461982617780)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 12617996333166656897094) (lf 3227941)) (node (lf 32437673631771) (lf 12550758555) (lf 860261) (lf 3359067)) (node (lf 725166411895472272) (lf 127008023044231) (lf 110016824881924623227781164) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 114912858284177) (lf 1711438235534524524)) (node (node (lf 7748434236364146507923) (lf 131955220676686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 66526426767385) (lf 3359031)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3457383)) (node (lf 1482925) (lf 1044949476249747592) (lf 13577380161132188991536) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 13825851470) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 63228026216531) (lf 3187075)) (node (node (lf 47830836371475) (lf 133055537627226) (lf 47830836371475) (lf 47830836371475)) (lf 3825655861) (lf 1794205) (lf 3440961)) (node (lf 18144022421519) (lf 1441222253529727008) (lf 136904835915945) (lf 3457393)) (node (lf 1384489) (lf 120410416439435) (lf 1666395641519685682) (lf 128653061865496)))) (node (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (lf 58827831861259) (lf 44535523139655) (lf 139104933028083)) (node (node (lf 7600842271574581174406) (lf 136351656640566) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 92484965266054652776169490) (lf 7852433491) (lf 3375389)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 33539064487979) (lf 1712289) (lf 3211601)) (node (lf 2214846481) (lf 56630151012359) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 3020251149) (lf 62127843434569) (lf 13872528070710125199416)) (node (node (lf 5570224147) (lf 827459) (lf 5570224147) (lf 5570224147)) (lf 3825639445) (lf 118211661586583) (lf 3162407)) (node (lf 32437539397643) (lf 4094124077) (lf 57731273482311) (lf 3490139)) (node (lf 811043) (lf 1646665) (lf 139104127639757) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 16174948557) (lf 16980549869)) (node (node (lf 86321931657363) (lf 119861129461846) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828630) (lf 1558297154224275530) (lf 3522871)) (node (lf 6862900449933387776138) (lf 1532087) (lf 62129454243913) (lf 3228009)) (node (lf 56628540153895) (lf 58829979639883) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 43432789811215) (lf 15436464230) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 47832447049751) (lf 15704342629) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 14698520733) (lf 3547567)) (node (lf 10551960966121102983190) (lf 581699) (lf 136904835670185) (lf 3424627)) (node (lf 3825606697) (lf 981897982156300426) (lf 134156727894226) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 12322848423588720623630) (lf 139104664576181)) (node (node (lf 88520417992841) (lf 117660227125306) (lf 88520417992841) (lf 88520417992841)) (lf 133603213615283) (lf 1745107) (lf 3359007)) (node (lf 101715631349897) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 2214797329) (lf 127007486189767) (lf 62129722712141) (lf 3539325))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 12396716465226540220488) (lf 16712106216)) (node (node (lf 12013707411) (lf 16241279043) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 118211594469526) (lf 3424553)) (node (lf 32437673615371) (lf 68723570860085) (lf 1612345848116068390) (lf 3162467)) (node (lf 1859747) (lf 7047094345) (lf 1080994218401956012) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 16241680498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702671) (lf 14027399313) (lf 25636634718)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3440955)) (node (lf 1286173) (lf 1499295) (lf 66528037642313) (lf 3391851)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 132506990543024) (lf 100065759117336))) (node (node (node (lf 96216999387275) (lf 16644423800) (lf 96216999387275) (lf 96216999387275)) (lf 797232803100295312) (lf 133605092925651) (lf 3416479)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 8120639529) (lf 2072781) (lf 3293509)) (node (lf 88521357615247) (lf 630857) (lf 1925227) (lf 3178869)) (node (lf 11879653543) (lf 7315497035) (lf 133605831098546) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 15906480331) (lf 68727329415253)) (node (node (lf 113810124955787) (lf 117659958689846) (lf 113810124955787) (lf 113810124955787)) (lf 32439284441139) (lf 120410953375891) (lf 3383707)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 1135026967093543068) (lf 3293515)) (node (lf 720663361889681550) (lf 14228750536) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 13355786375) (lf 119857371365406) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 114363102478534) (lf 1135043461982863572)) (node (node (lf 7674638247921714299016) (lf 131953878499386) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 48934106587207) (lf 3522847)) (node (lf 1269787) (lf 12685107379) (lf 133056343859362) (lf 3490135)) (node (lf 10805813401) (lf 127008023109831) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 66526426882121) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 127558852821190) (lf 3359079)) (node (lf 1482915) (lf 15638077641) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 12215238710) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 50033618231379) (lf 1056889)) (node (node (lf 47830836387863) (lf 126458467762266) (lf 47830836387863) (lf 47830836387863)) (lf 12282290327) (lf 1794261) (lf 3350935)) (node (lf 1302559) (lf 3825606689) (lf 132506789404873) (lf 3285391)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 64329148424243) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1941709) (lf 112434528969722038816768052)) (node (node (lf 113811198828687) (lf 128655075131446) (lf 113811198828687) (lf 113811198828687)) (lf 63225878470707) (lf 1089990970819895442) (lf 3227925)) (node (node (lf 118209782145159) (lf 138554169589866) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424628740248) (lf 6376054863) (lf 3440975)) (node (lf 2214846493) (lf 56630687899719) (lf 129758144512202) (lf 3187075))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 113813011087502) (lf 2039929)) (node (node (lf 1204243) (lf 13825065027) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 12617996333166656897046) (lf 3260709)) (node (lf 50029859676187) (lf 846779546229620890) (lf 893029) (lf 3391835)) (node (lf 319523) (lf 963883583378350214) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 16174948559) (lf 14020102025498824900668)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 31339772796951) (lf 12691900403601361141784) (lf 3408183)) (node (lf 120407194820747) (lf 139100906021037) (lf 127008761233574) (lf 3506535)) (node (lf 98967590600866) (lf 1663051) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 17043571204107) (lf 14362722390) (lf 17043571204107) (lf 17043571204107)) (lf 7583703081) (lf 50033618214931) (lf 3195139)) (node (node (lf 47832446984211) (lf 136354072559706) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 16980336853) (lf 3473729)) (node (lf 52229017165847) (lf 1441222253529661472) (lf 136905372803273) (lf 3482023)) (node (lf 3288670247) (lf 129206509461643) (lf 1666395090623021106) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 10994520700901422022666) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3391773)) (node (node (lf 31337759301653) (lf 136355683172466) (lf 31337759301653) (lf 31337759301653)) (lf 33539064487963) (lf 1704096) (lf 3244369)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 129207784521898) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 1425443) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 62127843434513) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 14430126278) (lf 3211559)) (node (lf 50031738724379) (lf 4094124061) (lf 57731273482279) (lf 3539291)) (node (lf 1368227) (lf 5973286983) (lf 139104127639725) (lf 11678122000))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 11879702699) (lf 14027432081) (lf 16980484285)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 1558297154224275482) (lf 3211577)) (node (lf 8043492070650799079562) (lf 1532079) (lf 62129454243881) (lf 3309929)) (node (lf 56628540137479) (lf 50033081278475) (lf 132506789224625) (lf 10200834072))) (node (node (node (lf 43432789794827) (lf 15704899690) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 47832446984199) (lf 16107044965) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136281) (lf 16980336797) (lf 3178821)) (node (lf 10551960966121102983182) (lf 614467) (lf 1080992019110232232) (lf 3473779)) (node (lf 7046832169) (lf 1053962173263995018) (lf 134156727894194) (lf 86871887822876)))) (node (node (node (node (lf 4764917767) (lf 102265185058846) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 12322848423588720590862) (lf 134706483601589)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 133602810945683) (lf 16443416787) (lf 3408159)) (node (lf 720660063086346376) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 10805829789) (lf 113812943986823) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 1138699) (lf 12482723875) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 12396576851988690042896) (lf 136905574121656)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 14430027926) (lf 3162411)) (node (lf 50029859659787) (lf 68723570860077) (lf 1612345298024710182) (lf 3228003)) (node (lf 368681) (lf 7047028745) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 9887797121270329483274) (lf 16643981347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11745452199) (lf 132505178546321) (lf 8658067577)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 14698569931) (lf 3473723)) (node (lf 10478020867438799962132) (lf 1433759) (lf 66528037642281) (lf 3457387)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 132506722107568) (lf 102264782405656))) (node (node (node (lf 113809185431691) (lf 16912859260) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026328744) (lf 118211795902611) (lf 3449251)) (node (node (lf 118207768879251) (lf 128658296356966) (lf 118207768879251) (lf 118207768879251)) (lf 8120639513) (lf 1679517) (lf 3342661)) (node (lf 10805829787) (lf 11953940565911115726914) (lf 59930564976683) (lf 3277173)) (node (lf 12416524455) (lf 7315529805) (lf 2007157) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eda48ec485096d 0xdec29c491f84e2 0x6d429d492186ea 0xf042154923835e) (w 0x247c2e84925885e 0x24a63d08746924f 0x1ba4495c7a10d39 0x1ba2497c175125b)) (q (w 0x5040ba49318f42 0x24d602980909267 0x1bca49bc4470855 0x24e61b886f38d0a) (w 0x1a941b886830de1 0x1e263c587888de3 0x9c41b8493b8dda 0x24fe2918546927b))) (q (q (w 0x228a4a0c5530c65 0x19724a1c8e70282 0x1e7a4a2c6870f3e 0x24a43c249478f42) (w 0x1b663d086d89293 0x14fc4a5c6810e99 0x251e4a38784929b 0x8042bd494f8cba)) (q (w 0x254e014842c92a3 0xe1a4aac7a10ed1 0x1a9a4abc447089a 0x1e0c3b049598d0a) (w 0x163a2d5c5ab0d5a 0x1ea432e495b8be2 0x197434287aa92bb 0xcdc40746a78d4e)))) (q (q (q (w 0xdb419b880692bf 0x258e08184be92c3 0x249a4b2c14102ed 0xa9400849278aa6) (w 0x114421649678376 0x1aa43c786c692d3 0xb4a14bc1c1052e 0xce41b546c785e6)) (q (w 0x25b6162862c92d7 0x197c306833d0c9d 0x25be1e084be867b 0x25c62e589550e8d) (w 0xf041d88445070d 0x25d615d82a692e7 0x25de12282470cb1 0x17624bcc6d90dd1))) (q (q (w 0x1e0c347497b8b5e 0x1e0c37d46898d12 0x25f62d7858e8d1f 0x25fe1b7892d02f1) (w 0x18f24c0c44f0a2d 0x212400849838ade 0x261e3438792930b 0x145a4c4c76f0e21)) (q (w 0x1cec389498b88b6 0x19fe33f86d08e27 0x1b463ca87970dd5 0x1424413498d86de) (w 0x5240a58010931f 0x264e3d0872c9323 0x1b6a4cac6830dc1 0x265e34f86db8f2e))))) (q (q (q (q (w 0x424cac9950e69 0x264c3c9484d909a 0x266e43280109333 0x1bfa420c8410021) (w 0x2676359837f0cf6 0x13e44cfc449070d 0x268e28b89a189fa 0x267a4d2c3a7084d)) (q (w 0x1e9432e499f89d2 0x13f427c8386934f 0x26ae4d188c49353 0x26b6285850f11a9) (w 0x5660ad800b02b1 0x238a0adc443070d 0x230a4d7c8350a22 0x20924d8c8230a22))) (q (q (w 0x26c64d885130a1e 0x1ba4366c7a10d99 0x1b4a4dac2d71367 0x1b4e35282d70d06) (w 0x1a844dbc78b0e45 0x1c7e3d0871e9373 0x255434e49bb8f0a 0x26f633f86a092ab)) (q (w 0x238241ec83d0021 0xe1a4dfc88705e6 0x14fc41544f389e6 0x270e3cb87949383) (w 0x1aaa341c6830d49 0x1a960e086d70f22 0x1b5e44289a3112d 0x1abc14c86750d91)))) (q (q (q (w 0x212642481ce8ceb 0x73a4e2c6f706fd 0x19ec359486590ca 0x1854320467b8382) (w 0x271e24384ba8d67 0x7024e4c2230b25 0x18542fb45ab8b56 0x273629185909397)) (q (w 0x19f633e872f09ad 0x26a2385c7a10e15 0x1e5c39749cf88b6 0x135c4e9c72113a3) (w 0x275e32f883493ab 0x276641a89cf105d 0x26a24edc6671065 0x277e32289dd8ade))) (q (q (w 0x23824f0c39b0859 0x185431e49e38cce 0x23742b288d893cb 0x27a607f812293cf) (w 0x21ba4f5c2eb0c81 0x2424f6c81b0a22 0x27be216842700aa 0x27c643685131035)) (q (w 0x23524c7c98f1049 0x263e4c785110a1a 0x20524f9c46d11cd 0x1e7a4fac339066e) (w 0x24c632e836f1262 0xcdc40549f78696 0xcdc45449f99146 0xd2c43f49fb9022)))))) (q (q (q (q (q (w 0x143447749fd8ff6 0x154c29e49ff9066 0x20cc28988d09403 0x20cc28888e09407) (w 0x1bc63788178940b 0xc0647d86a50601 0x42352c8390021 0x146c4164845908a)) (q (w 0x36a504c831140f 0x25cc2ef42bf857e 0x282e23f84ba92e7 0x177a0f4c1b703d1) (w 0x15e2506c1fd0402 0x283e2ee85db078e 0x5e23d4c73b0f51 0x1a043b64a118d4e))) (q (q (w 0x91412885929427 0x1d6e3d0875a942b 0xc3a50bc3ab0859 0x1dd2187c3110396) (w 0x1dd636e83118f16 0x9f250cc7a10ee1 0x1b441b64a1b8406 0x287e3688650943b)) (q (w 0x1604510c75b0f25 0x1dcc3cb86ce9447 0x1dc64c387708d9f 0x261e08581070021) (w 0x1934512c9c30f0d 0x25e41904a278c6a 0x19aa515c36d1453 0xc3548a2d8f1e)))) (q (q (q (w 0x18044194a2f8382 0x1dce3cb87729463 0x2432519c2670bb9 0x28c441a4a3585e6) (w 0x19b433580029463 0x19b61e083b28cd7 0x17b23b5c9c30ed5 0x19b42154a378c02)) (q (w 0xbcc3f9466d885e 0x25e41914a3985e2 0x28ee32d833906da 0xe1a51ec2f310cd) (w 0x1a143714a3f8896 0x149e0de85268d0b 0x193a520c6d90f25 0xfac2174a438b32))) (q (q (w 0x14c02a8596948b 0x29261798370948f 0x1642525c5530c71 0x1a043774a4d8b5e) (w 0x196c19b8a2a8d03 0x1a06340876c9457 0x13ca527c28f0bdd 0x26cc16a44f389de)) (q (w 0x1dbc3af4a5186da 0x2956147832094a7 0x10b23aec7970eb9 0x1a1418f4a578896) (w 0x296e2b385d894b3 0x17622a5c1d10a95 0x1e3c38c4a5d8b32 0x180446947198dee))))) (q (q (q (q (w 0x267e273899e94bf 0x23c3524a618a2e 0xfac2724a638116 0x24f632d893c94cb) (w 0x21e2533c4c90c71 0x196c5254a69923e 0x29ae2cd86529497 0xe1a536c39b097d)) (q (w 0x29b425d8a6f893a 0x29ce24284e494e3 0x1d2a53ac59b0b9d 0xe9c2174a778f16) (w 0x29ee1cd838694f3 0x12ea53ec4e9070d 0x23c2154a7f8212 0x2a0e1cd84269503))) (q (q (w 0x17642ee82070af1 0x28ce2cc8a32950b 0x18aa25cc4df0971 0x2a1e31e8645058a) (w 0xa02544c4e714f9 0x145a140c2830392 0x154432242838306 0x2a3615d830c9517)) (q (w 0x18f4320820b0aed 0x196c5118652951f 0x56e224815a9447 0x42548c44f084d) (w 0x1e4c32947d98fb2 0x173a54ac6871527 0x1bda343c6870ed2 0x1bde1bf8003145a)))) (q (q (q (w 0xa1e143828d145d 0x28b6468850b11dd 0x4254bc49d0975 0x116c1c341c38386) (w 0x222428588849533 0x2a7620585169537 0x26b446285091185 0x26764ce81c0935b)) (q (w 0x2a7e3e0850f0f7d 0x2a86436850f10dd 0x2a8e46e850f1199 0x21c2552c6850641) (w 0x1f6a553c86f0a12 0x10ba554c86705e2 0x61e043818700b2 0x17d2555c4850975))) (q (q (w 0x2abe2408aad8942 0x56c558c3eb084d 0x148c43a839110da 0x15d431e4ab38712) (w 0x18f41058640956b 0xb544d98370956f 0x19d633a81c09573 0x126c20082411339)) (q (w 0x194432982fb05fa 0x1e4c1b6815f02c2 0x1392200c6e90d2a 0x39c0ba4abb880a) (w 0x1e5c34f4abd8a22 0x19744a38636957f 0x1e8a560c601128f 0x197426a8ac393a2))))))) (q (q (q (q (q (q (w 0xf441eb86f6958b 0xd2c0978400958f 0x1532200c667031e 0x17d2564c3c70782) (w 0x26f40bc4acb8a46 0xd2c1b64acd85aa 0x103c2df4acf8cc6 0x135454a872c95a3)) (q (w 0x2b4e2cd85808e5b 0x2b5601383c50079 0x15942ef4ad78412 0x2afe55f872e95b3) (w 0x2b6e0a084d91266 0x10fc1bf868f0e2d 0x11bc23386f6887f 0x14e42ab81d88d1f))) (q (q (w 0x1e9c32e46f78a7e 0x1d3456fc76f15bb 0x1ce435d86f715c3 0x144c07980030cee) (w 0x12cc07683d70722 0x107c00c85550d1e 0x1d2c388853f0a72 0x1e9c3c5876f0e46)) (q (w 0xf5c1c885130f4a 0x15442ef46f787a2 0xbfc1b8863904ce 0x2a6622a8a9895c7) (w 0x2b961ea812f09b1 0x177c2ec824d15a1 0x1cd439d895c95a3 0x1d7c3b7873295cf)))) (q (q (q (w 0xf543afc58709aa 0x2bae096817495d3 0x2bb63d6818d0fa5 0x1cd42f4873b0ef1) (w 0x2bc648f837095df 0x2bce1f185b50b1d 0x2bd62ff82850bf1 0x21fa57bc9bd05a9)) (q (w 0x16cc0e74af98b5e 0x2adc54782bb15f7 0x2be443c4afd8c82 0x5e257cc6650cbe) (w 0x152257fc4af1372 0x1ea43934b018ad2 0x2c0e25887a98cba 0x1972582c6a71265))) (q (q (w 0x29c3db4b078f46 0x1e543cb87a29613 0x1934585c65d0f2b 0x1bfe37f837e961b) (w 0x1e84587c7930c9d 0x17040f08b009623 0xb9425d41e1839e 0x1a9c0ba4b018bf2)) (q (w 0x2c5657085389627 0x1f6a58bc8790aa6 0x12845804b19820a 0x2adc57d8a8e9603) (w 0x25d43204afb853a 0x30c57dcafb1637 0x2c7630b85f90976 0x154c29c89490c71))))) (q (q (q (q (w 0x194a4a4c87510f2 0x2c5c43a4b1f8da2 0x1b451e8acc962f 0x113c28b842b0312) (w 0x219c40d850d162e 0x25c429c4b2181ba 0x113c43c855312e3 0x2c84043842b0862)) (q (w 0x12dc06183890022 0x17e428c82850976 0x2c7443e84a10bea 0x21d42cc88391602) (w 0x174c31e4b0190e2 0x109c30b8a8f163b 0xce44344b218766 0x2c9640d83591647))) (q (q (w 0x172c3b6cadf0ed9 0x2a4443c855315bf 0x109c2188b2110fa 0x16645808aa70766) (w 0x2bf42fc4b0190ea 0x1c9a590c8390c2e 0x3d458147278e76 0x1e7c19c8a949607)) (q (w 0x206c1ac865d10d2 0x19743ca8652952b 0x2c9e11389668f2b 0x25242d78a9510fd) (w 0x17d428c8b03147a 0x142c2cc88670942 0x252643a886d0722 0x19743cf83391621)))) (q (q (q (w 0x186c43f835510d2 0x21b428585990bfe 0xce45524b1190e2 0x197440d87ab0282) (w 0x16bc43f8aa586ba 0xa141508869162e 0x2c442fa85f90a32 0x21f41c8850b1292)) (q (w 0xec425b886f1642 0x21d44388b0110da 0x2ca60d585169623 0x172c21884370f6e) (w 0x14e43a387a10ed2 0x18c432647478aa6 0x1e2c3c9874b0a72 0x19743cf87a50f42))) (q (q (w 0x21e42d7887f1657 0x12842fa85190e8e 0x166458884c90fb6 0x2c8443e83910a16) (w 0x21b41d884b710de 0x1d1e43a88711602 0xc94580c6850f55 0x29043294b118cba)) (q (w 0x54c43483410642 0x49c14280c70022 0x17e441c89910ff6 0x139427784a110fe) (w 0x423a3c5990e8e 0x12ec1d880c307de 0x253c4a04991896e 0x2c861ac881a9283)))))) (q (q (q (q (q (w 0x1d1e3a385891559 0x1eac36ac6f50da9 0x1fea596c65d05aa 0xc425d4b2f8682) (w 0x2a944344b31896e 0x17e41428b338542 0x2cc45538b358942 0x109a59bc74710e2)) (q (w 0x1e7a59cc42b005a 0x21e432e8a690d0e 0x2ce4218844f08a2 0x2bf443e46878b32) (w 0x12842fc86871292 0x21bc5538839166e 0x25263a388711662 0x21f259bc3070c81))) (q (q (w 0x21b41c88afb1656 0x17d42fc85190d0e 0x1c2cc88390942 0x21d43a38b3110de) (w 0x2cc45538949166a 0x2c8a343c8710e8e 0x26a443f494986aa 0x2cb2343c68715f7)) (q (w 0xd6440d8a3d01ea 0xa1441c82a710ce 0x21fc4378aa71666 0x186c1428b3110fa) (w 0x17d42fe861f0c2e 0x1c43886870b12 0xd0419046878e8e 0x1a1e27386868e8f)))) (q (q (q (w 0x2ab2591c1a10fb5 0x2bf2343c6870a46 0x185c2fa85f90a46 0x20e43438af910fa) (w 0x2cc41d884b68d0f 0x109c59c83b295f3 0x2cae182864495fb 0x2cce0298b270451)) (q (w 0x1a1c59ac40f070d 0x2cee07a81748d0f 0x29ba59ec1ab0fb5 0x14e2343c687081e) (w 0xb6c3204b3f8aa6 0x15240ff86449683 0xb6c2fb4b438ada 0x15b40ef8548968b))) (q (q (w 0x2d2624e848c968f 0x193237dc6fb06fd 0xcc1d74b4b8ed6 0x153a5a6c5470a92) (w 0x25442a74b4f8756 0x159431e49518a8e 0x2d4e4fe836c96a3 0xc7c19281411649)) (q (w 0x2d56508881a864b 0x2d5e43f8615151d 0x21c45acc50d1421 0x61427481891036) (w 0xf8c215851700da 0x12ec57c80dd02b6 0x198457d4b5b870e 0x2d7e1f18afc96bb))))) (q (q (q (q (w 0x27f25b0c38702b6 0x17fc5474b6389fe 0x14e42e2864d16cb 0xe44202858f0a32) (w 0x1d2c3cf87a10f26 0x21d432e87a50f16 0x1e7e343887916ba 0xc945b3c35910d1)) (q (w 0x12cc07a82d11036 0x14fc2aa81d70d1e 0x164c28c82110a72 0x106c1e783d70b1e) (w 0x1c8c3a587110f3e 0x1bd43c5876f0dc6 0x19743d587a50f4e 0xfe4439883710d6))) (q (q (w 0xe445508867070e 0x2d6c4378b6110da 0x21d4343887916ba 0x1c8e27488708aab) (w 0x21fa2aac3870aaa 0xe1c2aa874b89fa 0x1e962ff86508aab 0x17f420d85190ded)) (q (w 0x2a943b782850e22 0x197440d88690f4e 0x21ac1ae83550f3e 0xb2c1c38873106e) (w 0x21b41c88aa10aaa 0x2d745ad886f16c2 0xe1c391887510f2 0x146429c455596ae)))) (q (q (q (w 0x1e7e0a084d88def 0x12ea37ec6fd06fd 0x261e41c881b130e 0x261c391850d0cb9) (w 0x14e43a6876f0f4e 0x10ac28c838900a6 0x110c2c78593084e 0x21e42a9866507c6)) (q (w 0x14642fa498790ea 0x17f4160862c954b 0x253c31c4b578bea 0x1a1c4c38af8929f) (w 0x261e2aa887d070e 0x2c5643683911629 0x154c332850916c2 0x146443a887910fa))) (q (q (w 0x21bc2aa864916ae 0x15561c38723130e 0x261e17f819906d9 0x17e22aac55515f5) (w 0x73c5998afb8c32 0x17642ee85710486 0x11142c9842b1672 0x7cc2b14b3387c6)) (q (w 0x8a20f9c5390a7e 0x164419483e90486 0x19721f4c5fd0b1e 0x1d343b787a70cc6) (w 0xe441f485190a72 0x17742a88af910de 0x21b428584550bb2 0x21d434388391666)))))))) (q (q (q (q (q (q (q (w 0x2a121f4c555070e 0x1a1c1f4874d88aa 0x73a1f4c555070e 0xaf450a85d90ae2) (w 0x17e432c84050816 0xfa443f874d0c2a 0x15541c386871072 0x8a412185dc87d3)) (q (w 0x2aec19680570816 0xcb61f385931072 0x21c238cc71906fd 0xe1c2aa83e9065a) (w 0xb9458d432d8d0e 0x26440088593044e 0x20e425d8b310186 0x155630b8a8e87d3))) (q (q (w 0x844194832510d1 0x27ac1b64325850a 0x1cd639d87349323 0xf3c190899509b1) (w 0x73c4348a15026e 0xaf41938ab70ff6 0x20e432c85030662 0x5d258dc2850c2e)) (q (w 0x1e8407a812f0d3a 0xdc40d086e91036 0x1fec1338189061a 0x113c27d85dd0a2e) (w 0x198c58a886705d6 0xaec58d82db10fe 0x2a3c55b86410aa2 0xfa44378aa70c7a)))) (q (q (q (w 0x146443a868709a2 0xcb430b85f90bea 0x1a760a984e487d3 0x19723d0cb2110d1) (w 0x139c4384b019602 0xfa619683e9162b 0xcb258dc0f505a9 0x4dc3d04b338942)) (q (w 0x13ec3fd47a1825e 0x164c1e784d90f42 0x1e5c371872f064a 0x19743d587a30dea) (w 0x1a1c599832d0bf2 0x1b8e5808320864b 0xc9c3fd88690f42 0x21fc32c85030662))) (q (q (w 0xa141968687064a 0xa9a192cb330bf2 0x554114835d039a 0x13941948057018e) (w 0xc9e1f584f10b26 0xc9619683251629 0x28aa397caf91541 0x1f6c3fd87a10332)) (q (w 0x4044348a3d09f6 0x206c25d835906ba 0xc9c4388aa70a1a 0x17e414283250e5e) (w 0xcb434388391666 0xfd2192c3e910fa 0xc9e2c8858f00b6 0x1e8e43a8b3f10f1))))) (q (q (q (q (w 0x20e651e82ff1631 0xc9432f84f910fd 0xc9619683e910fa 0xcb632e8ac309ad) (w 0xe1a1f4c3910835 0x148c2c78aad080a 0x12da192c687064a 0x15942ec4a2b874e)) (q (w 0x2c0603a81769587 0x12fc3888389083d 0x28443d380dd0ede 0x1fea388c0750cba) (w 0x249a3b7c4d70f42 0xafa3d3c43108a2 0x6f429240bd817a 0x79e0db81e6857f))) (q (q (w 0x8a2292c1bd0a51 0x6e411642298372 0x8ae0dc822a845b 0xaa20f5c1b703d5) (w 0x6ec15342a98376 0x14a60dd8974854f 0x8624bac08714c5 0x14b42b042198362)) (q (w 0x184629886108ac3 0xf721efc37707bd 0x14b42b143dd86ee 0x184e29886128ac7) (w 0xa62307c5310c1d 0x6cc14a42998366 0x7660d781d8852b 0x16a22d6c52f0b59)))) (q (q (q (w 0xde423c45a98a5e 0x11d61bc847488f3 0x85a23bc37908ed 0x6bc0ed42178362) (w 0xe661ba839883b7 0x147a1cbc375072d 0x6d428e451f836a 0x14860da85208a3b)) (q (w 0xa5a499c50d1265 0x217c18042978366 0x298e1bb8ac68603 0x27da347c3790d1d) (w 0x240f049f78cc6 0x19de33b800283c3 0xa33cc6790005 0x19c4001466f8cde))) (q (q (w 0xe33980028ce3 0x702339c6a90381 0x1ab40e046a98d56 0x1ab635781c08d57) (w 0x7ea0e0c6b10381 0x1be41bf41fb8d7a 0x19763d5865c86ff 0x7ea34bc7970d2d)) (q (w 0x1cec34c41fb8f16 0x1a6e37a869a8d33 0x1c02357c78f0e79 0x1e3c35a46b18f1e) (w 0x1af63c786be8d6b 0x1aa2337c7910cdd 0x1e441bf46a98f22 0x1afe3c1873e86ff)))))) (q (q (q (q (q (w 0x1d5235cc7830d71 0x1e0c33846f58f06 0x1aae3c186aa8ce3 0x1d0237cc7830df5) (w 0x1d9c00146fb8ece 0x1ab63b386ac8007 0x19da380c7390e0d 0x1ce437e46778e72)) (q (w 0x19e637386788dfb 0x420dbc1b70021 0x6f400841c7838e 0x6e60dc8010837b) (w 0x420ddc1bb0021 0x206400841c5838a 0x1c1e42880108dcf 0x4239cc85d0021))) (q (q (w 0x2184008473b90b2 0x1cfe42a80108e7b 0x73a008c7b50021 0x340e740098012) (w 0x3e00781ce801b 0x14720e7c37b0a3d 0xdec290451d86f6 0x73e29581ce8a3f)) (q (w 0x147a28ec52b0a39 0x198c4b5451f8a56 0x1d062888b3a8a43 0x249a3aac50d15b5) (w 0x144458147678cca 0x1e2e53783248f07 0x18f443e874d0f45 0x269c53b85390aa2)))) (q (q (q (w 0x1e2c34385f70a32 0x10142c7478f90ea 0x1a1c3c785f10f23 0x1bf23c7c3250f16) (w 0x21fa3cbc4c70986 0x1eae4d487a38cc6 0x32c43683910f1e 0x2a9c437848d16c2)) (q (w 0x1e2c1c28875064a 0x1ed63d0832c8f1f 0x119440cc4ff0ff6 0x10aa428c3250f16) (w 0x110c1f1885592ea 0x142c286886d1036 0x1e2c192848910a2 0x13a4438878f0f56))) (q (q (w 0x1014537478b8f16 0x148c2c783250f1f 0xfa23c5c78b0d0e 0x274438643e987aa) (w 0x113c1f4886c90a3 0x15e42ef48598862 0x21762df824d0392 0x4dc3a34861950a)) (q (w 0x249e16f85288e8f 0x25ae3c582bf0be9 0x18d2563c3870942 0x17343278adb86c6) (w 0x251450989c30f0a 0x2b1a581cadd160e 0x6ea563c387093a 0x2af258ac00d0012))))) (q (q (q (q (w 0x67c3ed881b0282 0x206a58cc189034e 0x10ac036818116b2 0x1a94221818907ca) (w 0x2be454e80dd0186 0x10aa599c4bb1662 0x206c2218975080a 0x2064285850d10da)) (q (w 0xdb259dc0cb08ca 0x2d6e17f8b59866e 0x1e2c15f8b3b0bed 0x25ae4b58871158e) (w 0x13fc26b81370ff5 0x2da617f8ace9677 0x17da42ac8551035 0x17725b5c48d0196))) (q (q (w 0x1eac4b54b6d881e 0xe1427e8b568f57 0x7d41dd899c92d7 0x18d43198499046a) (w 0x58419185cb0b9a 0x1a14509878902be 0x1e743cd87990d36 0x4dc2a9859b0ca2)) (q (w 0x2b443fd88790682 0x21ac43984ff0816 0x21fc43b83f9106e 0x2b1c15f896a846b) (w 0xbfc1b844998f16 0x2dbe2dc8a8492d7 0x15662ac855b1339 0x1e4c4a28b33154d)))) (q (q (q (w 0x2b1c15f85fd10e2 0xd2c3284b338f16 0x17fc27f87fb1666 0x1eac24c861510fe) (w 0x2cbc3284499958e 0x25143744b2f89fe 0x206c567850d1667 0x21f41ac8355147a)) (q (w 0x21a25b8c9a910fe 0xaac2bc8b71046a 0x26a43fd862d0396 0x1e2c438838509fe) (w 0x1eac43a887d0bfe 0x8d65638a9d0312 0xaae232881910e1 0x2c822bcc6f306dd))) (q (q (w 0xaae43882ab0a1a 0x1434436848910a9 0x264c59d850b154e 0xaac4348b2f0f26) (w 0x119443884050816 0xc642c242ab90fe 0x8d430a82aa9033 0x1eac24c85ff158e)) (q (w 0x21e42dc874c846b 0x21f432f866510fe 0x18543d142ab958e 0x19dc36542ab8556) (w 0x1eac15582348933 0xaae19c8320846b 0x1b2e31b89bb095d 0xcdc3a6c12d0641))))))) (q (q (q (q (q (q (w 0x21561f08afc8f57 0x8d656384e90469 0x26ee22a8b5d10f1 0x1d02563c6d505a9) (w 0x12745564b21825e 0x17dc24f85fc955b 0x1cd43d084d8965f 0x173a59dc3d512ba)) (q (w 0x25143b48b7184e2 0x114443c87b70b36 0x10c459d886d089e 0x5dc40d4b7390ee) (w 0x10ac1ac806d16eb 0x13643a383cf10d2 0x2c1c34187350db6 0xfda5bbc7a112ba))) (q (q (w 0x10b42138b7980aa 0x2cec5bb886c96f7 0x21fc5b985170312 0x17e4142887710e2) (w 0x2a9c515886c96e7 0x1fec5b98b778a16 0x13ec24e84a110e2 0x16fa5b9c4e709f2)) (q (w 0x2df62ec85df049a 0x21e45698a5315b9 0x1e2c5b94b7f90ee 0x19ea5b9c387046a) (w 0x27f41b74b818692 0x185c5a84b83923e 0x2e1e23e8a2a970b 0x2e263ed84c915c5)))) (q (q (q (w 0x173a552c4651549 0x247c3cd84371426 0x2d8c0d186530f6e 0x194a5b1ca9d0c92) (w 0x264c3c98b8b8696 0x166c5b1881b15ca 0x1cda5b1c4ff0ff6 0x1e8426c89fd0af2)) (q (w 0x2d8c43c85dd04ce 0x103c27f840b0ff6 0x2a740c483d50c92 0x15e63c5887716e6) (w 0x1e8440d86a702ed 0x10ac3fd806d030a 0x2a740c4840509fe 0x2ccc1b84b638886))) (q (q (w 0x2e3e58f836e971b 0x2dcc2bc8b6310d9 0x2d8e31685f88af3 0x193a5c8c5190bf9) (w 0x2aa45c64b938ed6 0xdc449d8638972b 0x17742ec82670aa2 0x2e6633c871c972f)) (q (w 0x3400780090d49 0x2e7623285f89737 0x7442a64b9f850a 0xbf414b4ba18aa2) (w 0x2dcc2bc874a9747 0x1d2e0978abc8af3 0x21e43cac59b0f29 0x15945684ba590ee))))) (q (q (q (q (w 0x2dcc2bc8722974f 0x41c24484c08af3 0x110c1d3842d12ea 0x142c286886d1036) (w 0x15e42748871154e 0x21f2260c23516e6 0x198432f8879170a 0x13041c384f910fe)) (q (w 0x2e9c43e4579846a 0x2d7443f88790cbe 0x26ec11a878b1352 0x1ed211ac4c10af2) (w 0x1cbc4a244c188da 0x1e4c3cd8a130f4e 0x127427d89fd0ca2 0x21fc11a887b0c02))) (q (q (w 0x21d443c838709f2 0x1cc1ca841e8af3 0x1c8e2398a6280e7 0x11b442c885109a9) (w 0x113c43683d50a16 0x1e2e1c4841a8e5f 0x27f43cdcb0b0ca1 0x113c436850b0f4f)) (q (w 0x139c43884fb0af2 0x8d443d887d0c02 0x15e61c384f910fe 0x216630084fb0f4d) (w 0x13e443f823510f6 0x1bcc5a949bb870e 0x145c31a81890f1a 0x4343ed886705ee)))) (q (q (q (w 0x143425d881b0202 0x127427d89bb154e 0x21ec30084e710e2 0xe1c27c887f046a) (w 0x26ee43a88790aa6 0x135a5a9c6f306d9 0x274c2574b5d9332 0x11b426480e709ae)) (q (w 0x2ea63d084d696e7 0x21bc25d883906d9 0x1bcc4c98ba908da 0x27f4328879d0f26) (w 0x8d443d8601093a 0x13ec3fd85170312 0x139c43884f910fe 0x2ea62bc838710fa))) (q (q (w 0x2eae32686d1159d 0x2a143ed859905fe 0x145c40d81890342 0x15e44dd8ba90a1a) (w 0x139c43884fb0ff6 0x8d443d887d0c02 0x15e61c384f910fe 0x21f24ddc7a710fd)) (q (w 0x21fc11a887b10b2 0x21c242cc38709f2 0x16641934b7796ee 0x1b2e07486ca9753) (w 0x12742bc8b7710b1 0x1cb22bcc38709ce 0x1fea396c59b07aa 0x179c33e48598982)))))) (q (q (q (q (q (w 0x219c59689bb160e 0x12ec06e87a105c6 0xbac3fd885910de 0x128424e84f90c82) (w 0xe1c273887109f6 0x19f62bc823510f6 0x139c33e8b77151d 0x15e41c384a1093a)) (q (w 0x21bc397887690b3 0x113c58e8af9064e 0x139c438849d10f6 0x8d45a8852710ea) (w 0x1d3a397c3870942 0xe4429c84d50e6a 0x2ccc1b649bb87aa 0x2eb62cc85dc96ef))) (q (q (w 0x12ec40d872f0505 0x216433e8aa70a1a 0x139c438849d0af2 0x2d743284283870e) (w 0xdca2bcc341026e 0x10b21b9c79d0de6 0x19f602a80050766 0x216657e872f87ee)) (q (w 0x19443a385e709ad 0x2ebe496836c96bb 0x206c3ed812f16e5 0x163a5b9c1a30356) (w 0x26343284bb18b32 0x2ece300898d8696 0x17023c5c78b096d 0x2ede2cb8bb5848e)))) (q (q (q (w 0x6a448f4bb98b1e 0x1bcc5b487da9777 0x194448f879d0356 0x624300834b1766) (w 0x2ef606e84be96d3 0x1b2a5dfc19d06e1 0x64457f46cb85ee 0x1d625e0c4c901ce)) (q (w 0x25244334bc38cf2 0x2f162d783269293 0x2f1e2d486fd0ec5 0x15825e4c07502f1) (w 0x1a922b0c6a90ea6 0x1d4e25d8b310182 0x2c025e0c0751781 0xcdc5bb4bcb8d4e))) (q (q (w 0x169c2d2899c979b 0x2ee61f58bb8979f 0x19025e8c4650975 0x4dc5ae4bd38bfe) (w 0x2f5634085d096bb 0xe4429c4bd786e2 0x2f565ea836e97b3 0xa0a5edc12f09ad)) (q (w 0x99c5d94bdd953a 0x21e40c485dd17bf 0x102c3fd887f16d2 0xa0c20784ff1352) (w 0x1f6a5f0c23510f6 0x6240d3891f12d6 0x1edc5e087da92d7 0xcb25e0c1a9034e))))) (q (q (q (q (w 0x2f8443e4be3825e 0x6a44b54bdd97ba 0x2bbe57784d492d7 0x12da5f0c5510bb1) (w 0x13545f2c38908ca 0x2fa63c8832697cf 0x11da5f3cbe70835 0xf5456244778e32)) (q (w 0x21a414788668e33 0x40425d4ac586ba 0x140c282838697d7 0x2fb623284d48a0b) (w 0x2fbe2c783cf09a9 0x2fc6192852308ca 0x19325f9c9c30c99 0x3142474bf58b36))) (q (q (w 0xe845fbc4bf096e 0xe0c193852717f3 0xe842b3854697f7 0x29762a88a5c97fb) (w 0x12ea5fcc38317f1 0x60c25d4bff81ba 0x300e1d085469803 0x12fa602c105097d)) (q (w 0xe041934c078742 0x2ff62918bfc9813 0x302e1e183c10bb1 0x30362ee83c70bb5) (w 0xdc2607c101097d 0x30245f84c1184ce 0x2d5a5f8c4d10a46 0x148c2c74c098a46)))) (q (q (q (w 0x18e415b86109827 0x186c23e85f4982b 0x305660a8632982f 0x17d260cc61d0bed) (w 0xf9c2c74c1b88ca 0x11c1ef4c1d8b62 0x2921efc41f0836 0xe2425f44098812)) (q (w 0x1d82610c539183f 0x150425b46f58dea 0x308e1d084b68ec3 0x309660483830649) (w 0x29ca613c60117e9 0xe042e0414b8296 0x304c2cb8687048e 0xf0c2a44c298a46))) (q (q (w 0x2f8429c4c2b8a9e 0x304c202832697c3 0xeb425f4c2d8a46 0x30c61d18386985f) (w 0x30ce2d78c0b096d 0x196261ac5f1064d 0x1ba41b84c378be2 0x30de61b83269873)) (q (w 0x13b43fd83410f35 0x21fc43d887d0c02 0x67c5e0881a9877 0x135c18b86509783) (w 0xc444e889c30bda 0x21c423689a7160e 0x21ec300886f1876 0x30ee434887d10fe))))))))) (q (q (q (q (q (q (q (q (w 0x30f613782fd0a41 0x99c28b818906dd 0x16641c18a99181a 0x2c1c37989c30ca6) (w 0x1fec1a082350cba 0x21a443f8c3b09da 0x21d41c88b16987f 0x182c61e8bce9883)) (q (w 0x270c32986510c1a 0x21e432e8b070de6 0x13b43fd8341187e 0x21f441b886b10e6) (w 0x8d41da886910fe 0xce44984c3f9876 0x2f065e085169887 0x19744ac8b190a2d))) (q (q (w 0xe04434886f0a0e 0xe0c54c8c3f10e2 0x2fb258ccc3b046a 0x30a46128bed879e) (w 0x8bc0f7867a984b 0x16642e0833d0b9a 0x147c29e8745064e 0x31041c885530a32)) (q (w 0x21cc2be8c2510ea 0x21fc43e8413106e 0xe042f1886910de 0x30fc4388c3b046a) (w 0x270c4e889a714ee 0x21e456e8a13160e 0x206426c433d9632 0x21dc5d283d50b36)))) (q (q (q (w 0x21c4434887f067a 0x2c1c3ae89d1187e 0x123219ecb1910f2 0x178240cc3f50016) (w 0x28f456745e18b32 0x1bcc28b818906aa 0x1e9e27687a6947b 0x21f443d8b198c02)) (q (w 0x2f042834c3b90fe 0x21bc61d887108da 0x116c1c0887d10f6 0x298a5e0cbdd0706) (w 0xe442564c3f81e6 0x1fec51e865c9883 0xcf443f887d09da 0x28f65e0823508b6))) (q (q (w 0x2f04622c98b0469 0x1d40748a10988f 0x67c3db87db1036 0x62428381a9034e) (w 0x21bc1aa8867188e 0x8d41c18381067a 0x284219eca3d1782 0x4ec61f4a3d81ce)) (q (w 0x2f0626b84b309aa 0x21ec58ccb1910fd 0x19345d48876988f 0x11b42f48519184e) (w 0x2f741c08c4710e2 0x269c188886f0826 0xcf443c8b071386 0x21f443f887b0c02))))) (q (q (q (q (w 0x1fec4fe89869753 0x1fec0cd8b82930f 0x145c22e8b838f6e 0xcf443c865d0de6) (w 0x311e2768ba9046a 0x311c5c189871679 0x1974379887d09da 0x21da4c3c33d10f2)) (q (w 0x173c6128b3d8b36 0x11743b3891f10ea 0x21fc43e85170862 0x2b745098b0713a2) (w 0x21d25c1c23510f2 0xcf45c14c25927e 0x25ac4c388711752 0x1bcc43e89870a0e))) (q (q (w 0xe0419e88790cba 0xcf65d482350706 0x21d42e7893f1679 0xf1c1e08767123e) (w 0x25ae11a843108ba 0x2f3c17e826f06d5 0x194c328860d0c16 0xe446128876930f)) (q (w 0x1d420e841f07aa 0x11741e383c10f6e 0x137c6044b3d8862 0x16942e54b839852) (w 0xf045fb4ba98866 0x262c5ee4c478706 0x99c2a885e09893 0x270c1b886350c9a)))) (q (q (q (w 0x269c58386f30f12 0x69c3ed82ff0cba 0x2f741c083830a0e 0x180462481890a2a) (w 0x178643e887f10f6 0x166427f8bfb0505 0x1944326887713fa 0x21e458389c3184e)) (q (w 0x21ec3008c3b0bc2 0xcf443f887d0826 0x145c3b6896a8bc3 0x21fc43e898b10f2) (w 0x2b3a3b6c5e1046a 0x1fec41c896b9666 0x21f424284ed0976 0x62419e85e110fe))) (q (q (w 0x25241b6433d8eda 0x197450886f301ca 0x159c5be483985fe 0x3745e849498702) (w 0x206c03a883897bb 0x69c0cf87b70fb6 0x21f419e85070352 0x8d41c1838110fe)) (q (w 0xcf63b681890bc2 0x145a2f0c4650bd9 0x374508476d988e 0x13043b6886e9073) (w 0x140427587fb10e2 0x130643d833d1352 0x149a388c7111035 0x16bc4bd83270ace)))))) (q (q (q (q (q (w 0x140459d87fa8edb 0x2fee19e84eb10e2 0xdc440d82ff1645 0x2dcc236891f17c6) (w 0x21f432e86f30312 0x11cc0718a629647 0x135c26c817508d6 0x6ac40d87db025e)) (q (w 0x62441b88730346 0x10dc13885d096e7 0x154c5b987b71877 0x2c8c4378bf910ea) (w 0x2b7434187351426 0x21dc3b6887912ba 0xed43fd887117f6 0x13f428084eb0a2a))) (q (q (w 0xcf420984c11352 0x3114260c87d10f6 0x24fc3b388749647 0x11741e08b3b10ee) (w 0x21f428b8431078e 0x13ac43885010ff6 0x284c19e84c1046a 0x1d9e591887915ba)) (q (w 0x1842591cb3d0469 0x21dc3bf871908ce 0x9a415c897b0d5a 0xdb42a881f714d2) (w 0xbfc4a3863906e2 0x68c3ed87b70992 0x192441b88730342 0x269c3c481890bc6)))) (q (q (q (w 0x145443e865d0de6 0xcf427588710982 0x30fc26c4b3b8ece 0x4bc233846f1626) (w 0x274459d881b17c6 0xed441b8873160e 0x21c428087fb0312 0x130411a876709d6)) (q (w 0xcdc5b344c1867a 0x6843ed82ff06da 0x14043fd818910fa 0xcf43b3865d0de6) (w 0x2c4c5ee84d69677 0x274459d881b025e 0x14043fd8189160e 0xcf43b384eb10e2))) (q (q (w 0x2a1a19ec4c110de 0xc7a260c56f0706 0x166414785910422 0xd7454a886910ce) (w 0x1b6c40d8b2506b2 0x13c41c34767960e 0x15ac54344f589ea 0x165c2078bb4952b)) (q (w 0x1b0410c4b3b8b1e 0x80c3224b3d8d56 0x2ed601981e696cf 0x151a562c3591589) (w 0x2d0c5dac549176a 0x26462ff899097f7 0x2d0c32282e11769 0x3b425942e18a92))))) (q (q (q (q (w 0x16c42c74c3f88e2 0x31262b78386988b 0x300a625c56b0a8d 0x12845434c038ad6) (w 0x313e2b28b51189b 0x1942628c5b10bb1 0x1e2a4c8c3391322 0x19023c5c3cf09be)) (q (w 0x80c5cd4c538c56 0x315e2da838698ab 0xdba62cc33906d9 0xa141744c5b8672) (w 0x317e03480a698bb 0x15442b785cb10f1 0x1d40348b0898c3 0x5e410f822700da))) (q (q (w 0x174406e859504ce 0x318443c84bf0b32 0x15bc1e183cb078e 0x2a1a2cac33d0aa2) (w 0x21fa584c383078e 0x2a5443d85270ece 0x21c427384e90506 0x17243294767867a)) (q (w 0x25143c9834b13ee 0x19e438445c98312 0x107c1ef807700f2 0x21a24fbc391187e) (w 0x1e2c06e859515d6 0x17244fb886f097e 0xf0c43c81891752 0x2a1c26085170aa2)))) (q (q (q (w 0x21fc41b886b1612 0x1da429384ed0ff6 0x1c9c3898683128a 0x2a5443a887b12ba) (w 0x21c427384e90506 0x16563b3857d067a 0x1af633986bd042d 0x31823b3c551150d)) (q (w 0x145c43c85c90b36 0x21dc5848a870982 0x1da427687fb10fe 0x139c2748283128a) (w 0x16562ca833d10e2 0x17264d383110bd1 0x165643884eb0b29 0x151a4fbc0750de1))) (q (q (w 0x2b142f74c618aa2 0x2b162be85330a3a 0x18f2631c3cf1761 0x2d9c2ed4c658c42) (w 0x2fa25b3c5af0ae2 0x90c13e4be98b5e 0x257439a8bee98cf 0x16c454385650a4e)) (q (w 0xcf42608283070a 0x2fbe2ca887b08da 0x31a61c183850505 0x1bf440d87431589) (w 0x21cc21a84151782 0x11b426a883710d6 0x12cc00b841e882b 0x19cc5e7866b0716))))))) (q (q (q (q (q (q (w 0x17442e5826f04d6 0x181c30480b7082a 0x163c28c85e90bde 0x2ea441b886b10e6) (w 0x13541e784d70096 0x2a54141840f08da 0x1c9c4d383110e6a 0x25143b4895d0e26)) (q (w 0x21e46348a870aa2 0x165419e887f17de 0x10d4531438b90f6 0x2ec432685cb0c0e) (w 0x12cc29e80b1003a 0xe2c43a85270722 0x29dc26b84d5079e 0x1da43c987270e6a))) (q (q (w 0x15444a2895d134e 0x21cc5f78a8710f2 0x21fc634833d106e 0xe2e2ca887b08da) (w 0x101420ac5270b1d 0xf0c14185650b62 0x2ec62a0858e958b 0xf0c141840f080a)) (q (w 0x2a1c2ca84d117ee 0xcf41c5886f18d2 0x15dc0e5862a9783 0x2b145e08bef951e) (w 0x21bc5438bf70786 0xcf42ca84d10716 0x14043b7438b98d2 0x16544ae873508da)))) (q (q (q (w 0x26a23b7c38b10f6 0x2fdc1c58ac58786 0x21bc634859509a2 0x2a644bd4bc18ede) (w 0x1fec5b98af098d7 0x311c28b85010312 0x1a0c39a89a9076a 0x13444a2895d0dd2)) (q (w 0x1914175887b0b2a 0x21e419e876f10de 0x31a41c58bc118d6 0x1c642f2864c8717) (w 0x21ec4a28b7f0f26 0x21e42cd859507aa 0x2a1c2b2838b10ee 0x179643f8c69067a))) (q (q (w 0xe241c88bf710dd 0x16042cc8be10edf 0x2dfc53b875d1532 0x21d428d89a7160e) (w 0x21ec268887f0bca 0x16541c5887707aa 0x15ac4d485e598d2 0xe2c29282e1067a)) (q (w 0x1bd42d642e1867a 0xffc2e2823703e6 0x14e42c08587077a 0x1c4c53b875d0836) (w 0x1dbc4ae89a7160e 0x192417088750a36 0x21dc1ea8c690bca 0xcf431788730716))))) (q (q (q (q (w 0xb8643d859509a2 0x31021c5c46b0e45 0x2a64628459588da 0x16563d485948bcb) (w 0x12da37ac4310bb9 0x1942192c3250786 0x122c2fe4723943a 0xb6c19582a68edf)) (q (w 0x5d23d4c2bb018e 0x102c1c34a1d81ca 0x186414e85f895e3 0xafc60d871896e7) (w 0x119457c4b7f90ee 0xe241c88c249783 0x69403280a297c3 0x247c5cd89fd006e))) (q (q (w 0x3152051c2670616 0x247e2ec85df0b66 0x141a60dc5bb0cb1 0x17d25ddc5171776) (w 0x2eec2e84b6b96d6 0x31a426889450ed2 0x8d41e385510702 0x25ac3fd4bbb85c2)) (q (w 0x145c0c484ed12d7 0xf1c43f8bbb10e2 0xb8411a864105d6 0x6a42834c25867a) (w 0x6a44b54c418a2e 0x10dc3db85170312 0x21fc32082eb184a 0xcf41708235078e)))) (q (q (q (w 0x104c61a84b692d7 0x31043db4c258702 0x31a42688bbb086e 0xb8411a83c70702) (w 0x2eec3d388709777 0x1e9e43f896b0bfe 0x8d24b5c5231805 0x1e4c3268599184a)) (q (w 0x2eee17085ff128a 0x1edc0c4819f0e21 0xf0462085170a0e 0x21dc1c08c691776) (w 0x25143c9864d0b36 0x8d43d3863d0bfe 0x1c4643f833d05c2 0x1d0c25980e10ced))) (q (q (w 0x6428f87db0d1e 0x174429e85390146 0xed441b886b10e6 0x6241b840a380da) (w 0x145c5918b2481c3 0xf5c05185c701c2 0x21bc5f0841b083e 0x21dc5f888750e22)) (q (w 0x19442cc85a50b36 0x1c9c39a8a770c9a 0x1ba43b487930e26 0x21c44a2895d134e) (w 0x17fc43f85e30826 0x1914175863d0c32 0xcf417082350f4e 0x3864fe87228147)))))) (q (q (q (q (q (w 0x54c3fd834110d1 0x1e2c27284ed0ea6 0x3bc5964711890a 0x1aac0ec8679055e) (w 0x14e429f85570032 0x1afc35c88750a3e 0x11c38287091852 0x106c20f83df079e)) (q (w 0x21dc388886f17c2 0x19442d285a70b36 0x1e4c3898a770c9a 0x13444a2895d134e) (w 0x20dc43588730146 0x17fc2e1887f0bc6 0x1e9c32282eb0c7a 0x382051c33d05c2))) (q (q (w 0x1edc28b81890352 0x21fc0518431086e 0x1914175863d0bfe 0x2df2051c33d0f4e) (w 0x18f43228619123e 0x28c43c8a990ade 0xb8411a838118d2 0x11943da40a3867a)) (q (w 0x21c428087fb064a 0xb8430a863d09d6 0x19ca070c0a3067a 0xd0c0f7851f0d5e) (w 0xdc429e8539068e 0x269c3748a7706da 0x3844378391128a 0x15442f1883710e6)))) (q (q (q (w 0x15ac43a864105d6 0x14043fd85170312 0x8d430a863d078e 0x15f4051833d05c2) (w 0x15ac275887116fe 0x8d405186150c7a 0x2d72051c33d05c2 0xe9c2a340e18682)) (q (w 0x1b44ba8b7485c3 0xcf61f18386864b 0x14e22abc2470451 0x26941c488750a36) (w 0x189432046b9884e 0x9cc35486c48d7f 0xea44a984be84e7 0xe0c3108a8e8d8b))) (q (q (w 0x127e24f83868e13 0x1a96040807f0d49 0x19ea388cc4d0c79 0x12841c3475384de) (w 0x190e17586428f17 0x2e3a3d3c3eb1675 0x9c09147b593fa 0x2fda3dbc3b30062)) (q (w 0x10aa41bc3830736 0xe74213405380a6 0x254e1f18c4490e7 0x1c0a4bac6010ca1) (w 0x9ac3a94b2386fe 0x156c0ea853a8ea7 0x2d7607a8178964b 0x18f25bfc2ad052d))))) (q (q (q (q (w 0x2f4426b4bbb8a82 0x2fc61e1842697c3 0x29fa612c3ef0855 0x185c2fa4a7f8912) (w 0x122c0a884e49853 0x24de1f18936986b 0x2df251fc445147d 0x31061c3844b0ade)) (q (w 0x12ea622c44b1505 0xe045af4c4d8912 0x191430c891e96bf 0x30c294491f8c7a) (w 0x315610185de98a3 0x10b2636c2bf1559 0x2de61d389a516f2 0x2dea637c0f51265))) (q (q (w 0x31ce1c08c718736 0x2176542840710b9 0x303263ac5ff0bf1 0x1b2414a4c778b5e) (w 0x31ee2a88b7c98f3 0x294263ec3bd0a71 0x8542c34c7f851e 0x12fc0628a2a9903)) (q (w 0xc2c3224c83874e 0xe746254c858ada 0x5dc0a6881a9897 0xc960368127064a) (w 0x10b2643c30706c1 0x11b42564c89873e 0x32360ad85169917 0x323e051886d18d2)))) (q (q (q (w 0x122425b4c918352 0x11b457f4c938736 0x274c2594aff81ce 0x29a45ca4c9589aa) (w 0x162c4b3832e972b 0x2e545be85d907de 0x3254236887b06aa 0x21bc073875510d2)) (q (w 0xe241cd83c3073e 0x56c215842d079e 0xa0c051886d18d2 0x28f443748698fb6) (w 0xe6c36289ee947b 0x1f6c434806d147a 0x5940cf81a71036 0x21c4647818902c6))) (q (q (w 0x56c27f84ed0506 0x3244051886d18d2 0x1ae43b3887c82c7 0x270c2c78877184e) (w 0x21e44d38b0714ee 0x178c293840f10fe 0x58c2838405134a 0x28c4368c6902b6)) (q (w 0x26942f1841482cb 0x28c4368c6902b6 0x21dc57086b8882b 0x5942ec8551082a) (w 0x58c2838405081e 0x28c4368c6902b6 0x10564ca832282cb 0x2da443e8bb1150d)))))))) (q (q (q (q (q (q (q (w 0x103c2f18879174a 0x10141c08afd084e 0x21b4634815b0a0e 0x21fc64789fd0146) (w 0x1ae60b181650ff6 0x313c2ee8bdf10f9 0x10140b28afd0d72 0x6242838381081e)) (q (w 0x21b4634815b191e 0x178c0b187fb0146 0x2c6443e416590fe 0x1d9e26f84b68d73) (w 0x56c434c39b084e 0xa0c051886d18d2 0xd2c5d249fd89d2 0x1fec29387a7147b))) (q (q (w 0x28c43685e302c6 0x1ae2570c87f02ca 0xa0c2f18ae1152a 0x1ae60b28c6909d2) (w 0x1b406e818116a9 0xe6c21684270972 0x28c4368c6902b6 0x12e627482830312)) (q (w 0x2e2254ac5e30981 0x1e640d086f30f12 0x27c32689350f3a 0x149c2ef85990b2e) (w 0x10ac1ce83c31816 0x56c1f58b39084e 0x18040c485e318d2 0x17a42538632926b)))) (q (q (q (w 0x29dc18887890a72 0x21d42a8851b134e 0x24d443b894915a2 0x21bc54a887d0c02) (w 0x13a414186b90972 0x31a40ad81650a2e 0x59643f80a310da 0xe040b18c690a0d)) (q (w 0x12e60b2887b046a 0xc9427246b993fa 0x197431e89590be2 0x2ee4213842b0786) (w 0x145c0c4838107d6 0x8d425c8c6902b6 0x59443d80a310da 0x58c3fd887f147a))) (q (q (w 0x14645598b16864b 0x8d41c08b831772 0x31a40b2887b0972 0x1ae443780a310da) (w 0x21fc51e832510fa 0x3102192c1630ff6 0x1ae61c0856f123e 0x177c2cc82670f69)) (q (w 0x56c21383c31816 0x1ed60c4887f18d2 0x137c4a482bf16ad 0xc9435c87b507d6) (w 0x21ec25c823502c6 0x31a40ad851702ca 0x12da0b1c0a310da 0x18f20b2c4850736))))) (q (q (q (q (w 0x12e62ec83258caa 0x2dd235cc9a90ade 0xf3c215806d030a 0x145c0c487a109b2) (w 0x31a40ad85010ff6 0x1cd40b180a310da 0x21c432e895d12b2 0x1902051c16309d6)) (q (w 0x188c32341638c46 0x102c3c586588f43 0x1e8e3d180a28f6b 0x21d6051866910f1) (w 0x28c35c866710f9 0x21d44e788750f46 0x1a1419140a38f46 0x21d62738a988f47))) (q (q (w 0x21de306860b179d 0x254243cc13709ad 0x7342e0491f8a46 0x3140db49358c5a) (w 0xbfc44a49fd805e 0x2ace2918596947b 0x194a570cb330a41 0xea425f4b178682)) (q (w 0x15742af8bce9633 0x1a063408a749667 0x2d5609c813d0cf1 0x2da617d834506d9) (w 0xd141b682b70ca1 0x4ec09f867696eb 0x13fc27d83869707 0xccc17c836c9713)))) (q (q (q (w 0x3c006883c972b 0x24e649c879c974b 0x17e25d8c25b0a99 0x9742ee40c7818e) (w 0x2e960048ba497bf 0x10ba647c35f10cd 0x11b44ea4c918112 0x323c40e49d59916)) (q (w 0x194c519836e992f 0x32660ee85489467 0x10b237ac5990de9 0x100c1fb4c9b811e) (w 0x13744e984ac993b 0x164420383f493a7 0x81456a4c9f8b2e 0x7aa56ac0a50152))) (q (q (w 0x148c5db41eb8402 0x259c3b74bb79826 0x18642fb476f907a 0x2a945694ca1853a) (w 0x328e12485dc954b 0x3296097850d02ed 0x329e1d480810859 0x2a1a654c28f0bd5)) (q (w 0x1aac3824bef97de 0x173e2cc85ce9957 0x32b62f486cf05ad 0x32be25b89fd097d) (w 0x32c60e48275141d 0xcdc32d82f114a1 0x2ae61788ab894a3 0x6ea659c9b506e1)))))) (q (q (q (q (q (w 0x12745784cb58186 0xb041534af189ca 0x10b265bc5fd0bea 0x26d41b64c9d993a) (w 0x32e624285fc936b 0x12142fa82c10bf9 0x32ec15385fc9977 0x196c55c4cbb890a)) (q (w 0x9c43408c5a9573 0x196c51c89b48d03 0x32f60858b18936b 0x32ca62fc1cd18bd) (w 0x8040f34cb385e2 0xdba65fc5470a9e 0x482660c3370336 0x67449e4cc381aa))) (q (q (w 0x165c2ab858e998b 0x331e1d3854e8aaf 0x10bc21583c115e1 0x332e1d083869993) (w 0x17b2666c51b0bd1 0x16642c94ccf851e 0x17fc5c985cc99a3 0x2e4e32286410aa2)) (q (w 0x2c8e1ba8b23072d 0xb4a2f6c7730bd9 0xe9c25f4cd3851e 0xdec2958a2e99ab) (w 0x336619c884099af 0xc3266dc3c3097d 0x33763208ab70586 0xae015802d0a9d)))) (q (q (q (w 0x337e1c0896f18e1 0x193a668c21119a1 0xe7c52b4a25944a 0x2df41e1842c94af) (w 0x15942a44ce18896 0x196c0748cb299c7 0x13ec0ad4ce5833a 0x10f2674c51719cf)) (q (w 0x23c21bfc37f0e2a 0x26a221ec8ed0c02 0xa3c5284715873a 0x33ae28d88e894a3) (w 0xeca533c65b14cd 0x12843204ced8786 0xdc449d8a4a99df 0x24ee32d82ff0992))) (q (q (w 0x2a9e4c7835f154d 0x34609980d102bd 0x1762099c51b0bd5 0xd3c32c4cf18ade) (w 0x14a415d8b150b6e 0x17d40658641156e 0x165a679c6150bee 0x28a67ac591080e)) (q (w 0x10dc2e84cf793e2 0x12be07a84ae99f3 0x226c411812d1005 0x20bc096880e99f7) (w 0x16cc2c84cfd914e 0x16441ab868699ff 0xaec58a8529043e 0x17d40658ab70c82))))) (q (q (q (q (w 0x3d456646878bee 0xd641ab8cf6959b 0x32c2948b6b1772 0x2452680c5f70bea) (w 0x46c28b4d038cd2 0x34041e38cdb061a 0x33cc67a86870706 0x2c54294821f19fe)) (q (w 0x18f455b86410576 0x1a1e2fb85f50196 0x296619c8a590cb9 0x340610b86770d85) (w 0x341600680090e71 0x3c00680091081 0x342624e848e9a0f 0x3437344e189c2))) (q (q (w 0x29aa685c00f0012 0xdce1a5819b06e6 0x16fa512ca250c69 0x16fe2ed85df081a) (w 0x153a686c03b023d 0x148c2a44d0f8a46 0x18a625086289a23 0x1642658c5bb1961)) (q (w 0x177a689c21d0b6e 0x16bc2ed4d159532 0x34661ea841a9a2f 0xc3268dc3d50839) (w 0x11fc1c34d1d956e 0x297e52f88ce88ff 0x347e3e886010f99 0x1962690ca9d0a0d)))) (q (q (q (w 0x146c4464d238c2a 0xf5c1e8868e9a4b 0x16f620785bc9a4f 0x165a64fc223193d) (w 0x17fc5ce4d298446 0xe041c18506973b 0x16f62de86589a57 0x34b625d8b310221)) (q (w 0x115e22b845d070d 0x33fa697c2471a15 0x19843264d31843a 0x34d62a985cc9a67) (w 0x47a2f9c5f30a4d 0x2a644a44d37806e 0x15942ed49498706 0x328e2dd8ca29a73))) (q (q (w 0x191a69dc6230c79 0x17642ef86550406 0x170c32489d90ae2 0x31562b88c5493b3) (w 0x34ea69ec5af0cb1 0x27664ec8d0b13ba 0xe1a69dc3d509b1 0x1c1d84d3f88be)) (q (w 0x2b7a1d8c48f17ee 0x17da56fc6610b36 0x35062c486871682 0x2d162918b450d0d) (w 0x774153800b0aad 0x2c9c6858d4383be 0x148c2fa85fd0c32 0x342c0ee881a9a8b))))))) (q (q (q (q (q (q (w 0x35265a18d0a9a8f 0x352e1f1840f1825 0x165c6a6c2251035 0x15a46a185489a9f) (w 0x2edc1238b271a16 0x350e2918c130b2e 0x352c6a8caad070d 0xeba6a5c523073a)) (q (w 0x7746158d538976 0x352c2918d0b0452 0xf0c6a94d5580b6 0x35540e4821d176a) (w 0x32c14f82a30186 0x354e6a58523000e 0x35560e4835b0451 0x355e6a5858b1859))) (q (q (w 0x3566685821d1035 0x17d430f82a71aaa 0x355c1f383870902 0x148c6a986e7074a) (w 0x12326a9c32900b6 0x1b9a6aac3af000e 0x35526abc3ad0912 0x1b9a6adc38707ce)) (q (w 0xe041d283270916 0x17f45978d571ab6 0x148c2c5805b1aa6 0xfc43734d539a96) (w 0x206640c8d5d8916 0x2d5c16085b71a8d 0x30ac40c85f50bfa 0x352c1c183a1074a)))) (q (q (q (w 0x148c6a98cf50b22 0x148c67a8d509a8f 0x350a6a3cd531a8e 0x11f460b85f50c3e) (w 0x350e2918385165e 0x353e2918d471a9d 0x355c6a18c5716ad 0x351c6098523075a)) (q (w 0x35542da8b5698af 0x2ab26a1c523070e 0x315c6a18d518a46 0x351c6098d4b1a9e) (w 0x187c30d81e09a87 0x7861c284810bea 0x1c1426184c70df1 0x1c2c38f83df095a))) (q (q (w 0x1ec421b85cb0ed2 0x19941038465014e 0x16d4417857b16ae 0xfe460e8411081a) (w 0xac01381e1070e 0x26c45a683af0aa2 0x15f44148821104a 0x20cc6a588230712)) (q (w 0x165c60982470b32 0x350c26885231a8e 0x29cc02b8c568057 0x351c2cb8d430056) (w 0x19545ab402b8a46 0x1b2a0f0c48b0bea 0x2fc09187d50992 0xa942fe846513fa))))) (q (q (q (q (w 0x77c0ee881d0aae 0x20bc685866503fe 0x304c12385af0c3a 0x7762ff85230b2e) (w 0x20740f183550aad 0x48c3ea84c90d96 0x197c23289fd017e 0x77441a8b5712da)) (q (w 0x1b9c0f08b6b0bfe 0x30ac41289b11a9e 0xe0c1d083a5078a 0x20cc6a38c130056) (w 0x3522015cd4b0a46 0x20646098597048e 0x352c2918381074a 0x2fe01586190c2e))) (q (q (w 0x33d4609856d1a5d 0x2fc1c38d5b169a 0x185c6a585231aae 0x351205fc02b0c32) (w 0x342c2b685490066 0xac2918c13048e 0xcc15186e683bb 0x7720f0c549176a)) (q (w 0x185c1c38cf5080a 0x776291802b0c32 0x25142cc87930c99 0x87441785910cc2) (w 0x148c0e481e11a62 0x15ac1d089b11a92 0x186405f85fd03ba 0xac6a585230bfe)))) (q (q (q (w 0xa6c34340bf906a 0x78629181dd8bee 0x17dc0658b41054d 0x1a1a1d2c5230bea) (w 0x17dc0f083a50542 0x2fe0158523017e 0x342c2db89771399 0x33cc2fb829b168e)) (q (w 0x165a0f0c5230c2a 0x2fc11085911a82 0xe96291802b03c2 0xe1c61581e31035) (w 0x88467a83a50c2e 0x2fc14d8b471a16 0xe96291802b03c2 0x15ac1d7c35717f5))) (q (q (w 0xa9c5938cf5070e 0x1429186170c32 0xac0f080bf0016 0x148c1d28687074a) (w 0xe8440c43a58056 0x352c2cb8cf5070e 0xac0f080bf000a 0x148c1d28b2f0bfa)) (q (w 0xac0f080bf1a9a 0x16c42b383868057 0x15ec1c08bb6817f 0x18641d2c61d017e) (w 0x342c14d85f7165e 0x8941108c13197e 0x153c100800500b6 0xa6e015893f0a46)))))) (q (q (q (q (w 0x8a406581e50dcd 0x186465085f50bee 0x1b9c0f28228881b 0x17d42fb80cb053a) (w 0xa7430f83a4853b 0x91c2c58d0b081a 0x24fc291854f0402 0x8a21d2c29b0056)) (q (w 0x18d2256c1e306aa 0x1354398878905e6 0x35742448827131e 0x207440d81e50dce) (w 0x20d4232865f095a 0x17fc30f861d16ae 0x734206829d1066 0x24fc2a885230a9e))) (q (q (w 0x304c1e7829b0056 0x153c1008d59074a 0xa6e015893f0a46 0x1ec214ec7810c21) (w 0x172c1338437014e 0x142c4a287690b9a 0xfbc02788271046 0x7943738d5d148e)) (q (w 0xf2c30e85f51036 0x15ec6858665078e 0x16bc2db8833105e 0x153c100855103c2) (w 0x16642cb802b127e 0x13e291829b0b22 0x7340f18357054d 0x18b42fb81e19036)))) (q (w 0x153c100857b0706 0x17040e6802b127e 0xa6c2c8804f19ea 0x78459741e38a46) (w 0x17040f1856b070e 0x1644015854f127e 0x13c291829b19ea 0x9f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,8966176092742223118366),(39,73451099037217019577647134),(41,936862535503929483),(57,100949106390483070995275783),(81,1425502),(94,116560246309013),(95,8892398125847945208020),(99,1099011913835307155),(104,85837090770293658317168659),(112,63145348290971402350547985950191345693),(153,13651113095330943262770),(165,8966104026352293486731),(172,981886983952629915),(173,14228791503),(177,139104932528309),(178,1094495120404373705),(195,7637843847213575487627),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(231,194621209362531),(236,1324087979945549830),(237,1324114368224616454),(238,9187577560622870315189),(243,819750800968704134),(244,1035923583082487942),(245,1049465169229701254),(249,7302553858654636807934968194465862),(253,127243279689435022388150280),(267,1342104577746755594),(268,1342130966025822218),(276,837765199746654346),(277,1053937981860438154),(278,1053944578930204810),(282,16309092526),(313,277328793864097631546246447120),(320,131953275027600),(321,112163609231488),(323,16616688732438838669006218255830958086),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,11289920815357093109778),(333,8966176092740344070174),(334,15053101674829869383732),(339,837769598330101906),(340,1089973376620322962),(341,1414199006430904346),(351,15705358563),(368,1044962122311327951),(384,614054529363309102598229131288),(391,136351858475160),(392,3449203),(402,139104932962536),(403,8707921672962785788108),(406,576512435457507354),(414,1058462474557808840),(441,316950433158366384143919718417),(447,277328795044833386145847509058),(453,2332724719933924086383570313297926),(459,12027664488512367419398),(460,12027736546106405347334),(471,9187523510829667803318),(472,599232500292500700848365093064),(494,12175256455500821782538),(495,6775141880085588885621298107613254),(500,826976288808761382545797021775),(512,68457777383735339923533166140278956061),(516,62871706699349633019265160),(522,1562782060006162458),(542,9298249004114326233178),(543,247613398288011824690650169360),(555,14228791441),(570,12470404365078758055954),(571,2312442308819152052944432278290450),(572,12470512453668838203410),(575,968389932053233811),(588,11326598117525976858630),(591,134704336044232),(599,103366625961301253300871199),(604,1139547611097530576),(608,1135044011537342665),(624,133055068201106),(633,16980336840),(634,14698479773),(642,16980181149),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(658,16242262243),(659,16242229475),(660,837771247731761298),(677,1044962122311188519),(682,9187573055373639852232),(683,8670987639222433071242),(684,20106703344301110340738612848971055138),(688,2271889873848535090615370251567138),(689,13282196226605859799080),(700,316950433268988321034756644893),(714,316947410474823938545774420047),(724,13429734148749316948012),(725,2515288693821595256373964144181282),(726,13429788193594314162220),(734,9335151511563211866284),(735,9298244509318241452204),(740,4722888963654916227154),(743,13577871061738244931632),(752,1666447868389384242),(754,1085496718383546573),(758,1878064824006098994),(761,134705611301043),(775,13724918087124272185396),(776,13724936101522781667380),(777,13724936103172250435636),(788,136355885498548),(801,136905574121529),(814,28992077918),(821,14351864145614343323654),(822,8486466158039661658246),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,69521130771167260804972683),(831,3449143),(832,316950433158366397338797473809),(833,3514655),(834,3547451),(835,9187577560622870315190),(836,2269453),(839,2028466291749516060052333485178886),(843,3416349),(844,3514653),(845,3547421),(846,986403780672577675),(850,932340790176391311),(851,19261292638),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,3187043),(856,3187015),(857,139104933011640),(858,3186983),(860,139104932995280),(862,247605539200120032794440384522),(863,136903493353653),(866,118211460325511),(867,1396182408629731366),(870,3383607),(871,3039543),(872,3121473),(873,1292563883072208918),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(881,4722789854223926706202),(883,711649014735487006),(888,316941061880069820791631560718),(889,3547457),(890,132502963200081),(891,1612413468148555846),(892,14647165200672710262850),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3318091),(899,1035908187906162790),(900,1139547611030405333),(904,138555177189608),(905,3514703),(906,139103724757191),(908,4722848419712927940687),(911,3383639),(913,4722929496598767927328),(915,3514711),(918,2596457948433337590067419230625852),(919,4746653365566915466453483746058440),(922,3514715),(924,1089951383434608754),(925,1080944184179867760),(926,1116972981198831736),(927,1053922586415644778),(928,10551929453568162258970),(931,11585118278274758623261),(933,86441553801698162977775641),(934,11584825526706189361181),(937,15089945614031377539106),(938,3357640720225304567830),(941,3383659),(942,3416427),(943,32342381659918175750930474),(944,1049465722005807314),(947,120410953310406),(949,3121521),(950,5132048865549338324706838818947273),(951,601707171482019217629267410998),(952,3121523),(953,3416435),(954,3039547),(961,4722762847470307696671),(964,3449209),(965,16443343048),(967,14161633480),(968,129758144512205),(970,4722929494952654913596),(971,122408203798455938494070850),(973,576529479565557820),(975,12765570287404728147999),(976,1139547610493157557),(977,1950091627960025114),(978,1711502557166149692),(979,9298240006267967594703),(980,12416606363),(981,1414162721943052317),(986,1139540462124204220),(987,69521130735134064464044180),(1004,684627416971264024),(1051,1089990971021189321),(1052,5571493222691782254606),(1054,819735405792378934),(1056,837749804301860922),(1058,927821796849270862),(1060,963869287847886934),(1062,981864992377716826),(1064,2842959),(1066,69521315265630145689002184),(1068,579425459663930110651060027592),(1070,623996742093032377856596467912),(1072,623996742093032377856596476104),(1074,1135006073687965820),(1076,986406529854464201),(1081,1040445877025063113),(1082,16175030481),(1083,20771641895413477735266988153133924386),(1084,12765570287405265018909),(1166,133605361377478),(1167,74962367014719950362837190),(1168,196819561537603),(1169,196819561537571),(1170,113813011112078),(1171,837771247530205330),(1172,3383655),(1173,3383583),(1174,2629919),(1175,11843233051280771596310),(1176,576512433376854048),(1177,10551947470165694996502),(1178,76171477324296063951732940),(1179,1058459725644046478),(1180,1715941830530826272),(1181,299615645461923308780518637593),(1182,11806425166162566578193),(1183,1094503917638443206),(1184,38690090862213657397018712),(1185,8486484160886587252763),(1186,27717009502),(1187,4722911482202540408888),(1188,1135039612953878729),(1189,3481959),(1190,1914086473058533414),(1191,4722911475605470642232),(1192,9150666051479267770566),(1193,1085496717980852429),(1194,3023135),(1195,116562259992721),(1196,3547423),(1197,9039999100585275711690),(1198,28723642462),(1199,1080949679992578107),(1200,792347517355773034457127649312),(1201,118210788794503),(1202,86441664500191847218667534),(1203,1094477525801844870),(1204,113812742217870),(1205,9187573052624927908041),(1206,1135043461982617785),(1207,118211527385238),(1208,316946806196426614562297086022),(1209,72846340956976084891861126),(1210,14020102025499160502332),(1211,139104596893867),(1212,2629947),(1213,1139543212648366288),(1214,1139543212648317130),(1215,316941062027643773381307973646),(1216,16174932128),(1217,136905574195401),(1218,963850593868234838),(1219,517282369436115811950656172815412319715362),(1220,3481935),(1221,16174882976),(1222,4722929496597962424349),(1223,119861130018911),(1224,114859759901063630058643488),(1225,3383643),(1226,2842939),(1227,2580767),(1228,3121499),(1229,1134987379708313724),(1230,2028448957264014187371642338213922),(1231,14698553551),(1232,16980254927),(1233,16980238496),(1234,1040449725382910154),(1235,28186771550),(1236,2072776),(1237,1139530563230318670),(1238,119861130412127),(1239,1135024764445753439),(1240,117661569892447),(1241,2629943),(1242,614064202171845592480181649430),(1243,3449175),(1244,2810143),(1245,2170475350252355934763081817276495),(1246,2547999),(1247,1117010367546572857),(1248,108207347069405839422177310),(1249,3416445),(1250,14315123807345938333762),(1251,120410952876179),(1252,1062978718233223343),(1253,1139547611231699122),(1254,1094504467595583658),(1255,16980517073),(1256,3416411),(1257,232760233695066539720165605402),(1258,34760085711682396609888282),(1259,1134993976173994014),(1260,9335174030106943537182),(1261,136350046101534),(1262,139104932995305),(1263,139104932995256),(1264,968388282987126926),(1265,136353804197974),(1266,139104933011688),(1267,9187528005075795230806),(1268,7932928698149116207240),(1269,16712106041),(1270,117659422408799),(1271,62871780463815627174445190),(1272,113261375897695),(1273,8486484121853924925523),(1274,138548934582331),(1275,2596381185873150654672487250575377),(1276,1035930179346415677),(1277,1089973374874959933),(1278,116009685147786),(1279,1117012564959494239),(1280,13208413754460270542886),(1281,1117005967889727583),(1282,1117010365936238687),(1283,8633787858466026315806),(1284,8929278060856559296542),(1285,118211795402899),(1286,132505111175335),(1287,9150670557827942449320),(1288,4722789838828884639758),(1289,3481969),(1290,129206173802669),(1291,1040445877024571527),(1292,3383667),(1293,833263249520951440),(1294,86441664338047417159204889),(1295,1445725857519665212),(1296,3121515),(1297,37782916841616125547069500),(1298,316950433453554850310979551288),(1299,38690238458685894813351992),(1300,1445688469694595098),(1301,127008023134415),(1302,1117012568180719711),(1303,2028404384168011861222355525255174),(1304,9298275992726473170974),(1305,940931152814725641884941123616),(1306,1117021357562339383),(1307,13651153631026661179442),(1308,136349642858551),(1309,37782437010074333683646490),(1310,1116992766971658265),(1311,132505379938511),(1312,3121467),(1313,14020592919508079771708),(1314,1058466322848465038),(1316,11806492734450561318944),(1317,113643491664804369251631160),(1318,1139543212648317098),(1319,13651108582383788974135),(1320,284754923200816826941062717462),(1321,3481963),(1322,11585073225236054728730),(1323,1085481323139809415),(1324,4722929484504072863786),(1325,1085497268072218825),(1326,132505110683753),(1327,9298248997517256466510),(1328,14698537120),(1329,2028466290842674116885172300431366),(1330,1058466323049865370),(1331,113643491624267574021652505),(1332,131953073455153),(1333,14020102025498623565884),(1334,118211393167510),(1335,14161641672),(1336,118211393192086),(1337,1094495120404332698),(1338,111225898334040836727767088),(1339,3449191),(1340,1040449725315760270),(1341,968390482010407111),(1342,14698578120),(1343,133605092679827),(1344,936862535503962271),(1345,968388282987135177),(1346,9150670557827942711496),(1347,1135044011537268948),(1348,1794248),(1349,16711614569),(1350,833265998635532440),(1351,1121530463741853896),(1352,132505044336838),(1353,1855553423610314812),(1354,1135044011469906035),(1355,14430150806),(1356,16174973137),(1357,981897980679020598),(1358,1679520),(1359,963883579619401744),(1360,117661570023519),(1361,1080981572138434655),(1362,896342341883292443312474710090),(1363,14631485535),(1364,100067236315193),(1365,133605361377430),(1366,16309305557),(1367,133605831172309),(1368,1058466322915647686),(1369,1094503917571096746),(1370,136905573867689),(1371,16712106153),(1372,28714017582901922745229334),(1373,120410617782426),(1374,10551929440923711389721),(1375,2842911),(1376,38690238458685344117882936),(1377,1121528814205984976),(1378,16980451527),(1379,1950089428668399638),(1380,127007620407462),(1381,1099011915513651410),(1382,232759023588511171590498803726),(1383,1441220603993653277),(1384,1135039612953886928),(1385,13356005721448725102666),(1386,62871485144761566481203340),(1387,109413823348873),(1388,1121528813870252208),(1389,113643749955257345633656881),(1390,28455207006),(1391,4612194984016132948048),(1392,4722929484504072912944),(1393,7626978365443625776623451535310873),(1394,104576031423285595509874717),(1395,23287824478),(1396,32342381659918175750971434),(1397,86441664356061815668711446),(1398,5756068777307792465944),(1399,35063091961365645899743306),(1400,986403230916870298),(1401,1139539913509298381),(1402,133604756594739),(1403,1292563883072307222),(1404,1035946125889749192),(1405,1121529911972372658),(1406,8486466158589753508040),(1407,2332709864653637165266163386753038),(1408,86441664446133808216096785),(1409,316950433453554853060027416670),(1410,38689094625413994817773590),(1411,27918336094),(1412,1135044011537080521),(1413,25569525854),(1414,576529479565672542),(1415,15200693646216236204092),(1416,4722789853673566847002),(1417,4722789838828884672534),(1418,810746350761476242),(1419,14020102025498287628317),(1420,118211392749703),(1421,11437373169657520209951),(1422,1121530463809020113),(1423,1445725857519599676),(1424,86441553801710807428620317),(1425,247614002861602096447494873094),(1426,13208413748962376736809),(1428,13959897233),(1429,136904768413865),(1430,4722789852024635015190),(1431,133605831123122),(1432,14430126215),(1433,20771641885508748347590385332159676450),(1434,15906537672),(1435,136905573720217),(1436,114363102478471),(1437,1135039063265132746),(1438,262473513392650549699564290058),(1439,13208413754460270772294),(1441,136904701657257),(1442,9187577560622870356153),(1444,119861130453138),(1445,1661898639633449068),(1446,8560329705974331457736),(1447,1040455772629418119),(1448,136905574195431),(1449,1950129011422593056),(1450,123615100291544634567647238),(1451,9298276039463033012434),(1452,11806492700365767835677),(1453,96718788480621196274278425),(1454,86441664482175249685929998),(1455,8671005660219488985293),(1456,8671005660219757420744),(1457,76171477315273469722001586),(1458,1121528264047263861),(1459,1139547611097555113),(1460,11806492736654013800480),(1461,9003105606939157643476),(1462,132505111470256),(1463,76473708761179823231574216),(1464,13577380161132188794897),(1465,1121529911972421813),(1466,14020966718277151006752),(1467,576512433376919584),(1468,70730683825120790760251596),(1469,8634058125577939419334),(1470,9298244509318241714380),(1471,282280554205729115229634494482),(1472,123617277192007761833295906),(1473,122407096840658888262115334),(1474,1121529914053157077),(1475,1094501717474189519),(1476,1638557),(1477,1711438235534458909),(1478,576512433108418592),(1479,4722929492200721350688),(1480,133604757094499),(1481,616549754874751144794522091568),(1482,11806492700365566509081),(1483,596758433233332617564521955360),(1484,12507189738243388162054),(1485,98967724851368),(1486,133602609111123),(1487,134156726722611),(1488,127006881423399),(1489,2454453842596057850413397265711122),(1490,819754099772031030),(1491,9298280541963685781712),(1492,111225898334040836526432333),(1493,38690238436163495139737629),(1494,132505111232621),(1495,1292603465826500640),(1496,1044962120431968431),(1497,38690238458685341030416413),(1498,8560329705972183711912),(1499,76171292834334579537576138),(1500,76171182131347190535807180),(1501,1121530463137849543),(1502,14430027799),(1503,11806492698715963465745),(1504,1035946125621264467),(1505,13318846477486608433158),(1506,76473450479738995181469900),(1507,2271899778577775247328590166507564),(1508,86441664446133808216064017),(1509,38689094571355955815202833),(1510,4722789853673969418269),(1511,20771479616325677961960456857401491490),(1512,14429634643),(1513,16711614581),(1514,38689795660247137687830560),(1515,38689795660247137419395104),(1516,13208337187768711700559),(1517,12765570287405264789533),(1518,14429085719),(1519,1085497266528444559),(1520,12766115255396575436826),(1521,4722789871267900284957),(1522,14429085767),(1523,856755460423944311859510370378),(1524,9335137998015014060238),(1525,118211594150041),(1526,1558361483170791515),(1527,76171514204273412018962632),(1528,1049453076279804105),(1529,1878071421747232876),(1530,14020102025498824941675),(1531,1089990971021230278),(1532,1089998118048161993),(1534,8966203116541158547657),(1535,14430126103),(1536,118211594166431),(1537,1121523315976626377),(1538,118210789040281),(1539,127008023060630),(1540,76171477315286115515269330),(1541,132506990485703),(1542,132506990485680),(1543,118210788843673),(1544,1441249196128010272),(1545,1094504467595583690),(1546,7627107077052457967525339046019156),(1547,1139544311555875029),(1548,1139544311555596466),(1549,1139544862318100653),(1550,1085496717980950733),(1551,14429634631),(1552,13208837113166275862626),(1553,127008023134409),(1554,1058460275534053515),(1555,114852675792889122835538027),(1556,1121529913046376658),(1557,127008761258150),(1558,8966180598543021719758),(1559,127008022642823),(1560,968390481809039495),(1561,9335137998014275797193),(1562,1094495119531794579),(1563,5132051339918259620950751416254652),(1564,1855553418979311648),(1565,13577380161131920351249),(1566,11806479223655571611689),(1567,103367400751573946060759059),(1568,76171514199766512648708300),(1569,4722929484504072847392),(1570,1085485721589465289),(1571,1089990971021205705),(1572,1121528814004502732),(1573,1121523315976560841),(1574,133605092409491),(1575,1135044011537342695),(1576,837771247731761303),(1577,9298280542511964815540),(1578,1121528812326559913),(1580,11806492736649853075488),(1581,11806492736649853009952),(1582,828762947891413043),(1583,4219246331805963177450369021198472),(1584,127008761233513),(1585,129207783759947),(1586,139104932921557),(1587,797232803033186448),(1588,14295613568),(1589,1139543212648366292),(1590,133606368133333),(1591,86441553801713007995387935),(1592,70730204196260227071967433),(1593,8634058129426297249993),(1594,133604757094517),(1595,1139543212648112304),(1596,14757656497436332810258),(1597,9298244509316631068777),(1598,13208332681419164295238),(1599,316947408888246302976126484502),(1600,13355924648406880313355),(1601,127008023109779),(1602,136904701190297),(1603,9187316319954551423129),(1604,936862535436583047),(1605,103367400751576146292432966),(1606,14228775072),(1607,12215115830),(1608,932356186829086859),(1609,1094492920844198035),(1610,28413114460223453268590614),(1611,12214255646),(1612,1044962122311000233),(1613,936862535235526815),(1614,70730204160228680669446282),(1615,71032730812578761746538634),(1617,1139543210836074669),(1618,10551947455322220896270),(1619,968388282986668167),(1620,13651113095330338922551),(1621,12212194965348715659298),(1622,287236849347453308771902996502),(1623,118210788909194),(1624,9335169526511208620205),(1625,38687655585709916623675414),(1626,98416425255046),(1627,8966135548799832473746),(1628,1094498968963571890),(1629,73450582456316567458594962),(1630,118211392823431),(1631,8523413684433464967302),(1632,11806492700365230940177),(1633,6789122481387425939603),(1634,11806425166162566520849),(1635,1040455773166624934),(1636,986402131404865678),(1637,1040449725651321031),(1638,13651113095330943262802),(1639,13651113095329265180727),(1640,129206173147179),(1641,11437499272096421175334),(1642,127008023109782),(1643,245127845437653925773738852358),(1644,6862846396840845221949),(1645,128107534688406),(1646,1121530460318908568),(1647,8634058129426230091926),(1648,76171219020321291960393870),(1649,1121528813870399654),(1650,28715198197040638696038417),(1651,14027448477),(1652,13892845725),(1653,8634058074443668545626),(1654,1049465171377447046),(1655,16711852216),(1656,1121528814205796553),(1657,9335174031210683580598),(1658,129207784546474),(1659,13825851550),(1660,111225898279992691517685777),(1661,7600896314770914394139),(1662,8855274911783164182555),(1663,1085496717980573866),(1664,163425616233561760373040824326),(1665,138554572284028),(1666,8929034874177625145458),(1667,837768498281513018),(1668,133055538421906),(1669,810742502202261534),(1670,495226796502223161188336926854),(1671,1094503917571063974),(1672,1094503917638443174),(1673,1139539913509036205),(1674,132506722140336),(1675,1139543212648366256),(1676,100949253964441708053258310),(1677,100949253964441708053258254),(1678,9187577528733475963032),(1679,9298248963432396005392),(1680,1135026967093182620),(1681,1139547611231781052),(1682,8486321992267675230262),(1683,2028466291749516073564784185065478),(1684,1058470170803527855),(1685,138553096478876),(1686,7933045807683017572498),(1688,1085496717980590253),(1689,1711436585663078508),(1690,111225898316026438285582384),(1691,7416311777694326096017),(1692,1121528814205984944),(1693,12765628835850292420634),(1694,1139544862318485692),(1695,1085484072456257681),(1704,133606435250389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc0278aad017d 0x148c14d85910056 0x342c14f8b2e809f 0x153c1008cff017e) (w 0xa6c2c8802b127e 0x247a0f0c04f0a46 0xe1a0f1c3830c2e 0x78c5ab83a58ad6)) (q (w 0xa7c2fa8d0b0b6e 0x24fc2a782010196 0xa6c67a85910056 0x13e0f0804f0a46) (w 0x78e68585b70c59 0x78c0e6861d0b81 0x17dc59783870ad6 0x164467a81e1009e))) (q (q (w 0x24fc2a782010536 0x12fa015c5230056 0xfac215404f85ce 0x1144042842a83c3) (w 0xd440e6835283c7 0x146c4a68adc8537 0xd462368c9485cf 0xd4e45584c90fbd)) (q (w 0x103644a84c90fb9 0x193a256c3c70af5 0xf0c57c456d8ee2 0x41441246cb896e) (w 0x1c2e01588308e0b 0x287240cc38119c1 0xf0c322491f8316 0xd7440f494d896e)))) (q (q (q (w 0x17fc1644a1d86aa 0xc8432880cf050a 0x1a5c36d89c302be 0x12945534a478682) (w 0x32606484e0964f 0x316a270c0850d49 0x14343cf46a58cc6 0x29d63308a748f3f)) (q (w 0x33c258ac00f1629 0x197c4ba4b418896 0x29ae3308a6a92eb 0x2b92257c511095d) (w 0x142c1f44ae58a16 0x2d1e2868bda87d3 0x2592580c5131601 0x144461f4bdb8a1a))) (q (q (w 0x1d2e0c5874a97f7 0x2d725b4c65f16d1 0x6d466b4b5d8a22 0x11de1bc8476987f) (w 0x1a022cac50b0b29 0x6c468046818cd2 0x29460cc8a5098af 0x2b024a0c6651281)) (q (w 0x142c5744ac18cbe 0x21561c0885495d3 0x1c8a5d9c65f1765 0x14bc5e747238cc6) (w 0x274e28489d2979f 0x2cca62dc5091929 0x198c5ba4b338a5a 0x21de297887696eb))))) (q (q (q (q (w 0x156257fc50d15fd 0x19a41b945598a5a 0x26ee28789ba86e7 0x2e5a581c65f1605) (w 0x19845c94b978cce 0x2b8e3338ae29727 0x24e04980050129 0x322a04ac6611751)) (q (w 0x19946134ba98a12 0x1c662858718984f 0x27523b6c3810ed9 0x198c62149d58a12) (w 0x29663318a589887 0xd421b9c27106e5 0xcdc49843518a12 0x19c4345807a8a13))) (q (q (w 0x2cbc31685f680f7 0x1400381548c5b 0x1a2e13c8d1482ab 0x1c8a645c3eb03c5) (w 0x32864568c958696 0x332266bc51b0a75 0x15140f54ce187d6 0x1d1428f40338066)) (q (w 0x234c1c889068a8b 0x34be4e18a6a9a03 0x10ac1c483cf13a5 0x1524615857a93a7) (w 0x241c2a9891a9a83 0x163c02d82289a87 0x1adc0ec4d458b22 0x22e0458a569a8f)))) (q (q (q (w 0x295e04680890dcd 0x25d22e6cb4b0b99 0x33d42e04b4b8682 0x154c48b45c18b22) (w 0x180447149039206 0xf542c34d4991be 0x2d1c4cc86509a97 0x353e1e5803c9a9b)) (q (w 0x29a208c41100d1 0x1c143ea4d53810a 0x355623685e88e0b 0x2c8a6abc6291835) (w 0x3c0de44cb8996 0x6da591c009001a 0x18044884d59801e 0x8cc35e4d5b922a))) (q (q (w 0x1b9635686e49abb 0x2fc26afc4a117dd 0x18d25f8c577078e 0x12142fa4d618aa6) (w 0x35962428b309ac7 0x4a609581290cf1 0x1902095c3f10d39 0x1dac53a469d8f4a)) (q (w 0x284c53a476b94d6 0x18a6314865894eb 0x19126b3c6210c81 0x4143ea4d69878e) (w 0x35b63b985ea9ad7 0x25d26b7c6a91a8d 0x19426b8c65f1616 0x1cd43c984d7173a)))))) (q (q (q (q (q (w 0x193a5cec95d128a 0xe444114bad975a 0x35d61f58afc9ae7 0x20c4015c02b1059) (w 0x35e614782d49aef 0xce4147856d0bd5 0x16c539456d8cc6 0x2a043ed405780ae)) (q (w 0x109c26f8a2a9af7 0x1f943f383a7133e 0x1f6a6bec5110a1a 0x36063ea8d7f86be) (w 0x23c3ed4d7d9afa 0x360e3f285110faa 0x166c1a58271171d 0x6240d187ef0f5a))) (q (q (w 0x1fb46c185171032 0x13b43e9865b07d6 0x1fd427484e7070e 0x1f9428887d509d6) (w 0x1f9428887d51af6 0x13a4273838710d2 0x1f9c2868d80971f 0x9c45ea4b8f971e)) (q (w 0x2f5632d819b0696 0x2a3c3e987f30aa6 0x128427d87ad0fea 0x56c22889a90fde) (w 0x2e3c2188449089e 0x36025c7cd7d0fd6 0x2e3e5c787e30a26 0x3c00680090e7d)))) (q (q (q (w 0x1d43538bda9af7 0x3c00481b88d4f 0x3400488449afb 0x1ed42ee4d81801e) (w 0x4b44034d838b72 0x361e0bb8bdb1b0b 0x36126c4c5651769 0x18ec32c4d858282)) (q (w 0x36361ea87549b17 0x1f92537ca6f1661 0x1fda6c7c0f501ca 0x208a6c8c1370282) (w 0x1ffa6c9c50b0a1a 0x39c4434d95825e 0x22126cbcd8f0fba 0x2b9268dc88f1a36))) (q (q (w 0x243834d9993a2 0x34126cdc00d001e 0x114c2ef4d05801e 0x367e1e1891c9b3b) (w 0x1b2a6d0c3c11239 0x150406181bb07da 0x2ab46b2891d0bf2 0x29cc6cf83870942)) (q (w 0x368e2428abb1556 0xb5a6d2c66115b9 0x4b448f4da781ea 0xbc40c9836c9b53) (w 0xc8402482189b57 0xadc0e04dad863e 0x36c629881f11b5f 0x1418483030221))))) (q (q (q (q (w 0x2afc5a34db38016 0x333e2368cce9b6b 0x36de2908d0306d5 0x2c7e2908663163d) (w 0x244a570c66315c1 0xa9a6dcc6690cce 0x64c4154dbb8016 0xbcc5c64dbd8fd6)) (q (w 0xd2c3318d4c971b 0xc241858d809a9b 0xa8615085f89b7f 0x145a6e0c391083d) (w 0x105426c4dc38342 0x99c0c486a4882b 0x2a441e185df0a2e 0x263c49589649b8b))) (q (q (w 0x67c46a86e9104a 0x10ac03684ed1b8a 0x194a4b2c5170312 0x1bcc3524dc58cc6) (w 0x20141a08dc50f3a 0x99c605859912ca 0xf0c2ef85170312 0x259654c8a91070e)) (q (w 0x2e022d4c7630b51 0x1e9c4d84763868a 0x1d4c3c04b81931e 0x2d3a307c2b70c1e) (w 0x6fc0ed4b4f83ca 0xa3c669801d1b5a 0x371e36c86cd1af2 0x2c7a6e4c01d03b5)))) (q (q (q (w 0x372e2cd8b1f8672 0x285a43bc3b710ed 0xedc4c340818102 0x270c3c48b3f0c72) (w 0x2c1c4d3894b0de6 0x154c19c8da50cba 0x21404189b09b9b 0x373e52985828107)) (q (w 0x13926e8c1cd0c59 0x2244c24dd38916 0xfb44fe4dd5811a 0x37661f6842a9baf) (w 0x310a6edc13d0cd5 0x159431f4ddd84ce 0x24942408b608c7f 0x23826efc9b1131e))) (q (q (w 0x20e26f0c8df12ea 0x13b4402483980ea 0xc8c0a0812d11aa 0x9846ef865d0d0a) (w 0x17dc2fc858d0a46 0x84441283390cc6 0x9840f0458d91b6 0x198c3cd4de382b6)) (q (w 0x378a6f2c5ff0672 0x378e4d8898f0942 0x163646d858d1bca 0x37846f2c3090c81) (w 0x1e4c55b8de09bcf 0x237c147831f0db2 0x21226f0c8870672 0x1f943c98de11bce))))))) (q (q (q (q (q (q (w 0xc7c36c86e91b56 0xce433188df051e 0x378c52c4de1910e 0x163446f828f1bc2) (w 0x8741088825110e 0x91c2df458d91b6 0x14cc46e89e71a72 0x166c6e78da48b7f)) (q (w 0x378e2a0842c9bc3 0x17726f3c44f0bbe 0x16643e08de988c2 0x294c1b68583032a) (w 0x95c4a28add0dd2 0x19726f5c5190422 0x37ac46e47a38f46 0x84419c86631bc2))) (q (q (w 0x16c4c24deb8a32 0x9840ad842b142e 0x26c44c7848b0902 0xbac31f89be942f) (w 0x285c6f08deb11ba 0xafc28c8211104a 0x95c2df4ded8afa 0x17dc6f685f89bdf)) (q (w 0x21226f6c89d0b1a 0x63c4024df184ea 0x2c24684ed0e46 0x17f431681cd045a) (w 0x227419c8649165e 0x160c510864e9be7 0x9846f388dd0b36 0xafc6f589b104ae)))) (q (q (q (w 0x198c4df8df30a32 0x17fc2be82110672 0x2274412858d1bda 0x1e4c12b8bac9bcf) (w 0x2eb619c8663128a 0x263c6f5c8551881 0x192454c8bad1362 0x2ce4130866c975b)) (q (w 0x16144d883cf02b6 0x193c3c9875b128a 0x198c5d688dd0b36 0x2eb62be82110672) (w 0x25142c18a171721 0x166c32787930eb6 0x379c30b8bad1bde 0x84419c86630c92))) (q (q (w 0x17fc44e858d0afa 0x5bc32e4a179bda 0x198c4df8d7906da 0x5be44388df0672) (w 0x237412b899f0bb9 0x26c44c785990b36 0x294c28d8a590b06 0x84419c831f0dbe)) (q (w 0x16fc12a85488dbf 0x29aa2a4c8d913ce 0xce418f86d90f26 0x15222dfc89d0422) (w 0x16fc2be86490dbe 0x1a1433f86e902de 0xa3c18f86dd0db2 0x15f450b88df0a4a))))) (q (q (q (q (w 0xce444382110b1a 0x10b20b7c825113a 0x15265ef8a851816 0x113c57e838312c9) (w 0x177c13385208b1b 0x24fc3ce83c10de6 0x17fc1c380bf0c9e 0x16642d885f7165e)) (q (w 0xce433189cd0a46 0x15242c4858c817f 0xe1a2c6c44f16be 0x262c402849d09fe) (w 0x1ba41b68189031e 0x20942c689b1128a 0x17dc2fc86630672 0x263c58545bf817e))) (q (q (w 0x165c2cc83eb0c9e 0x198c227858d0a92 0x26c43cd45498672 0x198c19c85490b1b) (w 0x2fe05f85bf0bfe 0x37322a4cdd10b81 0x37546ef45bf8cc6 0x26c44c783eb0916)) (q (w 0x16645128c750dbb 0x26c44c783eb0b26 0x148c46c85530b7e 0x2fc46e85490a32) (w 0x235c45888e1137e 0xce43318649108e 0x16c41f18592817f 0x17742d988488a93)))) (q (q (q (w 0x190455b84610612 0xdb43f281950f82 0x2b8437482671b56 0x20942fc86dd128a) (w 0x1c8a2dfc6630672 0x2a6436fc5170312 0xce42df85ff0c2e 0x164c20185dc8b7f)) (q (w 0x21241c385b304ea 0x186430b85710ade 0x16fc17586410c8a 0x2b403288488b7f) (w 0x2adc1e380370612 0x201454786410c7a 0x1f043f28189031e 0x99c1388dab06da))) (q (q (w 0x1b744a28ae10dd2 0xce441288dd0bf2 0x56c36f40658cc6 0x17fc30b858d015b) (w 0x19619c866300ca 0x1b0429d82cd1b59 0x169c2c886ab0a32 0x1a144a5864f0b32)) (q (w 0x251432e8add0f26 0xbb417783390cc6 0x56c1e18ab08b1b 0x16344d8898f16c2) (w 0x19142ff86170aa2 0x237403282eb0c82 0x211c46b88d90b7e 0x26c44a2406591b6)))))) (q (q (q (q (q (w 0xe1c3278c4b0f26 0x1a1c67a8b2f0bfe 0x1944e685230b32 0xce43318887017e) (w 0x1b54669406591b6 0x1aec3618dc6817f 0x7407580490cee 0xb4c6bc831f0642)) (q (w 0x163614786cd0db2 0x1e722dfc5650c89 0x193c2b68537017e 0x23844df8d49144a) (w 0x237c19c86630c92 0x5cc19040bf910e 0x1b644a281739af2 0xa3c19c86630d9a))) (q (q (w 0x198c549856d91be 0x263a36ec5990672 0x1e4c4a289b107d6 0xbac32085ff0c9e) (w 0x165c2cc80bf0dba 0x221c46c85270b22 0x2fe41283390cc6 0x2cb236ec4510a2d)) (q (w 0x1b744d886e302d2 0xdb40c481950f82 0x211c458858d0dd2 0xa3c41283390cc6) (w 0x2e022c6c88711be 0x28644a285eb0a32 0x17ac3ba8dac92cb 0x164435585190d82)))) (q (q (q (w 0x1e4c32785990b4e 0x15944f385ff12ca 0xbbc17686450c82 0x14cc2c682eb137e) (w 0x192442388d7017e 0xa3c46d83390cc6 0x196032888711be 0x113c2ec8bdf1bc5)) (q (w 0x65436e87c0817f 0x17fc056458d8312 0xce44d885f7165e 0x115a056c57d057e) (w 0x1dd628b86ab89f6 0x6540c787c1100a 0x1ba41b689658312 0x2b4512c945142f))) (q (q (w 0x2b641283390cc6 0xe1c26f857517e1 0x263c0ad88551882 0x37c42ee4a939362) (w 0x166c46e8a990ae2 0x25143c9864f0b32 0x17fc30c86451526 0x26fc2fe85f7165e)) (q (w 0x192415f80ad05d6 0x2b62be83390cc6 0x289619c86631449 0x2fa53ec48114f9) (w 0x17e42fe85ff1486 0xdb437589c314fa 0x198c32489490b1a 0x2041f68984817f))))) (q (q (q (q (w 0x56c13887c103c6 0x17e4240848b1b96 0x16362c6836c9487 0x17fc327879d0de6) (w 0x23742cd86631486 0x2fe19c857d017e 0x145a521cd2f0dd5 0x2fc4c74a7d8312)) (q (w 0x2fe4128a251362 0x11443e081950d01 0x115c59446818862 0x166c5c982710f82) (w 0x1904322861713ce 0xbac4df82f10fca 0x221c0568533017e 0x285a056c0650672))) (q (q (w 0x2fe19c86630ada 0x1ab4303871b08e9 0x4e40a085eb0bde 0x296437187730426) (w 0x11d619c8663160e 0x113c42a84e71881 0x9c43688cc08adb 0x69c3e0880514d6)) (q (w 0x237434085170356 0x11d44d8898f0ada 0xbbc17682f10fca 0x236428d80bf137e) (w 0x198c324884711ae 0xa3c2be88250672 0xdb205fc88711be 0x1b8c59686e902d2)))) (q (q (q (w 0x1b640b94475928a 0x16320b9c28f0d9a 0x11d44d881730dd2 0xa3c41283390cc6) (w 0x26c20b9c88711be 0x1e4c0d589450dba 0x2e4c138864f0f82 0x19044f385ff0b36)) (q (w 0x26fc17887e50c8a 0x2fc299817305d6 0x221c0b78065015a 0x19644e83390cc6) (w 0x23544c781410dc5 0x113c6e140ad904a 0x17f4597848c817f 0x194c2bf84d882df))) (q (q (w 0x1961af806482e7 0x145a23ac14914c9 0x3c4335456d88ae 0x1a0610882648b1b) (w 0xdb4175869d137d 0xc8436c86e90f26 0x2b42768805025a 0xce43318065050a)) (q (w 0x20944b2889d104a 0x15a468b406586be 0x16ec6068504815b 0x19428088e28da3) (w 0x2c0455f8ae48e37 0x215660684f28fcb 0x23724f3c615156d 0x199c33488e11306)))))))) (q (q (q (q (q (q (q (w 0x23544c7887915ce 0x17e423289a909d6 0x13ac4c78944942f 0x26fc333836d0dd2) (w 0x238c50b861511c2 0x1c6c402833700ca 0x1254309471b913a 0x1ad635a86728c27)) (q (w 0xa14147871b11bd 0x178238dc887113a 0x4b451445e18bfe 0x15bc3d08848942f) (w 0x23744d4827504ee 0xda433482eb137e 0x19aa3d0c26706de 0x5dc07580f10082))) (q (q (w 0x263a424c12d15d6 0x212433949bf89d6 0x1a6434181610476 0xbbc17683210dc2) (w 0x235c458836f06da 0x8ee0968887108e 0x13e434cc56f1a29 0x2374424c9a9108f)) (q (w 0x8ec333866911c2 0x14044028a170f42 0x201211dc9bf104a 0x1c6c11d83370a02) (w 0x259403288e3113a 0x2952032c35f104a 0x358211dc6e90db2 0xee42b1471b8cca)))) (q (q (q (w 0x19121dcc53b0a7e 0x4e46ed45638ad6 0x1632470c6730f43 0xbac16a458d81d6) (w 0x19443749bf81ba 0x17ac30985ee80cb 0x1abc3c0851d0c27 0x33ca357c6730cf6)) (q (w 0x18142f54a178a46 0x28963a181c10a3a 0x1772514c0cb054d 0x365c4124a658b5e) (w 0x19ec24b829c9527 0x2b8622785de853b 0x2d7e437835b00c9 0x2e06121824d0b25))) (q (q (w 0x196222cc4591a7d 0x17ba5c8c2c50586 0x125c3084b938a36 0x16b2308c6350c72) (w 0x117c2ef45ad87fa 0x1d641dc445f8ace 0x154c56d8d34975b 0xd744c74adb8cce)) (q (w 0x20941af886e97bf 0x29d4377486f92ca 0x2044300881492cb 0x31d617987fc94eb) (w 0x51a14cc4990531 0x22420a3c6710d26 0x12ca24ccba50ae2 0xa62338c37506f2))))) (q (q (q (q (w 0xdc214cc1b3016e 0x33ce177869384da 0x2bde07a8af70e81 0x200a1a6c6e50699) (w 0xbb433946e58696 0x34fe2ba86449a5f 0x92469c4dc7870e 0x11b45a3425184a2)) (q (w 0x373603a8a109b97 0x28f651c8a3d0fb9 0x12946cb80e90fa9 0x37561758c109ba3) (w 0x37926bec00d1af9 0x1c0c1cc4ddb8c46 0x1f3c17987b88733 0x203c1a589148e07))) (q (q (w 0x203c09788ea9bbf 0x22cc38c88b89bc7 0xa143714de586f2 0x231409b88029bcf) (w 0x20741798b769bdb 0x3d44444b779066 0x1c0ab4def91aa 0xb0458a4157800a)) (q (w 0x37c60a088808583 0x3e26f9c5690bbd 0xcdc3d740f98d22 0x35e06b81208d23) (w 0x11026fac6e91821 0xa3c37144418e2e 0x13641c584d68e2f 0xc2430c86408717)))) (q (q (q (w 0x37e61c8853e9bef 0x23326fdc0450ced 0x204a6fec8cb0b36 0xbcc4684c7598ea) (w 0x3c39d4dff910a 0x2672700c00d0012 0x267642b88f71176 0x380e0a181450ced)) (q (w 0x81c702c2431af9 0x2c54007816e840f 0x229c6b088aa9c0f 0x2c540b74e099146) (w 0x22b45ed88349c17 0x1eec09687ae9c1b 0x3c5918e0a9c1f 0x34004884c9c17))) (q (q (w 0x5044554e11801e 0x37f43294e1391de 0x16bc6a24e1591a6 0x383670688f09a8b) (w 0x385e456814111e1 0x244270cc063014d 0x269270dc9151582 0x12b45158bf91bae)) (q (w 0x35041d382e112a2 0x350670d891292a3 0x3562113c2270b2d 0x253a6acc00d0012) (w 0x4bc44f4dd78aa6 0x24cc4034e1b8ffe 0x166c5864e1d95d6 0x38860dc85969c3f)))))) (q (q (q (q (q (w 0x353a711ca6b11d5 0x94c208420d841a 0x295e0478a568823 0x37426a7c1af1b61) (w 0x143c6e04db18596 0x34662858d189b83 0x34d261dc6691875 0x7346ab4d358cca)) (q (w 0x1af60d886bc9aaf 0x2f1a6aec1b11ab9 0x14445664bc78a5e 0x1a661c18698959b) (w 0xa1a6e8c1a50ee9 0x144c5e542878366 0x261e33489869797 0x2e3269dc50b1a75))) (q (q (w 0x142c1c54b8d8cce 0x1a9e28586a68717 0x20aa712c2471af9 0x4dc40a4d739ae6) (w 0x253c5608d429c4f 0x38ae0c887ae9c53 0x203a576caed0fa9 0x38aa716c82f0316)) (q (w 0x37020c5caed0316 0x19c44584e2b886e 0x202c09b88e69c5f 0xe0018c789c63) (w 0x35044a78e291205 0x350621d86fc98f3 0x2ef2714ce2d0fdd 0x376439f4bbd8712)))) (q (q (q (w 0x17442cd8dfd0862 0x33e62a98d3519f2 0x10aa6a0c4391a81 0x145a6ecc59304b2) (w 0x2e7c43c4e2d88c6 0x2e7e36c89930642 0x38ce6958da10a2d 0x34ca71ac48515f1)) (q (w 0x8044a84d33979e 0xb861708cc719aa 0x115a3a6c3410e99 0x301c1c34951952e) (w 0x301e6118386952f 0x1ec24aac9551601 0x62c57687f7032e 0x36446c288268317))) (q (q (w 0x17060dc85c095db 0x28a4e3c109138d 0x2c144624c2386b6 0xdc2824e379136) (w 0x37458987049c73 0x70400b8dfa8e0b 0x38ee27b88129bf7 0x3744ae873517c1)) (q (w 0x21464288d1897c3 0x2e4a029c05b00a5 0xbf43494b9388da 0x2dbe5b783868d27) (w 0x351452682451aad 0x6ec526862c9a8b 0x71e0de81b9038e 0x109c1c084071509))))) (q (q (q (q (w 0x195c42a462d96f6 0x7a650681e88caf 0xa5a42ac3c50245 0xd7c0514e3d8462) (w 0x164028866c9c7f 0x2dbc66d897a80a3 0x224539866c80b3 0xd744f6466d87da)) (q (w 0xd744d84e4186b6 0x20b428888da9c87 0x39161ad89ec91b7 0x364c41385131189) (w 0x246c49d87f49b27 0x56c64483869c8f 0x39261f08b389913 0xa0a725c35b13e1))) (q (q (w 0x110c7244e4d8cb6 0x39040878a6d1c9a 0x11ec6184e4986b6 0x2322618cb31097e) (w 0x1f8a726c82b0a26 0x39247254e4f8326 0x20bc28988cc9c93 0x39261ae8e489ca3)) (q (w 0x394e3ea85130fc5 0x18e272ac15b1671 0x24a43c485390996 0x10e421d86e90dda) (w 0x154c1388bd7127a 0x2f7a21cc2ff0cb6 0x1434415443b9c92 0x143441a44cb91ce)))) (q (q (q (w 0x2c646c94bdf91e2 0x10ee21d810f1c92 0x3926473850b1191 0x233221dc35d0875) (w 0x1f0a72bc8eb0a16 0x142c21e4e598a16 0x144336443d94be 0x19b665087fe80a3)) (q (w 0x12ec24282e50bf9 0x144c4224a5f890a 0x19145ab48458dce 0x12146d18aaf09d6) (w 0x20d428988d29943 0x19b44fa87229cb7 0x17e44a689348cdb 0xe1c17282e30b26))) (q (q (w 0xfc402b84eb09ce 0x13a453f84bb037a 0x39042428a5f057e 0x143442649358876) (w 0x14344174a5f8dce 0x143440d4a7f91d6 0x56c213481b90e2 0x397e02a842c9cbb)) (q (w 0x397623e84b51cb9 0x39862a982ff17ad 0x3972731c35b1035 0x11f40ad84b51cbe) (w 0x398632d8e609ccb 0x399e21580891035 0x12ea49ac9351cc5 0x39ae0ad8e6988fa))))))) (q (q (q (q (q (q (w 0x39b615184890bf9 0x1eea49ac35d1269 0x1a461b6893d0d22 0x26164c285110dcd) (w 0x236646c85111055 0x39be46e8511105d 0x11fe536847f0975 0x3332738c4eb1cc5)) (q (w 0x24a450c8b3f17ca 0x33625f2c51b0f26 0x18045f2864f06aa 0x1cec4cd859b0cb6) (w 0x10a266cc43b0e7e 0x41426f81ad09c2 0x29b422484b714c2 0x13b43888bef0786))) (q (q (w 0x211466c873d09ce 0x24d421d87390e0e 0x39144e38e711c8a 0x23a4286882c8853) (w 0x10a62148e6289c3 0x271c42283eb1c41 0x391449a85270876 0xd6c2ab47078852)) (q (w 0x42423f83e306aa 0x10a43838d9314be 0x391449a85270876 0x56c54183868853) (w 0x2f9461345579c8a 0x10a41f685568e0f 0x233a2abc4e709d2 0x144c46549c78a26)))) (q (q (q (w 0x271c4184a61905a 0x2a0e23d8af8938f 0x3332383c6010e0d 0x1dc632d864d0ee2) (w 0x34031821b00b9 0x19040d68db300fa 0x4144f887710bfe 0x145c23280c909be)) (q (w 0x2c243658cdb0aea 0xe1c276859b0e22 0x280c273842909d2 0x298449a89c70e0e) (w 0x393472884eb1cb6 0x19b2031c5571c8a 0x196c2e6407d85fe 0xfc42758b3a8193))) (q (q (w 0x10a449a852700c6 0x143441840639cc6 0x89440d421b91da 0x234449d87e28853) (w 0x1a422abc50f1192 0xd7403145cd8cb6 0x31141cd876680c7 0x18c27484e7070e)) (q (w 0x399452f466d9c8a 0x103c4304691896e 0x1d9e316839b150a 0x71a336c66d1cc5) (w 0x9ec70c486187de 0x19b203fc07f001a 0x19b6721827b86ba 0x25342ff807d1405))))) (q (q (q (q (w 0xb941718e530bf2 0xd5424284bb020a 0x9ec72d8d930cda 0x215405e82e885c7) (w 0x25cc5be85b31436 0x6ac25f8cdb1816 0x7a403e8b8f020a 0x1304501860106b6)) (q (w 0x145c0c482e3138e 0x139c274838700c6 0x396c276843b0cda 0xd5413d8d9309d6) (w 0x226c285889e817b 0x23c428588d283d3 0x2f61ae80bc85c7 0x9ec6c98a831531))) (q (q (w 0x18c05e845b0cda 0x21c612406386ba 0x32bc0de8cc6817b 0x15413dc3a71906) (w 0x26941d382e9885a 0x392c72080630876 0x226c289881e8877 0x10ea42ac3390cdb)) (q (w 0x142c438443b86ba 0x39643df493590da 0x200c28588069507 0x11ee23d815a97cb) (w 0x227644e8511103d 0x320c515899f1a11 0x263a5f7c43b00c6 0x10ec5f78c25933e)))) (q (q (q (w 0x2e1c0ad4bef9c96 0x2fbc21d8e4b00c6 0xd7421d8e4b184a 0x2074289888480c7) (w 0x196c63f443b80c6 0x19b41ab89f08a27 0x2fbe2a8854a93e3 0x30bc1d6802f0a9d)) (q (w 0xeb6179843a805f 0x18c40e8511110d 0x309628888308a9f 0x22443ee8e611119) (w 0x18046124c7f80c6 0x27b2612c9af1a92 0x14443d84c8386ae 0x143444447c18f82))) (q (q (w 0x9ea66cc063103a 0x34264d283ef0d8a 0x143644f850d103d 0x143270cc2f319b1) (w 0xa3c710c81b06ae 0x153e179854e9c83 0x2a4a721c25d13d9 0xf9413d4a939b62)) (q (w 0x39321f2c9a516f2 0x17fc2b5859b0ee2 0x19043228e5108ca 0xeb450184c1129a) (w 0x39161758e5b138e 0x1e2416b8bef0c69 0x3743ce87990daa 0xe8472884bf184e)))))) (q (q (q (q (q (w 0x298421d865b1292 0x2df25f7ce5b0c02 0x309e27484eb0d96 0x28643c28c7b0c69) (w 0x39446138465199a 0x1804274865b0e0e 0x298472684eb1cb6 0x139c1c384eb17de)) (q (w 0xd5c3364c2789d2 0x29c133827f163e 0x6b418681cd00d2 0x396c27684e900c6) (w 0x444002802909d6 0x1dc42ff86410236 0x166c7268465090e 0x1b2c66d83cb0aea))) (q (q (w 0x13045438e510ad6 0x18c28b8c271406 0x39142928e5b138e 0x13a4273838714c2) (w 0x149c59d400589d6 0x191426f856b04ff 0xeb450184c1129a 0x139c274838709d6)) (q (w 0x79a3b8c2eb000a 0xf34506825b004a 0x962b385df0a9a 0x1e1416b8ba10c69) (w 0x17a43bd8a190daa 0x3740128b3b0a32 0x12dc25f846509be 0x13ac031865b0742)))) (q (q (q (w 0x99c49c864c941b 0x1b2c60589730b32 0x62432d84b71662 0x154460885de9273) (w 0x1e6437987890c6a 0x163c2cc864d0f3a 0x62432d893909be 0x396c3008a0d0a2e)) (q (w 0x13a4273838709d6 0x35e44f849398876 0x2cec26f84bb01ba 0x1e3436a843b09d6) (w 0x24e472885530c6a 0x196c5068e4d0a4e 0x139c27483870876 0x396c3008771000a))) (q (q (w 0x2cea3b8c9c709d6 0x15ac365852709be 0x1dc450184c1150e 0x139c274838709d6) (w 0x21a41c34005800a 0x1600284e709d2 0x30c4a6811b1a59 0x12ec0318cb916ae)) (q (w 0x13a41c384eb1c66 0x1dc6276848509ce 0x280c33683ad163d 0x211408d86450256) (w 0x99c53980c11a5a 0x302c2ef85990b12 0x359472d84bb00c6 0x13b42758e331b3e))))) (q (q (q (q (w 0x24741d08771057e 0x121427384e9070e 0x2bd431a466d800a 0x24a436a878505aa) (w 0xeb42a98b3f0ea2 0x1c8a1d6c43b0cb6 0x17fc67b835710aa 0x280c4a6863d05d6)) (q (w 0x14643368e51075a 0x13b471981890ee2 0x13ac72d84bb01ba 0xe8472683891b3e) (w 0x139c2748387123a 0xe1a1d6c005090a 0x141d6866d82ca 0x2fba002c4e709d2))) (q (q (w 0x32b21d6c9c70a4a 0x153459d81d10a32 0x12dc232843b075a 0xeb64e38e5b0c02) (w 0x149c3838b3b14c1 0x137c17983ad1c9a 0x2c2425b80dd1406 0x396c21d89c712de)) (q (w 0xf1c54c8e5109d6 0x139c27483870782 0xeb6002899f000a 0x141d68da1070d) (w 0x1fda002c4e709d2 0x1427688050a22 0x6242a78c94875b 0xeb44d789b11302)))) (q (q (q (w 0x10ee00284eb184a 0x2fca2a7c0050a9d 0x18d446d87870b36 0x236429385530f4e) (w 0x30944d789b10cb6 0x1dc60028e6f09d6 0x151c2cd8551144d 0xe74558852511b6)) (q (w 0x10ec737854f0ee2 0x13ac4d7865b184a 0x13a41c389b1133e 0x19221dc00509ce) (w 0x2b4c6418a090a22 0x26bc0318bf1079e 0x23642608e6f0aea 0xf0c55888db0ad6))) (q (q (w 0x10ec50284eb150e 0x267c27384e9070e 0x2272288c0051362 0x1d6c6418793162e) (w 0x166c1d6865b0a22 0x2a1c1e18ab111b6 0x130473789b1133e 0x13a41c3843b140a)) (q (w 0x13ac00289af09ce 0x2d5c26f8a908877 0x25245be82bf0786 0x144627384e909d6) (w 0xe741e18e4312e5 0xfac55881e11caa 0xe1c4d8899f0a22 0x1421d84e709d2))))))))) (q (q (q (q (q (q (q (q (w 0x14641a58a228ee3 0x109c1e784df16ae 0xe1c4d8899f073a 0x10ec1d684e709d2) (w 0x26bc3b88e6f0b36 0x27b23c3c4eb000a 0x26c41cf898500a2 0x10ec27384e9070e)) (q (w 0x122c2138051800a 0x1e1c15f8b5709be 0x267c27584e711b6 0xe7e002843b1362) (w 0x14458b8c351139 0x13ac00289af0cb6 0x1392028c43b075a 0x14c4c2848b018e))) (q (q (w 0x17fc02885990b26 0x24a44e187850c6a 0x236459f85530e92 0x39545db85190712) (w 0xe7c1f58bb91562 0x13ac32d87711cde 0x26c44cf84e709d2 0x14502854f0876)) (q (w 0x474104830c80a3 0xf34322863d058a 0x145c031839d0ad6 0xbac2ff8baa818f) (w 0x26bc32d86450c7a 0x145c0c483ad09d6 0x144d8899f00a2 0x27b404187c0873f)))) (q (q (q (w 0x17d42ff80c904e2 0xafc213842d09be 0x15444cf843b018e 0x39bc2cd839f0786) (w 0x26bc46d89b11882 0x13a41c3805109d6 0x3252041c00509ce 0x18f4064c2eb0bfe)) (q (w 0x2ac41e18645073f 0x14428b81890106 0x26bc4cf8387075a 0x13a427380051362) (w 0x10145bc400589d6 0x113c028c767134a 0x20e0028d93131e 0x29fc17087070995))) (q (q (w 0x27fc27085250106 0x20dc4d48bdf0436 0xeb6002898f1b26 0x101420789a51509) (w 0x1b546bc8e208877 0x1664326879d0a9f 0x12ec70c8a8501ba 0x10ec1c3849d1a12)) (q (w 0x33644c7865b089e 0x27fc4d48bdf0c02 0x2cea383c0051b26 0x1e323b3c9a9080a) (w 0x196c70c86350a9e 0x12ec06e800519b2 0x154c3b38387093a 0x180468484cb0a4e))))) (q (q (q (q (w 0x29fc4ff89a917be 0x364c41b83ad0e0e 0x153e002821b131e 0x12dc515842304fd) (w 0x1c1c2a7815b093a 0x263c41b89a9075a 0xeb6002821b1b26 0x31c22a7c39b1351)) (q (w 0x263c04189a909fa 0x289a041c0051b26 0x399c0dd47078cb6 0x17d42fb84890f1e) (w 0x166c70c87070bfe 0xafc27089a917be 0x1b141f284cb0aa6 0x29fc4c78d93075a))) (q (q (w 0x31cc00289ff0106 0x20e0028d93131e 0x56c23e8a2b18d9 0x263c1d68d930106) (w 0x399c65a4083800a 0x2ab425d85f90b12 0x2a141c3847d0942 0x20c68486c50876)) (q (w 0x144c78d93075a 0x1dc63c78b3a8ecf 0x292a3c3caad16ae 0x2cfc592865310ee) (w 0x270c3c489231242 0x1ba437586ed1252 0x14344fa872306da 0x1e1c28c881b06ae)))) (q (q (q (w 0x132c3b38a7f0aa6 0x62470c8d091712 0xeb44ff8cd90cb6 0x2f7c6c98083131e) (w 0x1d9e28b80051352 0x324c53686c50d21 0x263c1d687670736 0x164a348c0051b26)) (q (w 0x154c4b885990852 0x132c1c48423196a 0x146429184b70bf2 0x29fc3c3847d0942) (w 0x56c7358a6f1346 0x110c28a844f0892 0xeb404186910862 0x364c4c7865b13fe))) (q (q (w 0x39040994083800a 0xe2429c87490ee6 0x19042ff84a117ee 0x86c28d8cd905d6) (w 0x263c04187110aa2 0x30821d6c0051352 0x144c37480dd1252 0xd5c28689f506da)) (q (w 0x336432d83ad1036 0x146c5c485170312 0x154427084cb0436 0x1b141f289a90e22) (w 0x144c78d930106 0xeb66af8a8e8437 0x122425d8cb50bf9 0x10ac40d808914be)))))) (q (q (q (q (q (w 0x86c5568387080a 0x364c36283e5057e 0x206a10dc005131e 0x37642ee4423800a) (w 0x317a214c405081e 0x6b4186808504f2 0x46c088820d0016 0x127425084bb0c82)) (q (w 0x15c42118429070e 0x26a428b80630e22 0x364c10d86c51712 0x836002898f0106) (w 0x12ec3208c510bf1 0xd5c1c3847d0942 0x18c10684230852 0x263c6c980830436))) (q (q (w 0x98440d420d800a 0x1014207842b0b26 0x83454784a1070e 0x263c6c9821b1a12) (w 0x34aa106c083000a 0x86e0d3811b0d66 0x29b410d86c50221 0x145c10688371926)) (q (w 0x263c0418d9300c6 0x28ac547420d800a 0x56c211c49d0942 0x834214c44f0892) (w 0x144c78d930106 0x20e1af8934800b 0x836002835f0469 0x27d41a583591159)))) (q (q (q (w 0x142c47444cb800a 0x395c6fe859b09c3 0x196c6f288ae8a1b 0x138627088ca8a27) (w 0x9c4662843712c9 0x200c3d787d3101a 0x3922348c80f102a 0x7ec59281d11a22)) (q (w 0x7b401a851f0af6 0x13346a08bcf0e86 0x210c599863917aa 0x2a6c179865b115e) (w 0x14bc3c4827100c6 0x178c2868e570b36 0x7b6516860d0c16 0x30ec459884b1665))) (q (q (w 0x182c30681ed0a16 0x136a0f6ce57145a 0x37b451d84770afe 0x2314465889b01a2) (w 0x1ba44c987230a62 0x1bac4e186530d2e 0x2f941a5865b159e 0x4c409a866a81a3)) (q (w 0x8d413a8e11148e 0x70401a81fb03a6 0x212c474889f0b46 0x271437e80d10a16) (w 0x1bb428980631536 0x194c28687230a62 0x196c56786eb1386 0xa6c1338be50696))))) (q (q (q (q (w 0x2a142ee83590ad2 0x2a0c18784a50bb2 0x183430586010346 0x16842868599087a) (w 0x1bac4e1865309c2 0x2e3c266865b159e 0x1c8c31880050342 0xb8c5c48be50696)) (q (w 0xbcc28b81891352 0x2a2451680631536 0x194c2cc850d172e 0xd2c56786eb1386) (w 0x145c5c4818917ca 0x18c54d82f30cb6 0x2a244d482e3145a 0x30b454281ec806b))) (q (q (w 0x270c50986530b32 0x1bac37686ef1252 0x1c8c5c78a830dd2 0x6240d081a3159e) (w 0xbcc002865b0a2e 0xd2c51680631536 0x26a41718b8917ca 0x1b7a01ac0351512)) (q (w 0x2f941a58035087a 0xbcc4d482e31712 0x18c5448a9b145a 0x346138893a806b) (w 0x26b20e9c2710aad 0x234a01ac0351512 0x2a0411a41ed8a1e 0x6640ce87ae83f7)))) (q (q (q (w 0x68451e8ace88ef 0x136e00280630312 0x242a270c35f0009 0x180468f8d5b06e6) (w 0x154c383450d94ea 0x377c406880b0b36 0x143628687230696 0x10e449481d70a75)) (q (w 0x24f46a1851b0dd2 0x243c3e88915120e 0x143448c88fd112e 0x104c0288b8f05c2) (w 0x67c0c48525094a 0x140d08a3d0346 0x145c106803500c6 0xdcc02889128873))) (q (q (w 0x68c40987cf1472 0xd4002819f0342 0x243448d8063112a 0x1464d485170872) (w 0xdce00281071899 0x1f2c0cd850d1229 0x6743f74439901e 0x300428b45138f96)) (q (w 0x32543d74557800a 0x155a2bdcd1f0fa2 0xd421d8387093a 0x149c3b885568877) (w 0x83421d89a91a12 0x11fa01ac03500a2 0x1702028c005020e 0x2a2401a41c5838a))))))) (q (q (q (q (q (q (w 0x8361ac8064806b 0x140318035164e 0x60c25f40359512 0x1221dc0050742) (w 0x142c47640838106 0x614216447f919e 0xe6c2abc5170a17 0x83401a80050106)) (q (w 0x15fe593800500c6 0x27e421b82710ed5 0x1f1c480890711fe 0x356c32845c19192) (w 0x234a318c9151bbe 0x18c42a98cf91876 0x1bac37789c31426 0x1f3a318c65b06e2))) (q (q (w 0x60c66d46398af6 0x18c2383c0050dbf 0x12ec618857b090e 0x170443e8a691942) (w 0xd7c0bf8183030a 0x67c0c4838106b2 0x140d08a3d0346 0x1c1c56882bf00c6)) (q (w 0x140d0830f09d6 0xd42bf843b00c6 0x194c30089fa82ff 0x67c0c4865b00fa) (w 0x21fc00281a1171e 0x246c58f88aa8b83 0xdc437589c30b82 0x2cec2cc85df04ce)))) (q (q (q (w 0x2aac26f85270b1e 0xd641af81830976 0x624275865b0e0e 0x18c00281a1147a) (w 0x15fc0bf80350876 0x10ee1388e6082ff 0x145a0e2c1bd0389 0xd7c550417f82fe)) (q (w 0x5fc318c0050b83 0xf34102803882ff 0x7b447147078bbe 0x2014287880283db) (w 0x237c28788ce8e93 0x1dae1ac80048ecf 0x14216818114d9 0x145c01a817f0736))) (q (q (w 0x5fc288857e8303 0x122c0e14511806a 0x5f42d984e504fa 0xe741e18c0b12e6) (w 0x2ac40f080bd1502 0x15fc0d1838307d6 0xd4002817f0116 0xe74285408b8a22)) (q (w 0x70e0bf8035000a 0x2d5c0c284df1249 0x13962758383000a 0x259c55c80e900c9) (w 0x14460c48063050a 0xd40e182bf09c9 0x202a272c57f02fe 0xd2c6ef880501a2))))) (q (q (q (q (w 0x1ebc002819f0312 0x140d1819f0696 0x5f46e981bc81a3 0x7845dc80bd1672) (w 0xd41c0800507d6 0x22c272857f02fe 0x391a045c57f09d6 0x5f6483891504e2)) (q (w 0x2062272c34b14d5 0x5fc01a8005030a 0x299a01ac57f09d6 0x35246ad87891206) (w 0xdb439186ed0c02 0x28f40c4865b01a2 0x34603180050342 0x238a376c18503c1))) (q (q (w 0x6242bd80d102fa 0x68451e81a3033e 0x136a068c063000a 0x2434489834b1486) (w 0xd4068891b1026 0x13ac5c781c30dda 0x67c0c0817f0afe 0x145c04580050342)) (q (w 0xd7c5558aa0806b 0x22e04180050306 0x1c8a068cccb1239 0x18f4175817d8bfe) (w 0x143c442417f8c8a 0x17ea0c0c063110e 0x185c23e86410a52 0x141c20281fa8387)))) (q (q (q (w 0x67c69580630386 0xf9415f8373000a 0x70e01a808b0d8a 0x6f40c1895314e1) (w 0x1dac0e180bd038a 0xdcc04580050d8a 0x270c5fa880c817b 0x1c8c375834b1bbe)) (q (w 0x67c0c4865b06e2 0x32f400241c3800a 0x18c05e820c83f7 0x19b205ecb27000a) (w 0x225a26dc4e709d2 0x14442ff82eb0386 0xf0c2fe85f50c8a 0x10b415f83ed09be))) (q (q (w 0x3224063892514d2 0x18c5448c41030a 0x13a427086ed0346 0x140d08b8f09ce) (w 0x22c05e84db006a 0x2adc54685f6817b 0x162421341c38c82 0x26a406383c3057e)) (q (w 0x18f466e81c30cb2 0x185403180050342 0x22e04580bd006a 0x13ac38886df1511) (w 0x229a05ec0050106 0x31e3dd889b1876 0x230c5e781d519c9 0x194c45788431192)))))) (q (q (q (q (q (w 0x9c45ea89c3086e 0x2a8c30386090dd6 0x13042b5872306da 0x2a241a582f1076a) (w 0x2a7c0f681810ece 0x1c442a880bd0e92 0x68c0cf81890cb6 0x13ac00281a1171e)) (q (w 0x2f604580350106 0x143c0748a511135 0x6060c0806300ca 0x16640e68a1b0bb9) (w 0x270c3208653061a 0x2b3c39186eb0bfe 0xd4031865b0696 0x140d181a10312))) (q (q (w 0x15c40cf87fb10fe 0x22c01a80050e22 0x20dc4d484e11552 0x140d080bd0116) (w 0x34241f244db80c6 0x20dc4d484db075a 0xd405e808b03f6 0x2c9c0028063041a)) (q (w 0x2a241e1850a841b 0x13ac002808b0e22 0xd601a80bd041a 0x229445384e51159) (w 0xd428b408b8ffe 0xd4218843a806b 0x9c44b28cc4817b 0x2be2106c0350862)))) (q (q (q (w 0x10ee5c283e588fa 0x9ec0c3878f1cb9 0x112400283a71456 0x61e01a81fb0a2a) (w 0xafc01a8aad02b5 0x2f447f44db830e 0x136e26d80828a17 0x114422784391225)) (q (w 0x243221cc0350106 0x2f5c6a1820d0a1a 0x11dc21c863904e2 0x10c4031865b147a) (w 0xd40418451089e 0x14941708b89022a 0xd4224844f09b6 0x12740ad42e18106))) (q (q (w 0x141708b8f17d6 0x14544d18083006a 0x2432170c083006a 0x2f5c6a1820d0a16) (w 0xd4218865b04e2 0x6740318115147a 0xb861708aa68873 0xb8226dcce70069)) (q (w 0x2a9c01a80830852 0x10a66d08a8885c3 0xd2285c2e1006a 0x66c64a450d90ea) (w 0x13b422b880f0f96 0x143e6ad803509ce 0x1434448891305e6 0x1446170850b00c6))))) (q (q (q (q (w 0xb84288850d1229 0x242c10687f08a1b 0x180448645118f9a 0x144431c8c95041a) (w 0x2e3c51e84770d22 0x2a2422b83c1181e 0x1403184e709da 0x14342e182e1006a)) (q (w 0x152c21c420d8a16 0x303c06e8b8f136a 0x25bc3e8819b0996 0x115c40a83c70782) (w 0x1427384ed1512 0x18c44b82e1006a 0x1434285820d0a4a 0xa0e1af8282841b))) (q (q (w 0x83617084eb0419 0x10e6170899f0069 0x3684584420d841a 0x132e01a84eb1512) (w 0x83631882e1041a 0x832170c4ed1005 0x2b2c57c420d8872 0x128403e843d0873)) (q (w 0x2a645c48477093a 0xd4106845b08c2 0x10e203ec9ad05c6 0x34ac283849d0942) (w 0x26b401a840b041a 0x67405e8e488873 0xf1c1e08a83127e 0xd421c8b8908ba)))) (q (q (q (w 0x1aac54140bd841a 0x1c8c0cc819d17ca 0x1f472b80bd087a 0x7a417180350672) (w 0x28b40318a9b05ee 0x19449f81d280fb 0xf045518a9f08ee 0x2a6422b8da1078e)) (q (w 0x83401a80631512 0x2f627684e7171e 0x2a64489850f1229 0x219a0e9c03509ce) (w 0xa0410781d11966 0xb2427082211afa 0x164c15480d90372 0x137c24380dd0216))) (q (q (w 0x18c32d84b712de 0xf1c54c820d000a 0x11dc54483c90782 0x13b401a84e708ae) (w 0x6043b340d9971e 0x173c06c410b8e92 0x18e437782711426 0x115c0e984770b9a)) (q (w 0x2e3c01a84310cb6 0xa6c031830f147a 0x42c273862709da 0x2e3c03e84ed017a) (w 0x18f40ce817c80fb 0xf1c17883391506 0xd421c8b8908ba 0x2f60318a9b05c6)))))))) (q (q (q (q (q (q (w 0x127425d80dd14a1 0x311c5c4838717ca 0x2a6c0f480bd08fe 0xd42058063135a) (w 0xf1c1cf8d68817b 0x115c54f8197006a 0x132c0f687491512 0x1f405e84e709da)) (q (w 0x141ac8035171e 0xa1455c8c7e80fb 0x37423b85f910fa 0x39ac26d8e650942) (w 0x13840e28a6902b6 0x10c45c7837303f6 0x83401a8451089e 0x56a05ec07d030e))) (q (q (w 0x113c0c380bd0aaa 0x2f601a807d0892 0xfac5db84e716c1 0x18c05e8065164e) (w 0x11242278443041a 0x9fa05ec03500fa 0x12740e28a2b07de 0x8340ad805103f6)) (q (w 0x14601a844f0886 0x2c9c03280bd00fa 0x1f42248a8900c6 0x2faa03ec76b006a) (w 0x1401a8a99093a 0x11f454e8386817b 0x68401a8beb12de 0x36600289ad0202)))) (q (q (q (w 0x311c54e895108c5 0x26b408080bd01b2 0x1403e81a1006a 0x4044b78a88817b) (w 0x170403e8035000a 0x14205ec005017a 0xd6403281011cd6 0x2f4002807d00c6)) (q (w 0x267c5934051806a 0x14601a80bd00a2 0x14602884eb0105 0x110c002865b0505) (w 0x1601a80510892 0xd63ef81990ffd 0x226c45288511a75 0x197c48a4051913e))) (q (q (w 0x34ec47840638cca 0x23c203ec90f11a6 0x10141f940839c4e 0x36671188e8817b) (w 0x270c4e8807d09ae 0x145bb410b800a 0xb401484be82fb 0x27d43318a328303)) (q (w 0x24ac374869f1386 0x197c3308912830f 0x6540c787ae832f 0x1ffc0978050838b) (w 0x1f0a028c81f113e 0x145828a1100ea 0x208c38c882c83a7 0x74c71b41e9904e))))) (q (q (q (q (w 0x50426b41ed800a 0xbc44fb41fb800a 0x1f7c3dd827101ca 0x140c481a70352) (w 0x24cc55f81fa841b 0x11940f681e8841f 0x336c25b80dd0cc6 0x6a45688b890786)) (q (w 0x83a110c1890a2a 0x12dc13fc0dd08ca 0xf0c66d883511e2 0x2b440c482211712) (w 0x88627d8a990a2e 0x1eea141c33914d5 0x6a466d86631072 0x2a644c58ad10312))) (q (q (w 0x2e24456881f09f6 0xce40be429b800a 0x3745e8810a8553 0x28c13c87c28217) (w 0x23c46c281871602 0x10520c3c005104e 0xb2600283d51b22 0xb8e413818f100d)) (q (w 0x29aa187c1930fa5 0x1e4c2c28d3b0632 0x25744a28a530e6a 0x142cd86611b4a) (w 0x36619c80d886e7 0x1ffc045899915c9 0x379c5ce439f914a 0x2ab428343f3800a)))) (q (q (q (w 0x10566168523081e 0x2e7a21cc0051c7d 0x316439186e90bfe 0x10f600286630682) (w 0x110e0028c231bfd 0x17fc2b28bc11a99 0xbac22186410c8a 0x200c6f6818f087a)) (q (w 0x10f646988c51046 0x198c19c8d9107e5 0x1bcc62c44438872 0x198c444865d05e6) (w 0x2db2231c00511de 0x10ec54c8507030e 0x63c051835b08c6 0x10f42218827100e))) (q (q (w 0x61e00284391a56 0x9e4568803304c9 0x1f441ad84bf08c2 0x844051806d01ba) (w 0xb245ed8d8d1602 0x205441a89f5031e 0x243c69d873712b2 0x61c4788083000a)) (q (w 0x61e6958439087a 0x1904591830306c1 0x15c42f8824304ae 0x2a142c785930bba) (w 0x145420784050bca 0x2be424e8d210a0e 0xc4c6958187082a 0x2afc3cf41878872)))))) (q (q (q (q (q (w 0xc4c11042c997b6 0x36ac072892e8443 0xd6c67b443d800a 0x69c3f1843d110a) (w 0xce4331898b0312 0x23144118b890282 0x377434c444391a6 0x1433182a91712)) (q (w 0x118e19c83f28553 0x62415481410cc6 0xaa65c4898b06b6 0x222433180e503a5) (w 0xd6c15488270fce 0x262c0d481a70312 0x246a0e9ccf71712 0x21945c680c315f6))) (q (q (w 0xd6c13b88971a5a 0x2d8a154c00504ce 0x9f417281cb1656 0x25cc2d982a906c2) (w 0x12dc59886cb1816 0x27440fd84650976 0x1f440a08b010d3e 0x110c0e988f1106a)) (q (w 0x62427d8bfd0626 0x2e244c581a9034e 0x61e0c384390442 0x310a0e5c61916a1) (w 0x2afc69d41d3800a 0xaa60028c228443 0x2db2221c49d15f1 0x103c54244778816)))) (q (q (q (w 0x10145c0847688ff 0x136e573807c8997 0xdca270c3391c29 0x13fc54b437387aa) (w 0x28f463a810109f6 0x19743798c5906ba 0x61c0cb8463026e 0xdcc406450b800a)) (q (w 0x9c43e4450d901e 0x144c29083730a1f 0x65c32e86f3147a 0xe847164511800a) (w 0x6242888101097e 0x142c0c4835d0ada 0x4dc28684ff09f6 0x2c1c4e184e108c6))) (q (q (w 0x4060028187032e 0x40441783731059 0x65c58389c309c2 0x1cb2080c005030e) (w 0x5042314373800a 0x4060c381970202 0x142e5c483b5130d 0x23d4484890d0672)) (q (w 0x14341bb83d510a6 0x270c09b84d509c2 0x2c1c23186f313a2 0x119400281970cba) (w 0x40415f8aad16ae 0x2c2c06c4101830e 0x140c381970202 0xd0409b83f28203))))) (q (q (q (q (w 0x270c285880288c7 0x197458384630de6 0xce442188af118e 0x65c46688d1000a) (w 0xff41ff8be68a17 0xbcc290823d178e 0x182c417835d1122 0x194c32883b50282)) (q (w 0x203c19c8b8907e6 0x404285857d1176 0x274432e86f308c6 0x25743898b071386) (w 0x14460028187032e 0x14f43fe81d7187d 0x18341c6835d0a72 0x5140a18d910b4e))) (q (q (w 0x194c32889870aa6 0xce461e880b07e6 0x105440487f91002 0x1bcc23181010a16) (w 0x29dc58389c30cba 0x14440c38197134e 0xed45e74143800a 0x51645b884f1712)) (q (w 0xe343a2851f167d 0x248c49089870cf6 0x14bc61e81450aa6 0x18343058c2d0b4e) (w 0x178c32986510b32 0x270c32e86f30afa 0x144d38a77160e 0x30245f68bb6828b)))) (q (q (w 0xce40a24513800a 0x61c0cb81010a16 0x145a0a1c1430a22 0x14460cf814588ba) (w 0x36dc0fc8e031b5d 0x9c421b8c3b00e6 0x241441985110f9e 0x194428981410b4e)) (q (w 0x13ec27f83f30ca6 0x244c4098b890672 0x50c42f88bf11f6 0x27444e187130ed2) (w 0x25744a284630de6 0x142c0cb865d160e 0x1ce00281870202 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,95),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,8892371089404626256054),(21,1094501713648107550),(23,127008761372807),(25,128106460790951),(26,837755302798901281),(39,118210789040295),(40,4746623651378161915606843670446138),(41,114363102224523),(43,1094495120404078731),(44,5132063720829809803317181830267030),(49,138554572284025),(50,117660227911766),(57,5111781311829993785843094989267003),(61,193138594659002634868287946758),(62,104581381609640746623664154),(63,596749970715936040035852312712),(64,1040445877024596103),(65,9298140883638609731611),(69,114857251103395487123996730),(73,927837191354318991),(74,13577366650333038239821),(81,1425502),(86,9335137998015349260457),(94,128657491869899),(95,132505043984537),(99,111230030769545052141977658),(100,1103483621920210973),(104,8966158071747718054092),(107,6789217058629136621718),(108,114856808354507320143331387),(112,63145348290971402350547985950191345693),(124,118477903405421912725274630),(128,5111781311830584095169205815451707),(133,69291121041790809157236568793710542871),(148,123615100178952994481725446),(149,1058466323049701515),(153,13651113095330943262770),(162,13490192529),(163,1825580289944514897476308764278790),(165,8966104026352293486731),(170,837756402579759239),(171,981871590655615111),(172,981886983952629915),(173,14228791503),(177,139104932528309),(178,1094495120404373705),(183,8966135553199758000274),(185,63145347830456800377844448818769518618),(190,74960116142588953004081182),(191,1121523858953175072),(192,14429577351),(195,76171292838828832242384955),(197,711654513233231905),(203,136355549028477),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,9187577560622265974936),(226,85771570913311),(227,74962367019223544285446278),(229,1121529914053157045),(231,194621209362531),(233,68723436552224),(236,1324087979945549830),(237,1324114368224616454),(238,9187577560622870315189),(240,1058466322915647630),(241,113813010899089),(243,819750800968704134),(244,70730204155700337332338718),(245,1049465169229701254),(246,4422075381112613579960434238414870),(249,7302553858654636807934968194465862),(253,1558295504352665631),(259,128105185681579),(262,3772926850426921886609963504558111),(263,3357676749022323531798),(267,1342104577746755594),(268,1342130966025822218),(269,75264598370525719458685079),(272,1292591923034972186),(275,1058470170803527819),(276,837765199746654346),(277,1053937981860438154),(278,1053944578930204810),(282,16309092526),(285,11843327642267988451354),(296,1121528813870096557),(313,277328793864097631546246447120),(317,1040449725315235974),(319,7785206092680902475807),(320,131953275027600),(321,1711436585461702715),(323,2028404386284037923462673126735878),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,282270278373146871828672757766),(333,5111763977949249885291113175703610),(334,2515308503280075520234416035397666),(336,1099011913835569335),(339,837769598330101906),(340,183),(341,1414199006430904346),(351,15705358563),(352,134702188298408),(356,3357640720225304567822),(368,120410348306460),(369,981871590655082529),(371,38689869460746878073749542),(372,69823399119559065517736070),(384,614054529363309102598229131288),(391,702645106968354844),(392,3449203),(402,139104932962536),(403,8707921672962785788108),(406,576512435457507354),(414,1058462474557808840),(422,2515266397298923014271456770277404),(424,4243161012353010024470),(425,9150422813659485626426),(441,316950433158366403387655315516),(447,277328795044833386145847509058),(453,7017998479299016757760075512365062),(459,12027664488512367419398),(460,14462706763836066160646),(463,5111761502068101268229460528152607),(466,1121524415823773900),(470,9298280542513844240584),(471,9187523510829667803318),(472,599232500292500700848365093064),(476,891425031574052344718489354278),(494,12175256455500821782538),(495,6775141880085588885621298107613254),(498,8966153565948933161160),(500,100949254004974105169363023),(512,68457777383735339923533166140278956061),(516,62871706699349633019265160),(518,9150404799260976144438),(520,130302598029450),(522,76171292811814381505069212),(529,9187559530829721493704),(532,133605361377489),(540,159),(541,75264598474116210959696072),(542,38687840084672552508801049),(543,247613398288011824690650169360),(544,14610325754071552163856),(545,1035946126091075784),(555,14228791441),(556,132505379938449),(559,1085494517279621265),(561,8965694149300729634845),(570,8670956118424497135763),(571,16174915760),(572,12470512453668838203410),(573,986406530055807183),(575,9150670554527931408584),(588,75264229273503114548084790),(591,134704336044232),(598,1117024664621293736),(599,12617969311018801094687),(604,1139547611097530576),(608,1135044011537342665),(613,132506923409581),(621,623992510003987342393548193818),(624,7707939643711617773674651571568699),(626,1711436585461702685),(633,16980336840),(634,14698479773),(642,16980181149),(644,4722789853673432547357),(646,594281946773377138742182502428),(647,1053921485226065969),(649,57494222599009442308622323437616595035),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(658,16242262243),(659,16242229475),(660,837771247731761298),(674,224308023345251),(676,1085496716705767594),(679,139102651015367),(682,9187573055373639852232),(683,114363102445727),(684,2454431560583041301546289728946210),(688,2271889873848535090615370251567138),(689,136904701452472),(694,14228390033),(700,316950433268988321034756644893),(710,117570471175457090184601610),(714,38689869442725882091987023),(724,14905473674646081077292),(725,2515288693821595256373964144181282),(726,13429788193594314154028),(734,9335151511563211866284),(735,136905372786872),(740,4722888963654916227154),(752,1666466566462398514),(754,1085496718383546573),(758,1878064824006098994),(761,134705611301043),(775,2434178864865948503441732438204450),(776,7627107077052457967525339045756980),(777,921139219441970303187357696050),(788,9335169527061367193780),(790,614091105900292572028834799814),(799,1121530463808970936),(801,136905574121529),(811,1139543211574272176),(814,28992077918),(821,14351864145614343323654),(823,14499438098204019736582),(824,1540282755446235158),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,69521130771167260804972683),(831,3449143),(832,792729752825872427),(833,3514655),(834,3547451),(835,9187577560622870315190),(836,2269453),(837,1085495067773624465),(839,2028466291749516060052333485178886),(841,11806492734449621663761),(843,3416349),(844,136905372541104),(845,3547421),(846,14020646993490135195708),(850,1441220604195110944),(851,38688983890906357032017937),(852,14499591230488700059682),(854,14794739135668052885538),(855,4125806661722910743014263376384913609589063714),(856,3187015),(857,139104933011640),(858,10884029392041627942946),(860,139104932995280),(862,30225285546889652440727562),(863,136903493353653),(866,118211460325511),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(871,3039543),(872,1139543208688459933),(873,1292563883072208918),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(878,13892845713),(881,4722789854223926706202),(882,927827293534535741),(883,711649014735487006),(888,316941061880069820791631560718),(889,3547457),(890,132502963200081),(891,1612413468148555846),(892,14647165200672710262850),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3318091),(897,1116992772810154000),(898,3712072192162342348069982219485208),(899,596757224307841808043638653062),(900,1139547611030405333),(901,1058472916629209118),(904,138555177189608),(905,3514703),(906,139103724757191),(907,38689869402176441069002778),(908,576519582283087951),(909,13872496542763753201720),(911,3383639),(913,563013729122713632),(915,3514711),(919,4746653365566915466453483746058440),(922,3514715),(924,1089951383434608754),(925,1080944184179867760),(926,1116972981198831736),(927,1053922586415644778),(928,10551929453568162258970),(931,11585118278274758623261),(933,10551947485558790660121),(934,11585118260681968443421),(937,15089945614031377539106),(938,3357640720225304567830),(941,3383659),(942,3416427),(943,32342381659918175750930474),(944,1049465722005807314),(945,15089999657227509891106),(950,626470808782878213465190285513),(951,601707171482019217629267410998),(953,3416435),(954,10738704529),(961,4722762847470307696671),(964,3449209),(965,16443343048),(967,14161633480),(968,129758144512205),(970,4722929494952654913596),(971,122408203798455938494070850),(973,576529479565557820),(975,1558295503815794719),(976,117570471193471488694116358),(977,4722789854223926640666),(978,1711502557166149692),(979,9298240006267967594703),(980,12416606363),(981,1414162721943052317),(986,1139540462124204220),(987,69521130735134064464044180),(1004,684627416971264024),(1010,264946674384197307520698761233),(1036,9298244509316563935374),(1051,1089990971021189321),(1054,819735405792378934),(1056,837749804301860922),(1059,1139547611097276592),(1060,139104932995248),(1062,981864992377716826),(1068,579425459663930110651060027592),(1070,623996742093032377856596467912),(1072,614091710621479308325842731142),(1074,1135006073687965820),(1079,14362001441),(1081,1040445877025063113),(1082,16175030481),(1084,12765570287405265018909),(1136,16616688732437931716369072554770653190),(1166,133605361377478),(1167,86441664338046867269173273),(1169,196819561537571),(1170,113813011112078),(1171,837771247530205330),(1172,3383655),(1173,3383583),(1174,2629919),(1176,576512433376854048),(1177,10551947470165694996502),(1179,1058459725644046478),(1183,1094503917638443206),(1184,4464634545523806421080),(1185,8486484160886587252763),(1186,27717009502),(1187,4722911482202540408888),(1188,1135039612953878729),(1189,3481959),(1190,1121514518809747640),(1191,4722911475605470642232),(1192,118211526967441),(1193,1085496717980852429),(1194,13614052928362477994001),(1195,116562259992721),(1196,3547423),(1197,9039999100585275711690),(1198,28723642462),(1199,1080949679992578107),(1200,792347517355773034457127649312),(1201,118210788794503),(1204,113812742217870),(1205,9187573052624927908041),(1206,1135043461982617785),(1207,118211527385238),(1209,72846340956976084891861126),(1210,1711436585998639164),(1211,139104596893867),(1212,2629947),(1213,1139543212648366288),(1214,1139543212648317130),(1215,316941062027643773381307973646),(1216,16174932128),(1217,136905574195401),(1219,63144820480378256494269469948987801634),(1220,3481935),(1221,16174882976),(1222,4722929496597962424349),(1224,114859759901063630058643488),(1225,3383643),(1226,2842939),(1227,2580767),(1229,1134987379708313724),(1230,594245071879327059109264850984),(1231,14698553551),(1232,16980254927),(1233,16980238496),(1234,1040449725382910154),(1235,28186771550),(1236,2072776),(1237,1139530563230318670),(1241,2629943),(1243,3449175),(1244,2810143),(1245,264950604278852041168223092815),(1246,2547999),(1247,1396217599444312114),(1248,108207347069405839422177310),(1249,3416445),(1250,14315123807345938333762),(1252,1062978718233223343),(1253,1139547611231699122),(1254,1094504467595583658),(1255,16980517073),(1256,3416411),(1257,4219253764885110406635521900691482),(1258,4243161012903638253594),(1259,1134993976173994014),(1260,9335174030106943537182),(1261,136350046101534),(1262,139104932995305),(1263,139104932995256),(1264,968388282987126926),(1265,136353804197974),(1266,139104933011688),(1267,139104933011625),(1268,7932928698149116207240),(1269,16712106041),(1271,62871780463815627174445190),(1273,8486484121853924925523),(1274,138548934582331),(1276,1035930179346415677),(1277,1089973374874959933),(1278,116009685147786),(1280,13208413754460270542886),(1283,8633787858466026315806),(1284,8929278060856559296542),(1285,118211795402899),(1287,9150670557827942449320),(1288,4722789838828884639758),(1290,129206173802669),(1291,9335174031210683621558),(1293,833263249520951440),(1294,12281397278),(1295,1445725857519665212),(1296,3121515),(1298,549957784193497929607120731413282958934050),(1300,950361788171845811),(1301,127008023134415),(1303,2028404384168011861222355525255174),(1304,9298275992726473170974),(1306,1117021357562339383),(1307,13651153631026661179442),(1310,136351656902713),(1311,132505379938511),(1312,3121467),(1314,1058466322848465038),(1316,11806492734450561318944),(1318,1139543212648317098),(1319,13651108582383788974135),(1321,3481963),(1322,11585073225236054728730),(1323,932341339932188702),(1324,563001634427650090),(1325,1085497268072218825),(1326,132505110683753),(1329,2028466290842674116885172300431366),(1330,1139543212648169648),(1333,1711436585461702716),(1334,118211393167510),(1335,118211191832711),(1336,118211393192086),(1337,1094495120404332698),(1339,3449191),(1340,1040449725315760270),(1341,968390482010407111),(1342,1703969),(1344,936862535503962271),(1346,9150670557827942711496),(1348,1794248),(1349,16711614569),(1350,833265998635532440),(1351,1121530463741853896),(1352,132505044336838),(1353,7896026205551489114135),(1354,1135044011469906035),(1355,1040449725651320982),(1356,16174973137),(1362,896342341883292443312474710090),(1365,133605361377430),(1366,16309305557),(1367,133605831172309),(1368,1058466322915647686),(1369,1094503917571096746),(1370,136905573867689),(1371,16712106153),(1373,120410617782426),(1374,10551929440923711389721),(1375,2842911),(1376,4612231017210527285304),(1377,1121528814205984976),(1378,16980451527),(1379,1950089428668399638),(1380,127007620407462),(1381,1099011915513651410),(1382,26296202859679909463449614),(1383,1441220603993653277),(1384,1135039612953886928),(1385,13356005721448725102666),(1386,62871485144761566481203340),(1387,109413823348873),(1388,1121528813870252208),(1389,931042135182645058132356423741),(1390,28455207006),(1391,4612194984016132948048),(1392,132506722099376),(1393,931027632500442595834974175257),(1394,12765628834200219279389),(1395,23287824478),(1396,3948044634570608992298),(1397,86441664356061815668711446),(1398,981871590654828571),(1399,35063091961365645899743306),(1400,986403230916870298),(1401,1139539913509298381),(1403,26296202859679909463449626),(1404,1035946125889749192),(1406,8486466158589753508040),(1407,284753715345052483775252078606),(1408,10551893412126692425745),(1409,37783396497502685851615326),(1410,38689094625413994817773590),(1411,27918336094),(1412,1135044011537080521),(1413,25569525854),(1414,576529479565672542),(1415,15200693646216236204092),(1416,4722789853673566847002),(1417,4722789838828884672534),(1418,98968060395688),(1419,14020102025498287628317),(1420,118211392749703),(1421,11437373169657520209951),(1422,1121530463809020113),(1424,86441553801710807428620317),(1425,124806650757288),(1426,13208413748962376736809),(1428,13959897233),(1430,4722789852024635015190),(1431,133605831123122),(1433,2535600816102142132265419658395682),(1434,15906537672),(1435,136905573720217),(1436,114363102478471),(1437,1135039063265132746),(1438,262473513392650549699564290058),(1439,13208413754460270772294),(1440,1121528814205788361),(1441,136904701657257),(1442,9187577560622870356153),(1443,1558295504352436253),(1444,119861130453138),(1445,14020088512500852023325),(1446,8560329705974331457736),(1447,1040455772629491847),(1448,136905574195431),(1449,1950129011422593056),(1450,123615100291544634567647238),(1451,9298276039463033012434),(1452,11806492700365767835677),(1453,96718788480621196274278425),(1454,10551929453568162258958),(1455,14362820694),(1458,1121528264047263861),(1459,1139547611097555113),(1460,1441220608355901472),(1461,9003105606939157643476),(1463,76473708761179823500034248),(1464,13577380161132188794897),(1465,1121529911972421813),(1466,1711543788650274848),(1467,614073271440088721703009779742),(1469,8634058125577939419334),(1470,9298244509318241714380),(1471,282280554205729115229634494482),(1472,129206173704365),(1473,122407096840658888262115334),(1474,1121529914053157077),(1475,1094501717474189519),(1476,1638557),(1477,1711438235534458909),(1478,544987235649716256),(1480,139104060121269),(1481,111829881547431942942285874),(1482,11806492700365566509081),(1484,12507189738243388162054),(1485,98967724851368),(1487,8377239354493023089999500712058906),(1489,2454453842596057850413397265711122),(1490,819754099772031030),(1491,9298280541963685781712),(1492,12618090910408166268998),(1494,1010267275345448851108805279782),(1495,1292603465826500640),(1496,1044962120431968431),(1497,4612231017207439818781),(1498,8560329705972183711912),(1499,76171292834334579537576138),(1501,1121530463137849543),(1502,14428987415),(1503,11806492698715963465745),(1505,13318846477486608433158),(1506,76473450479738995181469900),(1508,86441664446133808216064017),(1509,4722722284834474115089),(1510,4722789853673969418269),(1513,16711614581),(1516,13208337187768711700559),(1517,10551947470165694996494),(1518,14429085719),(1520,7932676464130564243479),(1521,4722789871267900284957),(1524,9335137998015014060238),(1525,118211594150041),(1528,8855486620551492485288),(1531,1089990971021230278),(1532,1089998118048161993),(1533,12618090908207934595091),(1535,14430126103),(1536,118211594166431),(1537,1121523315976626377),(1538,118210789040281),(1539,1040449725651370188),(1540,76171477315286115515269330),(1541,132506990485703),(1542,132506990485680),(1543,118210788843673),(1545,1094504467595583690),(1546,7627107077052457967525339046019156),(1547,1139544311555875029),(1548,1139544311555596466),(1549,1139544862318100653),(1550,1085496717980950733),(1551,14429634631),(1553,1499230),(1556,1121529913046376658),(1557,127008761258150),(1558,8966180598543021719758),(1559,127008022642823),(1561,9335137998014275797193),(1563,5132051339918259620950751416254652),(1564,1855553418979311648),(1565,1657386792259280913),(1566,11806479223655571611689),(1569,563001634427633696),(1570,1085485721589465289),(1571,1089990971021205705),(1572,1121528814004502732),(1573,1121523315976560841),(1574,133605092409491),(1575,1135044011537342695),(1577,9298280542511964815540),(1578,1121528812326559913),(1579,19949416044135956002979846),(1580,11806492736649853075488),(1581,3357699279667662995478),(1582,828762947891413043),(1584,127008761233513),(1585,129207783759947),(1586,139104932921557),(1587,797232803033186448),(1588,14295613568),(1589,1139543212648366292),(1590,133606368133333),(1591,86441553801713007995387935),(1594,1116992773615460380),(1595,1139543212648112304),(1596,41875712504042078660114793304267882552),(1598,13208332681419164295238),(1600,13355924648406880313355),(1602,136904701190297),(1603,9187316319954551423129),(1605,1058466322848276625),(1606,14228775072),(1607,12215115830),(1608,932356186829086859),(1609,1094492920844198035),(1611,12214255646),(1612,1044962122311000233),(1613,936862535235526815),(1614,70730204160228680669446282),(1615,71032730812578761746538634),(1617,1139543210836074669),(1618,10551947455322220896270),(1619,968388282986668167),(1620,13651113095330338922551),(1621,12212194965348715659298),(1623,118210788909194),(1624,9335169526511208620205),(1626,98416425255046),(1627,8966135548799832473746),(1628,1094498968963571890),(1629,73450582456316567458594962),(1631,8523413684433464967302),(1632,11806492700365230940177),(1633,6789122481387425939603),(1635,1040455773166624934),(1636,986402131404865678),(1639,111829918476942290041921591),(1640,129206173147179),(1641,11437499272096421175334),(1642,127008023109782),(1643,13208386729564038815782),(1645,128107534688406),(1646,1121530460318908568),(1647,8634058129426230091926),(1648,1058466322848104590),(1649,1121528813870399654),(1651,14027448477),(1652,13892845725),(1653,8634058074443668545626),(1654,1049465171377447046),(1655,16711852216),(1656,1121528814205796553),(1657,11806492698165737947153),(1658,129207784546474),(1661,7600896314770914394139),(1662,8855274911783164182555),(1663,1085496717980573866),(1664,9298194954321929101383),(1665,138554572284028),(1666,1089970077414260850),(1667,837768498281513018),(1669,810742502202261534),(1670,495226796502223161188336926854),(1671,1094503917571063974),(1672,1094503917638443174),(1673,1139539913509036205),(1674,132506722140336),(1675,1139543212648366256),(1676,12322906976431257542726),(1677,6774904225824438227951665614864398),(1678,9187577528733475963032),(1680,1135026967093182620),(1681,1139547611231781052),(1682,8486321992267675230262),(1683,2028466291749516073564784185065478),(1684,1058470170803527855),(1685,138553096478876),(1686,7933045807683017572498),(1687,117269494108169190139822114),(1688,1085496717980590253),(1689,63140865388220204789723465664258441250),(1690,13577348635934797389872),(1691,7416311777694326096017),(1692,1121528814205984944),(1693,1558304301049831450),(1694,1139544862318485692),(1695,136902688047273),(1697,9298276032309361516649),(1698,626472622208528154501192302766),(1699,1765440743427858438),(1701,13355924648408021327914),(1702,4612208486017445126173),(1703,1819518574713471015),(1704,133606435250389),(1705,62871780364736984255660168),(1706,13651113095330339184727),(1707,9335169527061702738093),(1708,98967590600871),(1710,30225396254380090508771338),(1712,113643749955257346237980728),(1713,1099011914909573335),(1714,133605361377415),(1715,139104932765880),(1716,136903225057464),(1717,7932924197298468274200),(1718,1878064824006230066),(1719,247604330274300416515931127814),(1720,563016481593081916),(1721,8486430102296889712670),(1722,71032878391039350506381512),(1723,1040418382992457758),(1724,11437499272096421175318),(1725,1053941280395296874),(1726,98967590625448),(1727,10671554584),(1728,927840490828922958),(1729,9335137981520594567344),(1730,981870484633411611),(1731,708167594684214036332414230542),(1732,75264524642109965081100456),(1733,9335174027362258354361),(1734,32342123337929553864810518),(1735,963853886832238615),(1736,711654509138894875),(1738,6862891406993494630427),(1739,963870386016215063),(1740,15385066492666975608861),(1741,1035926881885814886),(1742,1085495067438088337),(1744,1094495120404390089),(1745,1094502817254269082),(1747,11437373169657520111647),(1748,86441664356074460052430873),(1749,11806492700915456532505),(1750,94911671576630870917136428),(1752,711652309847171095),(1753,9187311814154826997899),(1754,1292583126337576989),(1755,96723363809080383468142640),(1756,16644964481),(1757,837769598330101899),(1758,1035914785915191329),(1759,9187406391946964574286),(1760,12322888959833724805134),(1761,13959946393),(1762,208915598770236),(1763,1121512869139513513),(1764,1324114368224616471),(1765,12765664862997775114269),(1766,38689094571355955815170065),(1767,1914089222441812010),(1768,10537345169),(1770,1441253597463445536),(1771,38690090848697360352739384),(1772,71335294263840300300902575),(1773,139104932503705),(1775,1135039057962598461),(1776,4612194984015730294826),(1777,8855419025868774957083),(1780,132506990280849),(1781,41875732783973988844894913459260096719),(1782,8043708243427744768027),(1783,8043744286519219970071),(1784,6863008500583537827867),(1785,1085494517749383337),(1786,1855580361846095904),(1787,136905506594969),(1788,13208332681419566997542),(1789,16616688715104353277841031299877453839),(1791,1117005969499996217),(1792,1080962878159519856),(1794,98967926169768),(1795,73450582451812417672675496),(1796,7626800101776549144912080545464376),(1797,8966099522201434030248),(1798,708177872841491411418101317646),(1799,6862891436128740794384),(1801,9150566947541339070491),(1803,9298140900131283918875),(1805,8043618171433854951451),(1806,708167594684214036332414230550),(1807,4722929496602325114974),(1810,130304208887976),(1812,8855148809893817745441),(1813,100949475365900790123339790),(1815,1540348726613663766),(1816,8486484144393913065499),(1817,9298253506070055223452),(1818,8966153568148090634440),(1820,1139497027656360073),(1821,1139547059864403996),(1822,2312442299146564760276648040136722),(1823,1302622),(1831,927825091356794911),(1839,936862535571259531),(1844,133605092925590),(1845,1094492920978464918),(1846,1094498968694874259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e17a81d505ad 0x239c380838d07bd 0x169c3068c2d0382 0x19441be84350b32) (w 0x1c4c61e89870ca6 0x2c1c4ae86f31386 0x2394459857d0cba 0x1419c88c51096)) (q (w 0x40447788eb032e 0x18f2039c073030e 0x40627d84ff074a 0x143419c86510bfe) (w 0x2c1c23189c309c2 0x65e0028073030e 0x65c4b58b890829 0xce43d2419780e6))) (q (q (w 0x194217acd2b151e 0x29f462c438d8672 0x190431e82eb078e 0x197437986510bfe) (w 0xce40028b071386 0x2c1c4e182f51712 0x61c0398197000a 0xe842f88546832f)) (q (w 0x2e2460382f58ad6 0x249a1d2c4ff0202 0x198c0cb43df8186 0x18f42a085f4832f) (w 0x22246d487e687e7 0xd7c1ad81ab104e 0x1a9413880a30f86 0x12da270c0050312)))) (q (q (q (w 0x12741f9c4a107e6 0x1bcc4ac84e08a17 0x105469080d90f3a 0x142c1d288eb100e) (w 0x3660cb8073030e 0x34ac54785ff0f35 0xce40c388eb0cc2 0x14039819701b2)) (q (w 0x1f0c1388c4281b3 0xe9600281890352 0x9c42ff8a1f1b6d 0x35a43e1863d05d6) (w 0xe9428b8457078e 0x1cc06c84fb1712 0xce40c388eb0cc2 0x20c26d4073832e))) (q (q (w 0x1cc48a8669082a 0x243a06cc005030e 0x2c1c38c89d10a26 0xbd40804197800a) (w 0x2e246038465032e 0x234c06c84fb09fe 0x1cc48a866911e2 0x2b9c43c40d9830e)) (q (w 0x34ac40a8af908ca 0x61c48a866911e2 0x406002807301b2 0x30ec3e881a90289) (w 0x234c6a189450ed2 0x65e00289150cd2 0x9c43fa86f3177d 0x1f4460782eb0cba))))) (q (q (q (q (w 0x145c22b83c11ad2 0x13ec48a8669033e 0x3640808b89032e 0x366002818700e6) (w 0x6240d486a70fa1 0x65435341978cd2 0x65c28b84570fa2 0x40427d80d9106a)) (q (w 0x245433488f111a6 0xc3a039c073030e 0xf5456940d9831e 0x1c6443c880c8203) (w 0x1458389d1000a 0x65e00280a2830f 0x23ac3e185531875 0x61c3b488ef11ce))) (q (q (w 0x1f0a17ac005128a 0x61c37988071982 0xf32187c0050cba 0x117c2b383a10142) (w 0x119470e81e88143 0x1466d86cb01ba 0xe9434580a2874b 0x262c0c4895d0d06)) (q (w 0x2a640d680a1000a 0x13c01240a19316 0x159c1d0804f8a9a 0x208c5f081ec89b7) (w 0x1418988c51bda 0x17d4232830e83db 0x176468a865504ce 0x1a0c1d2850109f2)))) (q (q (q (w 0x136c15f81ed12ba 0x262c0c480a10356 0x14044d484f91532 0x286002843900e6) (w 0x200c3f182ff1799 0x3872187c00511a2 0x119441684bb01ba 0x27446c881871a76)) (q (w 0x144ae8683160e 0x1f9c5ad8806830f 0x1974379818711de 0x62a187c30f000a) (w 0x5161878189028a 0x209c3e18d851601 0x144ae81870d06 0x1174594418783da))) (q (q (w 0x208c0ca87be8317 0x94c127865883db 0x98c2f8805d00d6 0x2b242a389fd04be) (w 0xbd44b783c1078e 0x12dc23281ed0146 0x61c0c485170782 0x56405081450316)) (q (w 0x26a427e80bd0872 0x1403983130a02 0x51633388d08143 0x1b2a0c3c66711dd) (w 0x258a127ccdb04fe 0x12240dd827f8746 0x9742fa85f700ba 0x1ac0d6865504ae)))))) (q (q (q (q (q (w 0x32c434585d91a2a 0x276c15f824f032e 0x10e426d818902b2 0x61c6dc8a991316) (w 0x13e428089a90142 0x2f4189807309fa 0x32dc06185fc8143 0x1b4c0ba41598976)) (q (w 0x9e422f41bb800a 0x35407f811e85eb 0xc3e1798ba2823f 0x2ddc1b682ff0e09) (w 0x2c143fb8833066e 0x135c23284bb01ba 0x2c1c32e89d10de6 0x10e40028d91094a))) (q (q (w 0x26a42b3824e8747 0x36e44ed84f918d6 0x28403984390746 0x93e3c086108143) (w 0x28603985010141 0x57c1b682b5061d 0x1a5c37980b30462 0x2c4c37187a31262)) (q (w 0x1419b8b070cba 0x201c21c88271b0a 0x239447781870a02 0x28603985e30142) (w 0x26a215ac2fb0ce5 0x3644196430f9316 0xf0425b84650872 0x62403989a90a2e)))) (q (q (q (w 0x1cc28080050142 0xe961878db88747 0x201c22b819b0f85 0xe8c27c85010a2e) (w 0x1cc0508189074a 0x17dc16f81c28143 0x336c15f85170436 0x1acc4d4856b078e)) (q (w 0x28416fc6150c7a 0x18545a243a380e6 0xcdc3348b52874b 0x135c3fb882f0e6e) (w 0x117e0028d91041e 0xcdc3348baf15d5 0x117c40388eb104e 0x145c06e81890306))) (q (q (w 0x26a42b783c719b6 0x1acc17586150c7a 0x1b2c2808465000a 0x18f435983a3074a) (w 0x1ce03980a10c2a 0x2860ac8c07057d 0x16bc61b8c33070d 0xe966c883208747)) (q (w 0x117e0028137173d 0x136e33186671235 0x22044c98ae51439 0x99c5678b8d0dd2) (w 0x1f7c17f800508ee 0x229445687ff1156 0xd5c11a44e19136 0x34840c484e10a17))))) (q (q (q (q (w 0x13860398d2b0a0e 0x207c3dd812f0fc9 0x143644d88a50ffe 0x1432288cd99160d) (w 0x13840d081ab0a16 0x34ac0398d210312 0x1471f811089c3 0x94c12585da8a1b)) (q (w 0xca4049805d00d6 0x2fac02883570656 0xb9421884610a1a 0x30c1c4854116fa) (w 0x12ec25b8af9196a 0x12845568a6f0bf2 0x1cc2708385093a 0x402028c0bd1a56))) (q (q (w 0x11943ad8b570a32 0xd2c04583730f26 0x229445687ff114e 0x1cc28584db1136) (w 0x1fda02ec0511a56 0x1ae06c87d50332 0x20d2045c6e511a5 0x141a5890f0a22)) (q (w 0x2f6695850a8127 0x14583810b1625 0x20543ca880c81b3 0x5f406c8de3025e) (w 0x2c2c27240d9800a 0x63c41a882d105e 0x17fc552410b800a 0x2c1c70f87190eba)))) (q (q (q (w 0x2034407819987aa 0x136c08588151006 0x2884272410b800a 0x22b43ff88a70202) (w 0x1ff2125c89b114a 0x22c0498c75165a 0x1426d835901b2 0x22c1ac810a8117)) (q (w 0x374142824b0542 0x2ab425d85f90a32 0x14402e849d0942 0x2f8c40f405180e6) (w 0x34ac57c84650872 0x1403987ff082a 0x8d202ec05109b6 0x103c202805d1392))) (q (q (w 0x14420a84430a0e 0x63c40a40519a56 0x1cc05e889e80bb 0x140cc405180a2) (w 0x19041758ace8117 0x1bcc3c986510bfe 0xd2c26a87371326 0x22b43ff83d50cc6)) (q (w 0x1444f889b114a 0x2f633188f08127 0x624039850b0125 0x2e9c57c84651a42) (w 0x144695843b1532 0x226c1cf881e8127 0x1cc11a835706be 0x227a049c0931a56))))))) (q (q (q (q (q (q (w 0x34ac03980930a16 0x11dc12b82348127 0x103c57c878f0b26 0x24c20a84430a0e) (w 0x256c54740d99a56 0x1e3c283840f01b2 0x24c20a8af90886 0x227a028cd2b00a2)) (q (w 0x8840bb409386ae 0xd7c14d40d9800a 0xd5c02880731136 0x21c2085c0050146) (w 0x65a0ccc89f06ae 0xd5c051422186ae 0x2294330808a846b 0x8d445688a71136))) (q (q (w 0x22e002810b00e6 0x24a085c6631a05 0x22c43880730116 0x1a0c0728bc88117) (w 0x6a44ae87df0f76 0x207c4408189034e 0x2a641af835b0a2e 0x144002889b09f6)) (q (w 0x1cc45688ab0cbe 0x1d4c04a86fe8127 0x182c32585531a6a 0x261c70488a30572) (w 0x1ba43b487850a26 0x2c1c4a289d11386 0x228441f888105e6 0x22b4455865f1132)))) (q (q (q (w 0xed41ad8005114e 0x14427d84ff1712 0x1cc44d80930116 0x28c1ab80050146) (w 0x6246ea408b800a 0x15bc4c586990c8a 0x1d40ca86f08127 0x1eec17580dd04e2)) (q (w 0x145c22b8d6912de 0x207c04988a7041a 0x1bcc051800506be 0x220444d86630cba) (w 0x13ec03988ad000a 0x22c11a80511712 0x1460028c23000a 0x22e02880730331))) (q (q (w 0xb7c45586670e31 0x28423288a5113e 0x6ea049c4fd09f2 0x30ac25f81d101ba) (w 0x1eea050c5230742 0x9e406e897f00ea 0x31dc02c833104ce 0x199c44d8a990746)) (q (w 0x141af881f1156 0x75433d824e80b3 0x6ec1a383430f12 0x247c072843d0d42) (w 0x140c782f30cce 0x1eec4aa80c68333 0x154c0cc87df0316 0x2844518059114e))))) (q (q (q (q (w 0xd7c40f812f031e 0x227c41f86490bc6 0x22ac17988a11136 0x143ff88810146) (w 0x29c4958df480b3 0x604097891f0822 0x6b440f8d231b66 0x60c66e830d0222)) (q (w 0x19a40c4821b0fbe 0x1b2c45385170912 0x15bc66d83cb078e 0x1acc55a863d05d6) (w 0x227c02c861512d6 0x26a427c84fd1102 0x226c04985010ffe 0x88400280730116))) (q (q (w 0x11740d1851680b3 0x22e1ab886c80e7 0x1ec2049c35710cd 0xcb2050c7f70336) (w 0x1ed454240a3800a 0xaa402c40c78b5e 0x2860e280a080b3 0x6060c4851708c2)) (q (w 0x16457c84430761 0x2d2c52087468333 0x7165fc8b888377 0x99c03681d104c9) (w 0x1b541b8817905ae 0x86e00286f312b2 0x5e20bac00502e9 0x140bb4179800a)))) (q (q (q (w 0x5ee002817a82ef 0x135a11ac00509b1 0x1426a424b800a 0x94e00284b0849f) (w 0x137214dc0050965 0x1420e42df800a 0xcae002841e85cb 0x1082196c0050835)) (q (w 0x145084373800a 0xe8e0028ac0873f 0x2cb21d8c00515d5 0x144a243cb800a) (w 0x106e0028578882b 0x2c0a20ec005128d 0x1432e441f800a 0x12c600289a68843))) (q (q (w 0x2572259c005160d 0x1456e44d5800a 0x13660028aee89af 0x2c4a26ec0051621) (w 0x1407044e1800a 0x142e002875e81c3 0x21e2286c00514b1 0x1456f4511800a)) (q (w 0xb9e00282e68a27 0x14222a5c0050b91 0x144a04509800a 0x15ee002891e8af3) (w 0x2c322bfc0051a35 0x146c34589800a 0x17260028d708b83 0x36a22e6c0050dc5)))))) (q (q (q (q (q (w 0x145c645cf800a 0x182e0028de08be3 0x24c20b9c00502e5 0x143d14611800a) (w 0x18c600286708c4f 0x1c5a31cc0051b99 0x1463c465b800a 0x19b60028dd68cbb)) (q (w 0x3872338c0051c3d 0x144a74691800a 0x1aae0028e2e8d4f 0x1cba002c0051609) (w 0x113c2ee8afd080e 0x1cdc4ac8174880f 0x1014538823501ba 0x15bc19246d3879e))) (q (q (w 0x6665448198864b 0x1ae436fc6631231 0x94a35cc6df139e 0x2a4c40e46df8e4e) (w 0x198c47146e39b2e 0x1bb61ac81ac8dcb 0x1fd2377c663112d 0x198c48346f18cc6)) (q (w 0x2dac30c8e068e03 0x18641018e0a8e0b 0x15bc126863d0c8a 0x234a38bc69919e2) (w 0x2e042ee472d8cc6 0x198c41a472f8b66 0x1bbc18386f08e93 0x65a3adc0f501ce)))) (q (q (q (w 0xafc382875f84ea 0x176430b8b348e0b 0x2b1c37747678c7a 0x1d6c14282db0ea2) (w 0x19042fc853905d6 0x2ab430b849d0a32 0x164c12b81968ea3 0x103c20284770e0a)) (q (w 0x1cb41c88751070e 0x1d2438086b90dca 0x1bbc0368acc8e0b 0xbac14282db085a) (w 0x1d4432085f90712 0x10143c785070c2e 0x1b943a4870515fa 0x15445c485170312))) (q (q (w 0x1d9c2b287010ae2 0x2a342fc47058d72 0x1d9e30b849d0c82 0x243a382c4390e09) (w 0x1c5c382476b8cc6 0xe6c38347058d72 0x2e240d481a70ade 0x2a443c784b68e0f)) (q (w 0x1d2409786d28e2f 0x20540cb818906be 0x14428b86c50e0e 0x198c38280bd0d72) (w 0x266c07f8c4c8da7 0x2a040f18089035a 0x198c0cb86d30856 0x14428b86c50e0e))))) (q (q (q (q (w 0x14638280bd0d72 0x1c3c5568a770ded 0x3432369c3cf065a 0x1d9c294800701f6) (w 0x1d4416d83290e92 0x128c24e85930bf2 0x15443808641156e 0x1b4c63686170c7a)) (q (w 0x2c7438085510722 0x185c5c286e50c7a 0x145454c843b0e5a 0x10c422d8461089e) (w 0xa6a028c6b900a2 0x198c43240fb9372 0x1a646788203049a 0x8c1e6420388b6))) (q (q (w 0x1864101402d805a 0x2a242b7863d0c8a 0x18f2028c6b900a2 0x144101c61513ba) (w 0x2c69642db8d72 0x11542e983268653 0x14a64ca85108877 0x174e34f89d10495)) (q (w 0x10ac1d9832907ed 0x24cc6ca4329885a 0x11dc28346b982ea 0x1bde03a81788da7) (w 0xfac2928caf198d 0x9940cb4705874e 0x1c3e1af88308e0f 0xcaa382c3ed0e09)))) (q (q (q (w 0x2f7416f4751977a 0x20c41af887a8ecf 0x71627681c48ee3 0x31623c3c2c50619) (w 0x5da3c6cbdb125a 0x1e560968cc1125a 0x1ce23cdc1091415 0x15bc24f473987da)) (q (w 0x341224fc6450c82 0x15da312c3870c4a 0x4b40bb457799b6 0x1e963108b508f47) (w 0x936561824d15b1 0x5ec3e0c9590841 0x1bcc3c989868fcb 0x198c19c8421082a))) (q (q (w 0x20440c787709037 0x270c25948399ba2 0x1f340ca8770908b 0x64c38747719072) (w 0x1c3e43d87710fe2 0x28a3b8cc9d085d 0x31dc4d447f188da 0x2146218832c9073)) (q (w 0xb7a42ac277032d 0x146c4dd4865957e 0xdc183812490d3 0x1fbc44887cb0356) (w 0x1d2c5908b0101ba 0x319a092c9a902ea 0x7842cb809f04b2 0x178c388487187d6)))))))) (q (q (q (q (q (q (q (w 0x136c085805110ef 0xe24073835090f3 0x6ac3a4842d0de2 0x260402881a3013e) (w 0x15bc54480bd089e 0x68e08584db10f2 0x1d240d6875b0f6d 0xe1c2518b891302)) (q (w 0x2f41c48351080a 0x15bc57e83cf1512 0x313c22786e510f2 0x42c26d80510bc6) (w 0x3a41ae86ee8947 0xd4425180bf0de2 0x2a241e780bd0712 0x1442f18c4f15fa))) (q (q (w 0x1b9443c856f089e 0x33fa251c10b09b6 0x149c047827d18ce 0x42c02885e3189e) (w 0xd543ff475b89b6 0x2d742e08ca50dde 0x1b43ad87490f6f 0x6240d184a3085a)) (q (w 0xfdc5c485711302 0x1cdc4ac84050cfa 0x113c57e83cf049e 0x14423685e3189e) (w 0x21e42b78a89017a 0x68e08584db0dca 0x1d223adc7b70179 0x624036875b030a)))) (q (q (q (w 0x15bc5448b891302 0x1d6e08584db10f2 0x33b42518027014d 0x1774208875b085a) (w 0x93c39b89590346 0x2f41e7867d08da 0x15bc5c48a8915fa 0x178c2278c4f10f2)) (q (w 0x1b9426d810b00a2 0x29e20283f4804f 0x3d437881a10e91 0x198c45641a381d2) (w 0x149c207858e8823 0x42c02885e3189e 0x2cdc37844a389b6 0x295414d81190dde))) (q (q (w 0x1a6c34289b702be 0x14444ea87370e62 0x198c4fa88150106 0x42c02880bd08da) (w 0x327c0cb411989b6 0xe1c25081190822 0x145c0c480a70946 0x313c38083910a4e)) (q (w 0x34ac013872d0bc6 0x136c08580510dca 0x4642ff8cce8947 0x1c843b982270822) (w 0x68c1a8829b079e 0x14405e846d0312 0x1e420d1c4db0216 0x4642508387081e))))) (q (q (q (q (w 0x68c37783550822 0x145c0c48d2b0946 0x313c38083910a4e 0x136c08580510bc6) (w 0x46637280270e5a 0x178c08c84c11511 0x46626d810b00a2 0x178c08c84c11711)) (q (w 0x46626d810b00a2 0x2f423688690ed5 0x2b442a8856f1512 0x1c04013872d0dca) (w 0x42c02885e3189e 0xc9a08cc11909b6 0x2a242508527163a 0x136c02885e3189e))) (q (q (w 0x2a6422d8455004e 0x2f20d1c10b0232 0x1d3c3898d191512 0x1c041c8851b0a72) (w 0x136c02885510aca 0x10c4013872d0dca 0x1dac085811908b6 0x21d408c42278346)) (q (w 0x2744127440f8216 0x11b41ea8d190e1a 0x42c028840f017a 0x9c39686e509b6) (w 0x68c3b581190862 0xe445a68700817b 0x68c2928227017a 0x1442f1811908b6)))) (q (q (q (w 0x1cb437284db0216 0x313c2214027804e 0x9c260844f1532 0x42c26d80510bc6) (w 0x145c24e8c00817b 0x266a08cc027017a 0x313c0cc86c50cc6 0x42c02885e30982)) (q (w 0x68e05e802709b6 0x15c43cd830300fe 0x66438b8ad70e22 0x46c08c81ad189e) (w 0x190428b849d0976 0x130405e8b890942 0x136c02885e3004e 0x9e46a9407f8216))) (q (q (w 0x7346d9819700d2 0x4640d6807f061a 0x12ec320811b15ae 0x145c1c2849d0942) (w 0x1c5c38885711712 0x9c2608c4f0332 0x42c26d80510bc6 0x23c0d64069817a)) (q (w 0x27c0e683091436 0x2fc13a809080ff 0x27c03f830d001e 0x23c4f481ac80ff) (w 0x18ac16381cd04fa 0x6b2047c09f0c82 0x1fc05fc30706ba 0x27c01d81a3011e)))))) (q (q (q (q (q (w 0x1b4c1c384050856 0x145c5c48a8900d2 0x15c462781990d8a 0x9c26080bd0e22) (w 0x42c26d80510bc6 0x73408d8c5280ff 0x123c0d6827d0976 0x1fc00580870112)) (q (w 0x1b4c202842b013e 0x6642b88069070e 0x2e246278a890e22 0x9c26080bd0a2e) (w 0x42c26d80510bc6 0xe6c4308b7a804f 0x26a441b8c93188a 0x113c36284eb09fa))) (q (q (w 0x20dc4d44051804e 0x9c034c4eb0406 0x19a439d407f80a2 0x1b14216842700aa) (w 0x56c25b84bf018a 0x1fe013807f0a9e 0x21e1c184231b71 0x1fc043806900a1)) (q (w 0x199c4554051804e 0x17cc19782c900d3 0x55c5268ca30cb2 0x276c0488c6704fa) (w 0x1b402a818504ba 0x10b43168573079e 0x296c60685d91522 0x113c4d485011816)))) (q (q (q (w 0x13ac0c389810312 0x1fca03fc0271b72 0x33c08b80dd0246 0xda40af829b05d6) (w 0x1cc4379869b136e 0xcdc09b85110e6e 0x62428086671026 0xf141c481871302)) (q (w 0x2dec1e18ae104ce 0x9c4d484fd09d6 0xc4c5af8db9089e 0x199c5b58916810f) (w 0xc4c5af808708da 0xe7415f818709f2 0x26a427e84eb16f6 0x21e6dc844f004e))) (q (q (w 0x144043822100d1 0x9c03f85af0caa 0x319451f407f9b72 0xd5c11540878bae) (w 0x23e1218053045a 0xa02043c087004d 0x1fc047808704ae 0x23e4d08026810f)) (q (w 0x16e42b783f715f9 0x2b642ee85df00a6 0x33e3348910817b 0x1fa085c30b0359) (w 0x11b447541178c7a 0x2f0a08cc66911ba 0x14fc0f9829b003a 0x1de41ed894b0e4e))))) (q (q (q (q (w 0x146c2f4850b0eee 0x23dc47589091202 0x19a446e88571176 0x33c08b85ff0232) (w 0x6e41da80af13ca 0xe2459c8afd19da 0x18bc0298b7b07ee 0x23c05e84fd0422)) (q (w 0x9c028807f010e 0x2f638a8b7a810f 0x9c04784fd010e 0x48c31d8976810f) (w 0x376c06d85751afa 0x1c01680290046 0x9840c289ef035a 0xb603f8027085a))) (q (q (w 0xc3206dcc870359 0x87c06d81a106ba 0xc2c37640db8392 0x36e06d8d7d0452) (w 0x8741af810b1af9 0x18f4322862301b6 0x1fc4d4802d0786 0x13e4280851700a6)) (q (w 0xc246be402d804e 0xb404340db8616 0x2162016c0271342 0x2b642ef85b90ade) (w 0x362a043ca650bba 0x2d02085c0870baa 0x48e4d48117864a 0x2dea0abc02700fe)))) (q (q (q (w 0x13f403f8645158a 0x158c2934185804e 0x6142db85911352 0x9c03f86b3005a) (w 0x6163348e00805b 0xb40c28d3f1351 0x58c0ab802700fe 0x155a016c02700fe)) (q (w 0xc240d6863d0786 0xb428b807f0c46 0x140427c84fd070e 0x2a040cb4163804e) (w 0xe240678351079e 0x6b41e689e501d2 0x82410588910fde 0x58c70083050616))) (q (q (w 0x19a446e88eb070e 0x13e428b807f00a2 0x9c0ab850109fa 0xf3c5f84163805a) (w 0x2c8434f89d1046a 0xc340d0882f1bc6 0x203c47581891122 0x1fc31e856b017e)) (q (w 0x73401685170a02 0x14446e81630392 0x13e427e8669070e 0x2c820c2c157004e) (w 0x6844178de30ba6 0x23ac0c48891061a 0x33c08c80bf101e 0x19a446e81850c2a))))))) (q (q (q (q (q (q (w 0xb40b181cd0392 0x14401385170a02 0x229a016c15700fe 0x23c016407f851e) (w 0x2fe08b84f2805b 0x9a08bcc550c89 0x2432016c02d09d6 0x9740cb41578cce)) (q (w 0x61633387f282c7 0x229a0d1c6671025 0x19a4407420b8cd2 0x87e33488ea843b) (w 0x1fba113c669105d 0x19a446e422b8cd2 0x302c04f842c8487 0x1a2c0cb427d8bba))) (q (q (w 0x2dec1e184f90503 0x262c13e84fd0b5e 0xb404789a909d6 0xa8468e427d804e) (w 0x33c30a86b316e6 0x274412584650232 0x9c1218abd0d3e 0xa86115821f1b72)) (q (w 0x279455b856b17e1 0x4641e780cf0c2a 0x39c105820f0eaa 0x4bc02882430542) (w 0x1cc0c4822b044e 0x87410f85170316 0x140413e8db9070e 0x9c27584f909fa)))) (q (q (q (w 0xc8a016c08f005a 0x2412028c23f046e 0x19a448040738cce 0xb433488cc811f) (w 0x8ae0c589a88417 0x1d5c047851903e5 0xe4c30a8acb0bea 0x349c1e880cf0dfa)) (q (w 0x2424232811908ce 0x29dc572824b046a 0x49434f86a113a2 0x10e41138de3031e) (w 0x215c6dc862f0486 0x26a41da88f71176 0x874275821f0cd2 0xcaa08cc0270a02))) (q (q (w 0xf4403c86f90882 0x27444c482350716 0x6b434f86a3012e 0x12ec06e811b02ea) (w 0x22ec42b846508d6 0x33c10f83b511ee 0x2fdc1e186450712 0x311c28b818909f2)) (q (w 0x4644d4802d00b2 0x13ac1138de31b72 0x49601385010cd2 0x17a428d83271211) (w 0x49412587310622 0x87c27e82271bc6 0x149c04780cf0a02 0x18f432a85ff17f2))))) (q (q (q (q (w 0xb402c8bf70786 0x19a44d484f909d6 0x10e40138db90232 0x33e365863c811f) (w 0x19aa08cc75f1819 0x2a642ec41258086 0x26a428a876c83e7 0x3640ab421d89d6)) (q (w 0x61c02c876d025e 0x1d427589a90a2a 0x6ac33387cf1026 0x10e44ed802d034e) (w 0x9c047830f0312 0x2fdc1e1828081b3 0x14044d48059035a 0x10e401684eb09f2))) (q (q (w 0x364013808f061e 0x87e33387ce81b3 0x39c0c281a70345 0x89e0c48179194a) (w 0x154428c8bd900e5 0x8746358bc5185a 0x13f427c802d0b5e 0x61c11386a114ee)) (q (w 0xc3c06c89e309d6 0x10e44ed8027011e 0x55c57281a280e7 0x89c34f89d100e6) (w 0x276c2758501030e 0x9c047830f0872 0x1a2039c0d913c6 0x55c0c38d8d06ae)))) (q (q (q (w 0x61453284eb01ce 0x87c23081ab04f2 0x278c0398075032e 0x276c187818901b2) (w 0x1a621c808f004e 0x15bc31e865503e5 0x177a039c4f91352 0x2d9c29240d98ade)) (q (w 0x39e2b889e51686 0x55e0a0886517b5 0x9c047807300d1 0x514039802680d3) (w 0x9e034820b005a 0x16ec69c827510d9 0x2d4431180e71b02 0x16e46258386805b))) (q (q (w 0x28fc1268ac31646 0x1e940738623005a 0x105461c402d96a2 0x5dc18c858280d3) (w 0x1ba44ac875d06da 0x12cc6838011032a 0x21452b84150842 0x3c132835700da)) (q (w 0xbac5cd8009001a 0x188468286410a36 0x366c1c381b71396 0x340048b151af6) (w 0x17547128b23001e 0x16642dd85b90b5e 0x12e42b8856f004e 0x326c0ca89d880e7)))))) (q (q (q (q (q (w 0x17ac166838906e2 0x29dc188853b0a72 0x126420a84b10dd2 0x9c32085ff06b6) (w 0x272c682851b0aa2 0x2439f8b9b162a 0x3c6be8b23149a 0x23e2e18571001a)) (q (w 0xbac03481891345 0x2e6c13c8011011e 0x3c00680091b36 0x99c25c8571004e) (w 0x17743af80730bba 0x1d7c2ee400980e6 0x3e236824a801b 0x1ac194806d073d))) (q (q (w 0x37421c802713b2 0x141424e80870976 0x190418181cd017e 0x16e41c385d50c46) (w 0x246ed85af0ade 0x42c3628b910972 0x188c32082c309e6 0x2625c856f0012)) (q (w 0x22039c46d0535 0x10543744009805a 0x9c047c36d010f 0x262278008817f) (w 0x42e34886b9113d 0xc9a0a2c5af0f69 0x226a0c2c58f0806 0xd6c436408b8116)))) (q (q (q (w 0x12f446141878012 0xf2c1c480dd0956 0x19042a882eb0a72 0x11942588a770c7a) (w 0xa3c2f585ef0bfe 0x221425883111192 0x9c004802d030e 0x22e00488cf0116)) (q (w 0x32c60d834f054d 0x17d42fb8ddb1b7e 0x61c35986150386 0x146c04541878012) (w 0x15f415f8187119e 0x22e01680091192 0x163c02d84eb014d 0x232c02dca4d0b5e))) (q (q (w 0x149a004c0090116 0x2601680090406 0x151a016c1930879 0x14e2045cb4d0782) (w 0x64c55e4187871e 0x70e393829a8347 0x12ca0f9c18f1005 0x11b438c420b8bda)) (q (w 0x5ec20c829a843b 0x4bc2bd421f85be 0x90e22985dc844f 0x5d2125c98b1711) (w 0x884032427d925a 0x18f43c3864480cb 0xa8652984d68503 0x166c3308415161d))))) (q (q (q (q (w 0xb0e0d089a2854f 0x19d2163c12f09c1 0xb4c16b82af0166 0x9ac37986d506da) (w 0xb26034842104de 0x30ea16bc2af0ce9 0x17fc09943038aa2 0x73431185bc860b)) (q (w 0x13e42b38d148617 0x7dc2b0430d9352 0xc660d3824a8627 0x1352192c2cd0771) (w 0x275c41943278e26 0xcbe1ea82de8653 0x2224442888f08da 0xd76422865286a3))) (q (q (w 0x25821b4c405084d 0x84c517438b804e 0x5dc1918045002e 0x1b6c26a868309c2) (w 0xc9c1f443c58966 0x1ba43c28ae287b7 0x10d421986fe87d3 0x1046300841a881f)) (q (w 0x106e1c886df09a9 0x16221aec33906b9 0x9b415a44238c02 0xad61b7836d04d2) (w 0x274011811d0071 0xf342a6842d03fe 0x15ac1ce85170c8a 0xe60c78b588047)))) (q (q (q (w 0x276084810f0e75 0x161a084c0270965 0x63c406410f8542 0x7fe17988aa823b) (w 0x1ffa150c02700d1 0xf363fb88070f3e 0xe2e44f82e30715 0xe2c1e6812f0469)) (q (w 0x108425986f313a2 0x10ce0c78812879b 0x10f64758141114d 0x283a220c339054d) (w 0x137222ac1c90b76 0x36d4113448f851e 0x128e4cb874c8933 0x3162255c66109a9))) (q (q (w 0x22e225ccd791366 0x12f61bb837b0b02 0x1bcc1b68b8913f5 0x1144216839b0842) (w 0x9c1ab80850e1e 0x245c1ad889305e6 0x274423282de89b7 0x24cc0a0869f1456)) (q (w 0xf3c38280dd11da 0x2143878a7919aa 0xd7c41883571152 0x255c38483ac8a17) (w 0x5043b3444d889a 0x110448c45119266 0xf8448583870e12 0x17fc28888ed03c2))))))))) (q (q (q (q (q (q (q (q (w 0xf3c2e1870f151e 0x2564216839b0856 0x1134259842113a2 0x2142e184db0a16) (w 0x20c41ab88a9004e 0x162c11643e186be 0x11361328053048e 0x177c2ee83a703d6)) (q (w 0x9e4653842b085a 0xd5c1f0891108a6 0x24620f5c08506b6 0x78448584f70506) (w 0x31bc09688ed1022 0xd7c44988310e82 0x11e20f0c70f06b6 0xf86129829b0926))) (q (q (w 0x27ec19c85011231 0x9c38786111152 0x13c6278881089b7 0x3d44ab88ed0762) (w 0x21446f81e118de 0x10e4418870f03d6 0x7020f0c35b1126 0x19dc19081eb8666)) (q (w 0x3ac0788077050e 0x1a144ac84e102ee 0x2042285c0270842 0x50409688ed09da) (w 0x25640f088cf0a16 0x22f420a84210f26 0x20c4387885b11f2 0xd6c44980270872)))) (q (q (q (w 0x9c4135887b0f9a 0x78645484db04de 0x10ac21680330899 0x9e40428d9d0486) (w 0x65c019c45306b6 0x5da121c1e11222 0xbbc19a844d91c2 0x18444ac80f105da)) (q (w 0x9c210839f00d2 0xbcc2df891680d3 0x121c39c445385d6 0x49c25d8b191992) (w 0x2f6c0bb88df11da 0xe7c4ac80dd01ea 0x10e4418870f0842 0xccc33944db804e))) (q (q (w 0x142e0b8858d0642 0x13841e587a11a5d 0x108434282870a16 0xcd43084287804e) (w 0x1ba4679828704d2 0x1bc0388027082a 0x114e22983708a17 0x23e445e850b09b5)) (q (w 0x10e4418870f10b6 0x3c43d0817689b7 0x19cc210839f12b2 0xdc41b682690666) (w 0x20c442d88f9117a 0x9c3878cf30872 0x3c4134844c8a17 0x10841cf806912b2))))) (q (q (q (q (w 0x216c47c88bd05da 0x9c21c88310e1e 0x9c3878cf30a16 0x1b4043835b1126) (w 0x65c1ad889309b6 0x90c3e680271152 0xfbc11285968487 0x34c467a8624889b)) (q (w 0x191432085270ae2 0xbcc48b84c10b7e 0x136e1ad889305d6 0x246426d808718b1) (w 0x21e13080270e1e 0x1541c384ef07e9 0x31dc53285930806 0x97413080870b5e))) (q (q (w 0x31bc28888de80ab 0x1c3c27988ed010f 0xd6c44984391062 0x24ac2d78593079e) (w 0x2ec212ec6e91326 0x16bc6058c770ace 0x345c133845289b7 0x2922229c0270e1e)) (q (w 0x1594132891704ce 0x136c12e84530a86 0x9c3878a4d0a4e 0x61212ec35b1126) (w 0x16bc69c852709e6 0x23b2229ca6518ee 0x1b64191814109e6 0x245c179836d0dd2)))) (q (q (q (w 0x29940a2833108a6 0x974108825718ee 0x9c21c88310e1e 0x15602a835b1126) (w 0xbac179869d122d 0x1c3c374879318b2 0x9212bc339004e 0x95a12ec96f0742)) (q (w 0x224c02a8919082a 0x65c488802706b6 0x1dc03c828680ab 0xdc4034833505de) (w 0x9c20a86e906de 0x4b427888ec80d3 0x12ec46f42578282 0x95c0ba874101ba))) (q (q (w 0x9c2108959093a 0x1c3c21c88311126 0x1a4133847684af 0x216c38784391062) (w 0x21a229c8bd11f2 0x10e4418870f07aa 0x20441798038810f 0x246442384f7122e)) (q (w 0x166404388ed06ba 0x114c12b8387181a 0xd6c449806904ce 0x1ba44ac873510f6) (w 0x242c20a842109aa 0x244412188cf00aa 0x23e445e802703c2 0x10e4418870f10b6)))))) (q (q (q (q (q (w 0x1b0c10c40559152 0x7862018408810f 0x34da10cc0e50009 0xfac4924243834a) (w 0x3d407d8b5c84af 0x114e13a8b148813 0x232c4648b931185 0x1ca26dc8c5119e)) (q (w 0x4cc40640738722 0x28246b681088267 0x1642277c8311056 0x1e8c41a42238446) (w 0x2f6a278c8ad102a 0xaa444a44f78f82 0x144621b832a8a17 0x1b7229fcc8d1109))) (q (q (w 0x3a412945438352 0x10bc201842c84a7 0x128e25183b08807 0x177a2a3ce4f1045) (w 0xe142f2454d84f2 0x153e30a85f4870b 0x3162011c4490045 0x6ac36e45578cc6)) (q (w 0x158e33386928ac3 0x1552208c65f0821 0xe0c22145558706 0x15ce331878c8887) (w 0x12ea2bac1b11679 0x63c3ca40cb8196 0xc4e29683128b23 0x19c225cc6630971)))) (q (q (q (w 0x18c32e452d8cc2 0xf3601383cc80c7 0x19b22dcc02706dd 0x30c06545bd8cca) (w 0x108e32f84228197 0x10ea1aec66306b9 0x18bc031443b889e 0xf360b383cc80c7)) (q (w 0x174e0a3804316b9 0x28da2eac2f31039 0xf7c2fc45d788da 0x15a62b48c988bcb) (w 0x6142ee82070bb1 0x2222103ccf50b62 0x1f22f6c7e701ca 0xbfc455407d9c2e))) (q (q (w 0x50444d45f38fbe 0xcba2fac823118a 0x32c2fe432f8282 0x36ec11445f78912) (w 0x170470d81768c4b 0x122415285fc8b83 0x18ee0b582e48c57 0x220232ec5d51065)) (q (w 0xbcc48941ff83fe 0x364431346679122 0x19b617985568cd3 0x8643f1467191de) (w 0x208c46288851136 0x20bc13887b08cfb 0x33607f80cc8d23 0x27d43ff834b1159))))) (q (q (q (q (w 0x114e13b84528d27 0x163e2c78e250b2d 0x1e2a34dc44f00a5 0x15941c28b510046) (w 0x1a766898196870b 0x348a0a5c3f10295 0x772350c5b7142a 0x1a8e2c781dd8c32)) (q (w 0x194c5ba823d0ce5 0x1b7e1b7836d03ea 0x15d20bfc33902fd 0xc7c02486e58462) (w 0x4346b546ed8642 0x1fdc19b83a4821b 0x28fc72f8c448ddf 0x397c4d246f18736))) (q (q (w 0xe9c515849d02b6 0x10b42028a7a8e03 0x295a382c15b0856 0x17de15f81970bee) (w 0x42216dc2db0651 0x20bc27283299386 0x2e243fb89a9106a 0x99c6f480a08e1b)) (q (w 0x194c1b5836d0b32 0x42420a89c30dd2 0x17fc31f470f804e 0x270c175865d0ca2) (w 0xd2c38681090e1e 0x1fdc4d488350cc6 0x18fe01582a91712 0x19a43c989d102e5)))) (q (q (q (w 0x5ce6c884150966 0x20b420a879309c9 0x20bc3308b890fee 0x6ea386c9a9106a) (w 0x88440f41bb851e 0x1c561a585c88e23 0x26a441a88311066 0x1c5e5c487f70c7e)) (q (w 0x1fdc4d4834b1069 0x27240cb47219712 0x38440f824f079e 0x2a2441384b313a2) (w 0x2e243fb84210d0a 0x1c8432985991062 0x18fc38684150f26 0x26a441a882f0cc2))) (q (q (w 0x19044df84ba8e1b 0x119423685e700ca 0x1c8432885ff0e1a 0x10843c986d50e2e) (w 0x20745448827082a 0x1984154863f1062 0x1c364d48835105e 0x313c41985c91061)) (q (w 0x26a441a870d0c7e 0x1fdc4d488350696 0x1c5441a463f9712 0x26a44198b890fee) (w 0x2114328470d9062 0xd2c01385ff0e2b 0x26a441a8b890fee 0x1904175808e8e2f))))))) (q (q (q (q (q (q (w 0x1c3438b8b3700d6 0x2e243fb834b004e 0x65a390c9a9106a 0x194c41685990446) (w 0x207c293834b09ca 0x20c4255873501c2 0x108434284150f26 0x2a24413882f0cc2)) (q (w 0x2e243fb89a9106a 0x26040cc40e18c7e 0x194c631824e8e5b 0x12cc0f4879313a2) (w 0x2604412846d082a 0x20c454488270e5a 0x384013863f0a4e 0x20d45c487f70696))) (q (q (w 0x27ac5ac40e19352 0x364452a86d90dd2 0x3840c48221103e 0x207401387170696) (w 0x209c418870d0e42 0x1fdc4d488351512 0xd2c38740e19712 0x1fdc4d4883505d6)) (q (w 0x132c68541e99712 0x185c30c8571070e 0x3840f486410c8a 0x11dc133898c83d3) (w 0x1fdc41a86410bfe 0x178c4d482db1712 0xafc55683870312 0x18660f480e10c7e)))) (q (q (q (w 0x2dac02c85f70e09 0xafc55686190192 0x20d4544818903d2 0x18fc5c487f71352) (w 0x7a628b80c981c2 0x17de2ff834b0e29 0x252c29c85190309 0xf6c26b8551105a)) (q (w 0x2c744118d730c7a 0x17dc0f48431089e 0x209c064872d104a 0x2e243fb88351512) (w 0x26a416d863f1056 0x2c5a064c0e10bc6 0x207c1a0866919a2 0x20b41e7819706ae))) (q (q (w 0x1fdc21883db065a 0x2a142cc8b8a83d3 0x26246b981e90fee 0x209420a879309ae) (w 0xb6c064882300b2 0x18fc41580e10bc6 0x2a2441389a9106a 0x20d20f4c9811712)) (q (w 0xb6c5c487f71716 0x2a142cc80e10bc6 0x14544d4863f0192 0x207c1a0845e85b7) (w 0x209c16d87930442 0x2e243fb88351512 0x7a60f480e11352 0x12841c38a9908fd))))) (q (q (q (q (w 0x32631f80c903d2 0x20bc33084630e21 0x20d43fb80e10192 0x2a244d48b89104e) (w 0xf3c28c8b3a81c3 0x26244a5832d0a72 0xb6e1af882e83d3 0x284280822b00d5)) (q (w 0xf5417243db8a02 0xe4428d8b3e88ff 0x4bc6c887fe8bef 0x26a230ccd85113e) (w 0xcdc401463f8ad6 0x221458087b88cc3 0x138426a80f50d06 0xfa626483e88e0b))) (q (q (w 0x1f0a386c1950f71 0x37c4444470f832a 0x2b613b80ac8e23 0x203c40985791015) (w 0x20bc0c7880e8e2b 0x1c8621b8b708e2f 0x23ac4848b931201 0x239a396c8dd1222)) (q (w 0x23bc47488d50bee 0x1b1417489a48bef 0x1cde17f87d285d3 0x1ce61fd83ff0b01) (w 0x14ee0fc81f10a75 0x3661c38a3f01b1 0x12042fc87a90c81 0x112c51f8af10c2e)))) (q (q (q (w 0x3074103444b87d6 0x229428d88a2840f 0x1cfe692888e8903 0xdca130c261032d) (w 0x62c54447498e26 0x1d5604281968e9f 0x1d5e3e58195105d 0x1eb2386c70d1039)) (q (w 0x1d6e0c981950632 0x5523b3c14512f5 0x5561c18ce109ea 0x235a3b5c14105bd) (w 0x14ac47288f91aaa 0x175c3e847778a62 0x209a2ebc7c30f9e 0x2e4c416470f8e1e))) (q (q (w 0x20ca3bcc82b104e 0x1fba3c3c7f30326 0x1e2e417843d0346 0x164a316ca3f0c59) (w 0x145a029c3ef00a6 0x414050818912a2 0x18ec11a43ef80d6 0x154c1c881e88c77)) (q (w 0xf544068acb1016 0x135c4e889890c76 0x8ac01384330212 0x203c3fb80a100d6) (w 0x1544289880c83d3 0x7a4547863d1596 0x200c21884a1093a 0x1b740c585171a42)))))) (q (q (q (q (q (w 0x1ac115805d0312 0x203c17187f70142 0x62436e41818302 0x193a0c5c0a11006) (w 0x34ca0f4c36b0b8e 0x289231dc2fb05fa 0x35842af8b33055e 0x169c30086650c6a)) (q (w 0xc442d286fd0c76 0x12c42e484230f26 0x20043fc8809082a 0x1bf6300852d0cca) (w 0x201c40284e9180d 0x152c232846b08d2 0x19ec24887450a3a 0x108c15985a71666))) (q (q (w 0x20043fc88090b92 0x7e4300852d0cca 0x15e433286370c66 0x10543c241f98c02) (w 0x19942e1871503f2 0x17420fcc8130c02 0x15741dd863506c6 0x88c3fd42b38cca)) (q (w 0x124c2a585190d26 0x1e142cc82b30dfa 0x10542e484230ed2 0x1994296880d03f2) (w 0x7e640986010c92 0x88e0c486dd0141 0xb3c44588830789 0x9b415681b10166)))) (q (q (q (w 0x23c31385cd09c2 0xace331833903a6 0x338a1ddc4391065 0xba2234cd591646) (w 0xe9e02c82e9874e 0x1641d38b87147d 0x12462f2864088d7 0xf7e32083df0bf5)) (q (w 0x11f430b84910975 0x12ea296c3870923 0xf7e23e861707be 0x1cbc2ee8dd90451) (w 0x11142a483e30b62 0x45e2b881168a93 0x12da1f2c38307c9 0x1d841ef45719776))) (q (q (w 0xfcc1c343df88fa 0x12dc2a0815887e7 0x5642a0862a82b3 0x14742a54159896e) (w 0x19dc53187430c0e 0x29722a0c3d707aa 0x352c42945e58862 0xd722fdc1b1036a)) (q (w 0x22ac48686338b36 0x5d403887a08c6f 0x6a43ba466382f2 0x1bf643a85168ccb) (w 0x15238acb9511c1 0x2d416f405586ae 0x135439a813b09c2 0x18603083f68e5f))))) (q (q (q (q (w 0xb521fbc3ff0b55 0x1b5407284e1062e 0x15443d43ff8842 0x1d344cb87a280ab) (w 0x94e26482528b57 0x87a0a2cc770289 0x299210fc46f01da 0x2342174145828a)) (q (w 0xf2a046c3eb0752 0x9c270808f062e 0x13262e981748753 0x28f22e9c3570fbd) (w 0xd5c3ed47618552 0x1f741ad87da8f1b 0x1e5633287ac8f23 0x612153c601054d))) (q (q (w 0x197c1c64185889e 0x197c20a87930fe6 0x1e343ef87f30fea 0x30c0c18110871b) (w 0x2aac6b286fd0bf2 0x117c3c9479b890a 0x16643e98341162e 0x1f7c32f8a851712)) (q (w 0x16422787e70f1a 0x180402a85ff0f36 0x117e3f987f5071a 0x1bc664986f10fb1) (w 0x113c362845f0706 0x180402a879b00b2 0x1fcc3fa838d0bfe 0x60c3ea438d8552)))) (q (q (q (w 0x13b404b81ac88bf 0x1f6a04bc16700b2 0x117c04b87ad0d16 0x13044c580591556) (w 0xe340cc84430ade 0xe0c37884c0812f 0x2b3c097827c88bf 0x3740c481830faa)) (q (w 0x128425d864105d6 0x6b213ec981093a 0x10ac04f87db1502 0x9f41c386d3080a) (w 0x2a245c487e70fa6 0x260422786c508be 0x25e3fa838d012e 0x11aa04fc44f05d1))) (q (q (w 0x159c027427d923a 0x127413e8bf71512 0x99c5d9404f896e 0x9f2174c5df04fb) (w 0xd6c51e427d8312 0x1e640cb87890c6a 0x9f42ee85990c9a 0x197c30082e90aa2)) (q (w 0xe9c02a8c4f0fe6 0xe845c48a890fa6 0x1fd428b8189009e 0x66c1d8404f812e) (w 0x1e743ee8959021a 0x43606e8b4b0376 0x174a0ddc3271a31 0x1f4c25d8197021a)))))))) (q (q (q (q (q (q (w 0x2a643f984fb093a 0x15402784610f5a 0x43604b8c4f0fea 0x116c0868a890fcd) (w 0x6ec3f3410d809e 0x197c3f187ed1512 0x1fcc25b83891aa2 0x116c0868b8508fa)) (q (w 0x27c02784311532 0x11aa027c7f5012e 0x1b14378409789d6 0x13ac27c851500b2) (w 0x27e027830f1352 0x60c3ea8027058d 0x1f9c18780dd0312 0x13c27585010fa6))) (q (q (w 0xac43018558821b 0x17bc3f98739046e 0x18f468c85390b02 0x26244a58a530622) (w 0x2ba439987310bfe 0x12ec232824f09b2 0x1fb428d83d5021a 0xe241e187e30eda)) (q (w 0x1f843eb8bf7106e 0x26a454c87eb00aa 0x27c02784eb0fce 0x13a086c04f09f2) (w 0x2fe44d4418389d6 0x27c0c1810d009e 0x27e31f89e4809f 0x1c0402c84e701a1)))) (q (q (q (w 0x60e28087d2821b 0x35fc3ea80270072 0x199409687d2846f 0x60e19b818284fb) (w 0x196a11bc761046d 0x9c43ee87ad04fa 0x1fbc0c1836f0552 0x1ba46bf87d5009e)) (q (w 0x1aa0c1c027082a 0x1546bf81830a02 0x9c40ca81d28307 0x4b432d879084fb) (w 0x9f43d686650fa6 0x1fbc0c187f50672 0x35fc3ea8027009e 0xd9c2e8418380aa))) (q (q (w 0x60c3ef42c78c6a 0x1ac0ca87948307 0x12174cd7f0faa 0x359461787e701ba) (w 0x2a2420583a6864f 0x5fc1ef856b070e 0xba43ef809f0fea 0x28f4047417f8306)) (q (w 0xce4154808f804e 0x5fe0bf87df05d2 0x13ac086827b00b1 0xc9c0bf87f509fa) (w 0x1f543ef818305d2 0x1f7a086c0271afe 0x23a0bfc6e9046e 0x5fc3fa833906b6))))) (q (q (q (q (w 0x23e0cb82e90fbe 0xd6c2bb8c930221 0x1fd44f289e71352 0x15540ad86c51322) (w 0x13c3748793011e 0x60c3ef8d7f004e 0x23e0cb810d05d2 0xc8a0bfc0270829)) (q (w 0x126c30742378aea 0x1944096815f130e 0x1f4c34986a50aae 0xed427584ed0fea) (w 0x1e4c047819900b2 0x4340bf86e90d2a 0x1f7c0c185e305d2 0x1fbc3f487e10fae))) (q (q (w 0x35fc3ea8027009e 0x10a402c404f8442 0x1d43a886f6811f 0x60e6878054821b) (w 0x19c56a427b8712 0x152174c4470806 0x1d444243279972 0x1d4468436f8f72)) (q (w 0x13ac05e438d8f9e 0xe9e072804e817b 0x10aa1efc3811b05 0x17f402a4403889e) (w 0x177460687b4880b 0xcec14583208817 0x10a661680548677 0x363a223c0f500c9)))) (q (q (q (w 0x1d471543a7874e 0x1be463e81ba88bf 0x85c62b86c1072a 0x12c453b83d5021e) (w 0xc641d341bb804e 0xe566268054842f 0x1974235c6910541 0x2f627e80bc88fb)) (q (w 0x229c4af87170c21 0x1d3c02c449b804e 0x1d3c05044c18dba 0x118428b44d980d6) (w 0x9340e584688a2b 0x63c3a781808397 0x60643780a100d6 0xac2ff8d2b151d))) (q (q (w 0x10543c984e50ca2 0x8ac3a788350696 0x28403587f7105e 0x13040c0402b804e) (w 0x2840c4802b0303 0x604035402b80d6 0x1a9a0c0c1890142 0x131c21a85d106ce)) (q (w 0x1da43c989870aba 0x20d41a584150dd2 0x20bc41188330456 0x1fdc4148821102e) (w 0x1b74260886f0302 0xac03580a10312 0x262c070402b804e 0xac0c485148303)))))) (q (q (q (q (q (w 0x1a2402f402b8142 0x8f4020809901a6 0x57c3298b7508ce 0xd2c5a3861102c2) (w 0x10543c986950dd2 0x1d2c65284b313a2 0x138407684d50d06 0x1afa020c027025e)) (q (w 0x6543e3405f8612 0x20d4290881e8133 0x1ec40c987ac81a7 0x6740ca87d4825f) (w 0x18042a5412f825e 0xaaa0afc02708da 0x16942c4424d8282 0xf5c16f42ab804e))) (q (q (w 0x4ec10f4367827e 0x229c59f88a2843f 0x302430f8aca882b 0xa3c17686ec886b) (w 0x273402a44b383ea 0x77629181dc8983 0x152242c48500a9 0x187402a429f853e)) (q (w 0x15562fc805489cb 0x1492291c52300a9 0x9c1b845258bc6 0xdae013836a86e3) (w 0x1522aec61500a9 0x9c31a45778c36 0x120e24180548b13 0x152245c48b00a9)))) (q (q (q (w 0x9c2e544898912 0x174e013864e8b97 0x1522fcc0270ca1 0xa9402a45fd8c2e) (w 0xa8e1518054854b 0x17421b6c02706d9 0x9c1cf45d1804e 0x183e5398054873f)) (q (w 0x152293c5e30a4d 0x2d5c02a4615955e 0xf2e01383ca8c2f 0x15230dc0270f05) (w 0x178c5fb461d9812 0x18d65c280548c3f 0x152326cc1700a9 0x9c20e464f927e))) (q (q (w 0x10860138420883b 0x1352258c0270961 0x9c26b44d5804e 0x1946013871889af) (w 0x1372329c0271829 0x2ab402a44dd804e 0x1a2659780548cbf 0x31a2270c02709c1)) (q (w 0x178c6274695804e 0x1b0660980548d7f 0x152362c5e317f1 0x178c58446d3923a) (w 0x1be62f18c468de3 0x20da380cb6b00a9 0x9c2ca47198bc6 0x5960b280548b2b))))) (q (q (q (q (w 0x152398c0271729 0x1a1c02a47339976 0x1d2e5db80548d0f 0x1523a8c0271981) (w 0x9c17347618ede 0x152e013854a85cf 0x14223b6c9cb00a9 0x359402a4509804e)) (q (w 0x1e0e6b180548edf 0x1523c4c5e31aad 0x178c314478d9832 0x1e4665b80548c53) (w 0x173202bc05700a9 0x9c6d545cd804e 0x1e666d180548f2b 0x1523cdcda100a9))) (q (q (w 0x9c308479d9556 0x1ace35980548c23 0x1520b7c16f00a9 0x2acc02a47a5942e) (w 0x1eb60138bca8f53 0x189a0bec02702f9 0x9c6794627804e 0x18e601386388f6b)) (q (w 0x196a3dbc0271c11 0x178c031465b804e 0x1f06565805480c7 0x1523e6ce3500a9) (w 0x9c35347d99c66 0x1f6e0138b168d4f 0x35123fdce6d00a9 0x9c00248058bc6)))) (q (q (w 0x71e0e38054800b 0xb2408ce6b00a9 0x16402a402d804e 0x86e013821a80b3) (w 0x28a068c0d100a9 0x9c23140a3804e 0x178c1d6446380aa 0x836013820c875b)) (w 0x1523f8c0270fe1 0x8259c16 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,409860003831472150),(4,139104932995150),(6,132506990543021),(7,1558308699096408090),(8,657604719695413264),(17,136904701501641),(18,8892371089404626256054),(19,129),(21,133601267253281),(22,270246216292581401),(23,127008761372807),(25,1085481322133446801),(26,837755302798901281),(28,11806492700365767827485),(32,37782289562233528018788381),(39,14429650968),(40,1414190210337841178),(41,1062978718636040331),(42,1982578),(43,986406527370879090),(44,119861197521010),(45,1139543212648317134),(46,1134992876326101023),(47,136903493329049),(48,70730204146717879035895949),(49,76171182108771461058199608),(50,14362787926),(52,2028436574840827119644608366379039),(53,86871888822305),(57,103367400792108542871592982),(61,193138594659002634868287946758),(62,856730678146176996345218301983),(63,8855274888140710928435),(64,1040445877024596103),(65,9298140883638609731611),(67,1819512526527094794),(69,8560329705974331482318),(70,8670956121173276352647),(71,133605092892878),(73,12550848566),(74,13577366650333038239821),(75,1139544312562639063),(76,1035907085977788447),(78,8855405529915917942896),(79,139104933011687),(80,86871888756769),(81,6107578394),(83,119860593516682),(86,9335137998015349252265),(94,1139539364089037007),(95,4026990624),(99,76473708761182573486997692),(100,132504574214174),(101,14429872275),(102,64987511238522682488291475),(103,9187577553474702426318),(104,8523382168583935721586),(105,96723363565939879458504734),(107,6789217058629136621718),(108,9187564032779678744752),(109,1121498023584948377),(112,13423067166),(115,1139547611097522345),(124,118477903405421912725274630),(125,1292580927314640918),(128,109412398870107956041179215),(132,416),(133,86446239720617418101612566),(134,827030392371196752716760342545),(135,576519582752784426),(139,136905372598441),(140,132506990485677),(142,1053928081825472543),(143,7932820613957418115208),(145,139104932995279),(146,117570471080877648846643206),(148,123615100178952994481725446),(149,1058466323049701515),(151,86871620321313),(153,916146356987535491015058538524),(161,11437526317883373985814),(162,1139543212648005808),(163,1825580289944514897476308764278790),(165,8966176086146227085451),(170,581898015011997952938223976583),(171,27506087995559712257204238),(172,73450840764776796531376275),(173,14228791503),(175,4612231017210795745367),(177,1450127),(178,986406529787306098),(183,8338910223695174844530),(185,391236205244074629058982805563),(186,1288047087694594070),(187,1288047087694594062),(188,1288047087694561294),(189,1288046537603203086),(190,9150404802557564420126),(191,413),(192,132501889859614),(193,1058472919313989746),(194,8892393622247847968977),(195,13208337187768711700553),(197,711654508266266652),(203,174),(204,126458267287752),(209,1288077324264357913),(219,91819019944070),(220,94018043199622),(221,9774940824157369249809953751065190916739494461450),(222,124804368777350),(224,14905419600110310195234),(225,1932092074401251350),(226,133056410869917),(227,74962293205176722878677106),(229,9187573055923462733992),(231,194621209362531),(233,68723436552224),(236,1324087979945549830),(237,1324114368224616454),(238,1121529913650503861),(240,7564079388915934544008),(241,113813010899089),(243,819750800968704134),(244,7708107969703015840642138135560248),(245,122105197404644304371384354),(246,927828394321231905),(249,927827290380050463),(252,9150287690829002579996),(253,1558295504352665631),(255,1116994974383554617),(257,139104933011697),(259,8892389113699075989684),(261,576524531696025650),(262,460562359671187540424050270239),(263,3357676749022323531798),(267,1085453825550311447),(268,38688983800832165461352473),(269,1072108970797892674968132771862),(270,4722884455656772526159),(271,856757880895007686586643243027),(272,187),(273,113810057953313),(275,10551947467966604615705),(276,837765199746654346),(277,16979796113),(278,1053944578930204810),(282,190221619118106),(283,52174349017582079009859652012376014858),(285,11843327642267988451354),(289,7416298266895443984529),(293,16174547101),(294,11585118278274758623263),(295,190221619183690),(296,1121528813870096557),(297,12618117929805699014681),(299,1058466322848489614),(302,8892371093252916822166),(304,1400975),(313,277328793864097631546246447120),(317,1058472917166080071),(318,563012079787958289),(319,118210990121095),(320,1121523862779265176),(321,1711436585461702715),(323,1115127104275570395223909618900013957127421958),(330,11289668611578937106450),(331,282280554095039643588122443794),(332,282270278373146871828672757766),(333,1540278906820018198),(334,2515308503280075520234416035397666),(335,99517816004722),(336,3758489632),(337,100617327632498),(338,102816350888050),(339,4612231017211802509372),(340,183),(341,68727262289997),(345,450647957179610338971116322833),(346,7870367246532081557994390608412689),(351,15705358563),(352,134702188298408),(353,139102113751193),(355,7627097173532032981500149702983713),(356,21269960407058144420950095176262762528),(363,2312442301262406305528384630046738),(365,131953140301854),(367,1558295504352788506),(368,120410348306460),(369,981871590655082529),(370,1504246261309063182),(371,517972787932479526),(372,62569475050789542951002254),(378,1085494517279613073),(384,614054529363309102598229131288),(385,1657452763560927249),(386,13651694059682874056754),(389,9335174029561348718773),(390,139104396042416),(391,16980517024),(392,3449203),(393,277330306866150144393750085666),(396,16174522521),(402,59822521210098784730594229708680224808),(403,1017933926738837618),(404,381),(405,1504246261309030414),(406,1504246261309063238),(407,104576031409769848825667615),(413,11585073224685896048666),(414,1058462474557808840),(422,2515266397298923014271456770277404),(424,7018293144695921571928420030791706),(425,9150422813659485626426),(430,8389492795),(435,12765556771658379026443),(436,114363102503110),(437,175925887434800),(438,175925887434784),(439,7600878292668978028559),(440,175925618933792),(441,1504245711217672206),(447,277328795044833386145847509058),(450,1121528814138876111),(453,96722109187342873920225336),(454,9150512881256066441231),(458,118207567519858),(459,12027664488512367419398),(460,14462706763836066160646),(463,17594266599438),(465,563016481593032760),(466,94906506713487256108621874),(467,83566574952471),(468,2176968032515577339926),(470,9298280541413661278323),(471,9187523510829667803318),(472,10551803340134145040406),(476,891425031574052344718489354278),(477,16643981342),(482,11693206324639258850398830625206598190873434079250),(485,30790016974870),(486,8043618171434928898079),(493,16979836961),(494,12175256455500821782538),(495,1139543210634739888),(496,846853145309220564801958363154),(498,1094501167718375630),(500,124528251687765581783891993),(503,968374535803076641),(505,75264598429080214484648136),(507,2515288693821595278891962281033762),(511,316931088352774505984667410457),(512,68457777383735339923533166140278956061),(513,132505044336782),(514,124258908258418),(515,596757829582484924594896044208),(516,26297162157928485549760526),(517,1139543212715114672),(518,9150404799260976144438),(519,123314603015258981840576578),(520,37783396492986989851140125),(522,886437612163849164542370693178),(525,4722830402015615115286),(526,66528238829624),(527,4612231017761558331496),(528,432),(529,68727597850732),(532,8707921675711564857458),(537,1116978477548183583),(538,76171477315286115515252917),(540,159),(541,8892389117548708970705),(542,8855419042361449373723),(543,247613398288011824690650169360),(544,563013732679901243),(545,126458267345102),(547,963870379506655255),(549,75264598474127206478651599),(550,1058470171138973835),(553,1085466478256726191),(554,9335169526511208628397),(555,14228791441),(556,132505379938449),(559,100949475365900790123454481),(561,563012631691485213),(564,9187564043223227007144),(565,8855148803290304872478),(570,8670956118424497135763),(571,16174915760),(572,12470512453668838203410),(573,986406530055807183),(574,74962256073004392680521758),(575,12322906976431257542670),(576,8634112156672665083962),(577,117112149532786),(578,120410953375858),(580,118211661160562),(581,120410684416114),(583,4722884429266077171738),(584,1121529912308179130),(588,3357676746823233151001),(589,8855274911783164182576),(591,1121528812528042168),(593,37781108803955435071840278),(597,28723617905),(598,1117024664621293736),(599,12617969311018801094687),(600,420),(601,6368961373795883989433495803322417),(604,37783174879837282938126358),(606,199027308986435),(608,1062978720179241074),(612,26125345419253054536899987026500122338348176130054),(613,132506923409581),(618,428),(619,424),(620,120407127719969),(621,7505090787060779112545627602010162),(622,32438948806682),(624,17594266632214),(626,139104664068210),(631,73148646198826344638726174),(632,708177871660773688811612012558),(633,16980336840),(634,14698479773),(635,4722776342873476685838),(642,16980181149),(644,32438814507037),(645,16643981366),(646,68723436568618),(647,1053921485226065969),(648,12322933991431280402446),(649,563012083009781840),(650,16174547089),(654,194620672491619),(655,194621209395299),(656,1441220604195176496),(657,129208120270962),(658,15705333875),(659,15436898419),(660,1418683915904180253),(662,9187573041627999568058),(669,1612345298024603689),(671,954863187298730038),(672,95792390568091402064855578647472985836203183930753030),(673,13892821137),(674,224308023345251),(675,927828394858102817),(676,8892389103253648261258),(677,63779392733266),(678,1085495067505189009),(679,1139547611231699154),(682,134154512908402),(683,1441220604195176480),(684,2454431560583041301546289728946210),(686,139104933027954),(688,13892788369),(689,1441218403963764753),(692,1085494518957334697),(694,14228390033),(696,9187577554025263587538),(697,37782289436121743336136718),(698,32040223802813787805122570),(699,139104664330354),(700,544999334170386520),(701,10551785325185745502233),(703,827014676003959742973000204302),(708,1693419988130267192),(710,117570471175457090184601610),(711,1058470170803470504),(712,38687803159658657807998990),(714,4243215057748501389391),(724,14905473674646081077292),(725,37781108803955435071840270),(726,13429788193594314154028),(732,175925887369248),(734,544997684231733304),(735,136905372786872),(736,86446239720617418101612558),(740,68727597850684),(741,1657386792527921232),(742,32989308665882),(743,10551803352778528759833),(744,1657386792259289136),(745,1711436585663037500),(746,819742001720664094),(747,7505115550092362133623752429551632),(752,1666466566462398514),(754,132498466873425),(758,8043600154838469697559),(760,66524144861216),(761,1116994972370288697),(762,8043708259925788049435),(763,59487983428382150590640564383324520527),(764,208915598835772),(765,1630431714076123171),(766,136905641074802),(773,563012083009732650),(775,986406529451376754),(776,4026925088),(777,921139219441970303187357696050),(778,124259512524914),(779,9298276030116244635762),(780,8043618172539943247899),(781,396364600662482975),(782,76171477279255118197964914),(783,981902930495455347),(786,56221766037669437796352171),(787,32989308600346),(788,9335169523759611019379),(789,1094498968694907027),(790,614091105900292572029103235270),(792,188022327369750),(793,68727060914235),(794,1121528813870293106),(795,9150639005135713271921),(796,355801964828868625),(797,63140865400600512946907182155287699490),(799,139104932929767),(801,136905574121529),(806,1139534964968824946),(807,1058473471284658290),(808,58829979664463),(809,931043344219167655751412547668),(811,1139543211574272176),(813,517946946456313882),(814,1116992773749678110),(815,15168348274),(816,927827290380279867),(817,7890565457472423925014783756255249),(818,1286289),(819,1117024661197946937),(820,47758325835439633890500650),(821,14351864145614343323654),(822,11806479223651947700256),(823,14499438098204019736582),(824,792356586586802898517040226336),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,4422075381114015667669158718980128),(831,3449143),(832,792729752825872427),(833,3514655),(834,3547451),(835,9187577556224219463794),(836,124259109585010),(837,1085495067773624465),(839,2028466291749516060052333485178886),(840,1080950781651591198),(841,138550948626493),(842,1745070),(843,3416349),(844,136905372541104),(845,132505044082827),(846,139103993348269),(848,9335174031210683383981),(849,9187573052624592257192),(850,1441220604195110944),(851,66527433523256),(852,14499591230488700059682),(853,188030850195478),(854,14794739135668052885538),(855,4125806661722910743014263376384913609589063714),(856,3187015),(857,139104932528242),(858,10884029392041627942946),(860,86445058993852977741291542),(862,30225285546889652440727562),(863,1135044011470151795),(864,1062978720179503218),(866,1040451375120064627),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(871,3039543),(872,1139543208688459933),(873,120410953269362),(874,3547447),(875,819743101433790518),(876,3383611),(877,3416379),(878,13892845713),(879,7870515857365493512158593484603424),(881,963870386419859479),(882,32040223802816536584192010),(883,711649014735487006),(886,6368939089060312379133258705018920),(887,94906506713487256041439262),(888,1135044009322422387),(889,3547457),(890,132502963200081),(891,10551893412126692392977),(892,981902930294153331),(893,3285347),(894,16175030432),(895,15052993570294320398402),(896,9003029041347177382002),(897,1116992772810154000),(898,510086307623607940697446146074),(899,96768433111182),(900,1139547611030405333),(901,1058472916629209118),(902,819742003264143393),(903,981871589849776161),(904,8043618185727237677083),(905,3514703),(906,29231460130434678420066483311014796621824894640134),(907,1080950782457413665),(908,981902930159935603),(909,13872496542763753201720),(911,3383639),(912,13577380161132188786705),(913,563013729122713632),(915,3514711),(918,7505090788874315469965556129333298),(919,4722776351119813894163),(920,1441184319908610073),(921,68312389450507019835555954),(922,3514715),(923,702645112874147868),(924,1630361895557537869),(925,1080944184179867760),(926,1116972981198831736),(927,8634112154473641828406),(928,10551929453568162258970),(931,11585118278274758623261),(932,1932087675817869326),(933,76171182131349938308202610),(934,11585118260681968443421),(935,14698094737),(936,1441184319573041169),(937,15089945614031377539106),(938,13892722831),(939,1080950781652107297),(941,1085453831523016735),(942,3416427),(943,16174686381),(944,559615093345517799776568885302),(945,15089999657227509891106),(947,9335137998015416565948),(949,12765556771658043711519),(950,1139547610090455154),(951,120410952753266),(952,8634058125027579117706),(953,3416435),(954,10738704529),(955,1666464917665529957),(956,7505070978810781734718419558088734),(961,1099002568590942322),(963,1116979579208007713),(964,9335169526508390031475),(965,708174246064032567532456902743),(966,1139534962686836850),(967,14161633480),(968,8338874179505261527154),(970,1441184869798633497),(971,122408203798455938494070850),(972,1049459124130234482),(973,986406529921523826),(974,120410952876146),(975,1558295503815794719),(976,117570471193471488694116358),(977,10551803340134145040398),(978,9335174026812368273522),(979,9298240006267967594703),(980,1058472919582457970),(981,1414162721943052317),(982,355801964828901393),(986,1441182120080048145),(987,931005871798895159290219675704),(992,1099007517198532722),(998,8486488680436113932402),(1004,9298127397581155958898),(1005,1711436585125765149),(1010,576477796478664718),(1016,63228026216474),(1021,1017931725567844466),(1026,626472622171607639805522198643),(1032,968388832742522994),(1036,9298244509316563935374),(1037,309521583996802971465259900962),(1042,8043744285425212391538),(1052,139104396075184),(1054,819735405792378934),(1056,837749804301860922),(1060,139104932995248),(1062,981864992377716826),(1064,1504317179809054790),(1066,16174686377),(1070,623996742093032377856596467912),(1074,1292583126337929242),(1079,14362001441),(1080,581900130853547722569569075361),(1081,1040445877025063113),(1083,138555177107571),(1169,196819561537571),(1170,113813011112078),(1172,3383655),(1173,3383583),(1174,2629919),(1177,10551947470165694996502),(1179,1058459725644046478),(1185,8486484160886587252763),(1188,1135039612953878729),(1189,3481959),(1190,1121514518809747640),(1193,1085496717980852429),(1195,116562259992721),(1196,3547423),(1199,1080949679992578107),(1204,113812742217870),(1206,1135043461982617785),(1209,72846340956976084891861126),(1210,1711436585998639164),(1212,2629947),(1214,1139543212648317130),(1216,16174932128),(1217,136905574195401),(1220,3481935),(1224,114859759901063630058643488),(1225,3383643),(1227,2580767),(1229,1134987379708313724),(1230,594245071879327059109264850984),(1231,14698553551),(1232,16980254927),(1233,16980238496),(1236,2072776),(1237,1139530563230318670),(1243,3449175),(1246,2547999),(1248,108207347069405839422177310),(1249,3416445),(1250,14315123807345938333762),(1256,3416411),(1257,4219253764885110406635521900691482),(1263,139104932995256),(1264,968388282987126926),(1266,139104933011688),(1267,139104933011625),(1269,16712106041),(1273,8486484121853924925523),(1276,1035930179346415677),(1280,13208413754460270542886),(1283,8633787858466026315806),(1300,950361788171845811),(1301,127008023134415),(1304,9298275992726473170974),(1306,1117021357562339383),(1307,13651153631026661179442),(1310,136351656902713),(1311,132505379938511),(1314,1058466322848465038),(1318,1139543212648317098),(1319,13651108582383788974135),(1321,3481963),(1322,11585073225236054728730),(1323,932341339932188702),(1325,1085497268072218825),(1329,2028466290842674116885172300431366),(1330,1139543212648169648),(1333,1711436585461702716),(1334,118211393167510),(1339,3449191),(1341,968390482010407111),(1342,1703969),(1348,1794248),(1349,16711614569),(1351,1121530463741853896),(1354,1135044011469906035),(1355,1040449725651320982),(1356,16174973137),(1368,1058466322915647686),(1373,120410617782426),(1377,1121528814205984976),(1384,1135039612953886928),(1385,13356005721448725102666),(1389,931042135182645058132356423741),(1394,12765628834200219279389),(1398,981871590654828571),(1401,1139539913509298381),(1403,26296202859679909463449626),(1407,284753715345052483775252078606),(1408,10551893412126692425745),(1420,118211392749703),(1421,11437373169657520209951),(1424,86441553801710807428620317),(1425,124806650757288),(1426,13208413748962376736809),(1434,15906537672),(1435,136905573720217),(1439,13208413754460270772294),(1441,136904701657257),(1443,1558295504352436253),(1444,119861130453138),(1447,1040455772629491847),(1448,136905574195431),(1450,123615100291544634567647238),(1452,11806492700365767835677),(1454,10551929453568162258958),(1455,14362820694),(1458,1121528264047263861),(1460,1441220608355901472),(1463,76473708761179823500034248),(1469,8634058125577939419334),(1471,282280554205729115229634494482),(1473,122407096840658888262115334),(1476,1638557),(1481,111829881547431942942285874),(1484,12507189738243388162054),(1490,819754099772031030),(1492,12618090910408166268998),(1494,1010267275345448851108805279782),(1498,8560329705972183711912),(1506,76473450479738995181469900),(1513,16711614581),(1517,10551947470165694996494),(1518,14429085719),(1524,9335137998015014060238),(1533,12618090908207934595091),(1535,14430126103),(1537,1121523315976626377),(1538,118210789040281),(1541,132506990485703),(1550,1085496717980950733),(1551,14429634631),(1556,1121529913046376658),(1557,127008761258150),(1565,1657386792259280913),(1566,11806479223655571611689),(1570,1085485721589465289),(1572,1121528814004502732),(1573,1121523315976560841),(1581,3357699279667662995478),(1582,828762947891413043),(1584,127008761233513),(1591,86441553801713007995387935),(1594,1116992773615460380),(1595,1139543212648112304),(1600,13355924648406880313355),(1602,136904701190297),(1605,1058466322848276625),(1607,12215115830),(1608,932356186829086859),(1611,12214255646),(1620,13651113095330338922551),(1621,12212194965348715659298),(1624,9335169526511208620205),(1626,98416425255046),(1631,8523413684433464967302),(1633,6789122481387425939603),(1639,111829918476942290041921591),(1641,11437499272096421175334),(1642,127008023109782),(1643,13208386729564038815782),(1645,128107534688406),(1647,8634058129426230091926),(1648,1058466322848104590),(1651,14027448477),(1652,13892845725),(1653,8634058074443668545626),(1655,16711852216),(1656,1121528814205796553),(1658,129207784546474),(1661,7600896314770914394139),(1662,8855274911783164182555),(1664,9298194954321929101383),(1669,810742502202261534),(1672,1094503917638443174),(1674,132506722140336),(1683,2028466291749516073564784185065478),(1684,1058470170803527855),(1685,138553096478876),(1686,7933045807683017572498),(1688,1085496717980590253),(1690,13577348635934797389872),(1692,1121528814205984944),(1693,1558304301049831450),(1694,1139544862318485692),(1697,9298276032309361516649),(1699,1765440743427858438),(1701,13355924648408021327914),(1702,4612208486017445126173),(1703,1819518574713471015),(1708,98967590600871),(1710,30225396254380090508771338),(1715,139104932765880),(1716,136903225057464),(1719,247604330274300416515931127814),(1721,8486430102296889712670),(1722,71032878391039350506381512),(1723,1040418382992457758),(1724,11437499272096421175318),(1730,981870484633411611),(1732,75264524642109965081100456),(1747,11437373169657520111647),(1750,94911671576630870917136428),(1752,711652309847171095),(1758,1035914785915191329),(1760,12322888959833724805134),(1761,13959946393),(1762,208915598770236),(1763,1121512869139513513),(1764,1324114368224616471),(1765,12765664862997775114269),(1767,1914089222441812010),(1768,10537345169),(1772,71335294263840300300902575),(1775,1135039057962598461),(1777,8855419025868774957083),(1780,132506990280849),(1781,41875732783973988844894913459260096719),(1783,8043744286519219970071),(1785,1085494517749383337),(1787,136905506594969),(1788,13208332681419566997542),(1789,16616688715104353277841031299877453839),(1791,1117005969499996217),(1794,98967926169768),(1798,708177872841491411418101317646),(1799,6862891436128740794384),(1801,9150566947541339070491),(1803,9298140900131283918875),(1812,8855148809893817745441),(1816,8486484144393913065499),(1820,1139497027656360073),(1821,1139547059864403996),(1822,2312442299146564760276648040136722),(1844,133605092925590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1522a7c54f00a9 0x80c02a483193ca 0xe601380388407 0x123a2c8c0270b21) (w 0x9c1e2448f804e 0xb2601382c8878b 0x2d6210cc0270431 0x344402a4837804e)) (q (w 0xad601382b4908b 0x87220dc0270835 0x9c087421d804e 0x1f9601387e4821f) (w 0x13ba26dc5e309b5 0x9c10544ef8bc6 0x211e61480548417 0x1c12396c5e30e59))) (q (q (w 0x1a8402a4705804e 0x1c8601387208d43 0x13da0b9c02702e5 0x279c02a44f7804e) (w 0x19f6013867c90b3 0x1520a5c14b00a9 0x18ac02a444b8896 0x1b7e01386de8c57)) (q (w 0x152334c0270cd1 0xfcc02a46a38d46 0x1dde2f1877687e7 0x1520f4c02703d1) (w 0x39a402a44918922 0x1c56013871490b7 0x1522a0c0270a81 0x56402a43e587ca)))) (q (q (q (w 0xffe01383fe82b3 0x712397c0270e5d 0x25c02a41c58bc6 0xb1e01382c6812f) (w 0x264204fc09f00a9 0x23c02a4027804e 0x14b62968054811f 0x1520e5c1cb00a9)) (q (w 0xac02a45e39bee 0x10d621a80548057 0x16e202ac1dd00a9 0x19cc19a831d0462) (w 0x1bcc17782ed059e 0x257c45341dd8d0a 0x218628d8d4a863b 0x1d1a434c2f1017d))) (q (q (w 0x1b346bc45298a52 0x28f415047478dd2 0x135c28d8dce90db 0xcbe232832e90eb) (w 0x21e645282e71145 0xf2a43dc55319ad 0x1e40bd487d851e 0x221e110888090ff)) (q (w 0x2202449c22b0f71 0x12c21acc34106b2 0x63c64b489d936e 0x6243ba48a98ffa) (w 0x233e6e888a8917b 0x1c364678c8f0e19 0x2e2422e819d0f71 0x1f7445481890a2e))))) (q (q (q (q (w 0x1b8c1cf419d8e1a 0x1b8c036839e88bb 0x22a619c80be8e1b 0x233e440819d112e) (w 0x235651e80930a02 0x108246bc3571101 0xe2430f48d992b2 0x117c21b832b00ca)) (q (w 0x13ec674853f06de 0x207433287b909da 0x12ac3898891191e 0x221a195c88d1122) (w 0xcac0d487b904fa 0x2244647881d112e 0x34a4440432b8a02 0x1d42bf84f708bf))) (q (q (w 0x100a29fc19d0826 0x14fc4428c450e1a 0x1354389881d033a 0x15fe3cf88d68a7f) (w 0x15fa386c889079e 0x15fe43384d50e6a 0xf5427b845f111d 0x117e0ce888506de)) (q (w 0x19403684c515fd 0x104c622840306fe 0x14fc2bf83fb08be 0x135439a88670e1a) (w 0x20740ce88831116 0x1f743dc85c30a4e 0x2e242768889076a 0xcac3328c8f034e)))) (q (q (q (w 0x1b8a195c32b0496 0x1ee437b8319038a 0xcac40e819d0cca 0x323c26a8683110a) (w 0x17bc1588002838b 0x2e0c3a1851d0bd2 0x2c409f801f09a6 0x144427b847f05ca)) (q (w 0x1ee41b786f71602 0x22140ce88831076 0xc4426a87130d06 0x22143dc84370962) (w 0x22240e288910cca 0xcac2998c8f103a 0x7e673800389da 0x2e240d3802311a9))) (q (q (w 0xc00f832b0a2e 0x7e19881448007 0x71637589c30ba5 0x1ee4647827d1039) (w 0x225a195c8910cca 0xcae440832b0a02 0x11721bfc4ed1111 0xdbc195819d0632)) (q (w 0xfee647881d0cca 0xfec22ec4ed00b1 0x15bc14043fb8006 0x113c18c8b89022e) (w 0x33a2195c32b07f6 0xcac46a83fb834e 0x2f6c332836e8657 0x2204647881d033a)))))) (q (q (q (q (q (w 0x24c46c837f0656 0x13cc2dd81188127 0x7341a786288233 0xcae21c802a839b) (w 0x3622187c189061d 0xd3e0e48d3904ea 0x207a1bfc75f0da1 0x2fa22fcda719a6)) (q (w 0x200c44d847f866e 0x20dc19b823a898b 0x23a440688a5026e 0x1d6419286128a23) (w 0xbbc356867b0efe 0xcc4205432585da 0x20fc192875f017e 0x8bc32485c31142))) (q (q (w 0xc4453b830f0b76 0x2f12205c2210962 0x1202091c4cb0246 0x48c317840b0442) (w 0x2fa205c1190a4e 0x1e240e681ff0662 0x88445141cd8b76 0xc3c16581cd0816)) (q (w 0x202c19b865a839b 0x33ac192440b9c62 0x6c410888e5149a 0x295418f82f3026e) (w 0x19242e18337106e 0xa3c293830f045e 0x29dc21086850de6 0x73420584b10622)))) (q (q (q (w 0x203209bc11906fe 0x48c09944cb8a36 0x16ec32c87890bfe 0xbcc26583248247) (w 0xcc412280bf149a 0x4dc3fc88090246 0x12c453b83110816 0x170c29381cd051e)) (q (w 0xdfc187822f0c92 0x116c3b341198232 0x159456182510a4a 0xc32091c5bb069e) (w 0x46409187890492 0xc3422a41198596 0x4663af81190406 0x48e16a8dc905a5))) (q (q (w 0x1ccc19380c30f39 0x34b41ac87228187 0x191428b82eb0236 0x13ac3fe88970c2e) (w 0x2aec1c3879b0126 0x12140ce87990c2a 0xc9c15287830bfe 0x20f409582bf0186)) (q (w 0x1e7455d876f01a2 0x30c19382a5090a 0x54c3b787608237 0x197c08d41338186) (w 0x594544411b8266 0x1f6c27588968267 0xec42cc869f1386 0x220440e87fd0b26))))) (q (q (q (q (w 0x4ac0a7814b00ae 0x67427180c1107a 0x12143ce80dd0ede 0x1a7c4e185f880af) (w 0xd5c44083b10682 0x13ac3fe889710ce 0x155440e85ff0126 0xfc40de8cb5020e)) (q (w 0x12140ce80570c1e 0x1e7406e876f0236 0xafc1d08a8880af 0x15e02b86d30236) (w 0x306279855d1305 0x13ac44b8b7f0e99 0x9b436d86e90072 0x164434f892b04d2))) (q (q (w 0x1d3c3dc836f1602 0x1b8c209819d1116 0x15c03280ed02ce 0x220404987fd025a) (w 0x4ae1de81868237 0x42209bc3110961 0xb14234414f93a2 0x9dc13a85bf16a2)) (q (w 0x39e073828082a7 0x82a0b2c2f306d9 0xca4535418788da 0x8be2cd8874839b) (w 0x916499814110c9 0x10ba0e1c1c309a9 0x44c014803109be 0x3145a482a9018a)))) (q (q (q (w 0x44e1ab88988063 0x91647882451159 0xe7a124c2f30751 0x21452b8011032a) (w 0x31406e806d0052 0x1dc423d842c8023 0x65c01884b50022 0x2441ab88408023)) (q (w 0x145c0c481ab02ae 0x2ac4213884d079e 0x1b401884b508ca 0xa437382a90222) (w 0x165a048c0c50022 0x6e40de8091084a 0x4600880c50052 0x10bc014c4490f1d))) (q (q (w 0xc425a8011085a 0x3244014842c8023 0x12d400881970112 0x81a008c4390062) (w 0x2e6423c402992a6 0x106c0e184930172 0x138402180790722 0x24b41d84031873e)) (q (w 0x2460c780f50072 0x1aaa05cc6910b71 0x3352062c8b101ea 0x12f2088ca2b0022) (w 0x1c4c3ae832d0dea 0xddc1ba84d50212 0x1d43a441bd8afa 0xdd41af882109aa))))))) (q (q (q (q (q (q (w 0x6f413c87bd06ee 0x20820dec8af032e 0xc5c58d420786be 0x94617887950346) (w 0x1f8404883191001 0x16fc45f425184a2 0x1b5412882eb05e6 0x18c439486f312b2)) (q (w 0x10e4410825181ea 0x22c213ac2211132 0x6f60de82750222 0x9d623081a90a2d) (w 0x22640ab84ed1165 0x1ef403a819106ae 0xddc18c87e104ea 0xbb411b415786f2))) (q (q (w 0x1ed401c833704d2 0x24ac36d86e90ea2 0x226409687a30d3e 0x22d403a818d06ae) (w 0x2a2445940018002 0x145c0d587e10932 0x43de846105ea 0x6f41bc81571002)) (q (w 0x155c25986a48003 0x99c00f41578672 0x7e179837102ca 0x6f61bc837b149d) (w 0x22bc08882511161 0x1daa000c1130002 0x21aa089c37906ee 0xd7c43540018002)))) (q (q (q (w 0x60008821046f 0x9461f58c4509e9 0x338444c8c6f1165 0x5d4036812706ae) (w 0x3d41bc83750812 0x9dc0c4898084ef 0x3d4355872912b2 0x9de458835f1042)) (q (w 0x1544152c54d0f79 0xcb429c80750862 0x1c944c4894b06e6 0xddc1ba80f50d56) (w 0x445b88b106f6 0x9de13b88af040e 0xcb403a84310549 0x200412888af06e6))) (q (q (w 0x1bcc08980391166 0x262426a84210e6a 0x20841bb837509ae 0x9dc1ab889906be) (w 0x252c26b42518aa2 0xdd4128853904ef 0x94600088b706f6 0x6f2152c113040d)) (q (w 0xb4e44c81bd826e 0x1902128c25110d5 0xd5c43543278bfa 0x29dc54585388653) (w 0xdd417988bf0962 0xbac00088b706f6 0x17942c0425184a2 0x26245298539065a))))) (q (q (q (q (w 0xdd425884d714ee 0x445b837b06ee 0x17621a7c2511172 0x29dc29c8551089e) (w 0x16042cc83750962 0x22e41bd84d714a6 0xddc00088b704a2 0x44a000c34f115e)) (q (w 0x226409988b3029e 0x44a099c86b06ae 0x4cc10341138e6a 0x3d40e1413390d6) (w 0x4cc45882371042 0xb4a099c37906ea 0x4ce099814f8652 0x2302062c0c5040d))) (q (q (w 0x15442e2883106ba 0x2cfc29c832d117e 0x12c426b8a771312 0x22bc1bd837706ea) (w 0x22ec45b81bd0266 0x21ac1ab88990002 0x226408988208267 0x44e1ab835f09aa)) (q (w 0xa9445980c30189 0x148c26a87350e4e 0x4cc0a783571132 0x22ca062c2cb10d6) (w 0x2b4c46084eb0226 0x31445c84d714a6 0x445d837b06ee 0xd6c441400190d6)))) (q (q (q (w 0x197a000c86b0002 0x7940cb40c58a46 0x44402c41138306 0x12b424188468267) (w 0xfd4216815b0876 0x12320a7c201036e 0x53c0058791018a 0x97c13187a919ea)) (q (w 0x32fc327818306ae 0xaa409981130a46 0x19142db861c8227 0x13040ef82dd0582) (w 0x148c67a83871856 0x19541d7861c8267 0x5bc24681330f22 0xe841fa87010016))) (q (q (w 0x13041c3839d0786 0x44c2918cf50f52 0x1c02099c5230cbe 0x53e32f865500b2) (w 0x120c0dc82250d29 0xe741c385770f82 0x4cc291814f0756 0xcf20a7c1130b6a)) (q (w 0x1b040dbc429073a 0x53e089814f09f2 0x197c36081b70225 0x31459a81b78a46) (w 0xd540058228837b 0x9541608bb502de 0x1d2c68a870103fa 0xe0461583c30742)))))) (q (q (q (q (q (w 0x162c0a781130a46 0x31409981b7048e 0x4fc0bb40c5837a 0x24b41b6411380ee) (w 0x68c461413382ea 0x654150414f8fc6 0x19341c3416f84e2 0x6de1f5860e8347)) (q (w 0xba0dec6650fa1 0x19b4453402f8a46 0x70e48a88911226 0x65a0efc85b152d) (w 0x148c0ef8cf5044a 0x79c0e4862483cb 0x1014422829f04be 0x122431587fb02b2))) (q (q (w 0x33d401781e50372 0x187a017c52303be 0xdaa0acc38309a2 0x1684325899d03de) (w 0x4a40a341b98b46 0x271437f87a1016e 0x13420c83d302f6 0x181c0dc88750b02)) (q (w 0x8428d885711ee 0x2452094c0010562 0x233409481b989d6 0x374008854b0bde) (w 0x23ac25b84bf08ca 0xbac66b853902b2 0x19041da85510786 0x242428d8a8f0c7a)))) (q (q (q (w 0x4243b9875d1202 0x256437984b114ee 0x1f02094c82f0842 0x93a0acc43509ca) (w 0x11b426384c314c6 0xb7c092872a8393 0x453184cf06e6 0x6d46fc884e824b)) (q (w 0x26f40ba41df835e 0x82409041e585aa 0x48606a81a7023e 0x11c12086770b51) (w 0x371405a801707fa 0x5d45a3823502c2 0x24ac4c986971386 0x58600086e90dd6))) (q (q (w 0xb20bac31d017d 0x37ec3d141e7863a 0x1a0c145823103ea 0x173431381750936) (w 0x23dc42b84d509c2 0xc7440788a7105e 0x13820fec0010e2e 0x1d3c3e5420181ea)) (q (w 0x203c4178e29031a 0x5d416785cc840f 0x82618e88a709c2 0x49c0cb835b1122) (w 0x524103882f02a2 0x27425d4149829a 0x13b467e81e6813b 0x41c07f87ef105e))))) (q (q (q (q (w 0x17fc2fc41078f3a 0xa144e18555029b 0x3d41d884a30d3e 0x203c10389150682) (w 0x20bc45384ed09d6 0x10e408388dd0916 0x41e11082a91122 0x54640782070945)) (q (w 0xb646a781d70ced 0x79e00080f51636 0x13b40a8c151105d 0x224441780f5114e) (w 0xd7c0dc88dd0552 0x32e0658285032e 0x32a103ccfd03f9 0x146c48440cb8442))) (q (q (w 0x13b40a881b88453 0xa3c07a8221114e 0x88445382a91122 0x54646e882f020e) (w 0x544243800b0139 0x244c4a684f48017 0xf2c40782eb05ee 0x20bc3f780e50b9e)) (q (w 0x224414784d50d06 0x33406a8206813b 0x524057800b013a 0x32c0838221114e) (w 0x2e21c8151090e 0x1f2a04ec747106d 0x229c10c81910cca 0x20bc00588eb0442)))) (q (q (q (w 0x3fc1ca40cb8872 0x1d5c1cf40cd91ba 0x3d467488cd00ea 0x1fbc06687cb105e) (w 0x1fbc6e884390196 0x24b45ae40cb8196 0x1d427b410782ca 0xd5445386650f96)) (q (w 0x2c4758ce9119a 0x224421c882f0326 0x23320a4c7ef0196 0x1f2c2b9807519d2) (w 0x23ac1aa8dd1114e 0x224421c882f0016 0x54648a81490196 0xe1a0dcc0fd1985))) (q (q (w 0x155424184ff0486 0x35606a84390eae 0xa8c06a850102a1 0x22440dc82eb01fa) (w 0x25b206ac1490196 0x6e428080d50942 0xc1c0a480cb1122 0x32c44881490372)) (q (w 0x10f41ff802c8197 0x22441788221114e 0x6240d387ef0552 0x10e4417800b0196) (w 0x37443ab820e805b 0x3d4475802d08da 0x88445382a91122 0x32e0058439105e)))))))) (q (q (q (q (q (q (q (w 0x48401d83c90a2d 0x32c46e80ff023e 0x1e00381a71ba2 0xe9c67486391199) (w 0x1f2c0c882a91122 0x10e441780070fde 0xa3c0f2403b8cca 0x884065c8a7087a)) (q (w 0xec0c487ef05e2 0xaa44488007074e 0x2c21c882f005a 0x65c1ab81fc800f) (w 0x20bc0058de3015e 0x19d2016c0070872 0xabc1a386e90f6a 0x2440f281331256))) (q (q (w 0x224433380f51642 0xaa40c688f710ae 0x23ac057822b0f96 0x2c4178de3101e) (w 0x1c21c802d019a 0x5fc1be84008077 0x244c01d89150082 0x2c47588f710ae)) (q (w 0xac066880f105e 0x40038439005a 0xbac67785068077 0x10602080bf07f2) (w 0x224417580f50265 0x102057cb370c82 0x203c47589151bbe 0x65c1ab831c8083)))) (q (q (q (w 0xec020855d015e 0xb4066802b1bc6 0x2c21c882f000e 0x22441d384e08077) (w 0x378c01d8e290552 0x10e4003800b105e 0x2e0008796800f 0x19e201dc0010ced)) (q (w 0x437f40418002 0x336000866a815f 0x2d5206ac0010cdd 0x42ac40fd8002) (w 0x486000858c823f 0x51a0a4c0010f41 0x414c41478002 0x636000881a82a3))) (q (q (w 0xa1a0c8c0010789 0x403441b98002 0x7f6000843e80d3 0x1ea107c001081d) (w 0x431d407b8002 0x9060008714846f 0x198a121c0010a81 0x426442478002)) (q (w 0x6ee00081ba849f 0x5da000c0010061 0xd5c01940319256 0x9460b386188067) (w 0x189a12ac75b0141 0x2494544425f825a 0x1c0a044c08907da 0xa1e308836d04e2))))) (q (q (q (q (w 0x1d0214cc4210de6 0x243207dc0f501f6 0x243c44788a50cda 0x22604481968547) (w 0x218c47e8191121d 0x9de13b8cd6854b 0x11142d880530a91 0xac6154889680a7)) (q (w 0x3202069c69101a5 0x48416d42c187b2 0x23dc45383330ce6 0x12419042d390ae) (w 0x37443f742db863e 0x20bc38b87570326 0x173416784e085bb 0x8ee11d85b885bf))) (q (q (w 0xcd44a583110649 0x135c25882a10a36 0x24242f881d30c22 0x2d7a17bc85711ee) (w 0x2bdc183c0dd19aa 0x10f4453828f0196 0xc8602285748197 0x3712194c06f0241)) (q (w 0x19ca028c33f00a2 0xe74012433d819a 0xcfe154819c804b 0x13521a7cb230b1d) (w 0x22421aac3910e92 0x14dc2f5407f80fe 0x29544bc816486af 0xd7e023807a86b3)))) (q (q (q (w 0x1e407cc0d501f1 0xdae0898bdb1266 0xccc19a81ef04e5 0xdce0b285f10d8e) (w 0x15521bac48708e9 0x174a162c2c50576 0x1be422e43778bfe 0x7e440743799712)) (q (w 0x13b426c41f9902a 0x10aa1bec43906f7 0x81401e437f92ae 0xde201ec0a50152) (w 0xce42e440a599d2 0x17602e8834840b 0x207a1bccaed0cb5 0x1a4a1cac7ff031e))) (q (q (w 0xe540ce83790456 0xdf4015806b07de 0x18dc48d406b8872 0x1ae45e806a8743) (w 0x21f2016c02d0e75 0x2921b2c65b06ca 0x1ac050837d0312 0x4425b406b8872)) (q (w 0x296536839b0023 0x65a035c06b14f9 0x2945c440338066 0x1ae110806a814b) (w 0x19720f4c1e90b11 0x28a1bec703032a 0x21a1d5c4e117ba 0x1e407e40878076)))))) (q (q (q (q (q (w 0xef606e879c875f 0x3461f9838301a1 0xb9e00c801b05cd 0x126024804b021d) (w 0x21a21e1c28f05b1 0x21fc69343c58672 0x9ee0e8827a8793 0x349c02085450255)) (q (w 0xf4e02481768257 0x76c1ecc03b0d75 0xa3c236889e87db 0xfc61b184b287df) (w 0xc2406b43f39af2 0xf0e07a83c281af 0xfce07a83f300d1 0x4243b9807f0e59))) (q (q (w 0x1f0c13e889e80ff 0x55a1fac82711e2 0x42436d817f0dd2 0x225c63788ac82af) (w 0x87444443f991e2 0x3541cc43fd911e 0x22246e587fc8733 0x24c3fe44018126)) (q (w 0x102619c841106b2 0x2421a8c74106a1 0x222440388ef05e6 0x102e19c817c8123) (w 0x220444786331121 0x3d408d8884881f 0x104635a81228237 0x1d12205c40b1069)))) (q (q (q (w 0x2e22020c51f0082 0xcbc25d44198ade 0x99c186432f911e 0xc361ad88810be2) (w 0xc4a212c1971156 0xe8c2c48349099a 0x1f7c2f980bf0542 0x18040bf8785107e)) (q (w 0x1a4c4ba43139156 0x22b45b483130632 0x42437989c3084a 0x170c29988ab0842) (w 0x109611583a68627 0x37a2213c895071a 0x7c2d7836f04f2 0xdcc18c88088853))) (q (q (w 0xcbc14783a70f56 0x10a42fd835116be 0x1d40a084130b86 0x109c0cb80dd06b6) (w 0x1a0c36a819706b6 0x1ba436d89d10eba 0x13dc08484d50842 0xc4c209817f000a)) (q (w 0x246c19c8a54865f 0x222c3724351912a 0x2fc14581f506e7 0xe9430883790cd2) (w 0x10a608486db0d26 0x3e2217c2170125 0xa4c2be83fd05fe 0x10a41bc80bf0366))))) (q (q (q (q (w 0x142178693074a 0x1b6c27b807900ee 0xd6c1a881670212 0xcbc08486db032e) (w 0x95207cc3130282 0x3e4189c1890a2a 0x1e40a840f982ce 0xe9c1cf84e10796)) (q (w 0xc642f9835b1102 0x22b45728b690ffe 0x1bcc08489d1061a 0x135434181130842) (w 0x3140cb88a51156 0x28f401c430d81f2 0xcbe1b787fd0456 0x25e637809716bd))) (q (q (w 0x25c1d2c093065d 0x25c69d82a2812f 0x50427b819706b6 0x274434186f3061a) (w 0x104c08484d50842 0x59c18980f9018a 0xe2c18c85ec812f 0xc3618c87e681f3)) (q (w 0xff60b382e30326 0x222417980f90751 0x1084379819706b6 0x25c44f88ef07fa) (w 0xce41ac409782ce 0x3d40178b5e81f3 0x296c4d4402f81ba 0x8ac3dd4429889e)))) (q (q (q (w 0x234400f8884885f 0x1bcc04b85af0852 0x6e200fc2a90842 0x3c419a81ef042a) (w 0xd642f8848f19a6 0x22146ff800509ee 0x226c2fa88d11196 0x1b540b388c71086)) (q (w 0x113c05e42158842 0x25c154801f042a 0x8560888b5e803f 0x2344442866d11a5) (w 0xfec1a944299136 0x2d1c2578c6f0ffe 0x4445af846d0802 0x1a0c39386f30852))) (q (q (w 0x42426a842113a2 0x7e04b801f0552 0x7aa1a9c9d30859 0xec15a8563066a) (w 0x31bc18341eb819a 0xd4437086831266 0x2d7a15ac141112a 0x37407a850504ba)) (q (w 0x22146ff84c50752 0x97604b889b0552 0x1bc03882af02a1 0x2fc1cf84e10796) (w 0x141451f802480e3 0xda45bd40258a06 0x71c14f878c86a3 0x34c42268b4f104a))))))) (q (q (q (q (q (q (w 0x2f40888523015a 0x974154816706c2 0x2b612e844f003e 0xce41548dff017d) (w 0x2b404b889b11a6 0xd4214fc11104bb 0x1a4c0994369889e 0x1c7c129413384a2)) (q (w 0x4cc18c87df07d2 0x31422783690712 0x22ac44081ff01ea 0x2d7c12e80ad003e) (w 0x98c21642538552 0x114c6f941838306 0x120c3448159104a 0x34c40c1839d070e))) (q (q (w 0x2d3c22681c712a6 0x15a441241838a46 0x60c51f848302b2 0x34c42268b4f038e) (w 0xc643fa41598a46 0xbcc07a83e90266 0x246c1fc88971256 0x223c04981728307)) (q (w 0x3d400241738672 0x2b40b3818302e6 0x56412982a916be 0x113c00f825d053e) (w 0x1f9a00fc19704ba 0x1b34227831907d2 0x4445af80911636 0x23bc1798097118a)))) (q (q (q (w 0x227c1548889051e 0x4446f740ad803e 0x2d7c012809082b3 0x227c04b88c50222) (w 0xf82012c01f0552 0x3141b4871d0712 0x369c09c801901fa 0x2d7c6f781070e82)) (q (w 0x24ac366871f0222 0x23c419c866d0dd2 0x222417980ad004a 0x231444f88ef0552) (w 0x7e04b801f1096 0x59c2a3831903e5 0x59c12a80970066 0x484339401f803e))) (q (q (w 0xcd4199804504de 0x137403484f7000a 0x2254489828f0b9a 0x960a088fb10be) (w 0x90a04bc26f0371 0xb9400a83bf09a6 0x10dc04d86f71876 0x5fc3b4807504e2)) (q (w 0x199435c40158276 0x108a04dc22b074e 0x22b430085890b8e 0x1a0c3c287bb0136) (w 0x13542f8817f02de 0x22ac44081ff114e 0x257c2808914815b 0x504448835901f2))))) (q (q (q (q (w 0x3f600f82a9015a 0x1f142f88335012d 0x41e1b782990f66 0x8ac1d38003065d) (w 0x23f404b85f082e7 0xcd419c889710c6 0x196c2e48896812f 0x1e40838173012e)) (q (w 0x13dc00286f300ee 0x9407e87ad0842 0x7c15480ad0282 0x198428088d2804b) (w 0x2344442835901f2 0xaa40568141004a 0x8ac3e14025803e 0x35e40b788f10bda))) (q (q (w 0xaa444482f30cda 0x23ac21086f30daa 0x7c012889f11de 0x224433380ca804b) (w 0x25e1548025003e 0x25645ed83291265 0xa3c33986af0ef6 0x2bdc18381e4815b)) (q (w 0xcd419980ad05de 0x50429982710476 0xfec43640ad851e 0x22ac13885091026) (w 0x28f41d381e48197 0xa3c06587cf0456 0x22ac44a82b50282 0x8426383988197)))) (q (q (q (w 0x12bc09f813b0536 0x11b43a080f51b4e 0x1b3438f811116be 0x9c41b886e91256) (w 0x3f641f84130a66 0x2d7c23680f518b5 0x10b408883cf0712 0x1eec228808503c6)) (q (w 0x22040ff819701fa 0x9415480970196 0x31bc00187fc81fb 0x256419b811116be) (w 0x225a001c4210532 0x3ec204840d0456 0x2d7c1c4846d06a6 0x65c042811112d2))) (q (q (w 0x3f40a0800308a2 0xaa401280970196 0x1b346f78d788007 0x9c41b886e90222) (w 0x23c204bc88911d6 0x24425c81a91356 0x1f0c0888b5f1bde 0x23bc44482f3012e)) (q (w 0x104c1548003113e 0xb72001c01f004a 0xc00f802582ce 0x25e07a83648123) (w 0x2c01d83931751 0x87c1b3851d0e86 0x180410e815f0556 0x22b44ac87270e6a)))))) (q (q (q (q (q (w 0x1f7c115842109aa 0x20fc44d88ab0f76 0x1f9a065c46d1142 0xd9207dc70f1ba2) (w 0x64c0ca80cb0282 0x32e035886f01ea 0x227c47782f310f9 0xaa40ce80f50196)) (q (w 0x1ac43785330122 0x15843ef40918006 0xfec09740cb8f76 0x35e436785d681fb) (w 0x21bc0c4837d1346 0x57e0ce828f00d6 0x214216839d1711 0x32c0cb815f08a2))) (q (q (w 0xaa40ce80f50316 0x63c0ca886f02ce 0x104c001806b0326 0x3d410a40038122) (w 0x1fc44374091800a 0x14040e1415f80d6 0x108444886f30412 0x5ce00f843d0552)) (q (w 0xf2c09180f107b1 0x9ac137872f05ae 0x22942f8816507aa 0x2284455888103fe) (w 0x256408986d50de6 0x4243ae85fb0842 0x18dc213891a8307 0x223c21282a28317)))) (q (q (q (w 0x1e40c581071a76 0x50427b80050f5a 0x256437981130306 0x41e26a87350842) (w 0x19b41c5850111e1 0x227c477888905e6 0xaa421086f302ce 0x5bc11587be8307)) (q (w 0x41c6ff867d0852 0xaa421086f30306 0x14cc0b38173018a 0xc06241078006) (w 0x2d7c16b8b1a82e7 0x78c1e781110e5e 0x1b54135826f0f76 0x17c405f816f032e))) (q (q (w 0x22040ff88a70842 0x7c450883f1156 0x60e15481070006 0x6420c5c0911129) (w 0x1ff4002833701da 0x222c41d8093111e 0x50417982fb05fa 0x24c23f87fc800b)) (q (w 0x4445af80050122 0x41c0b981830316 0x5641d440058552 0x227c477888905e6) (w 0x1608382a9000a 0x2463dd8dd10fbd 0x41e3c38dd10f9d 0x64c0ca80910055))))) (q (q (q (q (w 0x566001800502ce 0x1f626a873500f9 0x148431382670d01 0x1084379807d0672) (w 0x7440cb806d0282 0x14041d082f31b4e 0x5640a087e5004a 0x3d400181670056)) (q (w 0x108436a886f033a 0x14154817300d6 0x59c01580fb003e 0x7e00281930006) (w 0x1f626384c303f9 0x3f20acc3fb0fbd 0x18401e40fd82ce 0x10b42b082e9073a))) (q (q (w 0x11440f180850102 0x59c015818901fa 0xc002801f02e6 0x195c0a24003832e) (w 0x7e34985c8800b 0x17c444b403d915a 0x484123406183a6 0x2160ab88d28103)) (q (w 0x2fa07ec3390e45 0x1dcc1f886af0666 0x424135826f0d0a 0x244c14780690842) (w 0x51647d885f112a 0x23ec44a81571235 0xccc137841082e7 0x1e40dc4183866a)))) (q (q (q (w 0xe7c135826f00ee 0x2254489818b80d2 0xf20e3c8fb10be 0x16aa01ec4ed09d6) (w 0xbd4409891b071a 0x7ce54484ed09d6 0x225c40a812d06b1 0x1bac4e18975115a)) (q (w 0x1a4c68a82670b72 0x139c27684eb0ace 0x7cc0cb41fd9512 0x7ce4558895051e) (w 0x7ca104c693017d 0x7ce154800303fa 0x22ac0a2864902e5 0x8ac3d7414591a2))) (q (q (w 0x15d403b87a282e7 0x9ac13782fb0d06 0x18446784d50c4e 0x4b41ac888b1122) (w 0x234a0fec1f90d26 0x7f4096888501f2 0x3e627684eb03f2 0xf20fcc0f50491)) (q (w 0x7cc299814501f2 0xf6001857d0552 0x159c615825b1a29 0x185207cca8909ce) (w 0x3e41b041458a46 0x13b434940f98a46 0x7ce00181ff017e 0x7f63fe812d09c1))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c0fe82f3017d 0x92404941fd838e 0x13ac0f981c703fa 0x30c5af811b01f2) (w 0xc01e82a90a46 0x9ec14d40f982ce 0x1ba4366871f1b4e 0x3e44428dff0852)) (q (w 0x514275861d08ca 0xaa40618b5f0236 0xf6001803d0a46 0xfac544899f10e5) (w 0xf6001803d01f3 0x1eea0e3c33912e9 0x7f60ce837d10fa 0xc10ac16706f5))) (q (q (w 0xa3c3d5403d807a 0x8ee45588951026 0xc7a0c1c18302c9 0xb7c01c42438426) (w 0x5fc374812d066e 0x9263ce8b5e8073 0x3c40bc425381ea 0xe7c1d784e082f3)) (q (w 0x9764a48a8884b7 0x98e01e800309d6 0x225a13dc4eb0005 0x1a4c11d8165054e) (w 0x9ec0e182a309da 0x5fc21086e90d0a 0xaa401e800304c6 0x9ec15481f28533)))) (q (q (q (w 0xab4059819083e7 0xec4445883b053f 0x7d409680390f56 0x1a4c05f861118ea) (w 0x108434284d50d06 0xea41de8b5e854f 0x24c1d082f303f2 0x70c15181f3054e)) (q (w 0x98c13d817f0dd2 0xaa401e80030532 0x199c17983a083e7 0x10c05b807a83f3) (w 0x9ee3a787de84c7 0x6740fc81fd10fa 0x59c0ca819309d6 0x674035886f01ea))) (q (q (w 0x7cc275825d0552 0x1eea0cec003007a 0x13b401541fd84f6 0xc0f9819d04bb) (w 0xcdc12f400382ce 0x7ce0968e3a833b 0xa3c2f882f30305 0x2404479884f111a)) (q (w 0x12c433f817f0dd2 0x55c1ad88948307 0x9ee2cc842284bf 0x160a14cc1490ce5) (w 0x204a155c2130b46 0x8440ce82b58a02 0x43a172c527149a 0x184c18a85830b5a))))) (q (q (q (q (w 0xcd433d87650f02 0xba625883110666 0x6440a084eb11dd 0x23ec2f582930516) (w 0xbd6258831110be 0x84e109823d0b05 0x7dc11ec1ef04ed 0x146c05f82a105d2)) (q (w 0x8ec18c8a3c83ef 0x1a143ae81f70552 0xb9448684210212 0x241442f88fb0b86) (w 0x8ee48d88ab0006 0x9de45583370569 0x9dc30883f10a15 0x108434288ab11f6))) (q (q (w 0x20dc15a42778afa 0x5fc37488ab04ee 0x5c023803a84ef 0xc542708177021e) (w 0x1e043098293062e 0xccc19a867b0382 0x12c418884d50d06 0x7ec0f988ee808f)) (q (w 0x184c14985e70322 0xbd415b87530f02 0x23ec29d80470c22 0x135439a891b10be) (w 0x146c258831114ee 0xa841378046821f 0x243428d810f017e 0x246c11d891304ee)))) (q (q (q (w 0x23ec42f89051156 0xc643f540478006 0x10b4053410f9016 0x964275845b1816) (w 0x8942d78839018e 0x29940028184814f 0xcc42d7861104ce 0x2014526897d014e)) (q (w 0x5da002c0030a4e 0x37c120803b00de 0x19cc139824701c6 0x9b40de40a78382) (w 0x1fd417f82a1014e 0x1a4c19983350632 0x218c47e88ad0b86 0x1354341817f0dd2))) (q (q (w 0x67402286e4818f 0x1fd418c881509e2 0x184417d82ff05fa 0x135434180c7017e) (w 0x61647e88ad02ce 0x6120f9c3a71af1 0x16023857d000a 0xc6403a84eb0b81)) (q (w 0x3c1cd8b5e80eb 0x26a41a8889f04a2 0x1d444d844f09d6 0x1a0c18c822b0f76) (w 0x8b2007c4d50e6a 0x18e410d8cfb0d36 0x2c941d3857b04e6 0x1ffc1a1835b1102)))))) (q (q (q (q (q (w 0x1a0c21085c302ce 0x22842588a7709aa 0xa8411c87df107e 0xabc1e541858be6) (w 0x220459283a7069a 0x32c40c2815d06b6 0x20fc45084b114ee 0xa8411c84811146)) (q (w 0x3e0cb800f0be6 0x3c05f82a903fd 0x3e0018005008e 0x2d7a0aec35b0fb9) (w 0x201c128839b0fe2 0x113c27589a906a2 0x8ac3d780751006 0x1a0c0ae80758632))) (q (q (w 0xbcc17f819709aa 0x156c11e415d866e 0x1fe440487d3014e 0x24a0c2c80d1016) (w 0x7cc0c2821b86b6 0x1a0c0bf86e90b86 0xa84258867f09aa 0x65c26a868300ea)) (q (w 0xcdc199833502ba 0x3c0018005008e 0x5761ad8c7480eb 0xec1ad888b0381) (w 0x8c402280170526 0xec43d187ab0362 0x1354341815d033a 0x18440cb84210d0a)))) (q (q (q (w 0xbec0bf86e902ca 0x65a0aec0bf05fa 0x5940ae81858436 0x5fc374800f00ea) (w 0xa4c152400f808e 0xc6440a812d0f56 0xbec17f82fd0fea 0x108434280c7017e)) (q (w 0x11c002800f115a 0x174411f83f6800b 0xbec17e83631a6a 0x83c1af400f8aa6) (w 0x172c07180df079a 0x166408585c10fbe 0x1964275822b0a02 0x181430187bb0cf6))) (q (q (w 0x5bc135826f0bfe 0xcc400782a10f6e 0x1a0c0bf87850ed2 0x154c41f88a109aa) (w 0x228c0238005114e 0x10ba03ac57d0006 0x2fc30885f304e2 0x34d42cf8d6e818f)) (q (w 0xbcc17d82fd06c6 0x20fc450817f0ed2 0x26c0ec40df818e 0x1aa427586b7113e) (w 0x9ac13786050f76 0x37c15087b702de 0x120443d84150042 0x229c0638075114a))))) (q (q (q (q (w 0x11c450883f1146 0x1a0c0bf8785000a 0xc2588a7709aa 0x26e280880a80eb) (w 0xc743fc8809001d 0x26e2be809b0a02 0x7cc28082a90ff9 0x31e19b84b10cfe)) (q (w 0x140418e816f02e5 0xcdc04d80c701bf 0x1e8a04dc17f0ed2 0x1354341819d0642) (w 0x31c2808736818f 0xbec3f787e904d6 0x5ca071c2fd05fe 0x21a0aec80f04e2))) (q (q (w 0x8c402280170526 0xec43d187ab0362 0x1a1426a8683033a 0x14040ae41738842) (w 0x2fc30880e302e6 0x14023857d0136 0x351a04dc0750006 0x1aa459f80e38042)) (q (w 0x202428d887b03b3 0xc744fc880d0ff2 0xbf417984b114ee 0xcd419983370a02) (w 0x1aa40718538841f 0x154c137887b0a36 0x27e440687f91012 0x19fc0f98501063a)))) (q (q (q (w 0xccc19b84b114ee 0x37c10782a1066a 0x76206fc337041e 0x1fac28d887b0426) (w 0x1fb43f787e90fae 0x74443d88f281c7 0x65c13282070322 0x6c4108806d0526)) (q (w 0x6743d187ab02e6 0x1a0c0b3815d025a 0x1a142588a7709aa 0x2fc17e82fb0842) (w 0x38c0c2861104ce 0x59417d82ff05fa 0x26c06f80bf0c22 0x1ba4002804700ea))) (q (q (w 0x1d742588a7702fe 0x6f203ac0030212 0x1da4349800f02de 0x218c47e890702fe) (w 0xac2007c57d122a 0x1ba4023800f02ca 0x1403a800302fe 0xbcc17e8d6e801f)) (q (w 0xccc010886311fa 0x172a04dc8ad066a 0x2ba06fc7390b3a 0x1c6c3a98497076e) (w 0xccc04d82a100c6 0x23f4456817f0f0a 0x146c59f887b10c6 0x12c453b8907121e))))))) (q (q (q (q (q (q (w 0x9ac6b74063922a 0x18440b282fb05fa 0x8406f8063017e 0x243c28d887b167e) (w 0x218c48a8d43001e 0x1d7403a890711fa 0x424374876914ee 0x11c001817f0962)) (q (w 0x8c40534005800a 0x135434181410646 0x7d419c84210d0a 0x1ba4398855703a6) (w 0x13b4477400f82fe 0x204c18c87f3001e 0x217c45581d302e6 0x176a007c5c311f6))) (q (q (w 0x1624133855104f6 0x18043c285f30542 0x7a010c00502fe 0x3c32480210632) (w 0x3c10280050afa 0xdb2007c57d000a 0x29a00fc599038a 0xc02010c1f505f2)) (q (w 0x204c165812d0676 0x843f98319054e 0x1ba4342875d0426 0x42405f81f50d06) (w 0x13540bf851b0842 0x22ac486833903a6 0xc47d885f120a 0x3c2e180050c92)))) (q (q (q (w 0x174c2d186ac8043 0xc6414a86930d92 0x19242f982f305fa 0x108a023c83f1142) (w 0xd24249811f0b42 0x11c05f83a30b12 0xc445b485eb0176 0x152c37487850f26)) (q (w 0x2294240817f0962 0x814300883f1146 0x14001800f0042 0x23ec2be825e801f) (w 0x2432010c8ab032e 0x244c19c8021039a 0x74462e40219156 0xe242328a01146e))) (q (q (w 0x2d7c0828c050976 0x16942d381c10016 0xbac0ff85f305fa 0xc442c4841f16d2) (w 0x154c374878514ee 0x229c2bc817f0962 0x1804450883f1146 0xc0078021040a)) (q (w 0xa2c0c84005800a 0x3e27085cd0166 0x8670b850104a1 0x15b2023c1d50d8d) (w 0x13ac45640638352 0x26e07a83a880eb 0x2052053cc750ffa 0x1d409684eb09da))))) (q (q (q (q (w 0x5c400040218042 0x25cc25f407586aa 0xf7c1c3827f19b6 0x2d7c19887df10b6) (w 0x1d040b280e504ce 0x65c1ad88810be2 0x1a0c0bf86e9115a 0x2be27080dd09aa)) (q (w 0x9bc13582b90539 0x17c405f85bd0f6e 0x229c154888103fe 0x140bf8785015e) (w 0x22ac41f88a10042 0x12fa057c0031146 0x27841c340bb94f6 0xe6c5b740df92ae))) (q (q (w 0xafc3268a3f0c5a 0xe410b881281c7 0x41615484e1112a 0x1dc137826b0371) (w 0x4840ee411f80d2 0x1384210816f00de 0xdfc71c81e082bb 0x2344281806d01be)) (q (w 0x47c0ae87cf034a 0x1fcc5af81051226 0x86407a80f11026 0x225427084f70072) (w 0x217c48d88ef0552 0x416057802111f6 0x2d7c371822b0e09 0xaa4270816700b2)))) (q (q (q (w 0x216c1c34171800a 0x38c25f80530736 0x5ce03781ea81c7 0x20ec0b985610f71) (w 0x1b8c3a080ed1116 0x5c0b880e316be 0x1ba434180dd02ee 0xaa40bf84d509c2)) (q (w 0x38e002800302ce 0x1645af87410749 0x1a0c0bb817f0dd2 0x2bc00282a909aa) (w 0x5cc03d41718042 0x1c39d80eb007e 0x104c42b88f71122 0x216c06f4007802e))) (q (q (w 0x3743e3803f926e 0x146457981a281bf 0x2c640034185967e 0x57406f400781ba) (w 0x1384479884f111a 0x1354341817700da 0x12fc1c4839b030a 0x138406e84b114ee)) (q (w 0x37466f89a881bf 0x1ba400380df09c2 0x1a0c0bb84e102fe 0x6ac3dc400789aa) (w 0x1b5c445883b02e6 0x2d7c371874101da 0x1a0c0bb8017000e 0x5fc26a84e10dd2)))))) (q (q (q (q (q (w 0x38c0b884130552 0x84002800302ce 0xe1a003c105015e 0x2a40558067006e) (w 0x216c0d2805912ae 0x20540b987f50fa2 0x3ac072826716be 0x225c03083f90072)) (q (w 0x1ba434180dd0552 0x1354270806d002e 0x218c47884f702fe 0x14082800711fa) (w 0x2202003c0af0042 0xde06e800504a6 0x19e06e82531129 0x222c41d81731125))) (q (q (w 0x2d7c371874101da 0x59c01b80670f3a 0x5fc3748005000e 0x1a0c0bb801701ba) (w 0x8415484e109aa 0xdc1298896806f 0x1415484e101ba 0x2fa003c0070042)) (q (w 0xaa4010c89505be 0x22ac19c88ef0282 0x104c02c4037800e 0x19c05285f480cf) (w 0x229a033c16704a2 0xd24339831904de 0x59409083a70d26 0x228441f88810be2)))) (q (q (q (w 0x19240bf86e916d2 0xbf41b940a5800e 0x1842ab866d0c4e 0x15f403b80a50672) (w 0x13840bf86e916d2 0x1401b806702ee 0x192415484d50d06 0x20442154077800e)) (q (w 0xe6c42d838707c6 0x10a4052c0dd097e 0x13840bb806d00ee 0x1354374868300ce) (w 0x1c32482a902fe 0x75c0a84067800a 0x1d046d38b1b027e 0x228c44f888103fe))) (q (q (w 0x38f203bc0050006 0x13842e6862701da 0x19b417e87111116 0x1dc19c80610aae) (w 0x1a0c33f8b690552 0x5fc26a84b10dd2 0x1401b806716be 0x100a01bc0070c92)) (q (w 0x186227881910ba 0x19e0a182d705a9 0x4840a880470ce5 0x4fc09d806701e2) (w 0x2da40b283490756 0x228c44f888103fe 0x19fc450883f1156 0xc0bf86e90962))))) (q (q (q (q (w 0x11e00282a9000e 0x19e38881410ce1 0x5c03d836b1111 0xb7c0d980b3008a) (w 0x13842e6862702ee 0x28f408a80670566 0x129402383390aae 0x1ba415184d50d06)) (q (w 0xdc003864902fe 0x2da403b40478552 0x1d0404940779156 0x2d7c03b82a700ce) (w 0x1a0c33f82a3008e 0x5fc26a84b10dd2 0x1c32480370552 0x51c1a586de806f))) (q (q (w 0x12c05880f3019a 0x1ba426880750002 0x174a023c17f0f26 0x1eea033c5310a5e) (w 0x65c37b84150d16 0xe24374892b1252 0x13b434986d302ca 0x3740db889b0886)) (q (w 0x1e743cc8519057e 0x1c32480030186 0x22044558005006e 0xb5a03ac1270552) (w 0x19fc1a480b70286 0x3d425880bf0796 0x14003807516be 0x228c455883f1142)))) (q (q (q (w 0xaa40ff88810006 0x141de84e100eb 0x8045af4077806e 0xaa4440807500ee) (w 0x40c07f873c80eb 0xafc63a814b0f3a 0x15c06180390cda 0x5fc3748339017e)) (q (w 0x338403081f880ef 0x2d74000806d11a2 0x217c482889501ea 0x135434184d10c92) (w 0x2fc51e807716be 0x1c15480750672 0x18600280370006 0x29c030866d0125))) (q (q (w 0x5fc3748127025a 0x2fc51e807716be 0xdc15480750672 0xde0018005000e) (w 0x138417d80b31c79 0x8416f85cd0c4e 0x7d43c98067006e 0xce40e9817f017e)) (q (w 0x1400382a900ea 0x1ba40b08030800b 0x20fc34987ff06da 0x1b46704007915a) (w 0x1d045ae8021824e 0x1cc07981c88063 0x1c9c3418595043e 0x23ba01bc4d50e6a)))))))) (q (q (q (q (q (q (w 0x227a030c90500e6 0x1844a18073038e 0x9442fa85011c2e 0x1e4c437816702d2) (w 0x1ac26a872702fe 0x21bc3f888ee80c3 0x37446de407580d6 0x63c04c880b00ef)) (q (w 0xc00280a782ce 0x131c26182368153 0x23c430085790e36 0x1c3c3f388eb0456) (w 0x77c054803707fa 0x1e4c3c2819310de 0xc443bb8a7702fe 0x18403a806b0962))) (q (q (w 0xde001800502ce 0x18401b87f11189 0xc002806b10de 0x64c0ca80ca806f) (w 0xb1c2d2807c80c3 0xce430085d30af2 0x8ac2a98e1700eb 0xff438787e711d6)) (q (w 0x250c70980610282 0x1da40c9819510de 0x1ddc0bf87930f0a 0xc0b384b10622) (w 0xdc209800500d6 0x10cc1fd878680c3 0x1d4478407d82ce 0x1f9c475822b0aa6)))) (q (q (q (w 0x57c44f83fd0e1e 0x104c030807d014e 0x1e4c1888777006e 0x5fc25887690f0a) (w 0x654001806b10de 0xde00281670326 0x194a030c5610ead 0x8d423383d10016)) (q (w 0x1cd40bf87850146 0x1bec3bf874309aa 0x2802005c06b10de 0x129c0bd868f0032) (w 0x7a203ac4a9098e 0x26203ec2fb0c1a 0xac001807780ee 0x2660028167006e))) (q (q (w 0xdc0158195020d 0xa6a053c00502ce 0x2a61c8835509a6 0x50405480cb0be9) (w 0x654437816902d6 0x1c9c04c81670326 0x2a6002806b09aa 0x5b4079812b1b81)) (q (w 0x77c69d841b07ae 0x29dc26a87350e26 0x1ac437846f0962 0x2be0b383128157) (w 0x1eec3ef822b1159 0x34ec005851e8163 0x2cfc47e84d50e6a 0x154c28088d31a02))))) (q (q (q (q (w 0xac035886f05ba 0x2e2588a7702ce 0x9600280af0049 0x2541eb80750155) (w 0x5fc3b4806b10de 0x29dc2a989230d06 0x1cd411a80a30962 0x37440a7407589aa)) (q (w 0x59c015807503da 0x2bc00584d50d06 0xdc04c80a70152 0x94001800500d6) (w 0x14bc56d806680eb 0x9403a80958a62 0x1e4c3c287690016 0x29c05480af02fe))) (q (q (w 0xc00280370132 0x1f442b087f48017 0xac0c981950a02 0x2c002803702ce) (w 0x21bc030878a804b 0x186c14b406180d6 0x14403e838f098e 0xce461e824d031a)) (q (w 0x1ba4051846f0122 0x1a140bf87930f0a 0x29dc2a989230842 0x64c0ca886f0962) (w 0x94030809500d6 0x29c05480af0016 0x2640b380370056 0x5fc3c987850ed2)))) (q (q (q (w 0x3ec00284d50d06 0x59c01b802b0326 0x854002400b800a 0x1dc26c40058016) (w 0x9608b81ca8017 0xde177826f06e1 0x14b2028c07902f1 0x17742ef85b10ade)) (q (w 0x34e2030c27908b2 0xce417585ff003e 0x225c2df8b5102a6 0x7dc1098324803f) (w 0x55c48740758a36 0xc14484407791ea 0xbda03cc9010252 0x182c431407580ea))) (q (q (w 0x1f60d881b510a6 0xbbc17682310531 0xce42ab850d0cb6 0x215c47b891500d2) (w 0x1a0c028817f0dd2 0xfb2048c28f09aa 0x34204ac1f1035e 0xb6204cc48509d2)) (q (w 0xa3c6bc8139012a 0x29e0218019012b 0x2a61cf84e105b2 0x201a055c06d0b81) (w 0x8cc04340af87f6 0x123c07581b1008a 0x10200bc0170cb6 0x5541d94041836a)))))) (q (q (w 0x11612b8a45070e 0x2ea043cc1f10f1 0x461c3839b0022 0x2ce06e811b0491) (w 0x228c44f80731135 0x383a05dc89d016f 0x59c2708cfb0dee 0x153a065c4d50d06)) (q (w 0x1622066c76d1452 0xa3c3008cd306ae 0x1f3427687d881a3 0x281c5188ca881bf) (w 0x71c81f1056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,136354945515551),(2,16644522015),(3,343035533571541199243478917571377608515610),(4,139104932995150),(5,8486488649093051850783),(6,132506990543021),(7,19109822904841900322993826641530314778),(8,118211728761036),(10,2047628078051506941291794001784775734800301508877126688785),(11,284758247746820766621336002575),(15,5111783787106088913506412085559328),(16,1058466322847064079),(17,136904701501641),(18,1121528813870252146),(19,14020966784797604536352),(20,1085496717980836020),(21,86871888511009),(22,1080939785864765552),(23,71032915135853724371771415),(24,708172734943746073946409402399),(25,16174932113),(26,837755302798901281),(27,1441214006856851488),(28,265742616732360733),(29,1823976541990764550),(30,1117021915707818015),(31,71032324934638755090907250),(32,4206335084793312657414),(34,4766935775472798587275838187880590),(35,2442101759366151978968425057591092927604711451),(36,58830448975883),(39,14429650968),(40,10551893424771143294983),(41,1085496716705767610),(42,1121525515335147634),(43,986406528108871734),(44,119861197521010),(45,1139543212648317134),(46,1134993977985957921),(47,136903493329049),(48,5050916749440526446031913398444146),(49,14228365457),(50,14362787926),(51,208915598712892),(52,247611886318976968973818789919),(53,1761313),(56,282267860447734166629275320337),(57,103367400792108542871592982),(58,18582440458197078118141972640854060856041682106559899751432224),(59,76170960229920369300398112),(60,61481845719325617891637261857251524658),(61,23575307942155871548686342),(62,138554169499683),(63,4868357730336064831845895062315120),(64,7890565455356656166736593024065546),(65,9298140883638609731611),(66,5111677286176934997575028611407904),(67,579425459553123513527223926822),(68,14698537099),(69,8560329705974331482318),(70,8670956121173276352647),(71,118211527426162),(72,5111761466099827669776568462606367),(73,12215099446),(74,51509917566327511716459643920892116998),(75,34759827313132031034253338),(76,1121523315506864242),(77,3209999211993493667871),(78,34758794281953104350126102),(79,139104932913266),(80,86871888756769),(81,6107578394),(82,8670938102372357783575),(83,51509917566327511716495674917269979151),(84,6287831734170838832586085823143958),(85,86446239720617425550704671),(86,11601353052495474909730381347532284220424931843977408671899665),(87,981898528488636444),(88,837737704304345104),(89,66196289520228909550133271),(91,6937153602761000625204830342168598),(92,96722920717973624549802014),(93,569518312129340214870402351126),(94,1139539364089037007),(95,4026990624),(96,1139547611097423986),(97,8338914727845095194738),(98,129208120197234),(99,2150183023828508639873210566041629),(100,132504574214174),(101,62266542601589531305304086),(102,76473745587089785239273586),(103,9187577553474702426318),(104,62481221061005004897964556338986418231),(105,792357796324554009355804409886),(106,1769933346462318598),(107,9187293788211378331798),(108,9187564032779678744752),(109,1121498023584948377),(111,76170813124402074120093810),(112,13423067166),(113,61481906586361469475084013708197158942),(115,76473745654669071705620632),(124,129208120205519),(126,563013729055604768),(128,109412398870107956041179215),(132,416),(133,86446239720617418101612566),(134,827030392371196752716760342545),(135,1085493960878817304),(136,15503909071),(137,10551947481160811274251),(139,136905372598441),(140,139104395567159),(142,1053928081825472543),(143,18777373877034661764033056755624828934),(144,14351814606019314769930),(145,93702598165047054264844328),(146,2121223767992764304133457803596774729419829073878620192774),(151,86871620321313),(153,623987673119892043589476409366),(155,371),(162,1058472920723660914),(164,14351832620417824284678),(166,208923651973180),(171,37783175091530654948974624),(172,932347387983642648),(173,14228791503),(174,18777373827515850492025972285337903119),(177,1450127),(178,1441218405239021600),(183,62126165319697),(186,8855274910680699306016),(190,9150404802557564420126),(191,413),(192,132501889859614),(193,594280738806770214743078035488),(195,522480784801194034),(197,2292159897098957734867316498489366),(198,37783396483984737727635490),(203,174),(204,126458267287752),(206,32438411845661),(220,136122750940485778154724214206602305159174),(221,1193230081073897613502191620003070664092303370),(222,138549002207248),(224,14905419600110310195234),(225,792357796619945124310748626976),(230,68727060914236),(231,194621209362531),(233,68723436552224),(237,1324114368224616454),(239,1612415116274950179),(241,113813010899089),(242,16926990841650492131721238),(243,421969577030705656456758333513648002187274),(246,927828394321231905),(251,4036603680928788265304912242890043921801691168),(252,623996742056138865518175526967),(253,1558295504352665631),(254,986390576868032528),(257,139104932995186),(260,1135009371148189728),(261,63779392602162),(262,460562359671187540424050270239),(265,13355924648405873598509),(270,517972787127312463),(272,187),(273,113810057953313),(275,10551947467966604615705),(276,8855491060922825105507),(277,16979796113),(279,4612203994514123972650),(282,190221619118106),(289,11585037196439035723821),(290,5111707018196975146580953457221654),(293,16174547101),(294,11585118278274758623263),(295,3189129079498501617188107814150684140422447110),(296,981886983817388059),(298,1085454381278830623),(299,1058466322848489614),(301,123615579906890551083130902),(302,120407127375905),(304,1400975),(305,23575935203518019092471814),(313,277328793864097631546246447120),(314,16174522513),(318,563012079787958289),(320,1121523862779265176),(321,1711436585461702715),(323,96723215973965198516518944),(332,2028387053007461865898507810070534),(335,1193225991038563485151610531389329626622017559),(336,3758489632),(340,183),(341,13356005718149585920045),(345,450647957179610338971116322833),(351,15705358563),(352,13355924648407215857675),(353,139102113751193),(354,115461137539186),(356,2312474499490454489182211777249312),(361,39880612835046621321395870992745816074),(365,1414163272303001611),(366,131951999451169),(367,18136064266755552825303066),(368,120410348306460),(369,981871590655082529),(371,517972787932028935),(372,4036603680928788265304912132200573380002644002),(379,4868357695575536308212293714706464),(385,1657452763560927249),(389,9335174029561348718773),(390,1085487367500546072),(391,16980516897),(392,3449203),(396,16174522521),(402,33801217365467661710479232388333880489371964375074),(403,136903493353586),(405,10469916705),(406,1504246261309063238),(414,247603725516224686323537100806),(415,442401),(423,1058456975187476648),(428,36574249064727902658232346),(430,8389492795),(434,4243016879569996300310),(438,175925887434784),(442,8670956121173276205203),(443,1711502556964683836),(444,65892287042749350055206967),(445,14698135585),(450,1121528814138876111),(453,96722109187342873920225336),(458,837756402578964513),(459,12027664488512367419398),(463,17594266599438),(467,83566574952471),(469,968323949811458074),(470,9298280541413661278323),(476,891425031574052344718489354278),(477,16643981342),(481,93695994163116321102151711),(482,562982392705581081),(484,3189142691458380711835854386085780607027331094),(485,30790016974870),(489,86442144147048117584379915),(493,16979836961),(494,12175256455500821782538),(498,1035946126091075698),(503,65893319875754501448589363),(504,777461105199692869254003482673),(505,3501638965414092419356260011880152476537847839),(506,76170370253894177145102426),(508,5801393134317497750423480742182943),(509,13892821145),(511,18438295717155610491609113),(514,124258908258418),(515,596757829582484924594896044208),(517,76171477040524195503800350),(519,8855491099960185692214),(520,51509653890049997393332488773183012898),(524,136905372803229),(526,66528238829624),(528,432),(540,159),(544,563013732679901243),(547,963870379506655255),(549,75264524660120517112094834),(555,14228791441),(559,767579045237236939775961128998),(561,563012631691485213),(564,9187564043223227007144),(565,8855148803290304872478),(571,16174915760),(574,74962256073004392680521758),(576,8634112156672665083962),(584,1121514519010951282),(591,1121528812528042168),(593,37781108803955435071840278),(597,28723617905),(600,420),(604,37783174879837282938126358),(618,428),(620,120407127719969),(621,7505070978810781986970028349177906),(624,17594266632214),(631,70730646661362233630933022),(633,16980336840),(634,14698479773),(642,16980181149),(644,32438814507037),(646,68723436568618),(647,1053921485226065969),(648,4746623645332425819207001845456928),(649,563012083009781840),(650,16174547089),(657,129208120270962),(658,15705333875),(659,15436898419),(660,4612095891077415190557),(673,13892821137),(677,63779392733266),(683,1441220604195176480),(696,9187577554025263587538),(714,4243215057748501389391),(734,544997684231733304),(735,136905372786872),(742,32989308665882),(745,1711436585663037500),(746,819742001720664094),(752,1666466566462398514),(753,136901345615986),(763,59487983428382150590640564383324520527),(766,136905641074802),(776,4026925088),(777,921139219441970303187357696050),(778,124259512524914),(793,68727060914235),(794,1121528813870293106),(799,139104932929767),(801,136905574121529),(807,1058473471284658290),(808,58829979664463),(813,517946946456313882),(814,1116992773749678110),(818,1286289),(825,14315123789751604543522),(833,3514655),(834,3547451),(835,9187577556224219463794),(840,1080950781651591198),(841,138550948626493),(844,136905372541104),(846,139103993348269),(848,9335174026810422042738),(849,9187537018878160076914),(850,1441220604195110944),(851,66527433523256),(852,14499591230488700059682),(854,14794739135668052885538),(856,3187015),(857,139104932528242),(860,86445058993852977741291542),(862,30225285546889652440727562),(863,1135044011470151795),(866,1040451375120064627),(867,1396182408629731366),(869,1049465171444646094),(870,3383607),(874,3547447),(876,3383611),(877,3416379),(878,13892845713),(879,960756330244797695200460029984),(886,6368939089060312379133258705018920),(887,94906506713487256041439262),(888,1135044009322422387),(891,10551893412126692392977),(894,16175030432),(899,96768433111182),(900,1139547611030405333),(901,1058472916629209118),(903,981871589849776161),(904,8043618185727237677083),(905,3514703),(908,981902930159935603),(912,1657386792527716369),(915,3514711),(922,3514715),(927,8634112154473641828406),(928,10551929453568162258970),(935,14698094737),(938,13892722831),(942,3416427),(945,15089999657227509891106),(950,1139547610090455154),(953,3416435),(954,10738704529),(956,7505070978810781734718419558088734),(970,1441184869798633497),(974,120410952876146),(975,1558295503815794719),(978,9335174026812368273522),(979,9298240006267967594703),(982,355801964828901393),(986,1441182120080048145),(1042,8043744285425212391538),(1051,1441184320109936669),(1060,139104932995248),(1064,1504317179809054790),(1066,16174686377),(1068,139104932405362),(1072,109412029908202684592807978),(1076,32989040082969),(1079,14362001441),(1080,581900130853547722569569075361),(1082,517973337956999210),(1083,138555177107571),(1084,70730646787462470421659686),(1085,108203325485551235583762470),(1108,68723436617760),(1127,1135009372893020214),(1196,3547423),(1204,113812742217870),(1214,1139543212648317130),(1227,2580767),(1229,1134987379708313724),(1232,16980254927),(1233,16980238496),(1236,2072776),(1248,108207347069405839422177310),(1249,3416445),(1263,139104932995256),(1269,16712106041),(1273,8486484121853924925523),(1304,9298275992726473170974),(1306,1117021357562339383),(1307,13651153631026661179442),(1311,132505379938511),(1318,1139543212648317098),(1322,11585073225236054728730),(1339,3449191),(1348,1794248),(1351,1121530463741853896),(1354,1135044011469906035),(1356,16174973137),(1384,1135039612953886928),(1385,13356005721448725102666),(1394,12765628834200219279389),(1398,981871590654828571),(1401,1139539913509298381),(1408,10551893412126692425745),(1421,11437373169657520209951),(1426,13208413748962376736809),(1439,13208413754460270772294),(1441,136904701657257),(1454,10551929453568162258958),(1458,1121528264047263861),(1476,1638557),(1481,111829881547431942942285874),(1490,819754099772031030),(1494,1010267275345448851108805279782),(1513,16711614581),(1524,9335137998015014060238),(1533,12618090908207934595091),(1535,14430126103),(1537,1121523315976626377),(1550,1085496717980950733),(1557,127008761258150),(1572,1121528814004502732),(1573,1121523315976560841),(1584,127008761233513),(1591,86441553801713007995387935),(1595,1139543212648112304),(1602,136904701190297),(1605,1058466322848276625),(1611,12214255646),(1621,12212194965348715659298),(1639,111829918476942290041921591),(1641,11437499272096421175334),(1645,128107534688406),(1652,13892845725),(1656,1121528814205796553),(1669,810742502202261534),(1685,138553096478876),(1688,1085496717980590253),(1693,1558304301049831450),(1694,1139544862318485692),(1702,4612208486017445126173),(1708,98967590600871),(1710,30225396254380090508771338),(1715,139104932765880),(1716,136903225057464),(1721,8486430102296889712670),(1722,71032878391039350506381512),(1723,1040418382992457758),(1724,11437499272096421175318),(1730,981870484633411611),(1750,94911671576630870917136428),(1752,711652309847171095),(1761,13959946393),(1763,1121512869139513513),(1768,10537345169),(1772,71335294263840300300902575),(1781,41875732783973988844894913459260096719),(1794,98967926169768),(1798,708177872841491411418101317646),(1803,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x226c3dd84370a25 0xde423140eb915a 0x3b63fb8341104e 0x40429a84370659) (w 0x229407587bb07aa 0x229c456889f1136 0x1bf469580e081d7 0x15bc56840f18496)) (q (w 0x65a079c44f1512 0x78c0cb40fb9a62 0x406645819681ff 0x65a081cdd9032d) (w 0xb4c0cb408d811a 0x7e00f8196820b 0x21ba030c061032d 0x14043fb410780d6))) (q (q (w 0x197405f8337022b 0x207c20582cb0237 0x632093c2cb000a 0x20a440b85bd098e) (w 0xc6409741299056 0x34428b802b08c2 0x10843b987850daa 0x20bc0c4810902fe)) (q (w 0x20ac1ed88350252 0x49c08382cb0cba 0x34621c8005103e 0x34606880050775) (w 0x191432085e10d95 0x95c13085968253 0x1c241c3871907d6 0x98a095c52715e6)))) (q (q (q (w 0x1d045ae8b1b03ae 0x207c45188a702de 0x6bc21086d512b2 0x342c06d8dc68273) (w 0x1d5406b87070a06 0x3746d88691034a 0x20dc6bc8b1b0fee 0x117c0e88139051e)) (q (w 0x5fc37482a104ce 0x35e20984210daa 0x228445381390591 0x14ac2f540db907e) (w 0x10e406b41398a62 0x207c07a810a81af 0x1f7c16181a709d6 0x256434e80d705e2))) (q (q (w 0x149c57989a30842 0xb2c068812b00ca 0x370c63786ee8277 0x13ac4d087d3100e) (w 0xfc430883370a02 0xa3c09c80d705e2 0xc44210868512b2 0x2bcc032813b0962)) (q (w 0x3442be82cb0256 0x42a06bc5270d3a 0x1eec072866509d6 0x432072c6490162) (w 0x226c40f80e5086e 0x336c31e40e5914e 0x119410585ff151e 0xbac6bc80dd0976))))) (q (q (q (q (w 0x10e4072828f0252 0x1c4c21086d512b2 0x344258831109aa 0x13ac05d40e581ae) (w 0x10e440f410d81ea 0x19406b810d0257 0x36c206bc2cb01ca 0x26c6bc846b0456)) (q (w 0xa6204dc4210daa 0xf0c3a08019035e 0xcdc08a810d96ba 0xbb41f88611066a) (w 0x1a1436a89590136 0xc4414781390842 0x10e404d82ef0962 0xb2c072806501ae))) (q (q (w 0x10e41ed409b8afa 0x2c204dc09b01af 0x207c3ff816f044e 0xd3a072c42112b2) (w 0x11941e782c50d42 0x39457680a3046a 0x135437487350716 0x1404275817502fe)) (q (w 0xf6c359885905d6 0x344324809b0872 0x28e38c83ac8137 0x1eec3ef82f102dd) (w 0x1ae4072c54307f6 0x227c051806501ea 0x1a0c29382cb0f4e 0x22b406888a70956)))) (q (q (q (w 0x1bc41d640a38136 0x6ac3dd413b8a2e 0x21a430887df04e2 0x4ec09fc20d0d26) (w 0x229c40f80a31136 0x1382051c0d10136 0x20d47068e17002e 0x2564188813902ae)) (q (w 0x5e14784210962 0x149c04d857d0f4e 0x9c40de41438146 0x234c01c8069102a) (w 0x55c41a8863122a 0x50c25883110272 0x26c2be80a3051e 0x21a402740a38872))) (q (q (w 0x4ec0cf81a10d26 0x50e3ba87ba8277 0x62440f8395032a 0x20d470b8096828f) (w 0x6246744097820e 0x17fc1e386428297 0x5040c380e101a6 0x1ba43ba851707ea)) (q (w 0xce432d837902fe 0xa3c1bd80e1812e 0x34404d82dd028e 0x10e405181070312) (w 0x53e0cf8ce88147 0x266a018c03100c9 0xc40448375011a 0xb2c41a8039102a)))))) (q (q (q (q (q (w 0xe7a018c42112b2 0x1f42010c2df0042 0x57403280dd007e 0x385c1fc806d09c2) (w 0x218c47e89151c1a 0x28c165809b106a 0x14f201fc42112b2 0x1ec2e388c90036)) (q (w 0x29dc13e835d0316 0x1e4c03381d30962 0x155c16f813d073e 0x6e19c817f0dd2) (w 0x14412d80411759 0x4f400d8901119a 0x12c453b895905be 0xa3416782cd0366))) (q (q (w 0x108434282ed0dda 0x1ba42ab81d303ea 0xce40bf879300ce 0x3d43ce80648037) (w 0x1a4a020c2cb01ba 0x5bc30882f102b2 0x26c08087bb04e2 0x37c032406d914e)) (q (w 0x226c059813f0002 0xb2c04d84d100da 0x229c451883f0146 0xfec05580a480db) (w 0xb2c07a83a700ca 0x1ec072810a80f7 0x229c21089590146 0x3d402c806480f7)))) (q (q (q (w 0x1bdc0a1408d8596 0x226c09f808d0216 0x229c40f806d00f6 0x10844ac80a30136) (w 0x8416786ec80db 0x155c03381f505da 0x15f4018833903a6 0x5fc3c986e90136)) (q (w 0x8603684210d0a 0x23f448a818b11a5 0x84059801b10c6 0x344317857d0596) (w 0x8603680a30136 0xf1405c874f0fa9 0x26c01088350672 0x86036817f0dd2))) (q (q (w 0x5046c283fb0fcd 0xce41e2855705be 0xc60bf86e9007e 0x38344698051023d) (w 0x6c43188fd122a 0x26c317857d0062 0x34421089590146 0x1f5200dc02100da)) (q (w 0xce41e280b91ba2 0x8400d883501da 0x26c0bf86e900da 0x52c015401b8872) (w 0x86051801b0872 0x1ffc0cd86dd0f75 0x1f141e440318312 0x3d40a081fb0f3e))))) (q (q (q (q (w 0x35a417580d302de 0x13b45c4870f076a 0x1dd428b81ed03be 0x624015814705ba) (w 0x25640bf86e9020e 0x29dc26a87350842 0x26c01084390962 0x6e068801b0146)) (q (w 0x1772008c4910021 0x16c422283e30206 0x362d9800c8043 0xae63789970499) (w 0x35d40b1838301b1 0x10e4029844b008a 0xc9c6248644807f 0x2a244388698808b))) (q (q (w 0x14e2278517022e 0x1b8407a86830215 0x2bb46958a550192 0x944003889e80db) (w 0x7945ff8064800f 0xbac003828f00da 0x944250849d0c82 0x3245c483870d26)) (q (w 0x170c2be82cb152a 0x8428b81890012 0x149c029844f0826 0x1e21c80d10036) (w 0x1b60d684190501 0x1b42f1800d1049 0x10e40088033007e 0x8408b8517000e)))) (q (q (q (w 0x6c22780d10596 0xcc43118d3c800f 0x31dc18f88551c0a 0x4652684f30422) (w 0x13cc1e7885119e1 0x21201fc5af12fa 0xa3c25883110272 0xbc407484b880db)) (q (w 0x1141c084f480f7 0x155c01c82eb1006 0x1ba400388d31046 0x34400d80c102fe) (w 0x241c07a8000810b 0x12c453b81df106a 0xbc41ff8794811b 0x5fc37488350fea))) (q (q (w 0x28e54a81988137 0x28a008c01117d1 0x2fa202dc52700b6 0x21a43ef403f807e) (w 0x93c3dd834b0e9e 0x3d40288bfb0dee 0x1354393842112b2 0x21a2052c4d1107e)) (q (w 0x67c3ef80ab8d26 0x1bf4052881f0342 0x3d409540c1915a 0xe4401f80c1016e) (w 0x228c44d805b00ca 0x149c003801b0596 0x34426a87270e26 0x1a1436a83f2807f))))))) (q (q (q (q (q (q (w 0xc4414781390842 0x2ac3fa405b8962 0x196a055c1a1033e 0x1bf412586930106) (w 0x19402d88350156 0x55c03688630146 0xfc14781390022 0x108425886850622)) (q (w 0x149c00380d10afa 0x128a008c2cb0036 0x2cc065403f81ea 0xf94030805909da) (w 0x94413a87ba80b3 0x3d43a086f7008e 0x10e440f805900ca 0x228c450883f0596))) (q (q (w 0x1c21089591136 0x6c0088203115a 0x9c41a404781a2 0x1ba421c820300b2) (w 0x101202cc17f0f26 0x43a02dcc1d093e 0x29dc0ef80390002 0x35cc4e040618962)) (q (w 0xb3c02d851900c2 0xbb43768285059a 0x155c03381f505d6 0x2341e2833903a6) (w 0x80c2be84d1010a 0x1a140bf87930dd2 0x1942588a770842 0x10e4165804700b2)))) (q (q (q (w 0x34400d80070022 0x1b61fc883480b7 0x256463780611189 0xc643ea40838842) (w 0x1bb4167808301da 0x155c03381f505da 0x1b41e2833903a6 0x1a1402c806500b6)) (q (w 0x1084374879312b2 0xb2c003857d02fe 0x6c21c80470406 0x51a008c0d10022) (w 0x16600880478872 0x164349843906f1 0x1c29386fd17d2 0x92c00d80110312))) (q (q (w 0x1e00d80110312 0x1c02cc24b0655 0x1e00d80110312 0x55c19b81151069) (w 0xb2c40f882902fa 0x10e4003803d0afa 0x7bc0d784108023 0xa8466983350666)) (q (w 0x4e421086d5017e 0x6e14784b10622 0x354354833505b5 0x181422f81db0d6e) (w 0x1b5407b80ef0abe 0xf2c353841d0db6 0x16e14781090842 0x12a451b83db1069))))) (q (q (q (q (w 0x4241e5805b0ee6 0x205c16585d5020e 0x20bc40f828f1052 0x1c01e85331066) (w 0x3f2008c4390022 0x16e28088351462 0x1b0c09181bf1b59 0x1b1c00e803b0d76)) (q (w 0x4d409886cd0db2 0x20dc04e83590dd2 0x15f402d87f7066e 0xa3c40b88330a66) (w 0x62428a812e803b 0x740c4818080b7 0xb2c41985d5103e 0x10e40088007007a))) (q (q (w 0xf421c870a8023 0x17aa008c011000e 0xf609b801d97a6 0xe1c310849d0ae1) (w 0xfbc2a540678d8a 0x20e25883110bd6 0x2166ac8c2b1351 0x214311863f0c79)) (q (w 0x20a042c69d1686 0x26a42b5863d0bfe 0x21428c806700ca 0x13ac16580070022) (w 0x11b4122406789fa 0x20e41a88f101ea 0x16fc642830908d1 0x17fc6a687fe810b)))) (q (q (q (w 0xbc43ef864107f6 0x4ca046c01105d6 0x8c07a808d1712 0x227c2368067115a) (w 0x44088806501f2 0x8e09582cb000e 0x2b41e780ff0fa1 0x245447888350106)) (q (w 0x18bc2be886311fa 0x3e4088806500ce 0x8c16580070022 0xfc05787e68107) (w 0x14a43fb402b8056 0x209c3ea846d07f6 0x194041807b0056 0xb2c00380f90222))) (q (q (w 0x8e21c8023051e 0xae0a3814f0061 0xc621c814b0445 0x4400383850046) (w 0x21a413881fc8047 0x229c27686930c22 0xc4409c83f0807f 0x12c400d86110d0a)) (q (w 0x13b4349828f0842 0x1c299857d007e 0x543d6403f80ce 0x42c09086de802b) (w 0x543dd87750d26 0x1e4c4ac87130226 0x135409f86e90d1a 0x226c40f817f0842)))))) (q (q (q (q (q (w 0x228445388ad113e 0x19c0038533107e 0x19c2be80170046 0x21da00ac439007e) (w 0x4400a856500ce 0x6240704015800e 0x51c1bd828f05ba 0x19c00a81070022)) (q (w 0x4403386bf0872 0xbc0654015800e 0x145c3a78d77034e 0x15ac04582810872) (w 0x2d0c35183e7070e 0x3140a280990f4e 0x4429187a50afa 0x5e00a82cb000e))) (q (q (w 0x5c062843904b9 0x9200bc007002a 0xa42fe83870782 0x159402a86870c9e) (w 0x4400a8523002e 0x184a003c2cb000e 0x1df40dc851b0556 0x52409e809505da)) (q (w 0x3d45ae87411636 0x1d7421086d512b2 0xc4414781390212 0x2d942f540118962) (w 0x12c4188828f0a36 0x79c09e8364802b 0x1b5407a83c3035e 0x5e14781070842)))) (q (q (q (w 0xaac00b8633105d 0x11c42f581090eba 0x12c4188851b0bde 0x241200bc107051e) (w 0xccc19e40238306 0x6bc0eb80b504d6 0x334c6bc82a1017e 0xa3c09c84210daa)) (q (w 0x1ba401b84b10622 0x1d4480402982fe 0x4243ae8a7710ae 0x12c4188828f0272) (w 0x3741688086805f 0xb2c3a084e100ca 0xfe003842112b2 0x1af202ac3451ab9))) (q (q (w 0x2fc30882ed04d6 0x8bc569804d00aa 0x229c01b84eb115a 0x22844518481114a) (w 0x4243ae817f0dd2 0x37441d3404d800e 0x1a40c5880d0a1e 0x19e41688cb0072)) (q (w 0x202a034c2291201 0xbc401c87eb07f6 0x19203ac01b1056 0x18243ea804f021a) (w 0xb2c04d83c50556 0x1d7421086d512b2 0xc442f581390212 0xa1a027c28f0962))))) (q (q (q (q (w 0x1d3c34980bf13d6 0x5fc37482cb07f6 0x20e0028a3080f7 0x1ba401b807b009d) (w 0x146c2f585ff02fe 0x1ee14784b10622 0x7d400982990cb5 0xce42ab82ab0c12)) (q (w 0x245441782f7005a 0x146c2f5807b10ae 0x1d740bf86e900ea 0xc4414781390212) (w 0x13ac03b80890962 0x4e21c804d000e 0xbac0c58129088d 0x6c41588c90046))) (q (q (w 0xb2c0da80690a36 0x12c4188828f0272 0x2d741738010805b 0x2e203dc42112b2) (w 0x42043c8350672 0x21c5ae83c30032 0x13c3a780cf00ca 0x1ba4165807d006e)) (q (w 0x108436a895902fe 0x17ac2ff85ef08ca 0x12c41888077005a 0x2332008c62f051e) (w 0x20c008882f0122 0xc4403b802d0bd6 0x13414780070962 0x4621c801309d6)))) (q (q (q (w 0x17fc0328719151d 0x942009c5eb1726 0x14009803f01ca 0x228c25883110596) (w 0x229c00388a50902 0x66008812b113e 0x6ec01fc0491a75 0x17bc2f5849508e6)) (q (w 0x12c418884d50e6a 0xf542c0859d0b3e 0x1af2024c1090eba 0x167c0248289007e) (w 0x226c43083d50b02 0x1d7426a87350032 0x120445188a10212 0xdc008889f114a))) (q (q (w 0x1c0bf86e9114e 0xe4280880c8033 0x6421c8007105a 0x209c28086ee807f) (w 0x1c6400a4049800a 0xb2c01b807b00ca 0xbc317817f0dd2 0x18bc009884b104e)) (q (w 0x1d401f851b0092 0x1a1416586490872 0x1c25883110842 0x5600c828f0022) (w 0xfd401c8543100d 0x20c009882711d6 0xc4403a851b0bd6 0x4414780770962)))))))) (q (q (q (q (q (q (q (w 0x6400380150596 0x19c48440138872 0x1408d401590a6 0x77c0c5403f8596) (w 0x19426d877901ea 0xa3c09c8a770596 0xbc024c4b10622 0x17fc01f862f019e)) (q (w 0xb42f785eb08ca 0xc441478139002a 0x6400986490962 0x144200ac0070022) (w 0x1360038a350a02 0x4a428082eb0a21 0xed44d4404f800e 0x3bc07b8497024a))) (q (q (w 0x11b4667859501d2 0x13c032839100e6 0x23fc474804d0c5e 0x1c4c16588531196) (w 0x4e426a87350e4e 0x1c2588311051e 0xedc1608396809b 0x2cfc2de802903ae)) (q (w 0x1dfc30982f310f6 0x29dc33986ad0d62 0xdc09c81090eba 0x146c2f7817f0dd2) (w 0xccc14784b10622 0x2184421404f866a 0xeea033c1b11096 0x1ce0bf86e902ca)))) (q (q (q (w 0x12945c985f709b5 0x8c0338073009e 0x12c41888a770596 0xa3c00381090eba) (w 0xbac2a886468047 0xb041c880290a72 0x17fc067806509b6 0x146c2f785eb08ca)) (q (w 0x12c41888a770596 0xa614781090eba 0x4a403289f30ca1 0x6c46488e705d6) (w 0xb2c02680230052 0x192414784b10622 0x1c00880190026 0x35e200ac01502ce))) (q (q (w 0xbcc0b282c1020a 0xbc0348213164a 0x240448482f7119a 0x5fc3748649002a) (w 0x12c453b84210daa 0x6400381090eba 0x33c04140158026 0x17bc2f584650bfe)) (q (w 0x12c4188802d0092 0x440098077051e 0x10e400c8007002a 0x70c09d80788027) (w 0xa3c00a801300fe 0x1ba416580110032 0x1c258831102fe 0x2e4c16888788023))))) (q (q (q (q (w 0x227c05d889b0722 0x4e00388a3114a 0xd200ac0d70021 0x1c843dd874f0eea) (w 0x166c01580131136 0x1da445288a7115a 0x1c258831102fe 0x5400881070312)) (q (w 0x8e00280e28033 0x4740ca87750f91 0x6f2014c189105a 0xae0ca84d9002e) (w 0x1e4c01582831069 0x20aa015c2dd02fe 0x10e4014802b0016 0x1c00880150032))) (q (q (w 0x87400b88e68017 0x136c08380970052 0xc4400a8031051e 0x2c03580190962) (w 0x2e21c80070022 0x3d45ae80a70e81 0x300c4d440118786 0x2c001812a802b)) (q (w 0x562928014802f 0x6600b800b000e 0xae2928c4b1351 0xa44144826b0679) (w 0x2c41788b1b0542 0xac44d80510dee 0x3d45ae87410086 0x1b544ac86490016)))) (q (q (q (w 0xdc450883f0842 0x1c0bf86e9114e 0x6409582cb00ca 0x10e432e4017802e) (w 0x14cc00d82cb0006 0x660ad80bc8007 0x8ac32283030f61 0x4441787d51046)) (q (w 0xb2c00c801500ca 0x1b544ac817f0ed2 0x359c17880070842 0x5c00d82eb0006) (w 0xf6c21c800b0a66 0x1a4c0e640158872 0x145c3dd845709f6 0x44444d813f0e42))) (q (q (w 0x22b42cd817f0ed2 0xdda00bc007114a 0x1f7c1fd86410d26 0x6645682eb05e2) (w 0x5bc10485430f75 0x166c0bf87930032 0x229c00288a5115a 0x3184289402b800e)) (q (w 0x942016c4170712 0x1eec3ba802d014a 0xac44d813f0e42 0x5c0328b5d0e82) (w 0x229c456881f0b36 0x2c29282cb114a 0x25640bf8769002a 0x174a015c0070842)))))) (q (q (q (q (q (w 0xa3c054402d97a6 0x20ba017c4210daa 0x37401788350882 0x17fc10584650976) (w 0x6c175828f0c82 0x37443a78378805f 0x20d404387d50672 0xbc401780650022)) (q (w 0xac00d80770006 0x5400585330596 0x1b544ac817f0dd2 0xe21c80070842) (w 0x1740ca87750fa1 0xa0c005c189106a 0x51c008c02905ba 0x5fc3c98003002a))) (q (q (w 0x4aa001c439000e 0xaf41854015800a 0x1c165876d019a 0x27c15f40298006) (w 0xc00a80298052 0x640b7402b800e 0x199406187bb01d6 0x1354389859b0596)) (q (w 0x1e4c45688a5114e 0xc084875d02fe 0xbe4518007057e 0x166c209801901b5) (w 0x207c01780650f26 0x5fc00a81cd0d26 0x1c45288a7115a 0x66165802b0006)))) (q (q (q (w 0x6444d83d50001 0x1d0402186bd0b0a 0xbc03280f516ba 0x1354341859b1146) (w 0x1ba401b81090eba 0x1a4c1a282cb02fe 0x20fc00a81cd0692 0x229400188a71142)) (q (w 0x207c01588ad000e 0x1d0402580548003 0x73c0328ad30b06 0x207c0008533002e) (w 0x1d7426a86830b36 0x1d8c3a282cb0212 0x22844528003039a 0x5fc3748037107e))) (q (q (w 0xac45688a7000e 0x1dd439087ba8003 0x40a7819f1136 0x5fc3b481cd0d26) (w 0x229c01588ad0b36 0x60238007114a 0x5f403183370fed 0x13e4002843908fa)) (q (w 0x1c01482cb0002 0x22a441a40178006 0xb2c00281f90872 0x6600380170002) (w 0x13b4013806d00c9 0xfec0d38517011e 0x2034319880e804f 0xb2c01c8027102a))))) (q (q (q (q (w 0x1ba400c80010006 0x10844ac817f0f26 0x20b2001c007002e 0x6641a882f0c66) (w 0xf143f686330fdd 0x5c00c80030136 0xe21c80070002 0x270c008401781ae)) (q (w 0x5c00180010212 0x52000c439000e 0x10e4000830f007e 0x33415d86b28007) (w 0x90c19240118eda 0x1084342851b05d2 0x4e4084875d14ee 0xbbc2588311051e))) (q (q (w 0xa841338848802b 0x1ffa00bc0010006 0x9a418c8611068e 0xbc419280b10fbe) (w 0x228424088a3002e 0x42e18007107e 0xc4453b862f0c92 0x141200bc0030962)) (q (w 0x7dc133880d0d32 0x1c00d82a1106e 0x18bc32480010b86 0x4243ae817f0dd2) (w 0x12c4188828f0272 0x108436a8cd3035e 0x200bc0170006 0xc00b82eb13be)))) (q (q (q (w 0x5e00180010406 0x5c2b2808501cd 0xc00081190596 0x1bc1e9400381ae) (w 0xf2a00bc42112b2 0x75c01d81210522 0x70433987590772 0xdb41a283490ec6)) (q (w 0x12c453b817f0dd2 0x218c00a89068033 0x6c43181f6802b 0x1d740bf86e90aae) (w 0xc4414781390212 0x5c00c401b8962 0x92c0d487bb0f6a 0x42e1836d0d26))) (q (q (w 0x228441f817f0dd2 0xc4568007114a 0xeaa00cc0050c5e 0x3cc44f840704a2) (w 0x1a4c30882670d32 0x6417887df0632 0x1c00184811146 0x9e000881f000a)) (q (w 0x1d3c06582cf0079 0x9c44d8ae5113e 0xbc43ef83190ffe 0x207c002801905d6) (w 0x229426a87350002 0x10e445180070902 0x1c00180228033 0x2045e984ee8047))))))) (q (q (q (q (q (w 0x6c4118867304e6 0xce428681d305b6 0xbac17682ef002a 0x170c011862f0036) (w 0x4210868512b2 0x64147813900ee 0x1c00184b10622 0x1bf400940158872)) (q (w 0xc408381890002 0x4e2588311002a 0x9343ba86fd05c5 0x400580f104aa) (w 0x62400184210d0a 0x10e4009828f002a 0xe9c03887ba8017 0x1a4c12583190352))) (q (q (w 0x1ba4005800106da 0x532009c00302fe 0x1f7c18c86410d26 0x1400982eb05e2) (w 0xc456817f0f26 0x102a009c12b0002 0x5600182cb000a 0x11142ee85990059)) (q (w 0xc6440a4019808a 0x184032401b8136 0xb2c02080c305c2 0xe400582bf0002) (w 0xce416f8141078a 0x1c0bf86e90aae 0xc3440340078026 0xbac0a08019000e)))) (q (q (q (w 0x74c2ab82df04ce 0xe400d8339078a 0x1e4c374800b0002 0x4c00a800302fe) (w 0xbac23b8044800f 0x20d40e9855704ce 0x1ba40058015000e 0x4009800302fe)) (q (w 0x28fc6f540078872 0x2c02c80008027 0x49a003c0070312 0xc64050400b8872) (w 0x624000851500b6 0x1afa005c4390016 0x2c00380010006 0x18d454c80248007))) (q (q (w 0x4003800b0006 0x4154881c8003 0x1e20788968007 0x31a005c001067d) (w 0x2fc118826f055a 0xcdc0ce86110b9a 0x22042be8015825a 0x24c3fe88911116)) (q (w 0x660008c970002 0x6e000833f0552 0xe242c085c70a71 0x3fc3aa8969079e) (w 0x29dc3ae82710f72 0x146c25881090a12 0x8e04987fd111a 0xafc0028011000d))))) (q (q (q (q (w 0x2204448888f0046 0x464b80010036 0x6e000833f0552 0x2204308826f001d) (w 0x3e000888b1076 0x4b4007809f000d 0x224400d881d000a 0x220404987fd066e)) (q (w 0x10e40008019111e 0x1e000833f0552 0x14c5d2805f0a0d 0x45c209800901f6) (w 0x842278517035a 0x1c40e80050066 0x2e92007c0010126 0x3c29385e3001a))) (q (q (w 0x24c08b8517035a 0x20740028033089e 0x3621c8001000e 0x104c007c009003d) (w 0x340008881000e 0x660028c96801b 0x32aa006c001001a 0xc7c2d083dd0516)) (q (w 0x6e15588750b0e 0x50400d831b0039 0xce415982eb03ea 0x1a14188875d0d4a) (w 0x5c3748897119e 0x2421084b10212 0x20ec440873f02fe 0x4446888f1116)))) (q (q (q (w 0x15c0094009800a 0x225c15987110c2a 0xcc3dc80090022 0x22040038413000a) (w 0x3400082bf111e 0x62002c001192e 0x22040038413001e 0xcfc15480050002)) (q (w 0x9bc14f40058002 0x142427085cd017e 0x1ff400a812d066e 0x222c4488093103a) (w 0xaa400088811076 0x9ca003c00b0872 0x8c40fa82ad1602 0x2fc30885cd12b2))) (q (w 0x4b419b8421033a 0x20ec44588850ffa 0x170c00280011102 0xaa40008093000e) (w 0x88421c800b0006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3947,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1000 82),(R u34 Z1924 34),Z2966⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R Z1232 u96 96),Z2096,Z3335⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,Z1418,(R u112 (R u110 Z2371 110) 112),Z3642⟩,⟨Z755,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R Z1984 u55 55),Z3003⟩,⟨⟨Z396,Z4057,Z396,Z396⟩,Z1274,(R u110 (R u98 Z2160 98) 110),Z3463⟩,⟨(R Z614 u108 108),(R (R Z1470 u31 31) u61 61),Z2513,Z3718⟩,⟨(R u112 Z810 112),Z1780,Z2761,Z3881⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3986,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1095 18),(R Z2037 u48 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z634,Z1510,Z2623,Z3771⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨Z275,Z4014,Z275,Z275⟩,(R u95 Z1169 95),(R u112 Z2057 112),(R u63 Z3266 63)⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,(R u95 Z1372 95),(R u110 Z2309 110),Z3595⟩,⟨(R Z695 u46 46),(R (R u95 Z1600 95) u96 96),Z2670,Z3813⟩,⟨Z953,Z1880,(R Z2911 u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2972⟩,⟨⟨Z342,Z4040,Z342,Z342⟩,Z1239,Z2106,Z3375⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1436,(R u63 Z2394 63),Z3670⟩,⟨Z777,Z1746,Z2732,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,(R Z2006 u111 111),(R Z3015 u114 114)⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,Z1287,Z2174,Z3488⟩,⟨Z619,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3724⟩,⟨(R u112 Z818 112),Z1790,Z2776,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u112 Z2042 112),Z3177⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2233,Z3559⟩,⟨Z651,(R u32 Z1515 32),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z2875,Z3913⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4018 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1196 32),Z2067,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,(R Z1391 u123 123),(R u112 (R u110 Z2357 110) 112),Z3614⟩,⟨Z725,(R u32 (R Z1627 u31 31) 32),Z2680,Z3826⟩,⟨Z966,Z1888,(R (R Z2933 u59 59) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3958,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,(R u98 Z1950 98),Z2990⟩,⟨⟨Z347,Z4046,Z347,Z347⟩,Z1251,Z2117,Z3424⟩,⟨⟨Z559,Z4162,Z559,Z559⟩,(R Z1445 u96 96),(R u63 Z2401 63),Z3684⟩,⟨Z782,Z1763,(R (R Z2748 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2011,Z3085⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3495⟩,⟨Z624,Z1500,(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),Z2782,Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u112 Z2046 112),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1355,Z2276,Z3575⟩,⟨Z663,(R Z1549 u96 96),Z2647,Z3792⟩,⟨Z917,Z1854,(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨Z305,(R Z4024 u23 23),Z305,Z305⟩,(R u32 Z1202 32),Z2080,Z3321⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,(R u32 Z1400 32),(R u110 Z2362 110),Z3618⟩,⟨Z735,(R u32 (R Z1631 u31 31) 32),Z2691,Z3833⟩,⟨(R u18 Z972 18),Z1898,Z2946,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u23 23),Z1971,Z2995⟩,⟨⟨Z356,Z4051,Z356,Z356⟩,Z1260,(R u34 Z2132 34),Z3456⟩,⟨⟨Z569,Z4166,Z569,Z569⟩,Z1455,Z2488,Z3697⟩,⟨(R u32 Z789 32),Z1769,Z2753,Z3876⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3982 u23 23),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z2027,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),(R (R Z2218 u108 108) u111 111),Z3501⟩,⟨Z630,(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2053,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4118,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2300 u46 46) u61 61),Z3589⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),Z2655,Z3800⟩,⟨(R Z938 u23 23),Z1868,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨Z318,(R Z4030 u23 23),Z318,Z318⟩,Z1218,Z2089,Z3327⟩,⟨⟨Z536,Z4147,Z536,Z536⟩,(R u32 Z1406 32),(R u112 (R u110 Z2367 110) 112),Z3633⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1668 1) 34),(R Z2697 u114 114),Z3840⟩,⟨(R u18 Z985 18),Z1905,(R (R Z2961 u123 123) u125 125),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2968⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R Z1233 u96 96),Z2100,Z3337⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,Z1424,(R u110 Z2374 110),Z3644⟩,⟨(R u95 Z756 95),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z1985,Z3004⟩,⟨⟨Z400,Z4059,Z400,Z400⟩,Z1277,(R u110 (R u98 Z2161 98) 110),Z3464⟩,⟨(R Z615 u108 108),(R (R Z1471 u31 31) u61 61),Z2525,Z3719⟩,⟨(R u112 Z812 112),Z1781,Z2762,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3993,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u112 Z2039 112),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),Z2226,Z3524⟩,⟨Z637,(R u32 Z1512 32),Z2624,Z3773⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2859,Z3908⟩⟩,⟨⟨⟨Z276,Z4015,Z276,Z276⟩,(R u95 Z1172 95),Z2060,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z517,Z4123,Z517,Z517⟩,(R u95 Z1373 95),(R u110 Z2311 110),Z3596⟩,⟨(R u110 Z701 110),(R u32 Z1617 32),Z2673,Z3816⟩,⟨Z961,Z1881,Z2912,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u110 (R u98 Z1942 98) 110),Z2977⟩,⟨⟨Z344,Z4042,Z344,Z344⟩,Z1242,Z2109,Z3385⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,Z1440,(R u63 Z2396 63),Z3680⟩,⟨Z778,Z1751,Z2736,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1072,(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,Z1288,Z2185,Z3489⟩,⟨Z620,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3725⟩,⟨(R u112 Z821 112),Z1791,Z2778,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2043,Z3195⟩,⟨⟨(R u65 Z452 65),Z4109,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,Z2239,Z3560⟩,⟨Z653,(R u32 Z1516 32),(R Z2643 u119 119),Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R Z2880 u55 55),Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4020 u23 23),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1197 32),Z2070,Z3317⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,Z1394,(R u112 (R u110 Z2358 110) 112),Z3615⟩,⟨Z726,(R u32 (R Z1628 u31 31) 32),Z2681,Z3827⟩,⟨Z967,Z1892,(R (R Z2934 u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1032,Z1958,Z2991⟩,⟨⟨Z350,Z4047,Z350,Z350⟩,Z1254,(R u34 Z2119 34),Z3445⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,Z1447,(R u63 Z2402 63),Z3686⟩,⟨(R u32 Z783 32),Z1764,(R (R Z2750 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2014,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3496⟩,⟨Z625,(R u32 Z1501 32),Z2594,Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),Z2783,Z3898⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2047,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4113,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1363 u31 31) u59 59),Z2294,Z3578⟩,⟨Z664,(R Z1550 u96 96),Z2652,Z3794⟩,⟨Z925,Z1855,Z2897,Z3918⟩⟩,⟨⟨⟨Z307,(R Z4026 u23 23),Z307,Z307⟩,(R Z1205 u23 23),Z2083,Z3323⟩,⟨⟨Z530,Z4141,Z530,Z530⟩,(R u32 Z1401 32),(R u110 Z2363 110),Z3619⟩,⟨Z737,(R u32 Z1632 32),Z2692,Z3835⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),Z2947,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3963 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R Z1979 u55 55),Z2997⟩,⟨⟨Z378,Z4053,Z378,Z378⟩,Z1265,(R u34 Z2137 34),Z3458⟩,⟨⟨Z597,Z4167,Z597,Z597⟩,Z1464,Z2499,Z3703⟩,⟨(R u32 Z791 32),Z1777,Z2755,Z3877⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1088 18),Z2030,Z3112⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3505⟩,⟨Z631,Z1506,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4011,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1160 95),(R u112 Z2054 112),(R u63 Z3235 63)⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1368 95),(R (R Z2301 u46 46) u61 61),Z3591⟩,⟨Z668,(R u127 (R u95 Z1597 95) 127),Z2656,Z3801⟩,⟨(R Z940 u23 23),Z1872,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4031 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1224,Z2091,Z3328⟩,⟨⟨Z539,Z4149,Z539,Z539⟩,(R u32 Z1407 32),(R u112 (R u110 Z2368 110) 112),Z3635⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1669 1) 34),(R Z2699 u114 114),Z3841⟩,⟨Z995,(R u34 Z1906 34),(R Z2962 u123 123),(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u110 (R u98 Z1936 98) 110),Z2969⟩,⟨⟨Z336,Z4038,Z336,Z336⟩,Z1235,Z2102,Z3339⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,Z1429,(R u110 Z2375 110),Z3665⟩,⟨(R u95 Z758 95),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z1988,Z3007⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1280,Z2170,Z3465⟩,⟨(R Z616 u108 108),(R (R Z1473 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3721⟩,⟨Z814,Z1782,Z2767,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2040,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),Z2227,Z3546⟩,⟨Z638,(R u32 Z1513 32),Z2630,Z3774⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2871,Z3910⟩⟩,⟨⟨⟨Z287,Z4016,Z287,Z287⟩,(R Z1178 u119 119),Z2064,(R u63 Z3269 63)⟩,⟨⟨Z518,Z4125,Z518,Z518⟩,(R u95 Z1379 95),(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u110 Z713 110),(R u32 Z1618 32),Z2678,Z3817⟩,⟨Z962,Z1882,Z2920,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z2978⟩,⟨⟨Z345,Z4044,Z345,Z345⟩,Z1247,(R Z2112 u97 97),Z3392⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,(R Z1441 u96 96),(R u63 Z2398 63),Z3682⟩,⟨Z779,Z1752,Z2745,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1074,(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,(R u18 Z1290 18),(R Z2191 u59 59),Z3491⟩,⟨Z621,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R Z824 u96 96),Z1792,Z2779,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2044,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1343,Z2243,Z3572⟩,⟨Z657,Z1525,(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u82 Z910 82),(R Z1850 u108 108),(R Z2881 u55 55),Z3915⟩⟩,⟨⟨⟨Z300,(R Z4022 u23 23),Z300,Z300⟩,(R u32 Z1199 32),Z2076,Z3318⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,(R u32 Z1395 32),(R u112 (R u110 Z2359 110) 112),Z3616⟩,⟨Z729,(R u32 (R Z1629 u31 31) 32),Z2682,Z3829⟩,⟨Z970,Z1893,(R (R Z2935 u59 59) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1043,Z1959,Z2992⟩,⟨⟨Z351,Z4048,Z351,Z351⟩,Z1256,(R u34 Z2125 34),Z3451⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,Z1452,(R u112 (R u110 Z2476 110) 112),Z3690⟩,⟨(R u32 Z785 32),Z1765,(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,(R u18 Z1082 18),Z2017,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4087,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1302 18),Z2211,Z3498⟩,⟨Z626,(R u32 Z1502 32),Z2597,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2787,Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,(R u112 Z2051 112),(R u110 Z3220 110)⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2297 u46 46) u61 61),Z3579⟩,⟨Z665,(R u127 (R u95 Z1592 95) 127),Z2653,Z3795⟩,⟨Z926,Z1866,Z2898,Z3919⟩⟩,⟨⟨⟨Z309,(R Z4028 u23 23),Z309,Z309⟩,Z1212,Z2086,Z3324⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,Z1403,(R u110 Z2364 110),Z3620⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1663 1) 34),Z2693,Z3837⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R Z1982 u55 55),Z2998⟩,⟨⟨Z384,Z4054,Z384,Z384⟩,Z1268,(R u110 (R u98 Z2148 98) 110),Z3460⟩,⟨Z608,(R Z1468 u31 31),Z2511,Z3706⟩,⟨(R u32 Z794 32),Z1778,Z2756,Z3879⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R Z2032 u48 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),(R (R Z2220 u108 108) u123 123),Z3510⟩,⟨Z632,Z1507,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R Z2802 u114 114),Z3904⟩⟩,⟨⟨⟨Z244,Z4012,Z244,Z244⟩,(R u95 Z1163 95),(R u112 Z2055 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1369,(R Z2302 u61 61),Z3593⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2664,Z3803⟩,⟨Z950,Z1874,(R (R Z2909 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨Z329,(R Z4032 u23 23),Z329,Z329⟩,(R Z1229 u96 96),Z2093,Z3331⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,(R u32 Z1412 32),(R u112 (R u110 Z2369 110) 112),Z3639⟩,⟨Z752,(R u34 Z1719 34),Z2700,Z3842⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2971⟩,⟨⟨Z341,Z4039,Z341,Z341⟩,Z1236,Z2103,Z3341⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,Z1430,(R u110 Z2380 110),Z3668⟩,⟨(R Z772 u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R (R Z2005 u111 111) u119 119),(R Z3012 u114 114)⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1282,Z2172,Z3467⟩,⟨Z618,(R u95 Z1474 95),(R (R Z2538 u97 97) u114 114),Z3722⟩,⟨(R u112 Z816 112),Z1789,Z2768,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2041,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),Z2231,Z3553⟩,⟨Z643,(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2872,Z3912⟩⟩,⟨⟨⟨Z288,(R Z4017 u23 23),Z288,Z288⟩,Z1182,Z2065,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,(R u95 Z1384 95),(R u112 (R u110 Z2356 110) 112),Z3613⟩,⟨Z724,(R u32 Z1623 32),Z2679,Z3823⟩,⟨Z964,Z1886,Z2922,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u110 (R u98 Z1948 98) 110),Z2989⟩,⟨⟨Z346,Z4045,Z346,Z346⟩,Z1248,(R Z2115 u97 97),Z3415⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R Z1443 u96 96),(R u63 Z2399 63),Z3683⟩,⟨(R u32 Z780 32),Z1754,(R (R Z2747 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R (R Z2010 u111 111) u119 119),Z3071⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u18 Z1293 18),(R Z2193 u59 59),Z3493⟩,⟨Z622,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2781,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u112 Z2045 112),(R Z3199 u61 61)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1344,(R Z2249 u48 48),Z3574⟩,⟨Z659,Z1535,(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1852,(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨Z302,(R Z4023 u23 23),Z302,Z302⟩,(R u32 Z1200 32),Z2077,Z3319⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R u32 Z1399 32),(R u110 Z2361 110),Z3617⟩,⟨Z731,(R u32 (R Z1630 u31 31) 32),Z2690,Z3830⟩,⟨(R u18 Z971 18),Z1894,(R (R Z2938 u59 59) u61 61),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1044 u23 23),Z1965,Z2994⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1259,(R u34 Z2131 34),Z3452⟩,⟨⟨Z568,Z4165,Z568,Z568⟩,Z1453,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3691⟩,⟨Z788,Z1768,(R (R Z2752 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨Z185,(R Z3981 u23 23),Z185,Z185⟩,(R u18 Z1083 18),Z2021,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3500⟩,⟨Z628,(R u32 Z1503 32),Z2598,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2788,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1157 95),(R u112 Z2052 112),(R u110 Z3223 110)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3582⟩,⟨Z666,(R u127 (R u95 Z1594 95) 127),Z2654,Z3799⟩,⟨Z937,Z1867,Z2904,Z3920⟩⟩,⟨⟨⟨Z315,(R Z4029 u23 23),Z315,Z315⟩,Z1215,Z2088,Z3325⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1404,(R u110 Z2365 110),Z3632⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1666 1) 34),(R Z2696 u114 114),Z3839⟩,⟨(R u18 Z983 18),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R Z1983 u55 55),Z3001⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,Z1271,(R u98 Z2151 98),Z3462⟩,⟨(R Z613 u108 108),(R (R Z1469 u31 31) u61 61),Z2512,Z3716⟩,⟨(R u112 Z807 112),Z1779,Z2757,Z3880⟩⟩,⟨⟨⟨Z194,Z3985,Z194,Z194⟩,(R u18 Z1094 18),(R Z2033 u48 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨Z633,Z1509,(R (R Z2620 u55 55) u59 59),Z3769⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4013,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u95 Z1166 95),Z2056,(R u63 Z3265 63)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,Z1370,(R u110 Z2307 110),Z3594⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1599 95) 127),Z2665,Z3806⟩,⟨Z952,Z1877,(R (R Z2910 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨Z330,(R Z4033 u23 23),Z330,Z330⟩,(R Z1230 u96 96),Z2094,Z3333⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R u32 Z1413 32),(R u112 (R u110 Z2370 110) 112),Z3641⟩,⟨(R u95 Z753 95),(R u34 (R Z1729 u2 2) 34),Z2710,Z3847⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z2965,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
