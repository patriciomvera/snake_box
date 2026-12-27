import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573286 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 26941189349415) (lf 103366625961301253300994070) (lf 3187075)) (node (lf 5570224147) (lf 101167352135846) (lf 1585318752055590944) (lf 117661569302606)) (node (lf 120407194820747) (lf 14228750536) (lf 133605831098546) (lf 120407194820747)) (node (lf 100617059360903) (lf 13758980237) (lf 3277113) (lf 100617059360903))) (node (node (lf 891803995215036551) (lf 3288719401) (lf 729173) (lf 1425454)) (node (lf 954862087519248530) (lf 12416524441) (lf 1612345298024710182) (lf 954862087519248530)) (node (lf 121506840682651) (lf 127008023044231) (lf 7315628093) (lf 121506840682651)) (node (lf 15637749927) (lf 114363102478534) (lf 3342667) (lf 15637749927))) (node (node (lf 13624254603) (lf 133603213615283) (lf 120960977551514) (lf 126454038577176)) (node (lf 119307817394313) (lf 102816283967642) (lf 15638003880) (lf 119307817394313)) (node (lf 86441664369572064459407374) (lf 15638012041) (lf 3514795) (lf 86441664369572064459407374)) (node (lf 96218878664843) (lf 63228026216531) (lf 3408225) (lf 96218878664843))) (node (node (lf 43432789794823) (lf 16443154611) (lf 121510666338460) (lf 128653464518686)) (node (lf 50029859659787) (lf 4228341791) (lf 130307900154029) (lf 50029859659787)) (node (lf 160532187676712) (lf 129206375243915) (lf 3309861) (lf 160532187676712)) (node (lf 4094042157) (lf 7852433491) (lf 3457387) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 11142112670088899674126) (lf 119311441748167) (lf 3416479)) (node (lf 10403094675) (lf 1515577) (lf 63229100089443) (lf 133054732320846)) (node (lf 6862900449933387776138) (lf 56630687948871) (lf 7852679253) (lf 6862900449933387776138)) (node (lf 819750800968704134) (lf 14832738445) (lf 3506491) (lf 819750800968704134))) (node (node (lf 109962438189190) (lf 1466419) (lf 119311441666201) (lf 1753174)) (node (lf 47830836387863) (lf 32439015923739) (lf 127558852821158) (lf 47830836387863)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 208914457788476) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 113813011087502) (lf 3539279) (lf 15637749897))) (node (node (lf 11476885643) (lf 133603213598867) (lf 6241869901) (lf 100066027552796)) (node (lf 972878684850651272) (lf 4094124061) (lf 1630362445917470762) (lf 972878684850651272)) (node (lf 10738720910) (lf 58829174317131) (lf 3244303) (lf 10738720910)) (node (lf 129204227498123) (lf 12470512451469814947858) (lf 3514795) (lf 129204227498123))) (node (node (lf 113810124955787) (lf 12685058197) (lf 778319) (lf 102266795671606)) (node (lf 87421711769747) (lf 1548473) (lf 202317388120144) (lf 87421711769747)) (node (lf 12081004712) (lf 129207314768011) (lf 3244331) (lf 12081004712)) (node (lf 11879686315) (lf 14832804051) (lf 3408241) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 97318524477583) (lf 14497276102) (lf 3408255)) (node (lf 14161240211) (lf 3825541145) (lf 133606435250403) (lf 133055537627226)) (node (lf 8043618171440365453450) (lf 12027736550504451858438) (lf 16443408564) (lf 8043618171440365453450)) (node (lf 1035927981531652230) (lf 44535523106831) (lf 3178821) (lf 1035927981531652230))) (node (node (lf 2885804043) (lf 63225878470707) (lf 51133398212635) (lf 1982578)) (node (lf 47832446984211) (lf 11584834533905444192282) (lf 127008761233574) (lf 47832446984211)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 3187075) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 663631) (lf 3424599) (lf 58827831877675))) (node (node (lf 95118293049483) (lf 1482805) (lf 6241869901) (lf 126454307012636)) (node (lf 32437673631771) (lf 12685107373) (lf 129758144512202) (lf 32437673631771)) (node (lf 2214846489) (lf 58829174300683) (lf 3440927) (lf 2214846489)) (node (lf 129205167022219) (lf 133605361377491) (lf 3342691) (lf 129205167022219))) (node (node (lf 113811198697607) (lf 1499191) (lf 6376087583) (lf 126456051843126)) (node (lf 102814874558611) (lf 1515697) (lf 1666395641519816786) (lf 102814874558611)) (node (lf 56628540203047) (lf 1053962173398212746) (lf 3457327) (lf 56628540203047)) (node (lf 12685025453) (lf 16443449557) (lf 3359091) (lf 12685025453)))) (node (node (node (lf 13355786375) (lf 96768768655502) (lf 5973401673) (lf 3539327)) (node (lf 99516339626131) (lf 12416639145) (lf 1892455) (lf 99516339626131)) (node (lf 51129505521691) (lf 118210990497927) (lf 206715971502136) (lf 51129505521691)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 3162439) (lf 3825606697))) (node (node (lf 5033517067) (lf 102816619602099) (lf 12765570287405265141786) (lf 102264782405656)) (node (lf 1253401) (lf 846779546229620890) (lf 860233) (lf 1253401)) (node (lf 17044242358287) (lf 15638077641) (lf 3326211) (lf 17044242358287)) (node (lf 10994520702001000833034) (lf 1728595) (lf 3473755) (lf 10994520702001000833034))) (node (node (lf 1171471) (lf 93091568025198314593337364) (lf 761885) (lf 113260301500446)) (node (lf 50031738724379) (lf 12684992669) (lf 893035) (lf 50031738724379)) (node (lf 10805829789) (lf 129206509478091) (lf 3244321) (lf 10805829789)) (node (lf 1053944578930204810) (lf 981902380739747986) (lf 3506535) (lf 1053944578930204810))) (node (node (lf 927837190347636870) (lf 11437260579666835947542) (lf 6241853473) (lf 119859250413626)) (node (lf 120409073885339) (lf 178126521466952) (lf 133605898215603) (lf 120409073885339)) (node (lf 96218610196615) (lf 5436448781) (lf 3309875) (lf 96218610196615)) (node (lf 15906349229) (lf 16443416725) (lf 3375481) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 26941189349391) (lf 12617996333166656897046) (lf 3219847)) (node (lf 3422773267) (lf 12349530290) (lf 1585318751787155488) (lf 119860592590926)) (node (lf 120409073901723) (lf 1630279) (lf 2007157) (lf 120409073901723)) (node (lf 127005875364007) (lf 14832771277) (lf 3309881) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 11879702701) (lf 729161) (lf 1490998)) (node (lf 17044108140563) (lf 1531963) (lf 128108608643271) (lf 17044108140563)) (node (lf 103914386186389) (lf 963883583378350214) (lf 208914994790492) (lf 103914386186389)) (node (lf 11879653513) (lf 936862535504150670) (lf 3359055) (lf 11879653513))) (node (node (lf 10403045515) (lf 102816619585683) (lf 120410617757850) (lf 128653061865496)) (node (lf 828750302635262088) (lf 1548349) (lf 1925227) (lf 828750302635262088)) (node (lf 88521357615247) (lf 8560262142083443769480) (lf 3547567) (lf 88521357615247)) (node (lf 129204361732267) (lf 50033618214931) (lf 3440993) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 12685090997) (lf 121510666272924) (lf 133051511095326)) (node (lf 50031738740763) (lf 4228309039) (lf 15906472108) (lf 50031738740763)) (node (lf 1417385) (lf 129207314800843) (lf 3326245) (lf 1417385)) (node (lf 7315267629) (lf 6241853525) (lf 3506539) (lf 7315267629)))) (node (node (node (lf 1543626759) (lf 11142112670088899641358) (lf 118761685926086) (lf 3473789)) (node (lf 12013707411) (lf 3825655861) (lf 194620672491619) (lf 119861129461846)) (node (lf 8043492070650799079562) (lf 47834057990151) (lf 958549) (lf 8043492070650799079562)) (node (lf 1035927981531660455) (lf 15906480269) (lf 3522875) (lf 1035927981531660455))) (node (node (lf 1138699) (lf 32439284441139) (lf 119311374647496) (lf 1785946)) (node (lf 47832447000599) (lf 11584834534455804051498) (lf 1044962122311188646) (lf 47832447000599)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 778303) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 1712209) (lf 3162451) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 837769598330101906) (lf 761947) (lf 102265050841116)) (node (lf 972878685320454280) (lf 4094074909) (lf 1630362445917274154) (lf 972878685320454280)) (node (lf 10671571086) (lf 58829979623499) (lf 3244315) (lf 10671571086)) (node (lf 102816082649227) (lf 120410953392339) (lf 3539297) (lf 102816082649227))) (node (node (lf 113811198697611) (lf 16443220149) (lf 778271) (lf 113261912113206)) (node (lf 87421711769739) (lf 1548465) (lf 202317388120112) (lf 87421711769739)) (node (lf 1368103) (lf 981897982156300426) (lf 3309867) (lf 1368103)) (node (lf 12684992683) (lf 16443416787) (lf 3457393) (lf 12684992683)))) (node (node (node (lf 4765048839) (lf 96218744414351) (lf 14430126278) (lf 3441023)) (node (lf 14161436819) (lf 11511025036863824265240) (lf 15705358563) (lf 128658296356966)) (node (lf 8043618172539877081226) (lf 118211393167559) (lf 7852597337) (lf 8043618172539877081226)) (node (lf 1384489) (lf 43435743043599) (lf 3195205) (lf 1384489))) (node (node (lf 5033287691) (lf 63225610002451) (lf 12765570287955625001034) (lf 85772107743256)) (node (lf 30238650327047) (lf 103916399648939) (lf 1908841) (lf 30238650327047)) (node (lf 1302559) (lf 15638012103) (lf 3195139) (lf 1302559)) (node (lf 32438747488267) (lf 663629) (lf 3490135) (lf 32438747488267))) (node (node (lf 112710479093899) (lf 3825639475) (lf 6241869853) (lf 95668115193886)) (node (lf 50029859676187) (lf 12685107357) (lf 129758144512170) (lf 50029859676187)) (node (lf 2214830105) (lf 58829979607051) (lf 3473695) (lf 2214830105)) (node (lf 837765199746654346) (lf 120410953375891) (lf 3359079) (lf 837765199746654346))) (node (node (lf 113811198828687) (lf 34638441930803) (lf 6376054815) (lf 128655075131446)) (node (lf 120407060603027) (lf 1515681) (lf 1666395641519816754) (lf 120407060603027)) (node (lf 56628540137479) (lf 5436448843) (lf 3506479) (lf 56628540137479)) (node (lf 11879686285) (lf 14564368533) (lf 3391859) (lf 11879686285)))) (node (node (node (lf 11208351879) (lf 96218677297294) (lf 729175) (lf 1245208)) (node (lf 99516339658901) (lf 12416639129) (lf 1612345848116297798) (lf 99516339658901)) (node (lf 51131384569883) (lf 127008023109831) (lf 206715971371064) (lf 51131384569883)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 3211591) (lf 11879653543))) (node (node (lf 9597722763) (lf 100617462112403) (lf 120410684874907) (lf 113259898847256)) (node (lf 119307817394325) (lf 103366643826858) (lf 860201) (lf 119307817394325)) (node (lf 86441664369572614550798358) (lf 14027399305) (lf 3350935) (lf 86441664369572614550798358)) (node (lf 10994736874783114616842) (lf 50033618231379) (lf 3490139) (lf 10994736874783114616842))) (node (node (lf 25840603750411) (lf 12416622771) (lf 121510733455517) (lf 117658348077086)) (node (lf 32437673615379) (lf 851282596235411612) (lf 7315742765) (lf 32437673615379)) (node (lf 10805829785) (lf 113813212455051) (lf 3178789) (lf 10805829785)) (node (lf 3288703019) (lf 1089988771796639890) (lf 3539303) (lf 3288703019))) (node (node (lf 927837191354310794) (lf 11437260579666835849238) (lf 6241787937) (lf 126456320278586)) (node (lf 102815008776339) (lf 1679561) (lf 134156727894226) (lf 102815008776339)) (node (lf 127005338443943) (lf 14027432139) (lf 3424565) (lf 127005338443943)) (node (lf 15906218125) (lf 1761367) (lf 3424633) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 25841409253391) (lf 12617996333166656798742) (lf 3375485)) (node (lf 5570256915) (lf 12349530278) (lf 1585317652275527712) (lf 126457662455886)) (node (lf 120409073868947) (lf 47834058006599) (lf 958579) (lf 120409073868947)) (node (lf 127005338427527) (lf 15906513101) (lf 3359035) (lf 127005338427527))) (node (node (lf 110511187370119) (lf 11879702697) (lf 729113) (lf 1523770)) (node (lf 17044108140551) (lf 33539064487963) (lf 127008828350631) (lf 17044108140551)) (node (lf 121506572230805) (lf 1035941177416278150) (lf 208914994790460) (lf 121506572230805)) (node (lf 15637815465) (lf 114363102478478) (lf 3457359) (lf 15637815465))) (node (node (lf 11476787339) (lf 133603213631667) (lf 1810525) (lf 133051108442136)) (node (lf 972865490711117960) (lf 4094124085) (lf 59930564976683) (lf 972865490711117960)) (node (lf 10738720922) (lf 1663051) (lf 3383707) (lf 10738720922)) (node (lf 102815948431499) (lf 63227757748243) (lf 3473761) (lf 102815948431499))) (node (node (lf 9961593105863866925062) (lf 12416622741) (lf 778331) (lf 100067235512366)) (node (lf 50031738707987) (lf 4228309023) (lf 7315726417) (lf 50031738707987)) (node (lf 1482921) (lf 120410416439435) (lf 3211559) (lf 1482921)) (node (lf 7315365933) (lf 7852433429) (lf 3285391) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 11142112669538808283150) (lf 118761685926086) (lf 3359103)) (node (lf 14161191059) (lf 3825655849) (lf 194621209362531) (lf 126458467762266)) (node (lf 8043618172539944263826) (lf 56630151012359) (lf 958517) (lf 8043618172539944263826)) (node (lf 1035923583082487942) (lf 1695823) (lf 3350935) (lf 1035923583082487942))) (node (node (lf 1006739467) (lf 63225878454323) (lf 119311240331416) (lf 1884262)) (node (lf 30238650327059) (lf 11584834534455804051482) (lf 1044962122311188646) (lf 30238650327059)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 25636356158) (lf 8117414157133615939724)) (node (lf 1400875) (lf 5436465229) (lf 3342675) (lf 1400875))) (node (node (lf 13624500363) (lf 1089971177462849682) (lf 6241869853) (lf 113260167282716)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 1630361895557480490) (lf 7969822190145161560200)) (node (lf 1318945) (lf 58829979639883) (lf 3490077) (lf 1318945)) (node (lf 129205167055019) (lf 133605092925651) (lf 3162467) (lf 129205167055019))) (node (node (lf 96217938911367) (lf 16443154581) (lf 6376087639) (lf 117659958689846)) (node (lf 102815008792731) (lf 1548449) (lf 202317387923504) (lf 102815008792731)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 3326251) (lf 30239724216359)) (node (lf 11611234445) (lf 14295916693) (lf 3482023) (lf 11611234445)))) (node (node (node (lf 9597689991) (lf 96768768688294) (lf 1777753) (lf 3473791)) (node (lf 1220629) (lf 12416639157) (lf 16242229475) (lf 133056342933606)) (node (lf 1286173) (lf 127007486189767) (lf 7852597305) (lf 1286173)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 3293509) (lf 3825541159))) (node (node (lf 2885902347) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 86871619387416)) (node (lf 47830836371463) (lf 103916399583387) (lf 860263) (lf 47830836371463)) (node (lf 18144022454287) (lf 13490512009) (lf 3227907) (lf 18144022454287)) (node (lf 58827831894059) (lf 663625) (lf 3359067) (lf 58827831894059))) (node (node (lf 112711552966797) (lf 4094107701) (lf 761941) (lf 100066161770526)) (node (lf 50029725442067) (lf 103916399599773) (lf 129758144315562) (lf 50029725442067)) (node (lf 1297054836638056472) (lf 12175256455500821782538) (lf 3490079) (lf 1297054836638056472)) (node (lf 1053944579064430763) (lf 133605092909203) (lf 3424615) (lf 1053944579064430763))) (node (node (lf 783713206178758790) (lf 31339772796951) (lf 6375989279) (lf 113262180548666)) (node (lf 102814874558603) (lf 1450145) (lf 1666395641519685682) (lf 102814874558603)) (node (lf 10847144907794660253702) (lf 6241755211) (lf 3522863) (lf 10847144907794660253702)) (node (lf 15906250925) (lf 16443482325) (lf 3424627) (lf 15906250925)))) (node (node (node (lf 13355835527) (lf 1450033) (lf 5973401625) (lf 1277980)) (node (lf 117108525703317) (lf 101717107875993) (lf 1612345848116297766) (lf 117108525703317)) (node (lf 85837127663781805736280084) (lf 118211393151111) (lf 206715166064696) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 3342663) (lf 12416524455))) (node (node (lf 10403029131) (lf 133602945179827) (lf 120960977617098) (lf 117657945423896)) (node (lf 119307280490633) (lf 103366643826842) (lf 15638249672) (lf 119307280490633)) (node (lf 86441664369572614550798350) (lf 15638143177) (lf 3449251) (lf 86441664369572614550798350)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 3318163) (lf 10994736881380184383498))) (node (node (lf 43432789794827) (lf 12685058227) (lf 121510733389981) (lf 119857371365406)) (node (lf 50029859659795) (lf 4228341815) (lf 893005) (lf 50029859659795)) (node (lf 10805813401) (lf 129207314784459) (lf 3227941) (lf 10805813401)) (node (lf 4094009387) (lf 1089990970819895442) (lf 3359083) (lf 4094009387))) (node (node (lf 927837191354310790) (lf 11437260579116744491030) (lf 1585318752055656528) (lf 128655343566906)) (node (lf 120407194820755) (lf 1745097) (lf 134156727894194) (lf 120407194820755)) (node (lf 100616656707719) (lf 14832738507) (lf 3424567) (lf 100616656707719)) (node (lf 8707709976289488486540) (lf 48934106587159) (lf 3449251) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204363) (lf 11142112670088899674150) (lf 12617996332616565440534) (lf 3391869)) (node (lf 5570453523) (lf 12282380454) (lf 1859683) (lf 128656685744206)) (node (lf 120409073868939) (lf 43435608825863) (lf 7852679221) (lf 120409073868939)) (node (lf 127005875298439) (lf 15906611405) (lf 3391803) (lf 127005875298439))) (node (node (lf 110512261243017) (lf 97318457409704) (lf 119311441764505) (lf 1687630)) (node (lf 30238650343447) (lf 33539064422427) (lf 127558852821190) (lf 30238650343447)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 208914994659388) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 114363102445710) (lf 3490127) (lf 15637881001))) (node (node (lf 13624270987) (lf 133602945163411) (lf 6241869909) (lf 86871887822876)) (node (lf 972878685320454292) (lf 4094124077) (lf 1630362445917470794) (lf 972878685320454292)) (node (lf 87971601793166) (lf 50033081294923) (lf 3260685) (lf 87971601793166)) (node (lf 129205167038635) (lf 12470404365078758055954) (lf 3490145) (lf 129205167038635))) (node (node (lf 96217938911371) (lf 16443187381) (lf 778327) (lf 119858445107246)) (node (lf 85232590957988797898440714) (lf 4228243487) (lf 7315726385) (lf 85232590957988797898440714)) (node (lf 1482925) (lf 129206509461643) (lf 3326247) (lf 1482925)) (node (lf 90673421238059478307651596) (lf 14564368595) (lf 3375473) (lf 90673421238059478307651596)))) (node (node (node (lf 4764852231) (lf 97318524510375) (lf 14497276114) (lf 3383707)) (node (lf 12013756563) (lf 3825655833) (lf 194621209395299) (lf 128657491050586)) (node (lf 8043618172539944263818) (lf 12027664488512367419398) (lf 16443654356) (lf 8043618172539944263818)) (node (lf 1035927981128999046) (lf 44535523139599) (lf 3547567) (lf 1035927981128999046))) (node (node (lf 1812062219) (lf 32439284424723) (lf 1794139) (lf 1917034)) (node (lf 47830836371475) (lf 11584834534455803985946) (lf 127558852591782) (lf 47830836371475)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 3162371) (lf 8117414155484147122316)) (node (lf 32438747504683) (lf 5436465225) (lf 3359063) (lf 32438747504683))) (node (node (lf 1207006483456303114) (lf 1089973376486105234) (lf 6241869909) (lf 119857237147676)) (node (lf 1269787) (lf 12685107381) (lf 129207851638955) (lf 1269787)) (node (lf 2214846493) (lf 50033081278475) (lf 3359007) (lf 2214846493)) (node (lf 129204361715851) (lf 133605361361107) (lf 3309923) (lf 129204361715851))) (node (node (lf 113810124955783) (lf 9002857885867424759956) (lf 6376087631) (lf 119858981978166)) (node (lf 120407194837147) (lf 12416589985) (lf 1990771) (lf 120407194837147)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 3375405) (lf 30239724199943)) (node (lf 15906218155) (lf 14832836821) (lf 3506545) (lf 15906218155)))) (node (node (node (lf 11208302727) (lf 96768768688270) (lf 5973401685) (lf 3506559)) (node (lf 86321931657363) (lf 101717107974297) (lf 16242262243) (lf 86321931657363)) (node (lf 33537319477275) (lf 127008023060679) (lf 206715971502168) (lf 33537319477275)) (node (lf 7046766631) (lf 100948774286038799349235726) (lf 3342661) (lf 7046766631))) (node (node (lf 5033385995) (lf 11289920815357093109778) (lf 12765570287955624935450) (lf 100065759117336)) (node (lf 47832447049751) (lf 102816351084699) (lf 7047274569) (lf 47832447049751)) (node (lf 18144022421519) (lf 14564335817) (lf 3293443) (lf 18144022421519)) (node (lf 58827831861259) (lf 14027423944) (lf 3391835) (lf 58827831861259))) (node (node (lf 112161729912970) (lf 7852204085) (lf 761933) (lf 102265185058846)) (node (lf 50029725442059) (lf 12685058205) (lf 129207784521898) (lf 50029725442059)) (node (lf 88521357631641) (lf 12175328519691929477130) (lf 3522847) (lf 88521357631641)) (node (lf 1053937981860438154) (lf 133605361344659) (lf 3457383) (lf 1053937981860438154))) (node (node (lf 927828394254614662) (lf 11437260579666835947558) (lf 6241853521) (lf 117660227125306)) (node (lf 120407060603019) (lf 103366442483872) (lf 1666395090623021106) (lf 120407060603019)) (node (lf 100617059377319) (lf 6241787981) (lf 3162419) (lf 100617059377319)) (node (lf 12684992653) (lf 14832803989) (lf 3252619) (lf 12684992653)))) (node (node (node (lf 13356032135) (lf 3288719405) (lf 5973401625) (lf 1294366)) (node (lf 954862087250813074) (lf 12416622745) (lf 1612345848116068390) (lf 954862087250813074)) (node (lf 85837127663781805736280076) (lf 127007486173319) (lf 7852630109) (lf 85837127663781805736280076)) (node (lf 11342766217) (lf 113813078204559) (lf 3162443) (lf 11342766217))) (node (node (lf 11476770955) (lf 102816485367955) (lf 120960977617050) (lf 119856968712216)) (node (lf 119309428007061) (lf 103366643761306) (lf 15638249640) (lf 119309428007061)) (node (lf 86441664369572614550765582) (lf 14564270217) (lf 3482023) (lf 86441664369572614550765582)) (node (lf 102816082665643) (lf 63227623530515) (lf 3375457) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 12148170901) (lf 121510666338508) (lf 126454441230366)) (node (lf 32437673615371) (lf 4228341807) (lf 892973) (lf 32437673615371)) (node (lf 434221) (lf 120410282221707) (lf 3260709) (lf 434221)) (node (lf 7315234859) (lf 6241820755) (lf 3391851) (lf 7315234859))) (node (node (lf 1543675923) (lf 101717107957927) (lf 1585318752055656480) (lf 133053390143546)) (node (lf 102815008776331) (lf 1745101) (lf 134156727763122) (lf 102815008776331)) (node (lf 127005875314855) (lf 15906480331) (lf 3522871) (lf 127005875314855)) (node (lf 1433647) (lf 12617996333166656897094) (lf 3506553) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec434bc4690729 0x1a6e19b83008d33 0x1a761d4832f0749 0x153a34fc60f0ba5) (w 0x1094320454f8c1e 0x1d2351c4b50d43 0x74400446a5808a 0x1aa6212861a8d4f)) (q (w 0x10b2355c5fd0bf5 0x124425346ad866e 0x1ac61ea80088d5f 0x170a359c4290601) (w 0x120c2fdc5fb0bfa 0x1ade25a85168d6b 0x1ae634680e30cf5 0x14b235dc54f0b7d))) (q (q (w 0x15542a086bd8c2e 0x183429646bf827e 0x1b062fc85458a8a 0x1832361c60f0b7d) (w 0x14b4362c5bf0c1e 0x1612364c4830d8f 0x1b2e2df85858c1e 0x12842ebc53f0bad)) (q (w 0x1b3e36086b68d9b 0x1302368c3630879 0x68426046d38672 0x1b5e1bd869a8dab) (w 0x183c2f346d9874e 0xa0a36ec60d0db7 0x1a7419346df848e 0x150c2ab46e18752)))) (q (q (q (w 0x1b8e0e6821a8aaf 0xa0a372c171040d 0x91415d46e7848a 0x1b06360851a8dd3) (w 0x154e2b885ed0aa5 0x63a375c303074d 0x1bb610b821b0336 0xea2377c0e30279)) (q (w 0x6d410446d98db2 0x1bce0c284ae8de3 0x15da37ac2490011 0xfc427d45778c02) (w 0x144237bc3cd081e 0xb14292426784ce 0x12ec27546f98a1a 0xcdc20846fb8442))) (q (q (w 0x1b6c2e946fd865e 0x136425a849f09d2 0x85c02384d48ba7 0x1bfe17981488db7) (w 0x5a236bc3e70dad 0x18242e04701853e 0x1cc0a347038c0e 0x1c1e03380088e0b)) (q (w 0x1692384c5c90b8d 0x169a2d2c6150bda 0x15ce2b985a78b92 0x120229ec53d0af9) (w 0xb7432b457d8d76 0x3cc07b80088d77 0x1c3607a80088e17 0x183c2da470f81e2))))) (q (q (q (q (w 0x1622388c5bf0b6b 0x18242c347138a82 0x1c4e38985ba8b0f 0x165a38ac5b50c09) (w 0x1c5e2b182f90a76 0x14b238cc31b0741 0xa8438046138c26 0x1ace21386b28e03)) (q (w 0x15c238dc3d10815 0x1a4004471d8a7e 0x43c003810c8e3f 0x3f40808008821b) (w 0x1c8611482ac821f 0x15442d8c5fd0b61 0x16be30785ae8e47 0x1852392c53d0aa1))) (q (q (w 0x15c629685710bda 0x150c2ba47278416 0x1ca620d866c8aeb 0x181a395c5af0b7d) (w 0x15042aa472d8c12 0x15042e384808aab 0x1cbe11181688a83 0x5a2398c59105f1)) (q (w 0x14ec2b147338542 0x19c0a3453b82c2 0x1cd607d81448ac7 0x52a397c2250e5d) (w 0x72c00447378206 0x1cee1e9840e8e73 0x1cf607f80fb0011 0x1cfe07f80670295)))) (q (q (q (w 0x52a3a0c1cd09a9 0xd94004474380e6 0x1d1e02480088e8b 0x223a4c0fd0289) (w 0x183c2d1474b81fa 0xe6c3a6c5bf0b47 0x16de30485b68e9f 0x1d23a8c4910a01)) (q (w 0x1d4e1d383a1008e 0x12ba3aac3650879 0x12d424f47578306 0x1d6e24486608eb3) (w 0x97c050475d8cc6 0x185e2e486168ebf 0x1d8616782390575 0x17aa3b1c2430505))) (q (q (w 0xe14271453f8a7e 0xbf417f83b68bd7 0x177630785dc8ecb 0xaba3b3c31f074d) (w 0x9323b4c2c9036a 0x1dae15d82bf011e 0xdba2fac5fd0be9 0xe9c1d4837b86f6)) (q (w 0x17c630785f08edb 0x1032307c1570289 0xdf41b643cb8796 0x1cc3b7c43f0886) (w 0x1dce18e80208ee3 0x1a323bac4650c55 0x187a3bbc66f02e2 0x17c42f3477988d6)))))) (q (q (q (q (q (w 0x12162fd84848ef7 0x14722fdc06f0e3d 0xeac1d3477d8bf2 0x1e060f481688eff) (w 0xaf416081eb03ad 0x1e16300852e8f07 0x1e1e0b080010ab6 0x17ca3c4c4250a35)) (q (w 0x6d410645f38c12 0x1e3603580088f17 0x1d63a5804300e9 0x23a5c33f0051) (w 0x17a2297c5310a5e 0x141427a45318e5a 0x8640f481d88bd3 0x974126478f8436))) (q (q (w 0x150e2a1858a8f23 0x1e222c5c5050a4d 0x10942428789851e 0x1e4e0b884a0890b) (w 0x5223cac5850c09 0x1164291479780de 0x12402584d68f33 0x1e761b183a88f37)) (q (w 0x1e7e022804709ad 0x86a3d0c4b50a39 0x1dca3d1c16b035a 0x223b9c19b0346) (w 0x11a431347a580da 0x4141e984428f4f 0x1036359840c8f53 0x17823d5c105087d)))) (q (q (q (w 0x7c410b45e18bda 0x66c10b41eb83d6 0x177e30485de83e3 0xaaa2f6c25d0495) (w 0x18042d547ad8a86 0x1cc31045ab8b22 0x167e300859e8f5f 0x13f23d8c4d90a51)) (q (w 0x1bc0a547b38a22 0xc9619883248f6b 0x223dbc413081e 0xf4422147b98122) (w 0x1ef626c84ec8f77 0xa0a2eac5fd0ba9 0xc6c1d447bf849e 0x85c02481468f83))) (q (q (w 0x1f1600f84128f87 0x103c3e3c3ef0601 0xe923e4c3830dfa 0x1b5c20847cb80e6) (w 0x1f3618e84128daf 0x223e7c3e90601 0x107c28d47d1808a 0x1f562f084ca8fa7)) (q (w 0x6323ebc0730751 0xa1c3ecc283033a 0x43c285908fb7 0x8bc3c3459185f2) (w 0x9ac28847858456 0x1f76122828684d7 0x5823efc2d1057d 0xbfc23147178e2e))))) (q (q (q (q (w 0x1a40a4446188c2 0x17be2e485ee88c7 0x10423f0c3d1081d 0xfd427d47e38d66) (w 0x1f9e1e7843f0fcb 0x10c3f4c01b0011 0x1fb61b183a08fd7 0x10fa3f7c3f10a21)) (q (w 0x12523f8c44306fa 0x8ec14147f3894a 0x1fd628286c08477 0x18423fbc6c708fd) (w 0x14b421987f98b6e 0xd1c1a785908ff7 0xce419784ae8ffb 0x10f4025836c8fff))) (q (q (w 0x1c9409f4801887e 0x40c15e472584f2 0x201626c84c69007 0x201e07182e10275) (w 0xeee1e183bb0b21 0x10941e1c6b50a39 0xc6c20946b5896a 0x202e22584369013)) (q (w 0x1d4a0f8c1f10435 0xe92406c3a70036 0x11fa407c04b0086 0x171a408c4350e22) (w 0x91427e45c78bde 0x12dc1da84e88bdf 0x205607781469027 0x120a40bc3b109d1)))) (q (q (q (w 0x109423f4819875e 0x14b430b85b29037 0x18442964617880a 0x207e0f781d2903b) (w 0xa12410c4590fed 0x1fda14ec17d053a 0x182430848238896 0x148c303c52d0c0e)) (q (w 0x165e2cb82f88c13 0x1992308c6050a49 0x7bc26b482585ca 0x1b0c23e482789c6) (w 0x17242d9460d8c1a 0x2dc17286168b67 0x1b0e2a186188c2f 0x15fa414c52d0562))) (q (q (w 0x9e430c857f8b1e 0x2ac147858f8a5a 0xe9400e83a09057 0x20be16482ac905b) (w 0x171e27485c708f9 0xa0a418c57f04f9 0x2dc09d483384ce 0x1b7636e852c906b)) (q (w 0x20de2e185b10805 0x148a41cc2990501 0x12c2298c4e90a62 0x1b54258483b863e) (w 0x38c15846d5894e 0x20f607184368563 0x11f241fc03306ad 0xbe2420c4050e56))))))) (q (q (q (q (q (q (w 0xd7421e45958b2a 0x2116238852c9087 0x1442423c48709f5 0x212627d850104c2) (w 0xbe2306c60d0a59 0x1d3c24145ab8b56 0x16ee2e485ba8e9f 0x14b2425c1070885)) (q (w 0x2dc13c46c38d86 0x1344026836a909b 0x1b0c156484f89a6 0x194e41286528d87) (w 0x112c42286c50901 0x14b43fc84348d8b 0x209616982bc8ff3 0xc2434c484581da))) (q (q (w 0x21460b5849c8d33 0x214e0a280430291 0xe6a2d2c5a50a59 0x22c3af48558606) (w 0x201e23888068ebf 0x20d2405c4651015 0xb94392483585ca 0x208e23288228e4b)) (q (w 0x2042420c4671081 0x11ac362481188ca 0x14de29b80008d8b 0x229cc5390001) (w 0x14d400045338a66 0x14d62ad81608003 0x5822adc55d02c1 0x15840b0455d8abe)))) (q (q (q (w 0x79e2b781e682c3 0xbe212cc57b04b1 0x186429642f98b26 0x14b630a852c8abf) (w 0x153212cc5fd04b1 0x18042e6454d8b92 0x15be30085988ac3 0xbe2299c6030a65)) (q (w 0x17dc00042f98c06 0x156e2fb855a8003 0x15722a3c5e50a8d 0x16f429b455d8bca) (w 0x15ee2de85948a6f 0x15b22b3c58d0acd 0x163429c456d8b1a 0x163623988348a73))) (q (q (w 0x185a2c9c2df0ed1 0x364417459588e6 0x16f619687168b33 0x1f6a2e4c04903ad) (w 0x2443c145cd800a 0x1b7427645e5800e 0x15e629b85788bef 0x14022fec3e90fc9)) (q (w 0xdba300c4fd07d6 0x180e1d383a1008e 0x2230ac5e10a59 0xc142c8461781fe) (w 0x61c00446198616 0x1f962db881c8ed3 0x2012417c3b9108d 0x14e42e84835890e))))) (q (q (q (q (w 0x215e02281d6908f 0x12ba42cc3b909fd 0x14088485b82d6 0x17de26c85f68223) (w 0x3f420983210011 0x217e1dc843e90bb 0x104a430c403019e 0x155409d48638642)) (q (w 0x7bc27148658d7a 0x209e41384d090cf 0x1baa434c0ab0805 0x5a2375c40500b2) (w 0x137438b486b85ae 0x1b74274471789be 0x21be26c84e890db 0x103a413c363104d))) (q (q (w 0x114c21a48718772 0x24c2e6487381a6 0x33c11482bc8b9b 0x21de00e841290eb) (w 0xf2243cc59b0621 0xd343fd43c98b56 0xc4600783108b57 0x16723fdc3b10c19)) (q (w 0x1364291459d8a72 0x21f624584f290f7 0xc461cc83110729 0x134243fc4911091) (w 0xc5c25748818922 0x22162e7848a9107 0x20fe1cd883f0729 0x11fa443c3030821)))) (q (q (q (w 0x21ea381c5270e06 0xda4220487b8a0a 0x222e3af80c89113 0x223625883330951) (w 0x213a41bc83708fd 0x213e248888106fa 0xafa447c3210821 0xafa3c8c2c10f22)) (q (w 0x224e0e8889181ea 0x2256220809107b5 0x179244bc08f0505 0x71c15f45e58126) (w 0x1374274489985a2 0x227618b84109137 0xa021b6c36d0881 0x116c180489f848a))) (q (q (w 0xe1c433445d88ba 0x6ea433c4d109ae 0x167c39848a18ad2 0x150435e483f907e) (w 0x228e02c81468a83 0x12a4253801f0311 0xa1412d824e914b 0x22a60c388a7850e)) (q (w 0x2156208805910a9 0x22ae22a841708f9 0x1a6e1f783830d35 0x10fa44ac8950879) (w 0x17d427848ad81e6 0x12cc25348af8c26 0x22ce02180089163 0x5fc45ac23902d1)))))) (q (q (q (q (q (w 0xec426c85c6916f 0x21ae16c886a8b8f 0xaf245cc3830601 0xec443748bb848a) (w 0x22f6049800890df 0x104245fc3e70da1 0xfac36848c1863a 0x107443443eb87ea)) (q (w 0x21a622e844087eb 0x135c461c0450749 0xfbc45f48c586ce 0x4c2cd830e917f) (w 0x4fa009c49d05f2 0x41c00442f9816e 0xd141d2459b820a 0x232600d8188918f))) (q (q (w 0x10fa465c37d0f8d 0xd9c1d248cd811e 0x23461ea840e919f 0x234e17d82ff0855) (w 0xb02301c3130c05 0xdf43e748d58492 0x77400088a08f9f 0x42a480649143)) (q (w 0x6dc26640b5816a 0x22b61eb88ac91af 0x104246cc3e707b9 0x24440448db8636) (w 0x129c19e86d491bb 0x4ac0fb805691bf 0xf0420141f78252 0x238e1e083fe91c3)))) (q (q (q (w 0xaba472c6f50579 0xb3c0b448e78a86 0x1c0e22c870291d3 0x23ae0b28167044d) (w 0x13cc1df82730469 0x17442bb848b09e2 0x8d638b853b0a6a 0x9ce286850b0e2d)) (q (w 0x8d21c0c38100ad 0xb2c16484bb0972 0x146c28b86b7059a 0x1414293887b0a46) (w 0x170439685bf0be2 0x147211ac5c30d56 0x10d2148c4bb0522 0x124436a42cb81b2))) (q (q (w 0x8640c28492859b 0xe7c22143bf839a 0x1d3a1cfc3d30826 0x103c20984150606) (w 0x734160457788d2 0x1d3e21288228be3 0x14a2476c49109ad 0x10ec1d448ef8592)) (q (w 0x1b6221dc7cd063a 0xc74478c41107ce 0x37c29c48f38f9a 0x1acc20748f581b6) (w 0x374070853691ef 0xafc12e82c091f3 0x23ee07c82be84bb 0x22c247ec3d51011))))) (q (q (q (q (w 0xf9c27d48ff890e 0x73415f490187e2 0x241624889009207 0xea2483c0fd0295) (w 0x13bc3f9490980d6 0x1104048843c9217 0x243e0bd84a8921b 0xaea488c073074d)) (q (w 0xdfc1b549138482 0xaf21b5c4d709a6 0x144c29149158492 0x246600e8410922f) (w 0x852417c82f1009 0xb44474491b82f6 0xafc04782ba91d3 0x34c238813c923b))) (q (q (w 0x164c3ca87b0923f 0x5ac25845938592 0x248e03880089243 0x22e2492c8d90821) (w 0x22e6221844107d2 0x140427d82610495 0x1f5c1bd83a6924f 0x1f5e0f7816886f7)) (q (w 0x149236bc6d7074d 0xf4428044db89b6 0x13ec13085009253 0x92c280426187a2) (w 0x1e42130c3d104c2 0x60c142492b8396 0xcbe19788b8925b 0xe9418d804d0dd9)))) (q (q (q (w 0x6840c4492f874e 0x104a498c4a70962 0x211c24748f191e2 0x1f341f38410908f) (w 0x121c2664933863a 0x135c40f84d0926b 0x24de2fd87a6903f 0x128249cc33d095d)) (q (w 0xcbc1d244a18606 0xc5c180432f8752 0x24f618d89309277 0x1de43ba87490bf5) (w 0x1de40a484690c4e 0x5940ce87be927f 0x1dd23dfc8a7031a 0x1dd24a0c779021e))) (q (q (w 0xeda21dc9410876 0x17cc27a49418706 0x25162ba82069287 0x20224a3c23104ed) (w 0x1b5e18d87c10dae 0x25261f384090db1 0x52a4a5c31b095d 0x104221dc7790876)) (q (w 0x1e9a199c33d0666 0x74192443b8876 0x138a192c413081e 0x6c453494d83f2) (w 0x1054443494f8f7e 0x6c00e84b0910f 0x254e282851892a3 0x10ea25ec3330979)))))))) (q (q (q (q (q (q (q (w 0x1dd249bc779126e 0x24fc0a18937073e 0xe7e3bc843b0f4e 0x10ee17d86fd0c05) (w 0xe7e233839f0c51 0x212c1ed83e90881 0x6bc0d987868c07 0x1dd61f483da8dfb)) (q (w 0xb7411582c50555 0x1e9e03787668ef3 0x149249bc3151271 0xdfc26b493989b2) (w 0x18c30f493f89a6 0xec431349558c4e 0x15c62b8820c92af 0x256617382e30ca9))) (q (q (w 0x188a4adc0630d7d 0x2dc201495d85c6 0x2586171862092bf 0x19324b1c0ed0289) (w 0x259633a865901a2 0x1c924b3c45908fd 0xec41cc4725816e 0x134c4a682be92d3)) (q (w 0x1eb42af494d927e 0x6e429b856a8f5b 0x25b608182c092d7 0x19524b7c06d0291) (w 0x1fac10a46bb8d76 0xb9431147eb842e 0xb8433449718c3e 0x19c3d2497385ca)))) (q (q (q (w 0x194e4ac865292eb 0x18824acc95d0c41 0x6fc0b4495d92de 0x25e639c82be92ef) (w 0x240e280ff057d 0x189439a895d02d2 0x25ee31182e305ba 0x1faa35dc9730d75)) (q (w 0x6fc4b9c2bf123a 0x1aec4bfc16912fb 0xba4179897b0ca6 0xa6c14f82a105e2) (w 0x13f430082668d77 0x260607d814a92f7 0x1e5c4c1c0730319 0x6c4c149858292))) (q (q (w 0x261e04984429307 0xa2191c88d0645 0x12442544989866a 0x98e13182ba9317) (w 0x3124c6c3e907b1 0x7ac15f498f804a 0x26460b481eb837e 0x189212dc25b04c5)) (q (w 0x3ec312426381fe 0xc92131c2630012 0x6fc310499390c6 0x1f6c46e8078932b) (w 0x2404782870426 0x188416f8624932f 0x266e14a81689333 0x5224cbc9970dfd))))) (q (q (q (q (w 0x265e4cb821705de 0x14ac4cec9570905 0x265e4cb8998933f 0xc96192818300f1) (w 0x67419288091305 0x2440478287132e 0x109431943258012 0x260e212863e8c67)) (q (w 0xc9619280430dfd 0x5124cbc2df0c41 0x862192c32505e6 0xbbc16f862100da) (w 0x2662177c3250c4a 0xc94177814900da 0xbbc0c0899885df 0xb7431142ef864a))) (q (q (w 0xbbe1778625064b 0x266629d85d10919 0x5121cac34d0729 0x25d40a449a181d2) (w 0x24924d1c2ef0e6a 0x268a4d2c7c5003e 0xadc10d49a385e6 0x1b40a549a7850e)) (q (w 0xf4c3b889069353 0x72c08189a90012 0x14142424771839a 0x744928992890b) (w 0x3fc081800900de 0x264e08182be920f 0x26ae33382e30cdd 0x193a4cdc2991335)))) (q (q (q (w 0x1a224d6c44b08b2 0x141431849af8a0a 0xf743ee89589363 0x268c209841107ce) (w 0x52400d801d0e6a 0xbbc17981450206 0x2407f81449367 0xbbc17989b30e6a)) (q (w 0x26ce184866a85df 0x20da4dac4890ce1 0x11c3dd48378a56 0x25be4b78958936f) (w 0x25c24dcc2e50c3d 0x1cf40a3496f92de 0x1cd44ba89589377 0x25be4b789711376))) (q (q (w 0x49c095838900ad 0xdae0e6836a9377 0x198242cc50310b1 0x61410c49bd89b2) (w 0x7e40fa897c937f 0x9541bb85bc92fb 0x148c27481e10332 0x11022dec4eb0a4a)) (q (w 0x13424e0c36901ee 0xaf24e1c4d3009a 0xec424049c58092 0x86402281d8938f) (w 0x272625a84ea83b3 0x10da4e5c34d0cb9 0x136443649cd869a 0x273e19e84c090db)))))) (q (q (q (q (q (w 0x6d426449d1834e 0x2756225865c93a7 0xcf619e83310d5d 0x14b24ebc3630749) (w 0x31a366c4890d9a 0x109431e49d98d76 0x179c27449db8836 0x277e048840e93bb)) (q (w 0x276a4f0c2e10c3d 0x19c45e49a39346 0x52c4d4840f0506 0x278e0228214917b) (w 0x1faa4f2c4250c69 0x19c024814905ea 0xa1404881810012 0x268c4ed88bd081e))) (q (q (w 0xc9417089e5082a 0x1e245ec2df0c42 0x2242fd80430036 0x27640a28149050a) (w 0x1aec20a866502b6 0x52404587068bf7 0xa0c0c0815b13b2 0x1aec20a8623050a)) (q (w 0xb7c16e88bd0bf6 0x7c4c442dd93c2 0x1996035892e8bf7 0x86236dc1cf0db5) (w 0x68410c470793c6 0x1cf40a548bd834a 0xbec1b7869c925f 0x111421f89ac86df)))) (q (q (q (w 0x1c7401c82089347 0x112c2cf852d06ae 0x1b1c455847d0e62 0xc1436e84ed09ba) (w 0x11a42d283990736 0x17ec06540398762 0xec4335459f8822 0x4c401e80568b4b)) (q (w 0x1041c045fb8256 0xe06238883c8083 0x238236ec47312bd 0x11c4439483d88da) (w 0x11c623886ee90e7 0x22a217cc47305f1 0xc33246ef800a 0x171e23485c68ccb))) (q (q (w 0x1ee03d800300f9 0x11c203ec46707e9 0x11b447143f585c2 0xbe617282f888db) (w 0x271a238c46912d1 0x1c49548a988d2 0x1fee23487fa9157 0xdea2d5c46f0b55)) (q (w 0x18043d9437b80e6 0xc00281088f67 0x26407489ba8213 0x10fa04cc00705ae) (w 0x122424e48e1888a 0x446001811091c7 0x1eda495c363065d 0xbbc14180090126))))) (q (q (q (q (w 0x25a616c899a92bf 0xa1a381c52b0e05 0x136426449bb848e 0x27661b78326938f) (w 0x18824f1c04d0dc1 0x1d1c3f549e5842e 0xa0c142808f0302 0x1243f5474785de)) (q (w 0x12a444684c093cf 0x27ae036861e93d3 0x70c24b82470012 0xa1c14c89e91336) (w 0x85419282e1050a 0x271a4f6c2190e0e 0x27aa4f7c5f90bba 0x8644dd800905c2))) (q (q (w 0x14724f5c3250e0e 0x1d7433084b513de 0xa2416e82e10cbe 0x5140a6899e8ebb) (w 0xb74151824f011e 0x1c241438325052a 0xb7425a851d0bfe 0x1cc3168289064a)) (q (w 0x8644f681c30eba 0x266c4f58215035a 0x17fe1928285064a 0x5123aec7a50291) (w 0x3ac0a347a5912e 0x1f0e03387c2912f 0x17fc0c087a50012 0x5224cfc9e1064a)))) (q (q (q (w 0x9ca459c1451166 0xa4416485290972 0x1904328851d0a36 0x1cb435587a105ba) (w 0x26b423e85c10b86 0x22cc0a280fd01d2 0x14ac4cf82890d76 0x17fc0c1818105ba)) (q (w 0x255a074c9e1064a 0x17fc0c18177130a 0x3a64f080e9064a 0x11fc07e844d0c55) (w 0x242ec87090e86 0x85c181804d093e 0x12d403989110f96 0x18b41d886270c3a))) (q (q (w 0x6040b582dd0a56 0x53419285ff0306 0xa461d580e902b2 0x8ea28dc0490295) (w 0x8ee0e181691336 0x3f40bb832706de 0x146c004814b0e8e 0x6040c18073042e)) (q (w 0xdea193c3250bfe 0x52c07e83270476 0x1cc10b851b0012 0xc942ff818102ee) (w 0x8ee003895e81fb 0x16fc34f87590c59 0x189a193c52b0906 0xb74193862d0612))))))) (q (q (q (q (q (q (w 0x5ac192818301fa 0xa44074814d0bfe 0x60411d862901d3 0x3f419285ff0306) (w 0xc943a3814a81fb 0x24074862900ce 0xc942ff818101fa 0xb7c31082e10c3e)) (q (w 0x134402681d281d3 0x63414240fd89a6 0xa140c080088477 0x134c49f84e28523) (w 0xb7e25a869485bb 0x1b82170c3230961 0x110a191c00306ce 0x522193c49709f2))) (q (q (w 0xbc417a82850422 0x27844cb80e9064a 0xc961a684cc81d3 0x2228dc04300ed) (w 0x3a4312451d81e2 0x1d842e482bc8a57 0x187a2e4c2cf02ce 0x9144bd45ff85ce)) (q (w 0x1ecc0bf84928d77 0x227e122889f0e8f 0x12d4279877b09d5 0xb94337477b8912) (w 0x12c08549118cba 0x14624afc91d057e 0x261c15e4985896a 0x7c1d34987820a)))) (q (q (q (w 0x267e07c8440932f 0xae2425c3691095 0x1f1a15cc2d301e2 0x278620784130662) (w 0x27ae2498321095d 0x244f6c01b0509 0xb740fa84d293df 0x23861dc88e093e3)) (q (w 0x22de14188b70509 0x149a303c6070b15 0x181442cc43510b2 0x27ce35e85450b76) (w 0x1faa4fac2251235 0xc2432c49f7820a 0x27ee0e689f493f3 0x1eea4fec23104f1))) (q (q (w 0x19aa4ffc049009a 0x18b2500c68502e2 0x193a501c62302e2 0x281609e83f501a2) (w 0x19a2503c1b50c5d 0x1c1a504c0e905c6 0x18f2505c009031e 0x186a31ec0b7014e)) (q (w 0x3a44a34a0d82a6 0x18dc054866c928f 0x109423e46378c7a 0x19b64a2855e8c7b) (w 0xf443f889e1087d 0x283e074852c928b 0x1b0a508c0b704f5 0x71c37446c381d2))))) (q (q (q (q (w 0x52c17989ec9427 0x6c37f4a15828a 0x9f237fc283050e 0xe2c2714a17845e) (w 0x65412b81609433 0x143e1f8850e9437 0x1bc433981710d25 0x13644e94a1d8416)) (q (w 0xb440e286e8943f 0x288e049840e9443 0x862512c16b13d1 0x1e941484a2782f2) (w 0x11542bd42918f86 0xece1d9889a9453 0x115622b84550b2d 0x135a44dc3770af5))) (q (q (w 0x1aec3734a2b86d2 0x20662118818945b 0xa12514c4571451 0x173c2464a2f830e) (w 0x141428689989463 0x20ee0c2883a9333 0x27a2008c01102e9 0x11f2519c4a9117a)) (q (w 0xa2c29d4917922e 0x224c004453b851a 0x231e02c88c6946b 0x28de3cf81cf042d) (w 0x132251cc2c305ed 0x1ac10b4a3b8bc2 0x28fe4a882e0947b 0x862520c53908a9)))) (q (q (q (w 0x20b2521c9ed0302 0xbd44b94a4586c6 0x37c2974a4785da 0x136451d8a0e9493) (w 0x239e473855e9497 0x2936280860107b1 0x131629484c5086d 0x216639685b710b1)) (q (w 0x582399c2d90e65 0x2cc2974a4f9452 0x2c196859094a3 0xde401683e500fe) (w 0x4ec23f84810a4e 0x181408f811d027a 0x16142a685550e12 0x34422c82ad0b12))) (q (q (w 0xb623580e90592 0xb2a03fc0e90a89 0x25041d2411d889a 0x5b413b411f8d3a) (w 0x8bc414432d851a 0x9f21bcc0e901b6 0x1e1a1f2c20d0272 0xb1c1f2816f02da)) (q (w 0xde441482ab01be 0x150c2bf85750ef2 0x29221bcc0e90abe 0x153629a846b81b6) (w 0x14dc2e88a1b10f9 0x16260568a508b0b 0x6cc0b7816d0f09 0x108c23e487d835e)))))) (q (q (q (q (q (w 0x3a40da87ac9283 0x29263cb80088f5b 0x294629a85610915 0x584245850709e5) (w 0x16c29b45078b9e 0x18dc32d4a5380be 0x112c07188588cb7 0x295603088f490b3)) (q (w 0xb8252bc97b0505 0x1241974a598922 0x216252dc4d70f3e 0x1c8607480e30e42) (w 0x21660f481f509a9 0xe8a52ec1b50555 0x177c2664a5f868a 0xfd2530c489103a))) (q (q (w 0x5dc14243f580c6 0x231e46384ca94c7 0x312532c04710b1 0xf042f44a678676) (w 0x8de2bc823694d3 0x39a2bcc1cb1121 0x832073c0010a96 0x8622a5c13f0aa6)) (q (w 0x734310455380e2 0x29ae10c86209123 0x26fa041c083046d 0x2dc311423780e2) (w 0x29b6225862a937f 0x1352537c2150c41 0x7ac3104a7189c2 0x29d60e38a7094e7)))) (q (q (q (w 0xbe253bc0710435 0x106c23f4a7980b2 0x29f622c861c94f7 0x1cbc3104a7b94f6) (w 0x2a0602f88f894ff 0x1882541c2410c61 0x2ac31a4a858e72 0x186a543c3fb0c6e)) (q (w 0x208c3154a89883a 0x16ec1fe84349517 0x1c9e0b8872687fb 0x1fdc35e83fd10c9) (w 0x2a361fc875e87fb 0x42a547c13d0c3d 0x1084398410b8086 0xff607183fc9523))) (q (q (w 0x11fa549c0e310c9 0x8a43614a9594da 0x2a660bf8284952f 0x1a2e34580b70cdd) (w 0x2a6e00180050225 0x115254ec19f0509 0x4cc4aa4a9f91ea 0x2a8e11e82829543)) (q (w 0x8c43614297852e 0x2a964aa82088d87 0x25023b4c0fb0ed1 0xfdc0624941875e) (w 0x90415e4aa787de 0x2aae0c881aa9553 0x1a3a556c4d90d0d 0x2a740654aaf8896))))) (q (q (q (q (w 0xaec114827c953b 0xef61de85909563 0x238a158c1b50561 0xbe430f4ab382e2) (w 0x1b0620d86c0956b 0x15f6226857d123d 0x12a248fca070c49 0x1872503c1a50336)) (q (w 0x6244f44ab7829e 0x2a3e2ab8a8e9573 0x187a55dc8210c39 0x222c1414abd956e) (w 0x19d403186569117 0x15f62be862a957f 0x1872399c29f0e65 0x12244e9457d8afa))) (q (q (w 0x16ec53683809583 0xfd431a4ac38c56 0x2b1631d863f0c72 0x18ea563c1510c35) (w 0xfd43154ac9884a 0xfd62e585570c4a 0x11fa562c4251589 0x283430e4acb8d52)) (q (w 0x23b40f78880941b 0x2b36212863883df 0x187a567c4590c99 0xec45644ac7958e) (w 0x1fda564c47f0902 0x29b43064ad1935a 0x2b564ed895715a7 0x8d632782350d21)))) (q (q (q (w 0x49c09683f7013d 0x17c06d8a408d23 0x1afc43283b500b6 0x2b662ff86c695af) (w 0x184c43285b110c1 0x16c437548618152 0x2a4375c6130d7e 0x1824272851695b7)) (q (w 0x1baa272c6130d56 0x2182375c6c90756 0x10740a887f7088a 0x2b764ad868290c3) (w 0x284a56fc4911459 0x17fc4304ae185a2 0x5444118adc90c3 0x218437580a9083a))) (q (q (w 0x2a420e81510bfe 0x110c27c88668153 0x1bdc43f46eb8882 0x1eda430c3d10922) (w 0x2b761428413003e 0x25544ab85770c4d 0xec4364457787a2 0x15dc34089db15c7)) (q (w 0x2a40a880b90bfe 0xfae1f582668aef 0x91c00487c9101d 0x218411d83eb09fe) (w 0xd8c36887cd0f76 0x1bdc424423b87a2 0x2024430c49307d7 0x135211dc3d10476))))))))) (q (q (q (q (q (q (q (q (w 0x244ff880f0bd6 0xd8c3dd87cd0dbe 0xa64404886107a2 0x18a41e8823b02c6) (w 0x8ee05481ff0aee 0x255c31383f50905 0x15de5368aca87eb 0x218614284a50825)) (q (w 0x172c2ab8ac507e9 0x8ec0a880b90aee 0x1894158862e87eb 0x2a542e585430c56) (w 0x8a4158c151084a 0x201e403862a958b 0x1e7c35684f90815 0xd9c3a983a90eca))) (q (q (w 0x2b9646f84108817 0x2b9e404831b09f2 0x24cc20886ad074d 0x2b9c0c6831d13da) (w 0x7fc3148283050a 0x2ba61fa80a90172 0x295a575c0e30c55 0x124c11d85ff158a)) (q (w 0x1f6c00d88f2958b 0x295e1438a570922 0xfcc20a813115a1 0x7ec180840f13c2) (w 0x135c26a831309f2 0xd9c0e4840b14e2 0x29c652b82470012 0x16d450284330cf1)))) (q (q (q (w 0x11fc2e585bf0aae 0xd6422f81f7135a 0x16440f8415068a 0xee427c8411013e) (w 0xc7454d893311e6 0x5a453880030f9a 0x54405c8a57048e 0xf34216841083ef)) (q (w 0x10ec56288090636 0xbcc14a80b903ee 0x2ba4054862905d2 0x7fc2ff823b07ea) (w 0x3f427c840e83ef 0x10ee3b285eb085a 0x138c499c2ff0859 0x1a9427c84d5081e))) (q (q (w 0xc4c21d88cf118a 0x5f400483670816 0x7fc1418285048e 0xa640b183f50172) (w 0xc4e054862903ee 0xfd60b287471071 0x8a42ff823b0561 0x7de0fb831307ea)) (q (w 0x914570899b0505 0x61c35884128477 0x5a451087dd094a 0x172431487b30926) (w 0x227a158c2450476 0x8ec2e482b10532 0x2a40ff81f7048a 0x1164068859283ef))))) (q (q (q (q (w 0x8ee3638a9481a3 0x2b92158c7f50d11 0x2b5c33a43138636 0x1b4c1d3440b8762) (w 0x11fc20584828877 0x2902205c5ff15b2 0x1b1c4ce44a5876a 0x164e2ff842502a2)) (q (w 0x1ab4216880d126d 0x202418d841107ce 0x18a405c81ff0b26 0xd409e45938152) (w 0x157c2aa8575041a 0x1fd2344c05b0d7a 0x37c142867f0512 0x16c344813d02d6))) (q (q (w 0x28c0528555094a 0x102c35e86c90fee 0x1efa051c1510bfe 0x296453894f132e) (w 0x142e688cd0fb5 0xeac222823b014a 0x54405186c90fee 0x7fc2c985ff03ee)) (q (w 0x229c00f87be8147 0x105420784110b9a 0x7fc31485930146 0x2b02051c1f70152) (w 0x18bc318862509b2 0x8ee11c85c8814b 0xc8444789d10959 0x90c13f81c50012)))) (q (q (q (w 0x22205c2bd057e 0x8e43b082cf138a 0x12b644c8168894b 0x135c3f9892510c1) (w 0x74425681070096 0xa140c380090472 0x22da11cc2830486 0x83406781ad0fbe)) (q (w 0x120c2e58575151e 0x5ac2ff895512ae 0x125c2054593850a 0x155c09e80cf1132) (w 0x18c1d884830b96 0xa5417481690562 0x17fc31485930512 0x54405481f70146))) (q (q (w 0x257c15c83dc8563 0xe843f6827f099e 0x10b435682e9126e 0x104424b83e70472) (w 0x18a418d83131012 0x7dc05480b90562 0x26c435b40a98146 0x2e62a285f90c5a)) (q (w 0x2a60fb85ff0152 0xa64158c163116d 0x102e35382dc8573 0x17fc05482b90171) (w 0x135a051c0a303ee 0x109405140a983a2 0x7de2a2877c8147 0x18c55f80e30d05)))))) (q (q (q (q (q (w 0xae62ff813f0276 0x103c20983310859 0x173625a81f68b27 0x187a344c31b0db1) (w 0x147c4ee40a38146 0x12d436787fb0a8a 0xb1c4cc46a78762 0x287c37d87b10a46)) (q (w 0x17042ee853f0e5a 0x136423f85bf0b8a 0x170610f81608a47 0x1af438484e508f9) (w 0x284c24986ba89cb 0x1ac6051861a8d5b 0x18bc31280d10c39 0x1ade0fa822681a3))) (q (q (w 0x1aee0ae886b05ed 0x15f214bc29702d1 0x1adc35d895712aa 0xd9c1b485ff03fe) (w 0x244e1829703de 0x15f651786df0922 0x111453680f70259 0x14431786250a46)) (q (w 0x34424c815d05b2 0x1b7c55181690012 0x346358857d145e 0xa5c0fc81f505ed) (w 0x1b7c24880091386 0x121c5124523945e 0x15f60da8a4b0cda 0x18bc31286bb043a)))) (q (q (q (w 0x53429185ff156e 0x34654c86b101a2 0x8a4312802d0c39 0x8b426c8506805b) (w 0x160c149815f0df2 0x145c25c84bb1452 0x13942fc86050be6 0x14143fa8545103a)) (q (w 0x25520afc6390c8a 0x1c74536820b06c6 0x1414507816b09ca 0x18c43128859050a) (w 0x8742ff81ff044e 0x57454c886b05ee 0x28c24c80d102be 0x1392116c2710bfe))) (q (q (w 0x17fc30e89b108b2 0x8b6068822d09cb 0x874312857d0c5d 0x21ac0ae8a9905ee) (w 0x1264068815f1532 0x8b413885ff0146 0x18a2068c0d109ca 0x97c064415f8836)) (q (w 0x288c18b824f0052 0xa4445422d8822 0x5fc2cf831702ba 0x103c1428411079a) (w 0x106c30d8629111e 0x93e06880a3082a 0x18a4141888f0459 0x2a6420a861b0836))))) (q (q (q (q (w 0x34605180d1049e 0xa1400f80930f7d 0x8b61418411081e 0x104c142831d0319) (w 0xd8c561424f95ba 0x21640b44507868a 0xa0c435823d05ee 0x87c26f81e68a47)) (q (w 0x157402781af058e 0xa4c01585810a8e 0x148c0c9829d0012 0x143431383b30a0e) (w 0x1af436786a70a7e 0x12d40fb8a0f0a8a 0x9c436f862d0c4a 0x57408a80a30bfe))) (q (q (w 0x57a027c0d10d62 0x7a44f884f9049e 0xa0c43582f7044e 0x105454e815d03fe) (w 0x344358815d009e 0x17fc55e8aba809f 0x7c0c641e7809e 0x18a40c6c411050a)) (q (w 0x222a127c4150836 0x103c14283cd033e 0x79c20a824f02be 0x34435881ff009e) (w 0x89c0f489f0809f 0x2a820f3c86b05ee 0x1142f5820d119e 0x3f40b581ad03a6)))) (q (q (q (w 0x79c0b1828505ba 0x125435884e502ba 0x13c2ff855f0aea 0x57a07ec1ff01a2) (w 0x13c07e8415045a 0x2722027c0d103fe 0x179c07ec62f09b2 0x8740f3c62d0a8a)) (q (w 0x5a416c82f7045b 0x93e0ae8283047a 0xa4e31287ad0c5d 0x179c272c21d01f9) (w 0xb0c14945078a8a 0xfd4114850705ee 0x17fc0ae824f0c5a 0x93e358804f01a2))) (q (q (w 0x93c55e802d0505 0x296052862c805b 0x1a5434985051271 0x20742ef80a4849f) (w 0xb4068804f0bfe 0xa6c30d402d8c3e 0x5a2016c0a3005a 0x1364304404f9442)) (q (w 0x172402780088147 0x13e1228adf07ea 0x2960e280f50fbd 0x3460bf81a50951) (w 0x89c0f4870d0fbd 0x3440ff82d305ee 0x57417b8a35092e 0x34614d876305a6))))))) (q (q (q (q (q (q (w 0x1fdc20d82390c51 0x242568107135a 0x1d8c02780d1094a 0x1ac414d8a2f03fe) (w 0x18a211cc5ff005a 0x2a544aa841b0626 0x1f7c0678107027a 0x15540b48009038a)) (q (w 0x125c2a286bd0b7e 0x1d8c02782390476 0x1ac414d8a2f03fe 0xb415885ff005a) (w 0x2e2027c6b10536 0x219c44a415f82be 0x1b9a11cc2ff06ba 0x71c113423b8536))) (q (q (w 0x57417b429393e2 0x10540c642b185a6 0x63614d815f0172 0xa760b1829d0815) (w 0x125414d8763031a 0x13c11d818c87eb 0x7fc2ff802d0d62 0xa6c11682b0831b)) (q (w 0xb4027823b07ea 0x8b635881ff0bfe 0x67c44583ed0191 0x2e420a8285081e) (w 0xa6c0c6822d02be 0xb4358804f0476 0x1d8c14e404f8bfe 0xa6c51780d0831b)))) (q (q (q (w 0x3f40c6829281a3 0x179c06884950c5a 0x2af4158821d0a8a 0x13c11d829b0bfe) (w 0x187c0ff802d0d62 0x26b44ed87f6805b 0x1d1438f83a4809f 0x3f622c863281a3)) (q (w 0x16fc5068abb1596 0xe9c4ab418d8a8a 0x14ac56a422d8756 0xa4e295818c8477) (w 0xa7650689db1575 0x260c08e87130b31 0xfd635480b8823b 0x5140a480eb13dd))) (q (q (w 0x102e01686df02b2 0x52c0b4804b03dd 0x61c0bf80090f3e 0x1b7c1418285047a) (w 0x233a0f7c02d0922 0x1d9400484a580d2 0x12b656e85930f9a 0x141e2058a0d1575)) (q (w 0x1f841dc82290239 0x2b344ed84ad0506 0x7bc28384150c66 0x476205802d0dbe) (w 0xeac4ab87a701a1 0x2834016804f0d92 0x1a3c0678944809f 0xb242cc82ad14ba))))) (q (q (q (q (w 0xa0c11486250c3a 0x255c24185cb0a86 0x1b7c027828315ce 0x13e08e840b141a) (w 0x260c2bb86cb0b31 0x276c14187e10452 0x13c20a8633159a 0xb2a027c40b141a)) (q (w 0x18cc4c185990e26 0xf444d686251576 0xa0c42482290772 0x13c14e84930dee) (w 0x14ac2058a0d023a 0x89c5328146809f 0x21ac00482f701d6 0x228c10640d182b2))) (q (q (w 0x18bc00481b501d6 0x5ac296871d0c4a 0x2684068849713d2 0xb437781ff02b2) (w 0xfd40c6804f1532 0x27ba027c52b009e 0x5140a480430f4a 0xb4027815b01a3)) (q (w 0x5644d08008809f 0x25a4348411d805a 0xa5407581470076 0x6360ac89a10536) (w 0xbbc208841515a5 0x3bc00e89570476 0x4743cb81450292 0xa6c0168159031a)))) (q (q (q (w 0x4044a2411d809e 0xa6c08e8292831b 0x1a40a5404f809e 0x7be0fd8a18823b) (w 0x2a1a0abc1571341 0x3a415641fb84e2 0x8ee07482ae844f 0x1662149c0e90555)) (q (w 0x3a4378429d81d2 0xab623783948557 0x206204cc1670131 0x11cc39242af88d2) (w 0xbbe17187268597 0x28721cac0e91051 0x11d44ad43f581d2 0x11ce07488e68817))) (q (q (w 0x282a131c0e904c5 0x119c53d447582c6 0xf9617383e488cf 0x1c82256c5ff151d) (w 0x56c0a4446588ca 0x148e0ac88148a0f 0x284204cc1590131 0x3a44fe454785ca)) (q (w 0xcb6171832c8abb 0x2132234c4691281 0x11bc4e642e585ca 0x15f60748a5c88df) (w 0x522205c2e70815 0x160639a8145120e 0x52a2c1c2f30dcd 0xaf415f82430fa2)))))) (q (q (q (q (q (w 0xb402782ed142a 0xfa417f836c8b33 0x18c21b6c76f07b6 0x8d440883db8782) (w 0x18a44ed8abb08fe 0x160c067815b029a 0x13c2cc8103135a 0x18a22c1c02d02b2)) (q (w 0x40c0a243db87b6 0x52407f89ee8b33 0x13c0168735028a 0xf6c40845c98b06) (w 0x26b411a8145019e 0x28344ed8a951576 0x16642e4829b12c6 0xf6e016804f0b06))) (q (q (w 0x51407d86ff0011 0xf6c122899b1442 0x13c01685830b92 0x11417682be87b7) (w 0xa0c12189ed0012 0x269449745838296 0x90c2c181430206 0xb417982850506)) (q (w 0x24922c1c3db009e 0x16022e4c877003a 0xb41ed804f0b06 0x1ab43b482bc87b7) (w 0xa0c4cd82d11442 0x13c1ed82450fba 0x228c155402d805a 0x7a40eb404f819e)))) (q (q (q (w 0xf6e4ab860c83d3 0x18722c0c9f90cbd 0xb4c47d458388a6 0x7e60fc82dc8b97) (w 0x27a22f9c2250c41 0x106c33b45ff8306 0x7dc3fa82de8c1b 0x93e164824e85bf)) (q (w 0x192c20d85050e05 0x3a447486770cfe 0x214414046398586 0x27242f382290d3e) (w 0x122425a84d90ef6 0x19fc33e867b0a0a 0x93c328464b81d2 0x1c5c2de424f8cf6))) (q (q (w 0x19de1e8843c8b7b 0xa4a33fc29914c5 0x85234ac2c3035a 0x2b6c30d41d983b2) (w 0xeac4ab86290c3e 0x1674187469f8d92 0xc0c0b58758861f 0x186c14d8411050a)) (q (w 0x184c2ea8425082a 0x1c44237459d81d2 0x1ab606c844d1152 0x291a358c02d0c41) (w 0xbd41798a430e72 0xbc414a897e8d6f 0xaea35dc2e90532 0x89445a8281041e))))) (q (q (q (q (w 0x1d8c35b42818446 0x23a2140c28105ee 0x1ac435d828114c6 0xb7432581e68503) (w 0x88c10e8285041e 0x79e24a82810d62 0x1ac40f38aa30e5d 0x1a84351849c83cf)) (q (w 0x83e30986c90baa 0x18a4295841b0171 0x93c0ae86408c97 0x192c05c84250b3a) (w 0xa04074881d0e5a 0x288c20a80b8849f 0x290c1278a370012 0x192c31280e9092a))) (q (q (w 0xa0435881e705ee 0x57434f424f8506 0x18940748abb02b2 0x1676314841b029a) (w 0x85a325c2810c49 0x255c03583a5009a 0x174c55746a38756 0xc0c27c8a370c5a)) (q (w 0x1054208840f0fc2 0x3a40a686c90a82 0x1c1c2ce816b0c96 0x24351828105ee) (w 0x79c1278a43048e 0x18e20f3c2830d62 0x57e33f815f10d6 0x57c148886b1579)))) (q (q (q (w 0x79c17582ed0cfe 0x1b7c004415f8d62 0x14ac52186c90d46 0xbac0af86290836) (w 0x93e358828103ce 0x1c1c141c17710d5 0x93c55e86df0012 0x290c176815f0522)) (q (w 0x57e35881e705d6 0xa0431280e90171 0x10542cf86a88173 0xa1433f82ed0172) (w 0x2e635881e702be 0x26da127c2810a55 0xa464ff82170fd6 0x167c31f86c50c69))) (q (q (w 0x93c3648415084a 0x5dc35182ed01a2 0x290c00482910e0e 0xbac0af80b90dbe) (w 0xa1205cc6b103ce 0x34405c8abd0506 0x2e60f382ed0d62 0x2e605c892d0d61)) (q (w 0xa2431280e905bd 0x2e4140829b13b6 0x3a43488aba81a3 0x189456387eb03de) (w 0x266c24981c10db6 0x1c1c3e1827f12f6 0xbcc17882950012 0x57e14d89db05d2)))))))) (q (q (q (q (q (q (q (w 0x2440a28ac70d3d 0xa24360850309fe 0xa6c4ed862905e6 0xa0429582470172) (w 0xa0435880d102be 0x12d44a940d18172 0x1a842fc864502bf 0x14ac16f8545084a)) (q (w 0x2e414d82890502 0x1a8c563820e82ef 0x5ac13f897b090e 0x1ac400487070f86) (w 0x2e414d82f305e2 0x164a0f3c24f02ee 0x234412384ff07e2 0x3440bb81e707aa))) (q (q (w 0x1b22068c0b90536 0x5de0748ac713b6 0x5dc20884150d91 0x255c0368ac7003a) (w 0x86431280e900e2 0x34435882f10302 0x34605c829b0502 0x266c0e189bb092d)) (q (w 0x17fc1788183042a 0x2e414c86b101a2 0x218c4ed83c282ef 0x255c3ab84f90966) (w 0x1c400e8287158e 0xa240bb800900da 0x125c10c87070536 0x60c10a899b0386)))) (q (q (q (w 0x1ac406885ff05e2 0x1f7205cc0b90532 0x1f6a068c2450fb2 0x7d42f541778486) (w 0x1ac10b84d5074a 0x24320c1c1cf06ce 0x219c48641e786c6 0x3dc43441f586c6)) (q (w 0x90e0a7861e841f 0x18a2123c363103d 0x93e20a841b081e 0x30a140c1cf1455) (w 0x230a141c0c70e96 0x5dc0044285809a 0x73c4f88a3682ef 0x23c0488500850f))) (q (q (w 0xa562fe845e8523 0x104214cc3c50779 0x142e4429b803e 0xbae10d862085d3) (w 0xd9e00381070c05 0x221dec35f0879 0xef440043c38e92 0xfc61dc85e8877b)) (q (w 0x219a0fdc1fb0cb5 0x164e2fe88490f9e 0x18ea2cec0ef0289 0x1cd4004441f883e) (w 0x174e08088888b93 0x1bb22f5c93b0e35 0x217c2f445ff8396 0x18e63cf81468c07))))) (q (q (q (q (w 0x1512322c38509a1 0x1ec4347464b873e 0x19642d586608cb7 0x38c21a467f8cba) (w 0xe7c3f2469f873e 0x11bc15387b08d47 0x17842dd86050996 0x3a450786bd0a8a)) (q (w 0x27ca354c39f09b2 0x1ac61cf80e9152e 0x117a35bc9190011 0x15c217ec2fb05fa) (w 0xa522b8c39f02e2 0xa564278491070e 0x1ac2354c34d0d51 0x16aa358c2c901b2))) (q (q (w 0x141a35dc0e910e2 0xec431e864310aa 0x1af438485a70d76 0x6ea31ec39f01d2) (w 0x15b41ca814100c6 0xf242cb80870102 0x10841a78347058e 0x38c1c0869f08ca)) (q (w 0x1aa433087fb08d2 0x16dc38486270c7a 0x207435e85570a86 0x3a427783fb0abe) (w 0x21b2040c445073e 0xec43fd80a30a26 0x2043154087873e 0xd1e0b987588103)))) (q (q (q (w 0x10d406781590289 0x20742db840f0772 0xd1a1a7c39f01d2 0x11a421087fd061a) (w 0x197c32c86550d4e 0x10d421980e5069e 0x2e420783b90d3e 0x20742db8461088a)) (q (w 0x184c2ea86bd0e12 0xe7c0748081052a 0x18ec0a88ac88103 0x18aa072c39f0cb2) (w 0xc0c47f40818102 0x14fc15684c710de 0x181430585a30bba 0xd343d884d90762))) (q (q (w 0x1ec438a846e861b 0x1fe1cf807e868f 0xf6a1a7c58708c9 0xec43414381873e) (w 0x1054074838087b7 0x1f8a040c4450102 0x206c32143198632 0xe7c35e85ab0e12)) (q (w 0xe7c4c187f68703 0x131e04b80c488cb 0x24d22c3c3b10cb1 0x914419460b836a) (w 0x140c41742458bde 0x207405185ab0bbe 0xfa44f0463d869a 0x20431243e985fe)))))) (q (q (q (q (q (w 0x1f7414d80d08c87 0xa6e1cf863c81a3 0x18f632688730cb1 0x2392353c24112ed) (w 0x1a9c15e46a98af2 0x1bd43c146a7857e 0xf2621083c88d77 0x14720c3c1870fb9)) (q (w 0x1b0637488bb0092 0x258a362c0ed0c1d 0x245c43746c782b2 0x177438485e70c0a) (w 0xe7c1d884d90bc6 0x15e428e86a88bc7 0x15e619086f28a3b 0x1a1e3438aad0991))) (q (q (w 0x1aa619081850961 0x1b2e1cf83b10735 0x15ce36585730411 0xa6a36dc70f0d75) (w 0x19d433e86211412 0x2401581b88537 0x1aa42e883d50ada 0x12340ee85fd1092)) (q (w 0x178c40284cb090e 0x19f41a684d9061a 0x126427784450cea 0x13e443b402b83fe) (w 0x69c17b8121057a 0x12bc2608225117a 0x147419081850d52 0xa6a015c02b05a6)))) (q (q (q (w 0x6e61cf8621005a 0xa6e1cf86150d0d 0x104c4aa83030ae5 0x10b415082b1043a) (w 0x13e414d840f07de 0xafc0d682bd090e 0xc36329862105a6 0x10d41f2816f11f1)) (q (w 0x16dc29e871d0b9e 0x2074309852d091a 0xe7c32c866b0536 0x5340ae83808537) (w 0xa8450382b087df 0xafc01f89150d22 0x1c3c15e82410db6 0xee414d83ef05a6))) (q (q (w 0x111418685fd1092 0xafc0d6849909de 0x188438782bd0452 0xb4c36086c70ca6) (w 0x1b6c15f81c502d2 0xb4c38782bd0482 0xc36053861a8537 0xbf4015829b0371)) (q (w 0xa6e23084450102 0x33c20983b90ff1 0xfbe1cf84450642 0xfbc15e84f90da9) (w 0x6e40c3865305a6 0xc8420984450102 0xac0dc86c705fa 0x1114040846105fa))))) (q (q (q (q (w 0x6b44b9402b8536 0x121c26084c9044a 0x14740c286a913d6 0x26ac043418785a6) (w 0x178c0c38667005a 0x19e434784d905fa 0x204222802b0d06 0x21ba015c39f08c2)) (q (w 0x10cc2dc802d8a7e 0x19f433d834d096a 0x61e1cf84450cea 0xac20dcc0ed1351) (w 0x5341c0429b8542 0x1cbc14d869101ca 0x33c15e86a70482 0x15142db85bf086a))) (q (q (w 0x124c5168971103a 0x19aa072c39f05a6 0x19ca1c0ca0107ca 0x16ac03186930ae2) (w 0xaf40d682290702 0x1c7421a80cf057e 0x184c29685b70a7a 0x25c433f8621103a)) (q (w 0xb4c36380e5048a 0x11140c3845f0712 0xf541dc84610102 0xac24985fd1092) (w 0x17bc48840e5873e 0x14c44c185030d8a 0x12d404383b10b8e 0x19e4347868d09b2)))) (q (q (q (w 0x20422280e50d06 0xae015849308c2 0x2061c3837d0e81 0xac04083e908bd) (w 0x6406140818c86 0x13fc209842d04ce 0x1c3c21a83b9081e 0xaf40678121024a)) (q (w 0xe7c1f482d3088a 0xa6c10e8aa481cb 0x13e40b4840f085a 0x164c53a84d5035a) (w 0xdf41c383e90d8e 0x16dc38e80e50482 0x194c310881d0a5a 0xfa422f839f0d8e))) (q (q (w 0x1184321802b05fa 0x5f414b40e58102 0x5dc06887dd085a 0xdf453a84d503a2) (w 0xbf41f4845f070e 0x204072802b052a 0x184a015c62b0c86 0x2b429c4081873e)) (q (w 0x39632585be81a3 0x1982090c39f0ff1 0x1e542c541259396 0xe7c09d4177844e) (w 0x4fe1cf813e8277 0x120a0bec39f07fd 0xe7c23f4187873e 0x4f61cf813c8483))))))) (q (q (q (q (q (q (w 0x10da0a0c39f0281 0xe7c21a4245873e 0xa5e1cf8432852b 0x11f21c0c39f0901) (w 0xe7c20243e9873e 0xffe1cf840687df 0x10e2201c39f0805 0xe7c2004405873e)) (q (w 0xe661cf83988803 0xe5a1cdc39f0735 0xe7c1ce4397873e 0x101e1cf86be873b) (w 0x1fd2216c39f0fed 0xe7c35a4433873e 0x10de1cf858e886b 0x157a21cc39f1055))) (q (q (w 0xe7c40e445f873e 0x11f61cf86bc88c3 0xc4223fc39f0a59 0xe7c1ca4311873e) (w 0x12061cf8864872b 0x1b22241c39f107d 0xe7c4364503873e 0x14c61cf86cc8a5b)) (q (w 0x15022a2c39f115d 0xe7c3674541873e 0x15b61cf86088abf 0x27ca2b9c39f0c0d) (w 0xe7c262458f873e 0x164e1cf85f6898b 0x29821bcc39f06f1 0xe7c33645b9873e)))) (q (q (q (w 0xff61cf83fc8b8f 0x11ca177c39f05dd 0xe7c5654473873e 0x17be1cf8ac88bc7) (w 0x1b0a256c39f0959 0xe7c16f45f7873e 0x17361cf85cc85bf 0x152a051c39f0145)) (q (w 0xe7c4b3454b873e 0x15de1cf85768bfb 0xae20fbc39f03ed 0xe7c41042b9873e) (w 0x2e61cf80b88c0f 0x2a4a304c39f15c5 0x16cc1f7439f873e 0x18dc0fd86548c27))) (q (q (w 0x185639183fe83f7 0x1a0433582cb0cb1 0x63e00d818e8597 0x190e0e6895f09ad) (w 0xe02333c0630735 0x1642336c3ad0892 0xe02042c3df010a 0x1c241f445918e9a)) (q (w 0x117a33fc41b08fa 0x1a460a086818aae 0x279a349c72d08c1 0x59426046b5800e) (w 0x97c05d809e8d7b 0xfc097812d07e6 0x3d400382bf057a 0x61c3a6839a807f))))) (q (q (q (q (w 0x56c0a2409f8762 0xcdc19887ec8177 0xfce53b878c8663 0x72c0f581f102d1) (w 0x1afe0c2892e83d7 0x482360c5050fa5 0xf0420246c38782 0x16a42ab813c8d8b)) (q (w 0x215c00189e28b53 0x96c3b546c983ae 0x75c02683668d9b 0x7940ef823a86cf) (w 0x796371862083bf 0x7522d4c5a90731 0xbbc33441d586ce 0xa521b3c3f50cf6))) (q (q (w 0x11141c043f58782 0x1ac622986b08cf7 0x11821ffc5b307fd 0x18c0a046cf9286) (w 0x1b7e439861c8db7 0x11fa373c3630885 0x112c12046e98faa 0x1bc651386208ddf)) (q (w 0x25ca37dc2d3057d 0x6fe0df82d10446 0x184237fc5e108fd 0x852308c4d90c96) (w 0x61a0c7c217031e 0x61453b47038762 0xfce1f9821a8e1b 0x1ba2388c5a708f9)))) (q (q (q (w 0xd3420246e9869a 0x19ac33984058782 0x101433147138cde 0x101632c865d0cc2) (w 0x110c3ff83d70fd1 0xe841d480751172 0x6c3ff83b680eb 0xe841c183a900ea)) (q (w 0xede38e847e80eb 0xedc331c91f0419 0x18843ff816b0582 0x23b432988b9064e) (w 0x11403480431262 0x1641d080750006 0xdcc1aa40758752 0x105c20c8596864f))) (q (q (w 0x61c395883c86ab 0x11642a04373883a 0x184e309847c876f 0x1332329c5050ad9) (w 0x1a2c32e46ff8dfe 0x25ba236c46d07de 0x117a38ac0b905da 0x1414279471b9062)) (q (w 0xe5611883948e3f 0x296a390c28f0c35 0x17943b7472386c6 0x1a72392c007020a) (w 0x66c371472786c6 0x42a39cc1cd042e 0x9fc0c4410b811e 0x1f1a0cec01b033a)))))) (q (q (q (q (q (w 0x9fe06180c7067e 0xbe219fc3b10869 0x164a21ac0b70c2a 0x54432046158762) (w 0x21bc32c47458cbe 0x238420147478cc2 0x1d2e04085b1085a 0x15023a6c44b0d05)) (q (w 0x734269475793aa 0xff622583fc8ec3 0x1a4609989b90d21 0x7c3b1c2f50431) (w 0x291a3b4c27112de 0x1da43b6877b839a 0x1cfc08180fb0012 0x1cc138896f0296))) (q (q (w 0x1b8a138c61f0a56 0x189a371c1430d7e 0x2e4311896104e2 0x1da605c897084e3) (w 0x902138c2710266 0x106c0c3477d8836 0x1b9617186e48f1b 0xc621dec7550779)) (q (w 0x25f43b0431985f6 0xb9e173854a8eab 0xe7a15cc1330571 0xc3a940e981d2) (w 0x7ae07f81ea873f 0x85a236c3fb08d9 0xb8c2b8454b839a 0x7ae03381ea8ae3)))) (q (q (q (w 0x289a3a9c1cd1299 0x3bc307476180e2 0x694038843a8c1f 0x8de18f86f3046e) (w 0xf440c6885d1289 0x10ee34d8718831b 0x1e56447832111bd 0x254418d86890821)) (q (w 0xb1c26d479f927a 0x1b7e1e086de89b7 0x18fa3d2ca7d0859 0x61c1c0841d0896) (w 0x1eb64f882168f4f 0x18d631a874f0cb9 0x1d3e31f80a70cdd 0x4c2072c0e50bdd))) (q (q (w 0x436089810d007a 0x197431f815108c9 0x243c0d2891a8227 0x1a0c071867482a3) (w 0x70c0c744658cb2 0xf541248500831f 0xdc602383708387 0x1d5a340c6810279)) (q (w 0x94c041475792e2 0x94e4c2865e8107 0xcfa263c6b3098d 0x434095433f851e) (w 0x1efe184817c821b 0x1dd622087750885 0x135e26887d709ad 0x197a107c365041d))))) (q (q (q (q (w 0x19023e1c671016e 0x1efc20186710156 0x120e1ba84828f7f 0x5f436e89b30f85) (w 0x1f1e0be85810806 0x9040c383af08a9 0x190e32186208f9f 0x1db23e8c39b0c4d)) (q (w 0x1a8c23747d38006 0x1f561a683988d47 0x99606582650189 0x42e15f810b0575) (w 0x11ca3ebc9bf0901 0x2e431147d9836a 0x1f7645e86208fb7 0x1b3a3efc7390c41))) (q (q (w 0x1b3e1e086c310ea 0x25aa009c0130935 0x35c06a81db0406 0x11bc26587bd001e) (w 0x16d42ee853f055a 0x22a42df85c50b46 0x11641c6895709b2 0x168c3ea40d5869a)) (q (w 0x22a435685bf01aa 0x35622c838d12ae 0x45c06a40d7829a 0x1cb423784530f62) (w 0x114c23e84610b76 0x35605c80d712de 0x189416480d9068d 0x285a06ac45301aa)))) (q (q (q (w 0xee414b40b18162 0x16436c895481af 0xd1e2488290852f 0xd361e68427081d) (w 0x14fe18b833d0821 0x140a2d1c9b50ce5 0x7c3e945dd8836 0x1ab6039821b0dda)) (q (w 0x1b6645f83310601 0x18820dec56b0379 0xf4443b456b80e2 0x1f9637a85f08fa7) (w 0x244a3f4c2cf1551 0xcf418047f3859e 0x1bcc310433d920a 0x1fd6225867e8de7))) (q (q (w 0x3123fbc45d0da1 0x29a431547f987ce 0x94e28282528ffb 0x7be02081ef09a1) (w 0xdf61c1837d1059 0x1540fe83870259 0xfb61f687f89003 0x17fe001806b0bfd)) (q (w 0x1fe622284411359 0x203618180590869 0xa441eb87e71091 0x25440c28a32902b) (w 0x12a40d389e89033 0xd040d484c09037 0x111448689ac8353 0x6044d3814a8683)))))))))) (q (q (q (q (q (q (w 0x7e4269418180da 0x134e3aa82dc83f3 0xaac3728a531461 0x15c42464755836a) (w 0x14d40b0856114a6 0x287c3aa821f0442 0x23f4004448d836a 0x1586344806f00d2)) (q (w 0x25623aac159112d 0x2ac41b481d8172 0xafa0a9c153083a 0x7344fd88e90dc6) (w 0x2e43b4852b12de 0x442371c62d103a 0x4460a4814b02b2 0x12520a5c1591341))) (q (q (w 0x152c39787ad0fe6 0x50c3f2454b839a 0x19c036836b092a 0x1264295896f0a96) (w 0xe343b4842f0dc6 0x1b8e40e80b904e2 0x1b8c13880d50c5d 0x14ac4b781590c3a)) (q (w 0x18a206ac7690172 0x112c2a046e38dae 0x140c1da84548f5b 0x7342694821885a) (w 0x17f620d85fc89a7 0x442414c0f91049 0x1c8c123482b80de 0x101c2f088c6848f)))) (q (q (q (w 0x106c1f7482f88fe 0x16441cc43ef8612 0x110c21f8345088a 0x16fc33d843c8b23) (w 0x4f42d4854f068a 0x158a33dc591019e 0xec41db40eb81d6 0xea4026876c9063)) (q (w 0x6940cd84ae9067 0x46408b858a8337 0x46606a863e822f 0x184241bc2c90ae5) (w 0x1c4415646118a0a 0x111c2248730855b 0x11260da8378888f 0x8c4115822f0919))) (q (q (w 0x11fc22485750bc2 0x24a4318422b88be 0xd3e1a78630845f 0x15440d6853d1561) (w 0xb9e0b8813f05ce 0x18c2246c0031261 0x87c3c245018a02 0x1c603888f28aa3)) (q (w 0x2642388c7c50435 0x20e60e6825d0e72 0x20fe3b7809312d9 0x2452426c8d50c61) (w 0xa4427e860104d6 0x69c06642498492 0x1882066c1a90982 0x18c34041a78be2))))) (q (q (q (q (w 0xf04282854484d7 0x114426e856c8be3 0x8c4102871a88a3 0x18c2171c2e3072a) (w 0x8f431843d187a2 0x137627e8630847b 0x18c227dc4fb0c61 0x124431844fd89fe)) (q (w 0x13fe37a86308923 0x18c224bc4ef092d 0x13bc12644f989f2 0xf7627783dc849b) (w 0x18c21e6c3cd0c61 0xf5c31843cf879e 0xf561ea863087af 0x12522b6c7bb0c61))) (q (q (w 0x1f9c318449589de 0x1a0642486308c03 0x18c237ac87f0c61 0x220431846af8d5e) (w 0xb3616686308e37 0x18c23ddc9010c61 0x98431847e7915a 0x1e46277879084c3)) (q (w 0x18c2424c4ef1155 0x25ec318484f922a 0x215627789b090a3 0x18c23d9c7b30c61) (w 0x249c31847e18fc2 0x21764ff863090af 0x18c22c7c58f0c61 0x2934318485f928a)))) (q (q (q (w 0x2196476863090c3 0xb7a11ac4ef0469 0x1bac31842df89de 0x8e627782388dd7) (w 0x18c2174c4ef05d1 0xac31842918522 0x147628e86308057 0x18c233bc6770c61)) (q (w 0x17ac31846a78d4e 0x21b646886308bd7 0x18c2358c6b10c61 0x13bc4d746bb8d76) (w 0x75627781d490df 0x1b321b6c4ef06d9 0x13bc3b546cd89de 0x1d463a886308ed7))) (q (q (w 0x18c2439c98b0c61 0x13bc202407580ea 0x143e277850e880b 0x18c243ac4ef11b1) (w 0x13bc3ba418d831a 0x70e0e1863089df 0x18c229fc53f0c61 0x1fcc31847758fd2)) (q (w 0xd1e1a386308fd3 0x18c219ec33d0c61 0x1f9431845618ac2 0x1bde37b86308fcb) (w 0x18c21a6c34d0c61 0x205431843eb87d6 0x1f4e3e986308fe7 0x18c240aca590c61)))))) (q (q (q (q (q (w 0x14f404042498492 0x18fc19f868c8c63 0x16fc2da82950cde 0xc741bd42958bde) (w 0x21d43e2433f8006 0x7c08180050822 0x204414a868286f7 0x10441dc89ad082a)) (q (w 0x1fac15b837b0a02 0x141c0c0814d019e 0x7c0c284930372 0x40c19f8149000a) (w 0x52417a806d1352 0x1b40a4876300da 0x60603681490ef6 0x7ac4fd84950fc9))) (q (q (w 0x1cf412e81bf02d2 0x60426981b9839a 0xa56427897883d7 0xa5219fc0d50cdd) (w 0x20fa1bdc18105da 0x2e43b887911092 0x121408c41eb83d6 0x7ac4d680e5067e)) (q (w 0x53405c874312ae 0x3961bd815b02b2 0x60407285630b91 0x7ae06a868e81cb) (w 0xdee06a84530d45 0x39407d81810c2d 0x6061e8876e81cb 0x114c16484c50475)))) (q (q (q (w 0x73c37640d981b2 0x28ea033c00300ce 0x238a242c47f0912 0x1643bf44c5896a) (w 0x172630486748a0f 0x20da30bc2fb1265 0x1b431046a388b2 0x20f42d880808ec7)) (q (w 0xbfc1fb827e8ee3 0x1dee04784fc87ef 0xe023bfc49109a5 0x4413b47c58b7e) (w 0xb8c348401184f2 0x20462fb862484f3 0x82a41bc14f0c9d 0x162429a816d0442))) (q (q (w 0x234280483f826e 0xfe41368a8d0142 0x984148885e84db 0x97c045824c84c3) (w 0x18fa148c2bd0256 0xa3c21943f98fea 0x212607f88488a03 0x30a427c0890505)) (q (w 0x61410d40238046 0x1cc170421b80da 0x9740b448759466 0x11f243fc00901f6) (w 0x1cc4c043ff87fe 0x220442480089103 0x21fa41dc4971076 0x73439c88490436))))) (w 0x73605c80731076 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,6288274916705013683695291581448232),(9,7261360160768925175141195976376392),(17,6789163015433339699335),(21,995415378846400626),(22,233653402402895),(28,262469887906621427404564193294),(31,8117544776917985763467),(32,13624508557),(39,747764146627700804244639965211),(51,8671005642625087955083),(56,118211392954503),(58,4685783854137226491796772124737650),(61,113261375897743),(62,1540278906819895321),(63,3383355),(64,3440702),(65,34456525938062699905761286),(66,28110587807869520008265734),(67,58830046748734),(76,99516473909395),(79,396360202615783438),(81,63778855813182),(82,102815948316811),(84,1058470170803527819),(88,93694961032858202682998803),(90,215425142586378732116673421322),(92,183),(93,10671571097),(102,8597155625830064529556),(104,15089684367317892415494),(106,745535),(107,1558361475721683018),(108,114860719424477891580616733),(114,118210050777247),(115,27202970889757340920266758),(116,409860003831472150),(117,788217906391654539),(126,85772108275801),(132,837756402579759239),(133,65893393987035604224016527),(134,4462669911486872350414054800654482),(135,120407194820742),(136,981886984019624071),(137,8043492068447547506750),(139,1711431082534215707),(140,119856968491032),(142,113810125045899),(143,121509928059022),(144,414381199000584218),(146,8634058098081557733406),(157,10551816850933027127318),(158,10551816850933027127310),(159,10551816850933027094542),(160,10551816850382935736334),(165,10671595667),(168,1040455770481967273),(169,27808503953935104232103961),(171,87421711753363),(175,206715904385080),(176,222104838832168),(187,4243165501108223623194),(190,1540279456911474758),(192,70730241089747271422132338),(193,129206509232267),(195,193519952724000),(198,1040451924875534450),(199,71032878224385271357874344),(205,127006882013353),(206,833264349032538255),(211,1058448728715903022),(212,1908873),(220,8670992134574984913030),(222,14905446625006609326090),(223,12550791341),(225,1017931725836279922),(230,69823103877060699723391091),(234,70730241085226080816947315),(236,8633913992795529773222),(239,1414190210337841178),(242,1058448727910498350),(243,1058466873409659027),(244,1053939631262097546),(245,128657491050559),(247,129207784276109),(248,96218677321870),(250,1058470171944542355),(251,57180510732344),(252,129207784415402),(253,963870386419859479),(263,986402131270672523),(269,1040427732599824519),(275,1414163272303001626),(277,3947882487390025408543),(278,13288718417),(279,1017933926738837618),(282,874051559948549586906906296383),(283,127007485976711),(284,8670987648570161209459),(285,1414163272302936090),(286,100617462112370),(288,193520221224992),(289,10603470877),(290,1558296054712582170),(291,8670987648569691291822),(292,124257364500594),(294,819754100241612915),(295,1720409),(297,13872987458213014601758),(300,127243722429311588778786836),(301,102816753819818),(302,102816485294234),(304,8338914727845095194738),(305,87421577379903),(306,972877036053012616),(307,16443408569),(309,2914864812663677116442),(310,1103506163989913714),(312,639039),(313,64328745680936),(316,34758794277445106609111062),(319,8154379716069413822612),(320,1058470171944280203),(321,6789158511833712328838),(322,114363102224523),(323,129207784300683),(328,544750443698991235197847158899),(329,1414163272303001642),(330,6936818041062712983666),(331,8006841799973202681871),(332,34759827421229969580310534),(333,842269898684211353),(334,1414180314733232157),(341,11142315338119512449038),(342,3948013103325702045758),(343,193519348686880),(344,842274297200484505),(348,708167596529302768272017711126),(357,4340945741489597362302450498011150),(358,1058472919448469618),(366,129207784276138),(367,1035891142119899192),(368,8523413693231168536710),(369,34758794277445106273533967),(370,11437373169657520209951),(371,31240650966575794347954642318809808910),(372,981902925864427635),(373,93469629595694),(375,463901001410535438),(380,10551929453568162258958),(382,14832845001),(390,83566574952471),(391,25994783138088232987738118),(392,827042477460455760500823244872),(393,127008761372879),(396,118210990121095),(401,8671005660219421343883),(402,13355924648408021327914),(403,12175256457150223441930),(406,1396146124410445865),(407,986402131404865678),(408,1058466323519627465),(409,15638126793),(414,1058472920589369458),(415,119858981756982),(416,111061144592477),(419,1058472916428152946),(422,118211795427442),(423,15385098017863092363295),(426,224306345467980),(435,747786514375157185341655736334),(437,71032730812578761746538634),(438,579422134970316159343226077299),(439,8634058125027780444298),(440,1053962173398212751),(441,34759975013199154105229334),(444,2176963526168177623071),(445,481935193209544730),(446,121509928083591),(448,193520221159456),(458,517946396431958042),(459,12322785372643846045710),(460,1504246261309063182),(461,1504246261309030414),(462,1504245711217672206),(463,7674777888649368551563),(473,24696913997),(475,43984626122781),(477,27506272503542194532073478),(478,1053963273782313099),(479,68613440138143526198296711),(481,986376289995800710),(484,34457669766817254566592530),(485,986407080080089286),(486,118211795902578),(487,120410819158130),(488,120410953375858),(490,118211661160562),(491,120410684416114),(493,119860592590929),(494,981901281160478835),(498,6288294709540321106910483858055195),(500,193520221225040),(501,124259244064882),(502,959382729845317768),(503,1540287703248658454),(504,203423812050994),(505,932341341542989970),(506,12765664863547799822362),(507,995412627986579609),(508,8043465011114849845272),(510,3357699268671539773471),(511,391858252256100374),(512,12617969311018801217558),(513,1540279456911474710),(514,7018293144695921463842028973703194),(515,279240771163570190),(517,355810211233259542),(518,968389382297403545),(527,927825092095434830),(534,50583440965664),(537,63227824685112),(538,26297162157928485549760526),(539,279253966913945622),(540,391847256133091353),(541,8523391176882903441610),(547,213311497658440),(548,3947868974391784497183),(552,63777781948478),(554,27381178440),(558,121510733349021),(559,3539006),(560,3407934),(561,113810192195723),(562,8043708259925788049435),(563,193524516184096),(564,193520221151305),(565,1751932692720738310),(566,846816880043695580120248672326),(567,12765628834750780792858),(568,183623744045070),(569,32989308600346),(570,69519950035413761118060678),(574,3506238),(575,3473470),(576,279240771163602966),(577,55497418989722276008234279252146061382),(578,4243237584543737692202),(582,8523413684433464967307),(584,129208120270962),(586,15436898419),(587,15705333875),(592,1612398074918617126),(594,1058460275534192779),(598,15975591962414267187214),(606,15638249687),(610,1612351895698726950),(611,64987289796530653948436616),(617,129207784399023),(619,1058470170803470504),(621,1711431637256331309),(622,134155586650226),(626,202325844435047),(631,8080637785666051260531),(636,124808731189362),(637,134155586912370),(638,134154512908402),(639,842271545871089778),(640,517962339820429337),(641,48383880839200),(643,113812741693455),(647,16443449459),(653,927828395059961990),(654,6936818041062914310258),(657,120407194837134),(661,1523775),(662,58830852063294),(663,213856219643910),(664,4243233078742872473638),(665,216055242899462),(666,213308745809960),(667,222652312666118),(668,224851335921670),(669,224853953536044),(670,3449143),(671,1058472920455127154),(672,50582904094752),(673,3547451),(674,522480785270915134),(675,11437373169657520111647),(677,1058472368820052110),(678,17833574498879822037737478),(679,3383583),(680,146093549247483171330571976710),(681,932341891634348167),(682,3514655),(683,3547423),(685,218256548134952),(686,11437499272096421175318),(687,63778587344958),(688,69823472938063306794721394),(689,788217906391629963),(691,3350823),(693,113809051148334),(694,986406529451376754),(695,3187015),(696,463901001343385614),(697,63228093120572),(698,3547439),(699,193528677466144),(700,1044962121572802695),(701,222656742391880),(702,11585037196439035723823),(703,3547447),(704,8486430102296889712670),(705,10469744731),(706,4549855657513092737182362124116101405744381958),(707,113260301525022),(708,1751930493697449994),(709,208914927550524),(710,10551929453568162258970),(711,53801405244881001710583834),(712,66196436950010233708871694),(713,58829241303088),(714,396364600662482975),(715,224306009833544),(716,120409073909919),(717,120409073868934),(718,120407261962397),(719,65289927187896372162723993),(721,8634112154473641828406),(722,113261912137782),(723,3514703),(724,198094285300995596590237564942),(725,3948017612972844769342),(727,3383639),(728,3449175),(729,3514711),(730,3383643),(731,3416411),(732,4243233078743140909098),(733,3514715),(734,63145794013751172247063839162172342312),(736,1819482840048721960),(739,279249568330498086),(740,7600896276281699024928),(741,120409073991837),(742,56630754918456),(745,1058466873409265803),(746,3449191),(747,3481959),(750,47834125025312),(751,3416427),(752,3481963),(753,193524247789600),(754,1053958323832209555),(756,203417369329714),(757,69823546729544850863652978),(758,851282596369686674),(759,1585380328733376544),(760,517967839324987454),(761,11879653422),(762,3449203),(763,517946946456313882),(765,66498447197157976790245524),(766,193519885221917),(767,8486434621845811880075),(768,1017933926604423282),(769,13651581526869948653618),(771,48382672633885),(772,48383813730336),(773,13356465085309967097903),(774,117660227149882),(775,120407194837145),(776,63229099753532),(777,396364600662540310),(778,58829174194224),(779,14564303000),(780,26297235985448724523532298),(792,2547774),(793,85772108242972),(794,8043492068445533765662),(795,963870386016215063),(796,8670987616130876784779),(798,104579684166878301086433358),(801,581900130816564151433211117614),(802,1058470171273437386),(805,3383358),(809,63229167108158),(813,14020579458185006104636),(817,91282533294834617466273806),(818,7933036814229268979851),(819,12322785372643577421855),(822,1585317101915709472),(827,990912328974811250),(829,542281208764361198688587210766),(831,50583374004286),(832,124259042738290),(835,13356496664934795034666),(836,8523373161384681005198),(837,8043744286519219970071),(840,247715023680618510),(841,3121214),(842,1414234198319259698),(843,1504246261309063238),(844,1504258906229694538),(845,14832836817),(846,113813011112078),(847,12765561280206010277919),(848,126454038577241),(849,63226079830045),(850,783720354011013254),(851,6936818041063652671602),(852,1040455773166362759),(853,3449209),(854,579425459663898571157869510815),(855,1058473471284658290),(856,62678270173213),(857,119311441690777),(858,96768768565387),(859,972895726811078794),(860,8486484160886587252763),(861,70729060313450380912541810),(862,15638003893),(863,8523238031402607042702),(864,1693416687648833561),(865,4243165518152533000218),(866,12765664862997775466522),(867,12550660253),(868,70730646913613844503167147),(869,183623744012302),(870,6936818046562150465651),(871,465521976333532556917394300990),(872,1058466873409683663),(873,15638077608),(874,127008761249990),(875,127008023109774),(876,1058466323519627468),(877,86441110967258649601458198),(878,12617969311018801094687),(879,12765849523776905732127),(880,8486466158039661658246),(881,127007485706326),(882,11142297321521979711530),(883,1058466323049865370),(884,3984978655114472964138),(885,8670956114024571551858),(886,8486322025257252274310),(887,193520154116128),(888,792726452680319022),(889,1044962120431624238),(890,1058472920253874290),(891,124259244089458),(892,208914457518133),(893,102815746990234),(894,17833574512392270791196678),(895,481939041164967978),(896,12416549017),(897,193519952715808),(898,932341340871843994),(899,96768768655499),(900,3514721),(901,120407060603014),(902,1040445325121503367),(903,102814874558598),(904,7933045803835532099719),(905,7018293144695921571928420030791706),(906,12685107263),(907,490938543704014888),(908,1040449725382910154),(909,1062978720179503218),(910,3481903),(911,203417369460786),(912,10201014327),(913,1058470171944542347),(914,8634062628076712738963),(915,1058466322848489614),(916,117659958714422),(917,2892119),(918,3416445),(919,12081045679),(920,213310893555784),(921,103916265250969),(922,102815075917971),(923,120409073901710),(925,120411020517523),(926,102815008776326),(927,102816082550923),(928,1062978718233223343),(929,113811198828698),(930,1035914785915191329),(931,13577857593823336398878),(932,120407261962387),(933,66194370617440249982484502),(934,119860592615502),(935,8043600154838469697559),(936,1058472920119394418),(937,1058470169796796570),(938,87421711663243),(939,8043600158136333500446),(940,196819494158374),(941,8633787858466026315806),(942,788217906391564426),(943,116560246309013),(944,932341891634372743),(945,87420772081710),(946,1745105),(947,1040445877024571527),(948,1294399),(949,6936818044912748806259),(950,8634058125027579117706),(951,8634062630277010899082),(952,4243161012903638188054),(953,7933032294136094507143),(954,102816485163122),(955,8486484158686758821927),(956,1414162722278776874),(957,1098993768202395762),(958,193520221216800),(959,1058472918575865970),(960,98967926169768),(961,8633918497494601515146),(962,17833685210871661313736710),(963,1918659564040838266886),(964,206715971100697),(965,91277847263391892178780174),(966,193519885615136),(967,8633913992245169733770),(968,6899902032168378056819),(969,13208332681418425950255),(970,127008761372807),(971,113810192195719),(972,208914994790429),(973,129207784136843),(974,1058466322848465038),(975,69823804979456633566838958),(976,206715098955832),(977,96216797241383),(978,85767813054496),(979,12987489696179013943328),(980,986406529451647123),(981,990912328639144083),(982,50033148280864),(983,113810124955694),(984,208914390679612),(985,124256894992498),(986,113810125045895),(987,1035946125889749126),(988,116008879734918),(989,124259378307186),(990,202317320814640),(991,846820506821127387566534443087),(992,1040449725315760270),(993,8486322015906839584791),(994,226505569992736),(995,846820507706706249576388157522),(996,121510464995537),(997,936862535503962271),(998,118211594543239),(999,1837662167919878176),(1000,1504315530608689166),(1001,986406525491798130),(1002,12322906976431257542670),(1003,6715006690084866220058),(1004,481918149437284378),(1005,54),(1006,128104447197230),(1007,1058448728111824942),(1008,120411020517490),(1009,118211191816345),(1010,71031291772857637833588850),(1011,990912325082046578),(1012,102816485294194),(1013,792729753094414482),(1014,1058466322915647686),(1015,16443449524),(1016,120410617782426),(1017,124259511984242),(1018,50033618190398),(1019,8670956118424497488029),(1020,111061144649821),(1021,50583441104958),(1022,1666451716612743218),(1023,127007620407462),(1024,507612242114560930430376452250),(1025,986391685037965471),(1026,199018786078794),(1027,10552519427318371049494),(1028,127008023134415),(1029,190221619118106),(1030,60149335686491133622616095),(1031,114363102093451),(1032,837732756636491802),(1033,202317388111945),(1034,71032915262005098922950770),(1035,202317388120143),(1036,127008761045127),(1037,127008761127078),(1038,1425471),(1039,8670987639222433071242),(1040,224306278154272),(1041,50033685151776),(1042,102816283861146),(1043,1058470171944542412),(1044,120409074057373),(1045,981898530703794311),(1046,114363102478471),(1047,4219253737380756607687866854924310),(1048,43434870308893),(1049,8634058125027579355278),(1050,199026839216202),(1051,981870486713802783),(1052,1058448728514576526),(1054,12618090910408166268950),(1055,50179614486465122696923941129662160906),(1056,3394597274163891191830),(1057,1058466873409683661),(1058,102816283877533),(1059,4206335084793312657414),(1060,6899902034917492613235),(1061,1058466323049701515),(1062,842266599142613106),(1063,55616786528942871245119622),(1064,124257230536818),(1065,10738720907),(1066,958579),(1067,8338874179505261527154),(1068,129206173704365),(1069,127558852591655),(1070,986406527370879090),(1071,120410952908914),(1072,8338910223695174844530),(1073,127008023134343),(1074,1058472919582457970),(1075,129207784677578),(1076,986399382491603098),(1077,12684951709),(1078,118761685409906),(1079,113257550340174),(1080,14497275987),(1081,1058473471284396146),(1082,69823804974932690222702726),(1083,118211594018951),(1084,14462706768234112671750),(1085,208914927673436),(1086,2176963526717933445159),(1089,1044962121573015718),(1090,222108463186019),(1091,14429134919),(1094,127008761258150),(1095,127008090284167),(1096,129205167022126),(1097,1058449279075721355),(1099,720663362090942603),(1100,129205167038618),(1101,1824008982013550664),(1102,127008090284233),(1104,32038784929753889262092294),(1106,8560329705972183711912),(1108,193520221151264),(1112,127008761233513),(1113,87971601727622),(1120,118761685901447),(1124,819750800968704143),(1125,121510599155912),(1129,14564376781),(1131,13355924648406880313355),(1133,127008090284239),(1134,1040449725315375251),(1135,127008761389254),(1140,12685107368),(1141,12148154542),(1143,1711427238203187229),(1144,118211393142926),(1145,118211392684167),(1146,1842004685268148230),(1147,118211594518681),(1149,986391685037899933),(1153,1058449279075868826),(1156,932356186829086859),(1157,124807925784691),(1164,118761685377159),(1166,103366643761299),(1168,127008761233447),(1169,932341339932188810),(1173,1058466322848104590),(1176,8523413684433464967302),(1182,69823804979453883109982342),(1183,129207784546474),(1187,11437499272096421175334),(1188,977399330801049742),(1189,1044962121573064870),(1190,1058470169796755610),(1192,127008760782983),(1194,113260301246479),(1195,1687633),(1196,12215238719),(1198,87971601637422),(1199,65893947393870761792094364),(1202,7600896314770914394139),(1207,102816552321087),(1209,846779546095444138),(1210,96217938935951),(1217,119856968712281),(1218,206715971493944),(1219,986399381686542483),(1220,109412682375302),(1222,995415378779332754),(1223,7969898751338826858631),(1225,986391685037899935),(1226,102815948431406),(1231,990912328102273181),(1232,87971601817747),(1233,115459191160925),(1238,14631010397),(1246,128653464543262),(1247,100061396852759),(1248,1058466873409249419),(1251,199018786078762),(1255,15638143144),(1256,15638143161),(1257,13355929156955920621615),(1258,119857371389982),(1259,1058466322915647630),(1260,4746653365566915461945481910894726),(1261,14362542169),(1263,118761685475475),(1266,96768432914478),(1268,127008760987814),(1274,127005338452137),(1275,8080516174183870578843),(1277,1058472918575866025),(1280,8486430115490425069607),(1281,126456051392551),(1286,10470228001),(1293,1819518574713471015),(1300,27179851848),(1305,1040455770481934478),(1308,101166882226237),(1310,932341891634380939),(1311,8523413693231168536719),(1314,1058466322915647623),(1315,102816082641057),(1316,932333094467420298),(1319,418874351254077480),(1320,3911169165217732329512),(1321,1823983689688825871),(1322,15089792469102649106447),(1327,936862535235256395),(1331,7969934802676303995028),(1333,96768164479022),(1334,1785949),(1335,96768433111086),(1337,842268248410013742),(1340,10552181672741024563231),(1343,12081045550),(1344,14942272553111431372815),(1345,102816485367922),(1346,842267148361449518),(1348,10201276503),(1349,119852673515552),(1352,213311229100104),(1357,981886983952621703),(1359,3431418689320820891654),(1363,995412626375909512),(1365,4706088536082561923127191480107142),(1366,128656685768782),(1369,108203104088588605979025455),(1370,10552249226735435120654),(1371,10469253151),(1372,8523413675636835025030),(1374,10604478497),(1375,7600896314764337471503),(1379,10604445729),(1382,102264782659642),(1383,113260167405646),(1397,119850727104539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573286,get4 s2573286 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573286 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86239cc2f50291 0x21d235fc7390d7e 0x1b44fd817b092e 0x1afc39cc2cf02d2) (w 0x21d60dc84969077 0x21fe05c86cd05ed 0x84443f8143057d 0x1b443a82e10426)) (q (w 0x50e0e686bf1076 0x1ec20e6c1570011 0x136424242118d26 0x1216177862c8427) (w 0x1502349c7010355 0x57409446bf94da 0x1894115862e9077 0x189434f862a90eb))) (q (q (w 0x21fe1b2832e8d3f 0x10060c3872b0801 0x1f423aac0690ea9 0xf7401547d18b4e) (w 0xe6c500820a9103 0x11f422f85a70aea 0x222e04d81269113 0x1e7a44ac491048d)) (q (w 0x1e7e24888db0f76 0x229221dc43b11b5 0x8f62488165047a 0x8f426b817f0495) (w 0x188a0bfc49110e6 0x4f211ec61f086a 0x2912070c05d01c2 0x10d641383630c8a)))) (q (q (q (w 0x15b2037c06f11e5 0x1d54524464586c6 0x63e0b1818e8eab 0x18a2201c0850805) (w 0x1eee181831b0b2a 0x227244fc4910f65 0xb3244ec301067a 0xf6a29fc3210a7e)) (q (w 0x228e2168503089a 0x12441ea86f70de9 0x92c35e817e8def 0x1ecc0b28ab882ff) (w 0x24fc1bf81cf02fe 0x215c1e6889d05f6 0x14fc37b80090922 0x22741e6840e82ff))) (q (q (w 0x2a40bf41cf867a 0x73c248800906fe 0x1c6c05c853f0dee 0x14fc37b8009009a) (w 0x13624881cf127e 0xc8446f84f90825 0x2a0409d40a9911e 0xeac52f417f827e)) (q (w 0x3943b441cf848a 0x200a17dc52b103a 0x1dbc1b6809305da 0x40c4b78271071a) (w 0x1da405c852b0e7e 0x1ce424a409385f6 0x134c48188991072 0xbec3b481030126))))) (q (q (q (q (w 0x24e05c89590a56 0x10741b982350f4d 0xcfc08c89ad0156 0x56c0ac89570126) (w 0x18a4295896f029a 0x9c41c682fb0ed2 0x98c35340938172 0x68411ac18511d2)) (q (w 0x68604984a70962 0x8d6049817b0469 0x26b4055841d1081 0x200a055c33f0232) (w 0x1cfc3b7871509f2 0xc0c05581198206 0x5640ad84a9095e 0x18a4138838d12ae))) (q (q (w 0x25bc049877f01ca 0xb82131c2350172 0x9c41c684a31032 0xbb408c81a085db) (w 0xe343bf823504c6 0x46604980e504e2 0x7ac3d3802d0b89 0x1dfc13184b30232)) (q (w 0x255c0ad814d0126 0x18a44b78271071a 0x1dba016c0b901ca 0x1a341dc81030e7e) (w 0x190406a845902a6 0xe3418486710ca2 0x25bc0ac815b04e2 0xb405c80e50c52)))) (q (q (q (w 0x61c39587be8127 0x1dbc1dc89db04e2 0x24c05581030e7e 0x255c0ac815b029a) (w 0x18a44b78271071a 0x24e01680b901ca 0x134c2a5806d0371 0x20743b4802d0126)) (q (w 0x394310402d8a56 0x2ae01686308127 0x3560168a890f49 0x11f208cc02d0bb9) (w 0xb422f4153805a 0x6e601685028343 0xebc0708589088d 0x11f4281842d0aaa))) (q (q (w 0xcac15641eb805a 0x8d60168477088e 0xe7429983af10f1 0x101c2d380b30732) (w 0x220a131c02d08fa 0x71c3b542718666 0x12c4a642ad85aa 0x12e0e888650922)) (q (w 0x140a16ac51d0c41 0xbb601686130722 0x9f450d81730a6d 0xbee01680b705ca) (w 0xcce495880d0fd9 0xbda19fc2c30525 0x82a1b9c2150d2a 0xb4104420b805a)))))) (q (q (q (q (q (w 0x81e01682068413 0x4ea106c02d0419 0xb409f413b805a 0x4f6016813c827f) (w 0x9ea0a0c02d0281 0xb413b427b805a 0x9f6016827c84ef 0x10b21bfc02d080d)) (q (w 0xb42194391805a 0xf360168822873b 0x10e2203c02d086d 0xb4325442d805a) (w 0x10de01687fa8867 0x1182040c02d0101 0xb423f4439805a 0x118601685aa88bf))) (q (q (w 0x14b223bc02d0901 0xb4298447d805a 0x1206016854488ff 0x157a251c02d0a81) (w 0xb401c4503805a 0x147601685728073 0x164a295c02d0b1d 0xb42dc452d805a)) (q (w 0x150601685c68a63 0x173216fc02d05bd 0xb40514545805a 0x7de01681f68147) (w 0x18222afc02d0c0d 0xb40904573805a 0x21e01680868243 0x19fa2c7c02d0d85)))) (q (q (q (w 0xb43314593805a 0x16e601686528b57 0x1ba22e2c02d0dfd 0xb41db45c7805a) (w 0x16a601685a8876f 0x184a2e6c02d0e95 0xb41fe45dd805a 0x181e01687a487fb)) (q (w 0x2c2304c02d0fad 0xb431a40b1805a 0x44e01681128c27 0x1fd2318c02d0d9d) (w 0xb44104635805a 0x192e016882e8c83 0x20c2329c02d0cf5 0xb41154663805a))) (q (q (w 0x185601686148457 0x9aa228c02d08a1 0xb4173426b805a 0x17c601685f085cf) (w 0x2222308c02d0c21 0xb4351467b805a 0x84e01682128cff 0xffa1fcc02d07f1)) (q (w 0xb43b843ff805a 0x172601685c88d2b 0x1b6a351c02d0f59 0xb410846bd805a) (w 0x1b0e016878a8423 0x42367c02d107d 0xb42804011805a 0x1b6e01688748a03))))) (q (q (q (q (w 0x1afa070c02d01c1 0xb454546bf805a 0x1bfe01688a28dd3 0xfa2016c02d02fd) (w 0x22044c6417f92ae 0x1c6e05c87908e2b 0x50a156c1670559 0x185401c40e581ca)) (q (w 0x50e15382088073 0x16aa30ac3ab0a59 0x12437645ab80b2 0x1ac1b287c10006) (w 0x1ac1b2832f0172 0x7ec20d84008ddb 0xbd4397842b04ca 0xa421e83b90c52))) (q (q (w 0x1a741808383157a 0x3dc1d283ab0606 0x1ad40f880b90202 0x1ac37689090092) (w 0xe943b283650006 0x1ac197836500d6 0x1b6c30f404986ca 0xe0e2d9815280d7)) (q (w 0xc0c314841b02fa 0x5f61b284430772 0x11741a183ab0b25 0xb6425f812d088a) (w 0x18a406587010542 0xec0348ac7157a 0xee0be814d10fe 0xe7a19dc33b073d)))) (q (q (q (w 0x83c19d803b066e 0x21fc0348049157a 0x23243ff403b82fa 0xcec19b80cb0542) (w 0x2af410783150742 0x2e41b2803b158e 0x53443f80690092 0x24f44e084968077)) (q (w 0x2e41b280030876 0x91c035417d8092 0x2af438d817d092a 0x1140248621000e) (w 0xec2b6887f00d2 0xee05c862306ca 0x5f631489bf06fd 0x1c311871b00d5))) (q (q (w 0x1c8c43f8069008a 0x15b40248621092a 0x110421d80b906ca 0x280c2d5420f86ca) (w 0xcee0d08575066f 0x12403a83030479 0xec43f806900b2 0x1c27780b90c52)) (q (w 0x110c22083b9041e 0xcec310407586ca 0x1d405c887f0092 0xb0c108867280eb) (w 0x1641bf82bf016e 0x18a401d887f008a 0x1d42208445041e 0xdfa022c0b906ca))))))) (q (q (q (q (q (q (w 0x11430f4075816e 0x1f12022c87f00d2 0xccc17c83ab0a9e 0x11430f86290c46) (w 0x110c1dc8441088a 0x164034803b041e 0xee1b280b910fe 0x125433b83d10f91)) (q (w 0xd9439189d70646 0x18b2022c03b0086 0x9843178a0308fe 0xc1d486e10606) (w 0x41c02180b906ca 0x188402284930076 0xb8c31240458092 0x40407b8abc8093))) (q (q (w 0x40430f40698076 0x33c30440f78076 0xd9402287c10c52 0x1a405c803b0086) (w 0x79c004403b81ee 0x1a61e8843e808b 0x3de2a288870eb1 0x235a080c7970785)) (q (w 0xd4113420f86a2 0xa3c31d42278526 0x148c04c8974847b 0x88c5638a0d02d2) (w 0x1cc3134099844a 0xb8e1dc87f680e7 0x194a191c49110ad 0x11e42c743338762)))) (q (q (q (w 0xcee09b8135107a 0xd0e46d86170db1 0xeb41cc83750945 0x111a1a8c1530b4e) (w 0xe64007832b0a5e 0x38406e84310d2e 0xe6622585b886cb 0x1cc41cfc4210721)) (q (w 0x162454881ea874b 0x7ae0a9855501c2 0xf0e390842503ed 0x16fc536842502fd) (w 0x1674506417f8866 0x5fe563817f029a 0x10060a689a10ea9 0x5fe0bf8a0d158e))) (q (q (w 0x15d416281b30d9d 0x9e40d085f7072a 0x17da212c0b90c46 0x2e43118425058e) (w 0x109611b8620858f 0x14fa0bfc17f0c35 0x160c28e442b85d2 0x11ac0d785348863)) (q (w 0x188c11882c706f2 0x2afc34842c78172 0x1624348437984f2 0x9be287826e887b) (w 0x2aaa07bc17101ed 0x11642dc44bf897a 0xcb452884f28a1f 0x14d4235843c8a47))))) (q (q (q (q (w 0x6cc0d7816d02de 0x6842ba82090416 0xb5c47582f68367 0x5340bf8abd053e) (w 0x15b60b28282887b 0x117438a80190825 0xc6403880c307ee 0xa7c2b643f7800a)) (q (w 0x14b431745838136 0xbdc10e87410a5b 0xe2c020807112ae 0x160c1fb85fb0262) (w 0x5fc04d829f087a 0x2af416b814d02ce 0x19dc24a81ee8b13 0x1042c48a9b0f1e))) (q (q (w 0x4c400b80150af2 0xfdc06184c10256 0x10f42c180030632 0x59c14f809b05ae) (w 0x2af40bf814d02ca 0x1c040f687ea8137 0x4c4079872f05ee 0xb5e55e814d0256)) (q (w 0x8e380802302d1 0x1c1c0ec804500ed 0x30c112819f0432 0x2af2022c14d0506) (w 0xb4c02243198e66 0xb5c16c80230632 0x26c55e817f029a 0x18ac0718472808b)))) (q (q (q (w 0x6b430f82d78c4a 0xa6c17b82150586 0xa0c0618225033e 0xfde55e817f029a) (w 0x5a4048805511ed 0x4ac098803d0012 0x5341fb82a10632 0x11404d8abd02fe)) (q (w 0x4340f68972887b 0x1cbc01182d90262 0x534022843d000a 0x11604d8abd02fe) (w 0x314086c0190821 0x10f601180550d66 0xa8406181a305ed 0x131c4c4840c88e7))) (q (q (w 0x244239816900aa 0x4c401e843d0012 0x2af40bf814d0256 0x1354035403d8136) (w 0x13f21c5c0410716 0x33c048808f1022 0x1acc3f7838b0252 0x21ac0e982a1018e)) (q (w 0x188405c8623000e 0xb6416982c3008a 0x5fc04d8abd007a 0x20442954007829a) (w 0xb4c161865d13aa 0x11605c8623157a 0x189431585f7069d 0x4a40678439008a)))))) (q (q (q (q (q (w 0x1c0406386b300a6 0x188c00380090bda 0x8c16982c30172 0x26c55e803d05b2) (w 0x2af2003c14d02fe 0x104434403d8e16 0x30c013803d1076 0xb6401183190506)) (q (w 0x26c55e817f029a 0xf2c1804027800e 0x1acc06280250032 0x4c401e802300aa) (w 0x53400380270256 0x1e04d8abd02fe 0x104200cc429131d 0x117421480c5066a))) (q (q (w 0x1c55e817f029a 0x11142c5802a804b 0x1a9426a8336804f 0x15d4013811f0876) (w 0xe1c21981a10c0a 0x9fc16188cb0c42 0x68c06383f70562 0xbf401482a108e6)) (q (w 0x2af40bf80b9029a 0x13f2013c025000e 0x24204808f05be 0xa2421d880f0742) (w 0x99c465869b082a 0xe240938aa70852 0x2af400380c50d66 0x5fc01380c30632)))) (q (q (q (w 0xe740154041829a 0x105414480250082 0x9c0618007018a 0x14b2013c17f029a) (w 0x2af40158957055a 0x1514090868c8083 0xe9c00a80c30512 0x104420a80cf088a)) (q (w 0x104c1dc869b063a 0xc7420888cb0876 0x49c54d80410032 0x9405c821d03e6) (w 0x53404d802305b2 0x5fc0138abd000e 0xc741be87e28033 0x223c4c2862c8083))) (q (q (w 0x10dc21984150bf2 0x141414484450c4e 0x1c01280410056 0x8c16c801905ee) (w 0x53455e809b004e 0x29b434f400782fe 0x8e1af88688033 0x54c2dd80190c3d)) (q (w 0xa6c17b81230046 0xcd418080290346 0x27420784110772 0x25c004814d0196) (w 0x43455e817f000e 0x960bf814d0196 0x9e28682c504b1 0x1ec1b3835910b1))))) (q (q (q (q (w 0x82c0b58021095e 0x19ea014c1a10aea 0xc8418e895712aa 0xae31080b90606) (w 0x62c01080590909 0x188c3b582bb0152 0x1e0410e82d90172 0x2af40b482230c42)) (q (w 0xa5c01440418136 0x2e404e802b0082 0x10a426080bd0d66 0x88c310821d004a) (w 0x5a416c814d05ee 0x5fc55e809b000e 0x1ac1b088588053 0x2e43118abd014a))) (q (q (w 0xa400482230c42 0x5340b482d905ee 0x2af400380970136 0xa60bf80250d66) (w 0x4dc09a804909f9 0x1644aa861f1292 0x21f414580268057 0x20430f86250366)) (q (w 0x6842ba82090416 0xae10e802b004f 0x9e05c80270c45 0x12f428b8505113d) (w 0x13431640418966 0x11628b849d0a0a 0x139c37c8a4f0a51 0xb7424380450972)))) (q (q (q (w 0x6ac0b5820d035a 0x18142ba85d50082 0x20410f806b0bf2 0x12fa020c4330342) (w 0x1644aa88f30d12 0x104312404583fe 0xbdc1618045004e 0x2540a6824b0056)) (q (w 0x144405c8623012e 0x105404d8abd013a 0x1c0bf8025017a 0x9e014819302c6) (w 0x3d427f80a90c59 0x6b415f876b0576 0x68417785750412 0xb4c05c86230136))) (q (q (w 0x47c01f402b957a 0x25543b9800906b6 0xaa01fcabd00b2 0xac4169803f043a) (w 0x943598029004e 0x2af40bf8007012e 0x10ac2678868804f 0x86425e800912a2)) (q (w 0x2af40d58707042a 0xee400c89d48057 0x664ab87b707d2 0x6b41f482d713a9) (w 0x643328a3d0756 0x5e40bd80090046 0x2af40bf8007012e 0x16ec21985bf044a)))))))) (q (q (q (q (q (q (q (w 0x76200cc0b902a6 0xb0c09180190056 0x188411282f70562 0x2f40148163004e) (w 0x9420a84290d66 0x5fc0038097029a 0x1adc10c4019957a 0x1f440a940238e0e)) (q (w 0xc0c18e895712aa 0x1c00c80bf0822 0x9c4316402582fe 0x7240fe84e10602) (w 0x2042ea806b01ee 0x940048051014a 0x188c04e80230c42 0x2fc18c82890172))) (q (q (w 0x1c04b82a102d2 0xbc404d8abd02fe 0x200418040238032 0x11d435a81c1062e) (w 0x8c00f80090312 0x2e40a682f10822 0x5a405f8319013a 0x1c04b80190542)) (q (w 0x1e04d8abd02fe 0xfa200cc3d50ef5 0x10cc2df802394da 0x1f4c48c841512ae) (w 0x144400c80090f2e 0xd3405d81490086 0x660bf8007029a 0x9600480890ad9)))) (q (q (q (w 0xbda013c29f0086 0xa647580c304d2 0xa7c013806d002a 0x2ec0a681490032) (w 0xa200cc17f000e 0x12bc16f4027853e 0x284061828913a2 0x105421380ef004e)) (q (w 0x6c00e891905d2 0x524002806d002a 0x252c16f401b8176 0x52402180791192) (w 0x6405c801b0176 0xa84144814d000e 0x9e4e8841502fe 0x55c4d6843700e5))) (q (q (w 0x105401380090e92 0x6c05d81490086 0x5fc0a680070032 0x52402187b9081e) (w 0x1c00c801b0176 0x2ea013c14d02fe 0x10c004801b109e 0xa600d80bb0292)) (q (w 0x55c04482db08e5 0x10c0b180090e6a 0x9c01480bb0292 0x5fc00380190036) (w 0xa7c0124027829a 0x524021801b004e 0x5fc00380bb029a 0x25d431040078032))))) (q (q (q (q (w 0x6e06783948033 0x58423d81e10a51 0x9cc2bd84e909d6 0x13a2012c50b0766) (w 0x941da85930a3e 0x17e4146828b0a2e 0x10cc0fb872d0bce 0xf62012c41b0872)) (q (w 0x9e003814d07da 0x1462014c8710241 0x37423b402b851a 0x106118827c807f) (w 0x10e0cc8195040d 0x1ff2022c1bf0c41 0xbb41bf40498452 0x14e40c862080a3))) (q (q (w 0x100a02ac8390c41 0xca4007802f06ee 0x11dc1bf83910b66 0x1b60dc81530bba) (w 0x2012039c9570371 0x88c0c740798726 0x37c348407b8172 0x5d42b2853300ba)) (q (w 0x8c42ae827d051a 0x102047c1a10afe 0x10642414041816e 0xc2445483b1082e) (w 0x18341e640958d32 0xed40dc409b8cf2 0x29630685c88143 0x92054c58d0e25)))) (q (q (q (w 0x2dc23b40bd896a 0x3de4ab8118817f 0x1b2086c5af0f8d 0x2554348406d8836) (w 0x19a415781ea823f 0x48e0a987090cda 0x1df423483c908c1 0x19b422586ef0cfa)) (q (w 0x18d206ec0e301ba 0x18a2094c80b071e 0x1832026c0b7009a 0xe02095c41511b6) (w 0xe5a098c3ad08ae 0x28a403083af060e 0x13dc24585cf0a6e 0x10fc22083b9068a))) (q (q (w 0x189a09bc4c3088a 0xd1c191418984d6 0x62e2488601079e 0x63e1dc841b0db9) (w 0xabc2cb84210f9d 0x65c00841318262 0x159c29d8519128e 0x141426d84490262)) (q (w 0xf4440440118462 0x111406780688327 0x4fa0cac39108ee 0x217c31441978166) (w 0x11dc06785cc8347 0xdfc52a84768367 0x6fc05980d0837f 0x706154827c81a3)))))) (q (q (q (q (q (w 0x18a420d80b70365 0x18a20e9c1930393 0x17409e41198232 0x10d401d800883b3) (w 0x78c26441e183ea 0xa9430141e38362 0x14142dc8525088a 0xd9445441eb819e)) (q (w 0x68e05b81a283e7 0x18820fbc6090c51 0x1f3400441fd80e2 0x26fc314420787a2) (w 0x1c0c20a87e08417 0x88e20d8702842b 0x112c1e684150051 0x24ac1eb89228497))) (q (q (w 0x164a12cc03b0dce 0x121c34041cf839e 0x9a64ab86be84cf 0x65a139c3b10ce9) (w 0x219c220419780c2 0x15944aa817484ff 0x1bbc1ed41758a66 0x16fc0984187830e)) (q (w 0x3a43418433037e 0x11dc2df80dc837f 0xe3c06b40dd8866 0x1a8c22588570b76) (w 0x19e437b815306fe 0x19e433a80dd0922 0x76206bc0b9037e 0x16fc09880d111ea)))) (q (q (q (w 0x3460a985550866 0x119412540dd8166 0x35c09980dd0d06 0x19e4091867481bb) (w 0x35e05c80d701ba 0x3a420d80510d05 0x1834028867481bb 0x35c31480b701ba)) (q (w 0x3404740d78fb6 0xae413e846501b6 0x1554099837f08ee 0x8c4040853d02a6) (w 0x18ac071824a81bb 0x126406e80b70c52 0x111c1d240d781ae 0x384091803f0a5e))) (q (q (w 0x19d4157866d032e 0x16fc2aa80d70cf2 0x1f6c05c843302a6 0x15a400881ba807f) (w 0x4f40ee80310002 0x2cc05683950bee 0x1fc30285f90b7e 0x20429e81530aaa)) (q (w 0xebc28487308023 0xc0c27a839b08d6 0x169c20784110772 0x35e04085f502a6) (w 0x6e41c883af153d 0x4e41a880d7082a 0x8c405984990022 0x98c11583568023))))) (q (q (q (q (w 0xd4447a80df0b42 0x1264008806304d6 0x2cc05680b7085e 0xfc05b86290c4a) (w 0x18406d808e8023 0x12641bf84770816 0x1ca008c0110c4a 0x17a41dc840f082a)) (q (w 0x2042fa86750462 0x18600880b70c52 0x36c146800d02e9 0x11dc203827d005e) (w 0x20429e806106fe 0x4cc00886750462 0x10542b9400d8932 0x3401f80118fc2))) (q (q (w 0xe42030c0b70c52 0xc84030870b159e 0x217c3f08413082a 0x3405b862907a2) (w 0x106c0284061807e 0x11dc067885f0c52 0x146030800d007e 0x17aa039c41b0365)) (q (w 0x1a43f8841508b6 0x1cc31483d1032a 0x4cc23b80cf12ca 0xfc006806100a2) (w 0x121c189400d8fb6 0x20241dc823109ee 0x18a431280810bea 0x6e201fc00d016e)))) (q (q (q (w 0xc6c20a83a70756 0x1b4314405191b6 0x341bf805900a2 0x141c0dc403f807e) (w 0x1f6a028c7bb06fe 0x74c006403f807e 0x18ba030c03f0fb6 0x142034c345106a)) (q (w 0x1f6c05b800d0836 0x182c31040738c52 0x11c004807112a2 0x18bc38c83d5068a) (w 0x1341d586d71012 0x10e402881b90bbe 0x236c20a87db007e 0xf3201fc00d00e6))) (q (q (w 0x3403988db082a 0x3601f80610cf2 0x33201fc8d30679 0x10544ed82db012e) (w 0xc7c3dd82f70012 0x12c40b28163034a 0x53444684a913d2 0x2e40068623000e)) (q (w 0x15740b58289008f 0x14f424b80b70082 0x188c00386290102 0x92026c0b9001a) (w 0x13409587bb1162 0x3431180070c52 0x13601d84970172 0x102030c41b0f75))))))) (q (q (q (q (q (q (w 0x23e24b80739242 0x25e33c812b0d29 0x14f405b8061011e 0x188c00386290102) (w 0x13602680b9001a 0x95c37386fd0035 0x5bc0b683b9078a 0x17d402084f709e6)) (q (w 0x8c404084070a7a 0x1c3148625016e 0x2e412384870c46 0x6e0268621001a) (w 0x18a4040853d00e5 0x2e40068623000e 0x13cc12b82c6809b 0x5bc0b6804d090e))) (q (q (w 0x2dc11880410aba 0x18a404085f50a7a 0x2e40068623000e 0x188c05b8061012e) (w 0x3400386290172 0x1b9a00dc6210036 0x125c27b83b9007a 0x5ac11b8047090e)) (q (w 0x14f42fa82890082 0x4cc1188081080e 0x18a405c8623016e 0xec00d800d000e) (w 0x234533401b8c4a 0xcc437387ed158e 0x53422e80f3062a 0x1ce243871e808f)))) (q (q (q (w 0x17d404b8231009a 0x188c05b808100c2 0x3400386290172 0x1bf4104401b8036) (w 0xbda026c1a10aea 0x18610e8201067e 0x134245825709e5 0x23d42e880610556)) (q (w 0xa24020816f02da 0x14f42fa85750a86 0x684203813501b6 0x4cc11883790102) (w 0x188c05b814d0932 0x3400386290172 0xdd4042404d8036 0x10dc182830b0dba))) (q (q (w 0xdc0a985b30b2a 0x169c238860d010b 0x19d455f837902a6 0x188c05b8133009a) (w 0x3400386290172 0x1cc4f4401b8036 0x1040b58373044a 0x14f42fa85430512)) (q (w 0x8c404081a1080e 0x2e431180b7029a 0x3431280070c52 0x161200dc01b0c42) (w 0xa4c06d88f5035e 0x8c42fb857d044e 0x6842a180810bea 0x4d40a1404d82de))))) (q (q (q (q (w 0x534030804d04f2 0xa240d085430aea 0x10411880b7080e 0x1c31480810a7a) (w 0x32026c0b90c46 0x22540354061956e 0x110a035c1330c42 0x1fcc3f3804700d2)) (q (w 0x8dc01e800907ae 0x10e42ef806100d6 0xec00686230266 0x8b201ec01b0172) (w 0x18d420d80590f76 0x2dc575862b0d22 0x1c31480b90c46 0x18ba01ec03d001a))) (q (q (w 0x2e431186210456 0x9f4154820c80c3 0xd74180888d02d6 0x2dc067813504fe) (w 0x6842ba80810a7a 0x4cc08f80070c52 0x18a42488621016e 0x340c58623000e)) (q (w 0x2e400d8061007a 0xc0c246881e80d3 0xf6c2388667068a 0x4cc09a80e308ca) (w 0x54c2d3811f0c42 0x2e431180b70266 0xf400680070c52 0x6c03084910c42)))) (q (q (q (w 0x11e4108406980d2 0xee413e86dd054a 0x1fcc170885702d6 0x18a431180b71032) (w 0x5ac1b9406b800e 0x14f4203827d0512 0x1ce0d085430102 0xffc36e84170c31)) (q (w 0xd141a484430772 0x16cc05b82a9099a 0x33c21c85df02a6 0x1ef2047c0db01be) (w 0x1a1a04bc21d12ae 0x1ac1548487011e 0x14f40a985b30c5e 0x18a421c85df0102))) (q (q (w 0x28e2035c623000e 0x6b413d823b0512 0x16410c821702d6 0x14f405b814d0d22) (w 0x18a40d085430102 0x23e05c8623000e 0x53405b806b00e5 0x10cc2f38097011e)) (q (w 0x2e431180070c52 0x1a4317803d0036 0x106c042406b801a 0x1ac232808588e2) (w 0x169c04b808f026a 0x18bc21981530bce 0x18a405c86230266 0x1a401e800d000e)))))) (q (q (q (q (q (w 0x1b7406389da80d7 0xa243a883b9011a 0x14f413e827b0452 0x5ac0a980810b66) (w 0xfc40c88150012 0x1a40358491050e 0x2e431180b7029a 0x6c00680070c52)) (q (w 0x102006c625007a 0x18a4311804d02e2 0x154200dc0b9000e 0x13640f5403d8442) (w 0x2042fa84330c0a 0x13cc1f083c6809b 0x9840e4406989ee 0x18bc24980b9009a))) (q (q (w 0x132a026c00d0fb6 0x128c45482a7064e 0x16fc2d084550cb6 0x10e42ef84330c0a) (w 0x2cc403406b89b2 0x1364409806b11ea 0x38c06f804d0d72 0x155421985e70c5e)) (q (w 0x13600687db02a6 0x14d428284bb0055 0x7740db852f058a 0x2e413085f7072a) (w 0xae31484330bf2 0x192035c24b0d19 0x14e42a484551152 0xc426540018002)))) (q (q (q (w 0x136440980010066 0x177c21985e70b7e 0x54c2aa813d0872 0x2b40ff862f0003) (w 0xac03584770166 0x11dc31480ad0166 0x18bc249804d0b1a 0x1f6c0a9855500c2)) (q (w 0x34316402b801a 0x6c41a28530809b 0x13cc1dc82fb0886 0x18a4118848909ee) (w 0x33c05c8623000e 0x215a032c0db01be 0x188c31487f3031e 0x54c2d980b9000e))) (q (q (w 0x20429e85f500ca 0x34015862f0926 0x136071862b009a 0x14f41ca87a30081) (w 0x2dc34880590102 0x179c272808e8083 0xac026862d0866 0x22a2015c00d00c2)) (q (w 0x9fc1b18685026e 0x37c06784950462 0x169c21985bf01b6 0x13604085f502a6) (w 0x72432282150d09 0x2e433884330b7e 0x19c4067804d001a 0xac00686b90172))))) (q (q (q (q (w 0xee41278516809b 0x13425a85e90a0a 0x2042fa807f0bf2 0x18605c86230462) (w 0x4a032c0b700d9 0x190424784230842 0x175406888f50ba2 0x179c25a83b30102)) (q (w 0x3c3ac40138866 0x1754059817306fe 0xd54320400f8102 0xecc00788f50026) (w 0x179c02684c3096a 0x188c01580610866 0xc4450400f8172 0x2c2fb8395015a))) (q (q (w 0x54c2aa813d0c46 0x130c0ff800f08ee 0x1eda009c0b90056 0x19dc36884cf0e22) (w 0x1f8420a8391088a 0x164105826107a2 0x54c23b8555027a 0x3c00680b90026)) (q (w 0x99c24d40318056 0x60c004830307aa 0xd3425a807111e2 0x1754125874f0d06) (w 0x4f402c84770102 0x34403581530aaa 0x2c01880b70c52 0x11dc0a98555027a)))) (q (q (q (w 0x3405c802b0026 0x92c3144013801e 0x2e4009866f07fa 0x9f2007c031001e) (w 0x1e1a009c40b1402 0x251c0d781990516 0x122c0b8857105de 0x23d42e885ad00d2)) (q (w 0x130c06f80db0272 0x2dc059842f0bea 0xac24a82470026 0x1884040853d0462) (w 0x62405c800d001e 0x3c310802b048e 0x1bf2018c00d092a 0x8144a38255065a))) (q (q (w 0x17dc1ca80ad0166 0xc45758477027a 0x54c2aa86210462 0xc600780810a7a) (w 0xf6154803d0dc9 0x17c49580130d0a 0x68c1bf840b00b2 0x20429e80cf01be)) (q (w 0x18ea009c1a10aea 0x111436888430d66 0x1f841e884150722 0x11dc2c680a70c52) (w 0x54c2aa801304d6 0x9dc145854c8027 0xbbc15481af0442 0x14f409c80b30ae2))))))))) (q (q (q (q (q (q (q (q (w 0x343bb86b90102 0xf2026c0e30172 0x1341bf827d00be 0x38c06f86b90eee) (w 0x15d4040853d0172 0x1a0a01ec00d0342 0x1282026c26b0496 0x13431688f102e2)) (q (w 0x16402d8629108e 0x4f42c680ad0166 0xc4009803d08ee 0x188401584c30172) (w 0x2042ea81530aaa 0x282007c00d001e 0x3c3ed40138846 0x5a402b888a801f))) (q (q (w 0x89404c8abd10d6 0x188c0a68073029a 0x102018c07b0172 0xa0411c8031019e) (w 0x1c31480b70266 0x2e43118231092a 0x1884055801a8063 0x214342401b8062)) (q (w 0x1c05e86288063 0xc405c8623007b 0x54c2d386230c52 0x96409a80b9000e) (w 0xfbc3134031819e 0x2dc0a985b30c5a 0x2e431180070c52 0x42417183fe8083)))) (q (q (q (w 0x1c9c3ce86e10606 0x104026c3631256 0x4cc018869100b2 0x188c0038629016e) (w 0x34007801b0172 0x7042b840318056 0x2dc09a862d02e2 0x14f431086230c52)) (q (w 0x3c00380310102 0x127202bc00d0172 0x28040588847096a 0x175429e80b90d0a) (w 0x54c2aa86bd0102 0x2dc348805b00be 0x15c3488059009a 0x4cc00d80310c42))) (q (q (w 0x2dc006802b0986 0x3c31180070c52 0xae575801b8172 0x16542258303039d) (w 0x54c2dd868d0836 0x18a405b869100b2 0xf405c8623000e 0xac05c86230082)) (q (w 0x1894007801b001a 0x2cc056830e801b 0xeec090400f816e 0x202c22588130696) (w 0x16ec21985e709b2 0x20c13d401b82a6 0xbc0b8805f04fa 0x76c29b81bc8057))))) (q (q (q (q (w 0x4e42b882ef006a 0x11c2017c0ad0166 0xc602e813d006e 0x15fc09d802b027d) (w 0x107c3d0402b8aae 0x128a01ac685047a 0x3430f4037888a 0x13620d86e88083)) (q (w 0x104a02bc86d0011 0x236c18d856107ce 0x136026862880bb 0x187c030c03b0201) (w 0x118c3dc4069801a 0x1ba420a8145081e 0x134006861f1056 0x13c0ef406980d2))) (q (q (w 0x1c5c40b404f83c6 0xabc25a828b051a 0x17e425183e304a6 0x161c2b985bf0bce) (w 0x195c32c865f00fe 0x255c251406d801a 0x1ce3a4875c80e3 0x167430e8957076d)) (q (w 0x181c20a891880f7 0xda041c59d0292 0x1b2042c5d312ae 0x18e2036c06900f6) (w 0x2b342e4407b8f36 0x1a40368268811b 0x28a444284f280db 0x4c25185f50a0a)))) (q (q (q (w 0x195c2c382310102 0x22047c499001a 0x119a041c7490106 0x20c314814501de) (w 0x23c04281530e12 0x20e034806d0986 0x2162c389d50945 0x17bc20a89df0175)) (q (w 0x1c2453680090722 0xba4088408f82a6 0x25c429808e812f 0x20c0068069010a) (w 0x25e20d8186811f 0x26c04b807f0b7d 0x1a4041808f0c52 0x20e118871e80ff))) (q (q (w 0x26b432782c902ed 0x240a2814b019e 0x1f5402c8148811f 0x26633c867504e6) (w 0x43a04dca6d1151 0x26420a80bb111e 0x195c2e4808d014a 0x15bc188408d801a)) (q (w 0x169c32e8125046a 0xfc41de409982a6 0x223c04c873b0012 0x22a40098415088a) (w 0x1c2432c85870ae6 0x126404085f502a6 0x18ea04cc3fb0462 0x1e2430e874d0c1e)))))) (q (q (q (q (q (w 0x286282867f10f6 0x2963ca87491165 0x33c536846f011d 0x284052814510a6) (w 0x125c00680990f2a 0x10cc30285f90b76 0x169c036808d0462 0x1a403f862f02a6)) (q (w 0x1fe20d857280db 0x1b4046c0f70c51 0x19c039406d80d2 0x1a413480b90082) (w 0x28a41cf857a80e7 0x127424785cf0766 0x12d4039862102e2 0x1b403486850026))) (q (q (w 0x175421985e70986 0x4404d40138102 0x1c24036807f0c52 0x15ca008c01302a6) (w 0x25440a44013812a 0x241a3814480e7 0x44248807b00e6 0x582008c04100da)) (q (w 0x144c51486f909b6 0xabc45484d90976 0x195c32c87470ae6 0x18142f381530e12) (w 0x634249407f8866 0x2e403f808d04c2 0x44034862f001a 0x188c034826900da)))) (q (q (q (w 0x276c2af40118172 0x209c1c287ca80d3 0x1b61b1824709a2 0x12541a180690c39) (w 0x1040ac815b00da 0xa74315406d8022 0x150c30e86250462 0x236c350407f8342)) (q (w 0x1b403f408f882a 0x1b6008804102b2 0x1fe26c845911dd 0x187204ac8c10011) (w 0x10cc302862500fe 0x564036862f00ff 0x1872036c0110082 0x5642518acf0cc6))) (q (q (w 0x1b4008804112ae 0x186c25a83c280db 0x44020815b0c5a 0xedc18989568133) (w 0x56c0ac861d00d2 0x4404c861f0922 0x1fa034c00d00da 0x18bc008804102b2)) (q (w 0x3f42f1401180d2 0x36431540698c0e 0x1efc31d406d8c3a 0x23c4ed407d80fa) (w 0x23e0ff819080ff 0x188204cc1850c41 0x7fc0eb409b82f2 0x2960e586208143))))) (q (q (q (q (w 0x1882055c17b0c41 0x7fc2f240b183e2 0x31e0ff88a4817b 0x1882066c7410c41) (w 0x7fc49840d1877e 0x3661b5862081af 0x188206dc7430c41 0x291c31040dd93ee)) (q (w 0x3862b1862081bf 0x1882071c73f0c41 0x7fc3c140e98d4e 0x3ce0ff86ba81df) (w 0x188207bc6a90c41 0x7fc36440fd8af2 0x4260ff81d48203 0x1882087c7530c41))) (q (q (w 0x7fc39241118e0a 0x48e0ff81e88243 0x1882092c1ff0339 0x1d84310412b8e1a) (w 0x4ce1f986208263 0x188209ac1510c41 0x1f9431041378d5a 0x50e2ff8620827f)) (q (w 0x1882075c0eb0c41 0x152c310414989a6 0x5462a986208297 0x18820acca330c41) (w 0x19c3104161852a 0x59610d862080cf 0x1882072c0e50c41 0x7fc3cf41739092)))) (q (q (q (w 0x5de4fa862082eb 0x5520bcc0070c51 0xf400841558ab2 0x7344d6417b8c5a) (w 0x257400441838b26 0x156c0aa4185829a 0x1de42bf842d065a 0x6d40bc81a10a86)) (q (w 0x61e20e850082ab 0x83c027878502a9 0x15d40a689d30d0e 0x10e42ef81a10a86) (w 0x276c011404f836a 0x440a680608047 0x5342ce40618082 0x11644ab859282ab))) (q (q (w 0x5e40aa81898c3a 0x18603080410022 0x1020aac0730011 0x1ac20c5c0110802) (w 0xb24293862b10aa 0x62c0c6c61d135a 0x18431284330c0a 0x121c0ab81548317)) (q (w 0x5560c3808307f2 0x1cc00481570045 0x5344ab81550922 0x1894020817b000e) (w 0x10cc2df862f0316 0x440bc80810bea 0x20c248415580c2 0x5540c64083890e))))))) (q (q (q (q (q (q (w 0x18142fa808300f6 0x440a684330102 0x184312804102f6 0x1c011407b8c5e) (w 0x274c29085928047 0x257406784870fb2 0x55c004814500e6 0x5ec0a689570046)) (q (w 0x10cc2df86250082 0x62c03d84390bbe 0x8e008817900c2 0x5b451f8487009d) (w 0x164361816b02de 0x45401180eb112e 0x5ec003814d001a 0x15d426186250082))) (q (q (w 0x440c5807b0342 0x10cc302862500da 0x10e42db81a10a86 0x2e4311806100f6) (w 0x461818758801b 0x79a011c2e50c3d 0xd8c2774041808e 0x21cc0cf80c6808f)) (q (w 0xe42027c4910352 0x27643b64061882a 0x1ce4d684a280db 0xeac20a84a500ad) (w 0x1ee20d839080af 0x522041c2a30019 0x1baa063c00d092a 0x26c09f81a706d2)))) (q (q (q (w 0x5a42f98a6f01ba 0x3444880450fd2 0xd144cf40c7818e 0x13642dc84cb088a) (w 0x3ae006845f0bc2 0x3ac30e84d90a1d 0x29ba08ac1ad0c5e 0x556262816b09ca)) (q (w 0x1e6416188fb0c39 0x3426c85050c22 0x320b6c4330c0a 0x5b4317416f8b96) (w 0x3208ac0c7022a 0x2a0c006416d847e 0x61e167800c82f7 0x320c5c1c70019))) (q (q (w 0x2244006418d83a2 0x64627f800c831f 0x32083c1070019 0x3e40064105820a) (w 0x40e081800c81f3 0x3207fc0ff0019 0x3d40064195856e 0x3b6076800c81eb)) (q (w 0x3207dc0fb0019 0x3c4006419785a6 0x66615d800c81e3 0x320cec2bd0019) (w 0x2654006419f8582 0x296052800c8347 0x320d2c2d10019 0x71400641af8566))))) (q (q (q (q (w 0x6ce15a800c8363 0x320dac7350019 0x211400641b78e7a 0x2f605e800c8377) (w 0x320dec8930019 0x33400641bf9132 0x346068800c819b 0x320e0c7ab0019)) (q (w 0x247400641c5909a 0x7264a6800c838f 0x320e5c8e90019 0x264c00641cd8e36) (w 0x36606c800c839f 0x320e8c1e50019 0x96c00641d394e6 0x75e425800c83ab))) (q (q (w 0x320ecc95f0019 0x37400641db930e 0x37e06f800c81bb 0x32073c08301cd) (w 0x1c3c00641dd8b36 0x78e158800c83bf 0x32071c0e30019 0x3a400641e585aa)) (q (w 0x79e14d800c81d3 0x320f4c6c70019 0x3cc00640ef81de 0x7ae4cf800c81e7) (w 0x320f8c6cd0019 0x190c00641ff8ed6 0x69e0d3800c8403 0x32087c10f0019)))) (q (q (q (w 0x1bec00642098b32 0x83e412800c8417 0x32108c7df0019 0x11400641218242) (w 0x8563c8800c808b 0x32085c10b0019 0x18c400641c38386 0x8663ba800c842f)) (q (w 0x3210dc7e90019 0x50c006413f827e 0x5260a4800c8287 0x320a5c14b0019) (w 0x92400642219052 0x89e12e800c844b 0x32115c2e70019 0xa44006422d950a))) (q (q (w 0x5860b0800c8463 0x32049c0930019 0x5cc00640e581ca 0x8d63d4800c82e7) (w 0x3211bc7370019 0x12c006405580aa 0xbe041802e801b 0x7aa015c0830055)) (q (w 0x5a2025c345088a 0x2c60e980838162 0x8640748a7f0261 0x3a607c819703ca) (w 0x16fa098c5fd0c91 0x255c3c6841b021a 0x74e1e883ea821b 0x7ae08a80c70926)))))) (q (q (q (q (q (w 0x18a431180650c3d 0x18a4304861e80cb 0x1960f580648473 0x19408a80e91579) (w 0xee420d87c681d3 0x2af208ac0a50ede 0x5e408a81eb81f2 0x19407480c70706)) (q (w 0x90c01e8650818f 0x19431180c702de 0x16409e861e80cb 0x3a60828008818f) (w 0x13c2032c0b900c9 0x1db208ac5a30a0a 0x15ac0a8801f803e 0x65c4d6858a82a3))) (q (q (w 0x8ee21986050586 0x18143178a6d10f5 0x12540a4823d8866 0x1a3426c8398847f) (w 0x8fe032823e848f 0x91a124c15d0aed 0x12540a4862f02aa 0x10cc2f3845f0bae)) (q (w 0x1b453c81308293 0x65c30f81c30c52 0x17cc0a88161045a 0x50c032821902d2) (w 0x8fc0c784930346 0x10cc2df81a10aae 0x5560cb8abc8263 0x5a42f9815102c2)))) (q (q (q (w 0x4c40d1818f0432 0x4c60a1823f00ca 0x89c004856b0161 0x8fc0a18131038a) (w 0x15dc00a86928163 0x26c0d186f1097a 0x68c10c8a7f02d2 0x19ba04dc4330b7e)) (q (w 0x8b2098c5a50d46 0x25c31481c30136 0x10cc2df8493047e 0x26e0588065031e) (w 0x5462f981e70c39 0x1d140fd83ef0069 0xd63118179000e 0x68c10c815102d1))) (q (q (w 0x26c121803502a3 0x10cc0a985f90b66 0x1c201ac0b1047e 0x1941058071935a) (w 0x2af204dc0350162 0xd601a809b0416 0x26e0e181fd0459 0x1a2c1a9801b0f85)) (q (w 0x136404d84cb0c52 0x6b409e84770016 0x17840d085570926 0x19430f818f08be) (w 0x18bc11f8035019e 0x164419400b831e 0x2dc2ca81410606 0xf432f401b831e))))) (q (q (q (q (w 0x155c20d801b0137 0x188c06781790342 0x2e01a80650016 0x20a00dc0650292) (w 0x20e10d8045018e 0x644099856b003d 0x20a00fc199038e 0x33c00d81a10aae)) (q (w 0x2af200dc00b006a 0x20e0a5856b03be 0x20c0328155003d 0x50c005801b0292) (w 0x362005c03500ca 0x1640a5401b8f36 0x6842ab8085027a 0x2c01a80cf00ca))) (q (q (w 0x2cc0568000803f 0x18a4035862f08ee 0x16fc0428131012e 0x33c032801f0866) (w 0x1a12000c00b006a 0x1a4401e868d0252 0x5e40a985bb016e 0x431180cf0136)) (q (w 0x601a80650016 0x2e0c781d50185 0x11dc2dd86c50d15 0x2d200fc62902a6) (w 0x4ec09e8033015e 0x6842ab8629003e 0xec40f98572803f 0x10cc2df81a10aae)))) (q (q (q (w 0x1d5a019c1530b4e 0x2e400040358b0e 0x196081810e8003 0x1ae000810301b5) (w 0x119c20d815700f9 0x16c42fa85bf022a 0xdb404084330772 0x40c314806b0ede)) (q (w 0x1254049806502e6 0x1d241b6406b8002 0x194035814d0222 0x24c24a810302e6) (w 0x163c31540658002 0x33c31489ad00d7 0x24c03280db01da 0x25c314407d8002))) (q (q (w 0x20e04984330b7e 0x196000806500fa 0x25740da80e30011 0x1960008065029a) (w 0x19c09f876300a9 0xf5c00c823680ab 0x15424986010d02 0x6603280010206)) (q (w 0x3ec00487630295 0x194000806700aa 0x124c0ca886080ab 0x1ebc03680db000a) (w 0x1540a181370126 0x20c00080650032 0x283202ac0010032 0x6440dd89570306)))))))) (q (q (q (q (q (q (w 0x4440a380e10ec6 0x6403280930c52 0x660008055029a 0x6407f80fb0309) (w 0x605c800100aa 0x63c11683d30edd 0x5a453f86f08033 0x84c33040558432)) (q (w 0x26f42e340658cbe 0x19e33086590cba 0x19ca036c18702d1 0x146c108407d8c22) (w 0x5400b81d08107 0x5e0be861e802b 0x18a2042c05914d5 0x17cc04240978ffa))) (q (q (w 0x1f40b482f90156 0xb0c0d181870c3e 0x2161108abc80fb 0x18a42aa807d0339) (w 0x54c0d384970626 0x18a420d846c8137 0x1872057c1530b66 0x26c058c243041e)) (q (w 0x1f74260409b8002 0x15ac1d384ab0672 0x18ba05ac099063e 0x121c22f85e1138e) (w 0x26c212822d044a 0x26e0d681a70002 0x125c00080530459 0x6411d40c3834e)))) (q (q (q (w 0x4052807d0c52 0x26c0a98555033a 0x2c40618005034e 0x1a1c3fc88a88033) (w 0x171438485e1068a 0x121c121815308be 0x83c3d9861d0c5e 0x1dba03ec1a70432)) (q (w 0x6403e40b187ae 0x660cf81ad0136 0x2ac0ac80591569 0x14c116816d02d2) (w 0xc4c31481a30032 0x54c2aa84970002 0x10fc337407d831e 0x17a422283b90782))) (q (q (w 0x18142fa867310f6 0x8a4219808100fa 0x418986290032 0x25a03ec18f092e) (w 0x8a411680f706da 0x125c0008019014a 0x63c03e80810bea 0x17cc03b8a6a8137)) (q (w 0x140b681690156 0x2940d1807d0136 0x462002c0010032 0x1544ab84f910ee) (w 0x140c8842500a6 0x6405281a30002 0x17cc40d82f6800b 0x8b40b681690156))))) (q (q (q (q (w 0x6bc0d1800100a6 0x125c0a88ac680ab 0x140a6824300aa 0x5a2002c019031e) (w 0x5dc1138019808a 0x9244d640558002 0x15203bc9570702 0x5dc0e54005800a)) (q (w 0x1974229858e80fb 0xe3430e801f0137 0x2d411680f1020a 0x125c00083130c52) (w 0x7e00280cf031e 0x8b4052c0f70471 0x125c0678001020a 0x1bfa061c18f000a))) (q (q (w 0x24430e840f082a 0x3dc11680f1018f 0x7c24b80050002 0x101206cc0c3031e) (w 0x30c06c86290152 0x7c0a985550b76 0x7e0c78005019e 0x2d411680f11579)) (q (w 0x2d60c784970002 0x18aa042c1950109 0x2dc34881790676 0x16cc2dd8085080a) (w 0x5e431180b502a6 0x63c00280cf003e 0x18a44d6807a803f 0x8b40f2810511ba)))) (q (q (q (w 0x7c00281b3084a 0x1f744e740b58002 0x30e3f087d301fa 0x155409e80590041) (w 0x30c116402182a6 0x19a061c001020a 0x3f419081a90042 0x860c781ad0132)) (q (w 0x8411681e5018d 0x140d980cf0186 0x8600f80b50002 0x14c24382230d0d) (w 0x40d68105045a 0x17840a987090c52 0x1405a802108be 0x7dc03340c3831e))) (q (q (w 0x6b406780210186 0x8605a818f000a 0x421281e51579 0x18bc192862a80cf) (w 0x3c443084870d0e 0x117c2f08007035a 0x6cc033818f032a 0x8455e8005010a)) (q (w 0x242c1d4401f803e 0x71c08581d90266 0x7740ef807d0402 0x7c00280010256) (w 0x19e0ee80048043 0x1bcc03ec19b0981 0x7411c809904e2 0x374033809905d6)))))) (q (q (q (q (q (w 0x7c00280cf0002 0x19e022806c803b 0x1b600280210106 0x11dc209828303f5) (w 0xbfc1ee80df0c3e 0x744066890b09c6 0x42c0ec816704be 0x7fc0cc81c703e2)) (q (w 0x33c0ef808300da 0x8400e801b003e 0x10ac00b401b800a 0x6c04c82eb00b2) (w 0x5e00f8001003a 0x2200dc12b0011 0x40828107014a 0x5c24b8005019e))) (q (q (w 0x3c407a801a803b 0x136422985b88037 0x26c05f86730cde 0xc4c314801b0c3a) (w 0x7c00280cf0002 0x6e00e8017092e 0x6e414f84150b3d 0x29fc03b89570aee)) (q (w 0x279409a81530e12 0x4f4314805905d6 0x1406780010152 0x155400e8497003e) (w 0x5c00d81530b76 0x3dc0ef86468043 0x1964202862906f6 0x16ec01086610cba)))) (q (q (q (w 0x125c00e801b02a6 0x140678001002e 0x77c00a800a802f 0x66412f8ac7157a) (w 0x5dc022816900ce 0x7c002814d0002 0x14c0ef400b802e 0x5c24b8abd0002)) (q (w 0x62002c0050016 0x1400081770436 0xa2002c0b9003e 0x12005c41501a6) (w 0xd042c9401583d2 0x255c11680b106e2 0x17cc53587630f5e 0x68c07281690156))) (q (q (w 0x38c3148001031e 0x15400a80050126 0x59c0728218802b 0x560028001002a) (w 0x14c06882f512b9 0x3ec00481650ec6 0x14000801501fe 0x18cc22689828003)) (q (w 0x832002c4a30372 0x117c38e89551406 0x18ac069880a802b 0x128c1d5882d068a) (w 0x187430f89ad029e 0x83c00481530b76 0x93424a818d03c2 0x1c1d58072802f))))) (q (q (q (w 0x3bc08082850076 0x5c0ce8197034a 0x91200bc001049a 0x44c1a28a0307ca) (w 0x111443386130c46 0x49c097814d02ba 0x117c38e81530b76 0x67411480810a7a)) (q (w 0x18ac12580968033 0x83413e861f0272 0x6455e86231406 0x14f422f871d092a) (w 0x67411480810bea 0x7bc11d819d0116 0x6b424a818b03ea 0x3ac4d1887a8033))) (w 0x2f431784330c0a 0x400b8019047a 0x40d68015035a 0x2f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(2,981870490874937376),(3,1761313),(5,7932514332894577287197),(6,129208119550066),(7,23576710133417695275835402),(8,196825936879654),(9,871610736874019198936977891360),(10,8486430115495793778730),(11,69519950053425959597719667),(17,11437692942273560895538),(18,57180443566113),(19,8043730759781178212385),(21,1072090532207275337998464704534),(22,122414291183444772564230166),(23,32040334496790677406572567),(24,12323713114164265476107),(25,409870998947749915),(26,8043708257726764417054),(27,14831714336),(28,3247018813574393225230),(29,14698537099),(30,6912663585),(31,1058472920589451378),(32,581901642010817710317032857633),(33,1360118426701742121),(35,71032472540147878844317811),(36,1666451720907939927),(37,120407060095051),(38,14631485472),(39,8671010146222164820015),(40,69823103431138356519755798),(43,581896805864601208052165320785),(46,1040449725315407986),(48,14563377184),(50,8634112141279501828126),(52,193524516716576),(53,981847946860093466),(55,118211392823431),(56,119860593131552),(58,391843406298734606),(60,13355924648407215955983),(61,6174728224),(62,1049465720193728689),(63,113809654857817),(64,420),(67,7181402191),(70,14362984480),(71,1035927981061619759),(74,972895730904744074),(75,1666451723256750130),(79,396360202615783438),(80,1053936882281431087),(81,7785504860),(87,8043744286523784060998),(92,183),(93,10671571097),(94,128657021624367),(106,85772108226592),(107,8523413684433464639535),(115,3320540048901900681222),(116,120406926246022),(118,10671595675),(119,1053940179675463727),(120,10537361555),(121,8633769856713981050927),(124,14698127515),(127,10671579275),(129,14698143899),(132,70730241085224981237751855),(134,69520835506141545320038432),(139,1711431082534215707),(142,113810125045899),(143,62265509129004514824896534),(144,1053962723153567791),(145,1053939631060500527),(146,833264348562579503),(152,981897980678684704),(158,1288047087694594062),(169,428),(175,206715904385080),(183,14698234013),(186,71032915266509249379713071),(188,704545),(189,12148170866),(191,1245217),(192,70730241089747271422132338),(195,1548469),(196,13825704023),(197,15772000427),(198,15771984011),(200,98415552807026),(201,1040451924875927666),(202,12013887643),(203,1548445),(206,12617924762),(208,432),(216,11611234443),(217,12684976283),(218,10738720915),(219,10671579270),(222,129205234016395),(223,15772000410),(224,120960977617043),(225,124259243548786),(228,129207784259738),(230,93468824322163),(231,120409141100703),(233,124259512541298),(235,129207314825355),(237,120410080772243),(240,129207784661199),(241,101166882201753),(243,96768365928601),(244,1302685),(245,120407127711777),(252,129207784415402),(255,846776797584769139),(259,8080642292013920764018),(260,14698152095),(261,11409793178),(263,11946664090),(266,819748601005752435),(267,6936498252499659743319),(272,14698299549),(274,15167807602),(275,12148097178),(277,465496586640511594948123082766),(279,1017933926738837618),(280,66497856874319423049252979),(282,120410953302163),(288,193520221224992),(297,13872987458213014601758),(306,972877036053012616),(308,14631419936),(309,355810211233259546),(310,1103506163989913714),(311,65591162518627196704292979),(315,1396146674501828646),(318,1396146124410372118),(332,34759827421229969580310534),(357,4340945741489597362302450498011150),(358,1058472919448469618),(366,129207784276138),(382,14832845001),(390,83566574952471),(393,127008761372879),(407,986402131404865678),(409,8080619703639388446734),(413,103367400738063144695619599),(438,579422134970316159343226077299),(439,8634058125027780444298),(447,17594266599438),(448,193520221159456),(456,6174736416),(462,7718240312),(478,1053963273782313099),(487,120410819158130),(488,120410953375858),(500,193520221225040),(506,12765664863547799822362),(515,30790016974870),(517,355810211233259542),(536,85769625231420),(537,413),(540,416),(552,7785373773),(558,121510733349021),(559,424),(561,113810192195723),(568,183623744045070),(571,17594266632214),(574,7181500496),(575,517972787932479526),(576,63779392733266),(584,129208120270962),(586,15436898419),(587,15705333875),(598,15975591962414267187214),(606,15638249687),(619,1058470170803470504),(622,134155586650226),(631,8080637785666051260531),(637,134155586912370),(641,7785472088),(654,7718273084),(657,503669412980869863688796451468990805827628),(663,213856219643910),(670,3449143),(671,1058472920454586482),(672,26391433527334),(675,11437373169657520111647),(679,3383583),(682,3514655),(683,3547423),(696,463901001343385614),(703,3547447),(704,8486430102296889712670),(710,10551929453568162258970),(711,517964540790104090),(712,66196436950010233708871694),(713,6174728272),(723,3514703),(724,24181431311140196295327758),(729,3514711),(730,3383643),(732,7718404188),(733,3514715),(734,63145794013751172247063839162172342312),(736,1819482840048721960),(746,3449191),(747,3481959),(751,3416427),(752,3481963),(756,203417369329714),(760,63228496011351),(762,3449203),(776,7718395964),(778,14026629168),(794,6107619408),(795,963870386016215063),(798,104579684166878301086433358),(805,515045622238861879591110434838),(817,5301862429),(840,247715023680618510),(849,6107562016),(853,3449209),(855,1058473471284658290),(857,119311441690777),(862,10551893420373029634070),(864,1693416687648833561),(869,183623744012302),(873,15638077608),(874,127008761249990),(878,12617969311018801094687),(879,12765849523776905732127),(881,127007485706326),(884,14630453280),(885,8670956114024571551858),(887,193520154116128),(890,1058472920253874290),(896,12416549017),(900,3514721),(910,3481903),(916,117659958714422),(920,213310893555784),(934,119860592615502),(940,196819494158374),(941,8633787858466026315806),(943,116560246309013),(947,1040445877024571527),(958,193520221216800),(969,13208332681418425950255),(971,113810192195719),(973,129207784136843),(984,208914390679612),(986,113810125045895),(989,8523328116583991533599),(998,118211594543239),(1008,120411020517490),(1016,120410617782426),(1026,199018786078794),(1028,127008023134415),(1051,981870486713802783),(1064,124257230536818),(1066,958579),(1069,127558852591655),(1070,986406527370879090),(1071,120410952908914),(1072,8338910223695174844530),(1073,127008023134343),(1079,113257550340174),(1085,208914927673436),(1090,222108463186019),(1094,127008761258150),(1095,127008090284167),(1101,1824008982013550664),(1133,127008090284239),(1145,118211392684167),(1173,1058466322848104590),(1192,127008760782983),(1194,113260301246479),(1195,1687633),(1233,115459191160925),(1238,14631010397),(1261,14362542169),(1281,126456051392551),(1321,1823983689688825871),(1334,1785949),(1366,128656685768782),(1369,108203104088588605979025455),(1370,10552249226735435120654),(1371,10469253151),(1374,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573286 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6600b84950391 0x6e30884310d1d 0x6c28e84450381 0x7fc10a82c3017a) (w 0x400c80170416 0x66102827c802f 0x6e1bf802f0279 0x15040218a530b81)) (q (w 0x5c422f871d0ae2 0x54c2aa801a803b 0x9f4056801c8037 0x20429e817104ee) (w 0x12e41ef889a803b 0x13b427585b90b9e 0x13cc10f84df0916 0x179c28285e90a46))) (q (q (w 0x2042fa853d0866 0x94400e862c803f 0x6740d682290c3e 0x400b8187044e) (w 0x5c42a040178c46 0x86144815e803b 0x244044826f081d 0xb740ca88f30012)) (q (w 0x1640c381670f36 0x1d64195800e8053 0x84014886f0a06 0x1634314862d02e2) (w 0x175c21985f9092a 0x16c23b826b08be 0x33c0a98555027a 0xa63118001002e)))) (q (q (q (w 0x140c19584210b79 0x94c25a8759051a 0x197c32a81710a0a 0x17e430285d70052) (w 0x4219845f0bce 0x30430d402984a2 0x240d58091081e 0xbdc47984bd011e)) (q (w 0x7410e802100b2 0x7fc0d6818b02d2 0x12543cd84330bf2 0x740d981f8803b) (w 0x18a43168627092a 0x9ac014858d014e 0x54c2aa813d08ee 0x188c0008017019e))) (q (q (w 0x1c24009401d8c3e 0x12dc00740138b4e 0x5c43178ab308fe 0x11dc135845f0bae) (w 0x54c2aa813d00b6 0x5c00e862d019e 0x33c256400f8002 0x8600081a1002e)) (q (w 0x16410186150745 0x19440283450042 0xc0c3ad845f0bc2 0x5c400e866108fe) (w 0xa6000800f0cbe 0xa432c80790041 0x11fc3ad845f0bc2 0x197c0b8801d0cc2))))) (q (q (q (q (w 0x3e3118001001e 0x6842ab858d0dc5 0x8603a8628803b 0xf4c0e6818d0011) (w 0x7a014c88f081e 0x10541ce828b04ea 0x4f40678029003f 0x12640d0837f0aae)) (q (w 0x3c01080010986 0x54c2d386ca8043 0x18f4114820e8053 0xee401486830bd2) (w 0x16ec208840f0606 0x7c04085f502a6 0x4f4067837f0986 0x2dc31481a10aae))) (q (q (w 0x424c802106fe 0x44aa861f001e 0xcc01880e6803f 0x54c2d385550cc6) (w 0x4f41bf80b3015a 0x8c2010c1530aaa 0x46c161864d02ba 0x18ec2dc8525088a)) (q (w 0x33c0108aad10de 0x15541bf813d014e 0x2554219860502a6 0x7e30f801f0002) (w 0x121c1dc85050901 0x2dc31483131012 0x1054028402186fe 0xb4442402991b6)))) (q (q (q (w 0xa4314862b0be2 0x155406781391256 0x16424c8153003a 0x130c000801f0042) (w 0x80c3254029801e 0x136423e84eb0756 0x132a016c4330bce 0x3bc1a282290032)) (q (w 0x164000803b065e 0x10e42ef81a10afe 0x14bc22787308033 0x8cc43d84b908a2) (w 0x6404b88550c56 0x17c02d802d09b2 0x2042fa84330c0a 0x7409c862f019e))) (q (q (w 0xa424b831300b2 0x4007801f0042 0x3e05c86230c3e 0x223426781db09dd) (w 0x8c413e845d02d6 0x8840b781970452 0x188c003814d01f2 0x15fc31180b7156e)) (q (w 0x6600781790342 0x7630e8117023d 0x7e0bc86df106d 0x1af40678049041d) (w 0x17d40a98555016e 0x85a010c1790102 0x8443786830e9a 0x188c00f819702f2)))))) (q (q (q (q (q (w 0x6400fc1530b76 0x42200cc001001e 0x3e40b7836d0362 0x2dc003801d0242) (w 0x6421986050c46 0x7c000800f02f2 0x47a00cc001001e 0x40bc8623016e)) (q (w 0x3c00c8017019e 0x2adc00740198172 0x1c0208046803b 0x1d9a00fc0f9001e) (w 0x58c17b81250da6 0x48c44680d7094e 0xc5400f84970212 0x5bc0cb823108ba))) (q (q (w 0x400e80f90442 0xec0078007029a 0x5a00ec0190172 0x3c05c801d03d6) (w 0x1874069858e803b 0x7e0bc8837135a 0x5ac17b807d095d 0xbf4203827d0512)) (q (w 0x53410782310452 0x15fc0cb80b90c46 0x115c14c40218342 0x9436e83e90972) (w 0x17c3b383ab0836 0x1a44004805900b6 0x6f401080cf01e2 0x16cc38481970002)))) (q (q (q (w 0x2e431180b702a6 0x25441b7402182f2 0x125c06b86d50006 0x6405783030042) (w 0x74003801f0172 0x1a32001c001001e 0x16cc19d8019807a 0x188c05b869102a6)) (q (w 0x5c06781790172 0x3c00e80030172 0x3e0db80038c3e 0x7a40a9870900d1) (w 0x1c200bc0030176 0xc00b810301da 0x7e1b18234803b 0x5c00e806f001d))) (q (q (w 0x6dc00b400f8006 0x56c3cb40218006 0x18fc14786c08053 0x16d435583f50cde) (w 0x276c12085bf0b86 0xa44d680b90c52 0x33c08180ed0042 0xc00e800f002e)) (q (w 0x5340a28002801f 0x1ac0bc4017801e 0x40c07689ad019e 0xe001800f002e) (w 0x188c313830d0815 0x40c42f400f8002 0x73c42e8180802f 0xac0d0401d8206))))) (q (q (q (q (w 0xae24881e08043 0xc01d801f040d 0x1a140318332803f 0x6a016c0010cbe) (w 0x3c30f401b80c6 0xce41d3400f8172 0xc7c4a886af059a 0x3411288610322)) (q (w 0x40ba84910056 0x142015c0030172 0x3c24c807f014e 0x18fc0c98636805f) (w 0x16fc01786ef00a2 0x126403f80b90866 0x188c30f8003001e 0x84000400f8172))) (q (q (w 0xc3431680218006 0x2e4311861f001e 0xe4402b8004801f 0x3c037801703d2) (w 0x5c4d680710006 0x5e007800303d2 0x3c31481e901a9 0x3ca00bc017005f)) (q (w 0xc00087b5023a 0xe4420a80948063 0xc407f80030386 0xc60f489ad0926) (w 0xf4416189a30f61 0x763178103003a 0x7a400e89570009 0xc2198605001e)))) (q (q (q (w 0xc007805d000b 0x1600b8004803b 0x124c00281d30061 0x5c0078003003a) (w 0x642002c17f005e 0xf44117853f03ae 0x1762007c0030922 0xc3f040138026)) (q (w 0x14fc0e18008802f 0x1a3200ec0030922 0x28a00dc6830036 0xbe0bc80250a2a) (w 0x18ac30e800b0721 0xb2a005c0070c3e 0x8a41a280cf0b52 0x1c0442884d7037e))) (q (q (w 0x32c13282890542 0x2e4027861f000a 0x4001849112aa 0x13ec1e7875e8063) (w 0xbcc064826d09ba 0xce002800302ba 0x1c0455e818b02dd 0x255c01980cb0062)) (q (w 0x1244007803f009e 0xc05c80050002 0x2401b83bc801f 0x48400383d110c6) (w 0xc4ab8001001e 0x164c0258470801f 0x2af40a985a70c4e 0x255c0078629011a))))))) (q (q (q (q (q (w 0x127a007c00112aa 0x16040b884b50026 0x10bc32a86590cbe 0x4e05c800f0002) (w 0x16fc30e84590701 0xc64aa8ab50a9e 0xc0c25685db0f25 0x121c3f88413019e)) (q (w 0xb400b81d30d66 0xc003862307a2 0x3c0008955000a 0x164434240078172) (w 0x65c07c83b90456 0x255401880b7021a 0x3c05c800112ae 0x1ca4184809e802f))) (q (q (w 0x4c00b866b0ce2 0x1c31484c312aa 0x4e00780b90002 0x62c0b4821d03cd) (w 0x8840b7803902f6 0x4c55e86270836 0x1400180070c52 0x232003c00112aa)) (q (w 0xc007849303a6 0x6b400a4007800e 0x3c0038abd02de 0x4c2003c0b90002) (w 0x44aa800700ea 0x3400e86290c3e 0x1bd2007c0b90006 0x2af401380c5013a)))) (q (q (q (w 0x7401f800f029a 0x1244006804f044a 0x2e400280030002 0x1a8c00d400d800e) (w 0x4c401a89570986 0x2e40038001001a 0x188c31a8018801f 0x255c006800f02f2)) (q (w 0x21a006c0070172 0x18bc31586270896 0x822003c007001a 0x9a4003800502b6) (w 0x3e01e862c801b 0x7a4006818902f1 0x1ec3144007800e 0x407480f2801b))) (q (q (w 0xf4400f87cd0006 0x32009c03b0006 0x1c009861d08b2 0x344d6800a801b) (w 0x1df2005c00d009a 0x7b4384812d088a 0x65c00080a102a6 0x3e40b7803b02ba)) (q (w 0x1400380130c52 0xd8c375400d8016 0x88407c800d0027 0x2e00580070006) (w 0x29b4003806111b5 0x1042006c00b009a 0x8405b86290022 0x1054311862d1406))))) (q (q (q (w 0x1754005861f0dd2 0x3400080b90102 0xa242bf80228017 0x409181e30342) (w 0x2e43118179000a 0x8a40b780070076 0x4c0058abd0442 0x1c001822101f2)) (q (w 0x216a000c00b157a 0xbc30f85470f76 0x106c01284b314da 0x6842bf862302f2) (w 0x2e4003802b0c5e 0x188c00780010016 0x22000c0b90016 0x56c23181b50052))) (w 0x8007000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h95 h96 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u56 := (R (R (R Z3914 u8 8) u72 72) u120 120)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2573286 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1130,Z2192,Z3866⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R (R u48 Z2459 48) u64 64),Z4103⟩,⟨Z659,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2964 u123 123) u125 125),Z659⟩,⟨Z960,(R u98 Z1938 98),Z3585,Z960⟩⟩,⟨⟨(R Z139 u75 75),(R u56 Z1189 56),(R u60 (R u48 Z2235 48) 60),(R (R Z3900 u8 8) u72 72)⟩,⟨(R Z510 u66 66),(R u96 Z1437 96),(R (R Z2620 u55 55) u59 59),(R Z510 u66 66)⟩,⟨Z701,Z1792,(R u62 Z3197 62),Z701⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3670,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1268,(R (R Z2326 u111 111) u125 125),Z3934⟩,⟨Z609,(R (R Z1499 u95 95) u125 125),(R (R (R Z2699 u114 114) u120 120) u124 124),Z609⟩,⟨Z750,(R u98 Z1841 98),Z3337,Z750⟩,⟨Z1052,Z2076,Z3759,Z1052⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R (R Z2378 u112 112) u126 126),Z3976⟩,⟨Z633,(R u63 Z1569 63),Z2789,Z633⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1888,Z3495,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3806,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1153 u55 55),Z2198,Z3875⟩,⟨(R u65 Z437 65),Z1394,Z2499,Z4111⟩,⟨Z665,Z1763,(R u62 Z2971 62),Z665⟩,⟨(R Z964 u81 81),(R u98 Z1949 98),Z3595,(R Z964 u81 81)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1235,Z2258,(R (R Z3907 u8 8) u72 72)⟩,⟨Z519,Z1464,(R (R Z2642 u119 119) u123 123),Z519⟩,⟨Z719,(R u34 Z1800 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z719⟩,⟨(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),Z3688,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,(R u48 Z2331 48),Z3944⟩,⟨(R Z615 u75 75),(R u62 Z1510 62),(R (R Z2722 u55 55) u61 61),(R Z615 u75 75)⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1855,Z3385,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨Z1059,(R Z2088 u33 33),Z3763,Z1059⟩⟩,⟨⟨Z341,(R u82 Z1331 82),(R u63 (R u48 Z2390 48) 63),Z4034⟩,⟨Z645,(R u128 (R u96 Z1645 96) 128),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z645⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1898,Z3521,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3827,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1161,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3882⟩,⟨(R u65 Z450 65),(R u60 Z1414 60),Z2525,Z4130⟩,⟨Z669,(R Z1770 u33 33),(R (R (R Z3017 u114 114) u124 124) u126 126),Z669⟩,⟨(R Z969 u81 81),Z1965,Z3632,(R Z969 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2285,(R (R Z3915 u8 8) u72 72)⟩,⟨Z528,(R Z1473 u61 61),(R (R Z2646 u119 119) u123 123),Z528⟩,⟨Z723,(R u98 Z1827 98),Z3318,Z723⟩,⟨Z1032,(R u56 (R u48 Z2019 48) 56),Z3719,Z1032⟩⟩,⟨⟨Z281,Z1288,(R u62 Z2337 62),Z3955⟩,⟨Z621,(R u96 Z1528 96),(R (R Z2747 u119 119) u125 125),Z621⟩,⟨(R u48 Z784 48),Z1868,Z3463,(R u48 Z784 48)⟩,⟨Z1069,Z2102,Z3774,Z1069⟩⟩,⟨⟨Z345,Z1341,(R u63 Z2398 63),Z4044⟩,⟨Z650,(R u128 (R u96 Z1650 96) 128),(R (R Z2933 u59 59) u61 61),Z650⟩,⟨Z935,(R Z1904 u97 97),Z3540,Z935⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3833,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),(R u48 Z2228 48),Z3886⟩,⟨Z491,(R u96 Z1425 96),Z2594,Z491⟩,⟨Z675,Z1781,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z675⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),Z3642,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1262,(R Z2302 u61 61),Z3924⟩,⟨Z565,(R Z1494 u95 95),(R u60 (R u56 Z2664 56) 60),Z565⟩,⟨Z735,(R u98 Z1837 98),Z3327,Z735⟩,⟨(R Z1044 u17 17),Z2064,Z3738,(R Z1044 u17 17)⟩⟩,⟨⟨Z300,Z1311,(R u62 (R u48 Z2345 48) 62),Z3969⟩,⟨Z628,(R u96 Z1540 96),(R u62 (R u56 Z2755 56) 62),Z628⟩,⟨(R u96 Z806 96),Z1881,Z3471,(R u96 Z806 96)⟩,⟨(R Z1074 u81 81),(R Z2112 u97 97),Z3791,(R Z1074 u81 81)⟩⟩,⟨⟨(R Z349 u72 72),(R Z1364 u59 59),(R u48 Z2448 48),Z4055⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2958,Z654⟩,⟨Z949,(R u34 Z1918 34),Z3560,Z949⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3858,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1132,(R Z2193 u59 59),Z3868⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R u48 Z2460 48) u64 64),Z4104⟩,⟨Z660,Z1746,Z2965,Z660⟩,⟨Z961,(R u98 Z1942 98),Z3586,Z961⟩⟩,⟨⟨Z175,(R u96 Z1210 96),(R u60 (R u48 Z2240 48) 60),(R (R Z3901 u8 8) u72 72)⟩,⟨Z513,Z1447,Z2623,Z513⟩,⟨Z703,(R Z1794 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z703⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),Z3680,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R (R Z2328 u111 111) u125 125),Z3935⟩,⟨(R Z612 u75 75),Z1500,Z2700,(R Z612 u75 75)⟩,⟨Z752,Z1850,Z3339,Z752⟩,⟨Z1053,Z2077,Z3760,Z1053⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R (R Z2379 u112 112) u126 126),Z3978⟩,⟨Z634,(R u63 Z1571 63),(R (R (R Z2805 u114 114) u120 120) u126 126),Z634⟩,⟨(R u82 Z906 82),Z1892,Z3496,(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3808,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1154 u55 55),(R (R Z2217 u111 111) u123 123),Z3877⟩,⟨(R u65 Z440 65),(R u60 Z1398 60),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4114⟩,⟨Z666,Z1764,(R u62 (R u60 Z2977 60) 62),Z666⟩,⟨(R Z965 u81 81),(R u98 Z1950 98),Z3596,(R Z965 u81 81)⟩⟩,⟨⟨Z194,Z1236,(R (R Z2270 u112 112) u124 124),(R (R Z3908 u8 8) u72 72)⟩,⟨Z522,(R Z1469 u61 61),(R Z2643 u119 119),Z522⟩,⟨Z720,(R u34 Z1801 34),(R u63 Z3246 63),Z720⟩,⟨Z1021,Z2011,Z3697,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u81 81),(R u62 (R u48 Z2332 48) 62),Z3945⟩,⟨(R Z616 u75 75),(R u62 Z1519 62),(R (R Z2724 u55 55) u61 61),(R Z616 u75 75)⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1860,Z3445,(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨Z1063,Z2091,Z3764,Z1063⟩⟩,⟨⟨Z342,(R u82 Z1332 82),(R u63 (R u48 Z2392 48) 63),Z4038⟩,⟨Z646,(R u128 (R u96 Z1647 96) 128),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z646⟩,⟨Z917,(R Z1900 u97 97),Z3524,Z917⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3829,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1167,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3883⟩,⟨(R u65 Z452 65),(R Z1415 u32 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4153⟩,⟨Z670,Z1777,(R u60 Z3085 60),Z670⟩,⟨Z970,Z1971,Z3633,Z970⟩⟩,⟨⟨(R u1 Z207 1),Z1251,(R Z2297 u61 61),Z3918⟩,⟨Z529,Z1478,Z2647,Z529⟩,⟨Z724,(R u98 Z1828 98),Z3319,Z724⟩,⟨Z1037,(R u56 (R u48 Z2025 48) 56),Z3722,Z1037⟩⟩,⟨⟨Z282,(R u18 Z1290 18),(R u62 Z2339 62),Z3963⟩,⟨Z622,(R u96 Z1529 96),(R (R Z2748 u119 119) u125 125),Z622⟩,⟨(R u48 Z790 48),Z1872,Z3464,(R u48 Z790 48)⟩,⟨(R Z1070 u81 81),Z2103,Z3784,(R Z1070 u81 81)⟩⟩,⟨⟨Z346,Z1342,(R u63 Z2401 63),Z4045⟩,⟨Z651,(R u128 (R u96 Z1651 96) 128),(R (R Z2934 u59 59) u61 61),Z651⟩,⟨Z937,(R u34 Z1906 34),Z3542,Z937⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3835,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),(R u60 (R u48 Z2229 48) 60),(R (R Z3895 u8 8) u72 72)⟩,⟨Z497,(R u96 Z1426 96),(R (R Z2615 u55 55) u59 59),Z497⟩,⟨Z681,Z1789,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z681⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),Z3644,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1264,Z2320,Z3928⟩,⟨Z604,(R (R Z1495 u95 95) u125 125),(R u60 (R u56 Z2665 56) 60),Z604⟩,⟨Z747,(R u98 Z1838 98),Z3328,Z747⟩,⟨(R Z1046 u17 17),Z2065,Z3739,(R Z1046 u17 17)⟩⟩,⟨⟨Z314,(R u82 Z1316 82),Z2362,Z3970⟩,⟨Z630,(R Z1551 u126 126),(R u62 Z2762 62),Z630⟩,⟨(R u96 Z809 96),Z1882,Z3488,(R u96 Z809 96)⟩,⟨(R u18 Z1077 18),(R Z2114 u97 97),Z3792,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z350 u72 72),(R Z1366 u59 59),(R u48 Z2450 48),Z4059⟩,⟨Z656,(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z656⟩,⟨Z950,(R u98 Z1932 98),Z3566,Z950⟩,⟨(R u82 Z1121 82),Z2170,Z3860,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1141,(R Z2195 u59 59),Z3873⟩,⟨(R u1 Z424 1),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R u48 Z2461 48) u64 64),Z4108⟩,⟨Z663,Z1751,(R u62 (R u60 Z2966 60) 62),Z663⟩,⟨Z962,(R u98 Z1943 98),Z3589,Z962⟩⟩,⟨⟨Z176,(R u96 Z1213 96),(R u60 (R u48 Z2242 48) 60),(R (R Z3902 u8 8) u72 72)⟩,⟨Z517,Z1453,Z2636,Z517⟩,⟨Z704,(R Z1795 u97 97),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z704⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3684,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1274,Z2329,Z3937⟩,⟨(R Z613 u75 75),(R u62 Z1507 62),Z2710,(R Z613 u75 75)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1852,Z3341,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨Z1057,Z2080,Z3761,Z1057⟩⟩,⟨⟨(R Z323 u8 8),(R u82 Z1328 82),(R u63 (R u48 Z2385 48) 63),Z4017⟩,⟨Z637,(R u63 Z1572 63),(R u56 Z2871 56),Z637⟩,⟨(R u82 Z907 82),Z1893,Z3500,(R u82 Z907 82)⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3823,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1155 u55 55),(R (R Z2218 u75 75) u111 111),Z3880⟩,⟨(R u65 Z441 65),(R u60 Z1403 60),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4127⟩,⟨Z667,Z1765,(R u62 (R u60 Z2978 60) 62),Z667⟩,⟨(R Z966 u81 81),Z1958,Z3613,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),Z1242,(R (R Z2275 u112 112) u124 124),(R (R Z3912 u8 8) u72 72)⟩,⟨Z524,(R Z1470 u61 61),(R Z2644 u123 123),Z524⟩,⟨Z721,(R u34 Z1810 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z721⟩,⟨Z1023,(R u48 Z2013 48),Z3706,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R Z1285 u81 81),(R u48 Z2333 48),Z3949⟩,⟨Z617,(R u62 Z1520 62),(R (R Z2726 u55 55) u61 61),Z617⟩,⟨Z777,Z1866,Z3456,Z777⟩,⟨Z1064,Z2093,Z3765,Z1064⟩⟩,⟨⟨Z343,(R u82 Z1334 82),(R u63 Z2394 63),Z4039⟩,⟨Z647,(R u128 (R u96 Z1648 96) 128),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z647⟩,⟨Z922,(R Z1901 u97 97),Z3525,Z922⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z3830,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),Z2223,Z3884⟩,⟨Z459,(R u96 Z1421 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155⟩,⟨Z671,Z1778,(R u60 Z3086 60),Z671⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z3639,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1256 u17 17),(R Z2299 u61 61),Z3919⟩,⟨Z530,Z1481,(R u60 (R u56 Z2652 56) 60),Z530⟩,⟨Z726,(R u98 Z1829 98),Z3321,Z726⟩,⟨Z1038,(R u56 (R u48 Z2028 48) 56),Z3733,Z1038⟩⟩,⟨⟨Z293,(R u18 Z1299 18),(R u62 (R u48 Z2341 48) 62),Z3964⟩,⟨Z625,Z1534,(R (R Z2750 u119 119) u125 125),Z625⟩,⟨(R (R Z798 u8 8) u32 32),(R Z1874 u33 33),Z3465,(R (R Z798 u8 8) u32 32)⟩,⟨(R Z1071 u81 81),Z2106,Z3787,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z347 u72 72),Z1344,(R u63 Z2402 63),Z4053⟩,⟨Z652,(R u128 (R u96 Z1652 96) 128),(R (R Z2935 u59 59) u61 61),Z652⟩,⟨(R Z940 u17 17),(R u34 Z1910 34),Z3543,(R Z940 u17 17)⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3837,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1182,(R u48 Z2230 48),(R (R Z3896 u8 8) u72 72)⟩,⟨Z498,Z1428,(R (R Z2616 u55 55) u59 59),Z498⟩,⟨Z694,Z1790,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z694⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z3651,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1265,(R (R Z2323 u111 111) u125 125),Z3929⟩,⟨Z606,(R (R Z1496 u95 95) u125 125),(R (R (R Z2694 u114 114) u120 120) u124 124),Z606⟩,⟨Z748,(R u98 Z1839 98),Z3333,Z748⟩,⟨(R Z1048 u17 17),Z2067,Z3756,(R Z1048 u17 17)⟩⟩,⟨⟨Z315,(R u82 Z1319 82),Z2364,Z3971⟩,⟨Z631,(R u63 Z1566 63),(R u62 (R u56 Z2767 56) 62),Z631⟩,⟨(R u96 Z815 96),Z1886,Z3491,(R u96 Z815 96)⟩,⟨(R u18 Z1081 18),(R Z2115 u97 97),Z3801,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z351 u72 72),(R Z1367 u59 59),(R (R u48 Z2456 48) u64 64),Z4060⟩,⟨Z657,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z657⟩,⟨Z951,(R u98 Z1936 98),Z3575,Z951⟩,⟨Z1126,Z2174,Z3861,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1151 u55 55),(R Z2196 u59 59),Z3874⟩,⟨(R u1 Z426 1),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2488,Z4109⟩,⟨Z664,Z1753,(R u60 Z2969 60),Z664⟩,⟨Z963,(R u98 Z1948 98),Z3591,Z963⟩⟩,⟨⟨Z187,(R (R Z1231 u72 72) u120 120),Z2253,(R (R Z3906 u8 8) u72 72)⟩,⟨Z518,Z1455,(R (R Z2641 u119 119) u123 123),Z518⟩,⟨Z718,(R Z1796 u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z718⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),Z3686,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R u48 Z2330 48),Z3940⟩,⟨(R Z614 u75 75),(R u62 Z1509 62),(R (R Z2721 u55 55) u61 61),(R Z614 u75 75)⟩,⟨(R (R Z774 u95 95) u111 111),Z1854,Z3376,(R (R Z774 u95 95) u111 111)⟩,⟨Z1058,(R Z2086 u33 33),Z3762,Z1058⟩⟩,⟨⟨Z340,(R u82 Z1329 82),(R u63 (R u48 Z2388 48) 63),Z4024⟩,⟨Z643,(R u63 Z1573 63),(R u56 Z2872 56),Z643⟩,⟨(R u82 Z910 82),Z1894,Z3506,(R u82 Z910 82)⟩,⟨Z1100,(R u98 Z2145 98),Z3826,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1156,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3881⟩,⟨(R u65 Z449 65),(R u60 Z1404 60),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4128⟩,⟨Z668,(R Z1768 u33 33),(R (R (R Z3012 u114 114) u124 124) u126 126),Z668⟩,⟨(R Z967 u81 81),Z1962,Z3620,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,Z2276,(R (R Z3913 u8 8) u72 72)⟩,⟨Z525,(R Z1471 u61 61),(R (R Z2645 u119 119) u123 123),Z525⟩,⟨Z722,(R u98 Z1826 98),Z3317,Z722⟩,⟨Z1025,(R u48 Z2016 48),Z3716,Z1025⟩⟩,⟨⟨(R (R Z269 u2 2) u8 8),(R Z1286 u81 81),(R u62 Z2335 62),Z3951⟩,⟨Z618,(R u96 Z1527 96),Z2745,Z618⟩,⟨(R u48 Z781 48),Z1867,Z3460,(R u48 Z781 48)⟩,⟨Z1065,Z2096,Z3773,Z1065⟩⟩,⟨⟨Z344,Z1337,(R u63 Z2396 63),Z4040⟩,⟨Z648,(R u96 Z1649 96),Z2912,Z648⟩,⟨Z934,(R Z1903 u97 97),Z3527,Z934⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3831,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1179 u95 95) u119 119),(R u48 Z2224 48),Z3885⟩,⟨Z486,Z1423,(R (R (R Z2539 u81 81) u97 97) u114 114),Z486⟩,⟨Z674,Z1780,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z674⟩,⟨(R u18 Z974 18),Z1980,Z3641,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1260 u17 17),(R Z2300 u61 61),Z3923⟩,⟨Z531,Z1490,(R u56 Z2653 56),Z531⟩,⟨Z729,(R u98 Z1836 98),Z3325,Z729⟩,⟨Z1043,(R (R (R Z2063 u72 72) u112 112) u120 120),Z3735,Z1043⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u18 Z1303 18),(R u62 (R u48 Z2343 48) 62),Z3965⟩,⟨Z627,(R u96 Z1538 96),(R (R Z2752 u119 119) u125 125),Z627⟩,⟨Z804,(R Z1877 u33 33),Z3467,Z804⟩,⟨(R Z1072 u81 81),Z2109,Z3789,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z348 u72 72),(R Z1363 u59 59),(R u48 Z2446 48),Z4054⟩,⟨Z653,(R u96 (R Z1653 u95 95) 96),(R (R Z2938 u59 59) u61 61),Z653⟩,⟨Z948,(R u34 Z1916 34),Z3553,Z948⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3854,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z1186 56),(R u60 Z2233 60),(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z509 u66 66),(R u96 Z1432 96),(R (R Z2619 u55 55) u59 59),(R Z509 u66 66)⟩,⟨Z695,Z1791,(R u62 Z3194 62),Z695⟩,⟨(R u82 Z999 82),Z1997,Z3661,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1267,(R (R Z2325 u111 111) u125 125),Z3930⟩,⟨Z607,(R (R Z1497 u95 95) u125 125),(R (R (R Z2695 u114 114) u120 120) u124 124),Z607⟩,⟨Z749,(R u98 Z1840 98),Z3335,Z749⟩,⟨Z1051,Z2074,Z3758,Z1051⟩⟩,⟨⟨Z317,(R u82 Z1322 82),(R (R Z2376 u112 112) u126 126),Z3975⟩,⟨Z632,(R u63 Z1568 63),(R u62 (R u56 Z2768 56) 62),Z632⟩,⟨(R u18 Z894 18),Z1887,Z3493,(R u18 Z894 18)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3803,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1369,(R (R u48 Z2458 48) u64 64),Z4062⟩,⟨Z658,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),Z658⟩,⟨Z952,(R u98 Z1937 98),Z3579,Z952⟩,⟨Z1129,(R Z2191 u59 59),Z3863,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
