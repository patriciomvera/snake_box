import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2400742 : Store4 := (node (node (node (node (node (lf 548871) (lf 16912982188) (lf 13577380161132188794928) (lf 14362001443)) (node (lf 47832447000599) (lf 7315529805) (lf 8657969249) (lf 117661569302606)) (node (lf 56628003266567) (lf 66526963769431) (lf 3293509) (lf 56628003266567)) (node (lf 3557187603) (lf 1892455) (lf 3359103) (lf 3557187603))) (node (node (lf 10134610055) (lf 11953940565911115726914) (lf 16309305522) (lf 16912769148)) (node (lf 119309428072601) (lf 1712209) (lf 3211535) (lf 133055269191766)) (node (lf 11879653543) (lf 136903762043033) (lf 3490145) (lf 11879653543)) (node (lf 12416622741) (lf 108807751456828358694338600) (lf 123154966773776) (lf 12416622741))) (node (node (lf 2885804043) (lf 98530627489893313900199942) (lf 9298262528114529304756) (lf 13087719478)) (node (lf 6509830169) (lf 123709085524113) (lf 3309863) (lf 16108003440)) (node (lf 3288703019) (lf 16980386005) (lf 3441003) (lf 3288703019)) (node (lf 3825655849) (lf 1941613) (lf 123155503644696) (lf 3825655849))) (node (node (lf 13892968591) (lf 14564270279) (lf 2072701) (lf 15033172035)) (node (lf 1384611) (lf 52232775721031) (lf 3391803) (lf 133057014022256)) (node (lf 11745452199) (lf 63229100089443) (lf 3277173) (lf 11745452199)) (node (lf 1116994424494424216) (lf 1974479) (lf 15033171996) (lf 1116994424494424216)))) (node (node (node (lf 1597575) (lf 3825606689) (lf 1085497268139327664) (lf 1876131)) (node (lf 10268893319) (lf 1679501) (lf 3187075) (lf 126457662455886)) (node (lf 100616656707719) (lf 66526963769429) (lf 3162443) (lf 100616656707719)) (node (lf 7717937171) (lf 1612345848116297766) (lf 3473791) (lf 7717937171))) (node (node (lf 13355901063) (lf 1679561) (lf 66528306159669) (lf 113261375242286)) (node (lf 1319063) (lf 62128917192783) (lf 3162391) (lf 15369764960)) (node (lf 12416589993) (lf 136904298930377) (lf 3309923) (lf 12416589993)) (node (lf 1396146674501828646) (lf 136905372803273) (lf 131951059927056) (lf 1396146674501828646))) (node (node (lf 1171471) (lf 127008023060679) (lf 66528306077753) (lf 12214640694)) (node (lf 15100813465) (lf 63227757748243) (lf 3457327) (lf 16644874360)) (node (lf 7315365933) (lf 6510338127) (lf 3244397) (lf 7315365933)) (node (lf 66524279136281) (lf 68726792478797) (lf 131951596797976) (lf 66524279136281))) (node (node (lf 114908697059465) (lf 14027399305) (lf 1711438235534458940) (lf 15435874371)) (node (lf 1482921) (lf 12617996333166656897046) (lf 3522875) (lf 138554706460786)) (node (lf 62125695688749) (lf 133606435250403) (lf 3375481) (lf 62125695688749)) (node (lf 21072674858) (lf 1925295) (lf 15704342556) (lf 21072674858)))) (node (node (node (lf 2617368583) (lf 1441222253261226016) (lf 1666395641519816786) (lf 15704809578)) (node (lf 118209782161559) (lf 52232238784527) (lf 3326211) (lf 136353267253326)) (node (lf 3288670247) (lf 66526963769369) (lf 3490127) (lf 3288670247)) (node (lf 133052988022946) (lf 1908841) (lf 9663905808) (lf 133052988022946))) (node (node (lf 13745036271623) (lf 1876173) (lf 68727597867061) (lf 15369355310)) (node (lf 1318945) (lf 62128917192777) (lf 3244321) (lf 133055940280416)) (node (lf 1400875) (lf 8265118743802991411352) (lf 3424615) (lf 1400875)) (node (lf 828762948696850582) (lf 59930565173291) (lf 10200776728) (lf 828762948696850582))) (node (node (lf 43433863536647) (lf 127008023044231) (lf 13872528070710125199416) (lf 131953610063926)) (node (lf 352291) (lf 1777877) (lf 3359031) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 12987084341976450662432) (lf 3408241) (lf 8707709976289488486540)) (node (lf 8120639529) (lf 110016824868412175078228012) (lf 286748) (lf 8120639529))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 25636634718) (lf 16107044931)) (node (lf 1876149) (lf 14497276102) (lf 3440961) (lf 1876149)) (node (lf 62125695688721) (lf 827491) (lf 3506553) (lf 62125695688721)) (node (lf 499757) (lf 1080992568866095278) (lf 16912449564) (lf 499757)))) (node (node (node (lf 4765048839) (lf 680003) (lf 16376553698) (lf 16241680498)) (node (lf 118209782145159) (lf 12322848423588720623630) (lf 3482023) (lf 15369683030)) (node (lf 3825606697) (lf 123709622509769) (lf 3211609) (lf 3825606697)) (node (lf 7852236853) (lf 66527500754985) (lf 9664225296) (lf 7852236853))) (node (node (lf 84122371432583) (lf 47834058006599) (lf 112434676557187076642734132) (lf 133052584837166)) (node (lf 2214830097) (lf 123709085573265) (lf 3260709) (lf 15436914790)) (node (lf 95669055742114) (lf 1843405) (lf 3309929) (lf 95669055742114)) (node (lf 100617260679318) (lf 1630362445917274154) (lf 10201096216) (lf 100617260679318))) (node (node (lf 11745239183) (lf 7047028807) (lf 136905574121688) (lf 13825065027)) (node (lf 1400995) (lf 1761367) (lf 3522871) (lf 131957099724906)) (node (lf 1360113478899417126) (lf 15101272225) (lf 3539313) (lf 1360113478899417126)) (node (lf 136901614297269) (lf 9298240007368016167116) (lf 548892) (lf 136901614297269))) (node (node (lf 46732801155093) (lf 12175328511995280900106) (lf 1056893) (lf 16643981379)) (node (lf 56628003282983) (lf 14430027926) (lf 3547567) (lf 56628003282983)) (node (lf 1080961229026328720) (lf 1876195) (lf 3391869) (lf 1080961229026328720)) (node (lf 8389107765) (lf 62129722499121) (lf 12215148598) (lf 8389107765))))) (node (node (node (node (lf 548875) (lf 4094107697) (lf 13577380161131920359472) (lf 14362632278)) (node (lf 47832446984211) (lf 7315496973) (lf 1056881) (lf 123159127523406)) (node (lf 88858040197222780681601030) (lf 53332287348761) (lf 3342661) (lf 88858040197222780681601030)) (node (lf 7717953587) (lf 57731273482279) (lf 3383707) (lf 7717953587))) (node (node (lf 11208351879) (lf 1646787) (lf 2007157) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 53331750412365) (lf 3293455) (lf 136353804124246)) (node (lf 12416524455) (lf 136904298930389) (lf 3514795) (lf 12416524455)) (node (lf 16443187381) (lf 108807751488355205353373736) (lf 15369109520) (lf 16443187381))) (node (node (lf 5033287691) (lf 98531217785703672605851654) (lf 9298276040562678857908) (lf 113261912113206)) (node (lf 6509830161) (lf 132505178546321) (lf 3424553) (lf 16241279077)) (node (lf 4094009387) (lf 16980385997) (lf 3457387) (lf 4094009387)) (node (lf 3825655833) (lf 68727060930667) (lf 15369175064) (lf 3825655833))) (node (node (lf 927837190414786694) (lf 15638012103) (lf 1711438235534524524) (lf 15033983072)) (node (lf 1417379) (lf 48934106488855) (lf 3440955) (lf 136355548954736)) (node (lf 792729753094504590) (lf 106993846205060452603936802) (lf 3309941) (lf 792729753094504590)) (node (lf 4094058539) (lf 1974447) (lf 827420) (lf 4094058539)))) (node (node (node (lf 13020446854) (lf 1441222253529727024) (lf 1990771) (lf 15435874339)) (node (lf 12282175639) (lf 1695823) (lf 3195139) (lf 128656685744206)) (node (lf 100617059360903) (lf 53332287332377) (lf 3244363) (lf 100617059360903)) (node (lf 92487031301390908245950482) (lf 1612345848116068390) (lf 3506559) (lf 92487031301390908245950482))) (node (node (lf 13356032135) (lf 1745097) (lf 68727329415253) (lf 117659421818926)) (node (lf 1319055) (lf 53331750412305) (lf 3293463) (lf 126458870415456)) (node (lf 12416524425) (lf 123709622395033) (lf 3342691) (lf 12416524425)) (node (lf 1396146674501828630) (lf 136905372803241) (lf 133050571571216) (lf 1396146674501828630))) (node (node (lf 43431850270727) (lf 118210990497927) (lf 66528305946681) (lf 15369420854)) (node (lf 15100813457) (lf 1744981) (lf 3522863) (lf 16912449637)) (node (lf 11879686315) (lf 6376054863) (lf 3342701) (lf 11879686315)) (node (lf 3825639449) (lf 68726792478765) (lf 133051108442136) (lf 3825639449))) (node (node (lf 7674566190327676371080) (lf 15638143177) (lf 16980549869) (lf 15436636262)) (node (lf 1876137) (lf 12617996333166656798742) (lf 3350935) (lf 138555109113976)) (node (lf 3288719401) (lf 8634112179769926238370) (lf 3408249) (lf 3288719401)) (node (lf 21072592938) (lf 1892559) (lf 16107044892) (lf 21072592938)))) (node (node (node (lf 4764852231) (lf 1597507) (lf 1666395641519816754) (lf 16107044899)) (node (lf 12282159239) (lf 52232104501263) (lf 3350935) (lf 138552290541646)) (node (lf 3825541159) (lf 103972048106303450790821912) (lf 3539279) (lf 3825541159)) (node (lf 4094074931) (lf 66528037642343) (lf 10939924496) (lf 4094074931))) (node (node (lf 22541666230281) (lf 1876181) (lf 68727329169461) (lf 126455514972206)) (node (lf 18143888220177) (lf 62128917192721) (lf 3178789) (lf 136354475212896)) (node (lf 3154485291) (lf 9150562459341049888920) (lf 3457383) (lf 3154485291)) (node (lf 101167352135846) (lf 59930564976683) (lf 10939990040) (lf 101167352135846))) (node (node (lf 9961448974183116652550) (lf 8486430125394151096454) (lf 13872528070710125068344) (lf 133053121708086)) (node (lf 417827) (lf 16443449557) (lf 3408183) (lf 133056342933606)) (node (lf 1433647) (lf 12987084341976450596896) (lf 3457393) (lf 1433647)) (node (lf 8120639513) (lf 110016824881924623227781164) (lf 1335324) (lf 8120639513))) (node (node (lf 3422740499) (lf 58829174317131) (lf 8658067577) (lf 16107724912)) (node (lf 1026919682631073954) (lf 118761685827734) (lf 3473729) (lf 1026919682631073954)) (node (lf 7583703085) (lf 860261) (lf 3187075) (lf 7583703085)) (node (lf 499741) (lf 1974385) (lf 11677319203) (lf 499741)))) (node (node (node (lf 9597689991) (lf 811075) (lf 134156727894194) (lf 16643981347)) (node (lf 48932092846089) (lf 12322848423588720590862) (lf 3547567) (lf 126458199326806)) (node (lf 7046832169) (lf 136904298930391) (lf 3318163) (lf 7046832169)) (node (lf 93091568025198314593337364) (lf 57731273269289) (lf 13087408144) (lf 93091568025198314593337364))) (node (node (lf 756688309946753158) (lf 56630151028807) (lf 139104933028083) (lf 136351119769646)) (node (lf 53328528777233) (lf 132506252353741) (lf 3309861) (lf 15704342629)) (node (lf 128654404575394) (lf 2072801) (lf 3342697) (lf 128654404575394)) (node (lf 1515577) (lf 1630361895557480490) (lf 13087473688) (lf 1515577))) (node (node (lf 13892722831) (lf 5973352521) (lf 136905574121656) (lf 13826023502)) (node (lf 1466531) (lf 52232775721043) (lf 3211577) (lf 133056611369066)) (node (lf 1360113478899417102) (lf 15101206689) (lf 3359091) (lf 1360113478899417102)) (node (lf 136901614297257) (lf 9298226494919463764140) (lf 1597468) (lf 136901614297257))) (node (node (lf 14228553877) (lf 1679437) (lf 8658034801) (lf 16644595832)) (node (lf 56628540153895) (lf 1777753) (lf 3178821) (lf 56628540153895)) (node (lf 1080961229026295952) (lf 1908965) (lf 3416479) (lf 1080961229026295952)) (node (lf 8389107741) (lf 62129454063665) (lf 1597475) (lf 8389107741))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094107681) (lf 16175177961) (lf 15033172003)) (node (lf 47832446984199) (lf 1712333) (lf 1056865) (lf 13825253454)) (node (lf 88859811084653856798556166) (lf 66526426882121) (lf 3211591) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 57731273252903) (lf 3408255) (lf 3691405331))) (node (node (lf 13355835527) (lf 1679555) (lf 68727597867123) (lf 11677491246)) (node (lf 7969822190145161576596) (lf 62127843434573) (lf 3457297) (lf 138552827412566)) (node (lf 11342766217) (lf 123709622493337) (lf 3539297) (lf 11342766217)) (node (lf 1499191) (lf 136905372803303) (lf 126453501706256) (lf 1499191))) (node (node (lf 5033517067) (lf 118211393167559) (lf 2039929) (lf 117659958689846)) (node (lf 10625756950164750401552) (lf 132506252353681) (lf 3359023) (lf 16242221170)) (node (lf 7315234859) (lf 138553499222220) (lf 3506539) (lf 7315234859)) (node (lf 8120639543) (lf 62129722712141) (lf 126454038577176) (lf 8120639543))) (node (node (lf 82209907429036952849072140) (lf 14564335817) (lf 14020102025498824900668) (lf 1597541)) (node (lf 1482915) (lf 52232641372183) (lf 3473723) (lf 138554572243056)) (node (lf 1450033) (lf 106994141352965631956762658) (lf 3342709) (lf 1450033)) (node (lf 172627352502314) (lf 1925351) (lf 1875996) (lf 172627352502314)))) (node (node (node (lf 1105927) (lf 1441222253529727008) (lf 64329148424243) (lf 15436374118)) (node (lf 14429659287) (lf 52232238784587) (lf 3227907) (lf 131955220676686)) (node (lf 127005875298439) (lf 66526963769417) (lf 3359055) (lf 127005875298439)) (node (lf 133602945179827) (lf 1612345298024710182) (lf 3539327) (lf 133602945179827))) (node (node (lf 7305658333200028598407) (lf 1876169) (lf 68727329415221) (lf 123156980039726)) (node (lf 1237135) (lf 62127843434513) (lf 3490073) (lf 128657893703776)) (node (lf 15637881001) (lf 136904298930329) (lf 3359079) (lf 15637881001)) (node (lf 1396146674501730326) (lf 8855486620552901755048) (lf 136349106503696) (lf 1396146674501730326))) (node (node (lf 43433863553039) (lf 127008023109831) (lf 66527500640313) (lf 126456051843126)) (node (lf 123156108083344) (lf 7852433491) (lf 3162419) (lf 16913309820)) (node (lf 12685025453) (lf 1843297) (lf 3285391) (lf 12685025453)) (node (lf 8120639541) (lf 68727060930637) (lf 136349643374616) (lf 8120639541))) (node (node (lf 7674638247921714299016) (lf 14564270217) (lf 139104597409980) (lf 15704342595)) (node (lf 1482925) (lf 12617996332616565440534) (lf 3375425) (lf 1482925)) (node (lf 3288719377) (lf 8929260084949279064226) (lf 3424633) (lf 3288719377)) (node (lf 1548349) (lf 1892527) (lf 16241279004) (lf 1548349)))) (node (node (node (lf 2617434119) (lf 581699) (lf 1666395641519685682) (lf 16107462768)) (node (lf 14429642887) (lf 12322848423588720623686) (lf 3416479) (lf 123159664394326)) (node (lf 2751782921) (lf 123709622509781) (lf 3424599) (lf 2751782921)) (node (lf 4094107701) (lf 62129454243913) (lf 95667175669776) (lf 4094107701))) (node (node (lf 40133852274697) (lf 1026937276964864194) (lf 112434528969722038816768052) (lf 128654538260526)) (node (lf 2214830105) (lf 123709085573321) (lf 3195173) (lf 138553498501216)) (node (lf 3154468875) (lf 9150593986187708924056) (lf 3506535) (lf 3154468875)) (node (lf 101167352135830) (lf 1630362445917470794) (lf 95667712540696) (lf 101167352135830))) (node (node (lf 9961593089371192508422) (lf 8486466154191170060422) (lf 13872528070709319761976) (lf 136351656640566)) (node (lf 811043) (lf 2007253) (lf 3424567) (lf 136354877866086)) (node (lf 26941189349415) (lf 106390194929471083827036192) (lf 3482023) (lf 26941189349415)) (node (lf 94300641405253634983526424) (lf 139104127639757) (lf 11677319196) (lf 94300641405253634983526424))) (node (node (lf 15944596496403) (lf 58829174300683) (lf 8658067569) (lf 16241279043)) (node (lf 1368103) (lf 14497276054) (lf 3506497) (lf 1368103)) (node (lf 7583703081) (lf 893029) (lf 3219847) (lf 7583703081)) (node (lf 1024061) (lf 62129722695761) (lf 11678277678) (lf 1024061)))) (node (node (node (lf 11208302727) (lf 1630403) (lf 16376553650) (lf 16644333688)) (node (lf 84628054252200188107210772) (lf 12322848423038629232654) (lf 3383707) (lf 128657222615126)) (node (lf 7046897705) (lf 123709622509721) (lf 3375457) (lf 7046897705)) (node (lf 12416622771) (lf 66528037642313) (lf 113259361976336) (lf 12416622771))) (node (node (lf 900812294115631238) (lf 56630687948871) (lf 136905641320661) (lf 138550143057966)) (node (lf 6509830173) (lf 123709085556881) (lf 3326245) (lf 15705350250)) (node (lf 128654538793122) (lf 2072789) (lf 3359083) (lf 128654538793122)) (node (lf 3825655861) (lf 15906726115) (lf 113259898847256) (lf 3825655861))) (node (node (lf 11745222791) (lf 7047159881) (lf 136905573990584) (lf 14362001475)) (node (lf 1859747) (lf 48934106587207) (lf 3326265) (lf 136355146301546)) (node (lf 1360113478899384334) (lf 123709555343520) (lf 3391859) (lf 1360113478899384334)) (node (lf 136901614297241) (lf 1974507) (lf 13825064988) (lf 136901614297241))) (node (node (lf 1237015) (lf 5436448843) (lf 8658034785) (lf 16912449603)) (node (lf 30239724199943) (lf 53332287348821) (lf 3195205) (lf 30239724199943)) (node (lf 1466419) (lf 1941733) (lf 3506557) (lf 1466419)) (node (lf 12685050028) (lf 13577380161132188991568) (lf 13825064995) (lf 12685050028))))) (node (node (node (node (lf 1335431) (lf 4094042145) (lf 16175145137) (lf 15033720928)) (node (lf 10256777027746147745798) (lf 1941709) (lf 3162371) (lf 15369617486)) (node (lf 88859811120682653817520134) (lf 66526426882073) (lf 3342663) (lf 88859811120682653817520134)) (node (lf 7717969971) (lf 1612345848116297798) (lf 3441023) (lf 7717969971))) (node (node (lf 11208417415) (lf 1745091) (lf 66528306159701) (lf 13087653934)) (node (lf 7969822190145161576584) (lf 62127843434569) (lf 3490065) (lf 15033213024)) (node (lf 15637749927) (lf 136903762026649) (lf 3162467) (lf 15637749927)) (node (lf 31339772796967) (lf 136904835915977) (lf 128652524994576) (lf 31339772796967))) (node (node (lf 13691388045) (lf 113812943986823) (lf 66528306077785) (lf 123157516910646)) (node (lf 10805780625) (lf 8855378520966094717072) (lf 3408175) (lf 16643981413)) (node (lf 7315267629) (lf 6510338135) (lf 3539307) (lf 7315267629)) (node (lf 66524279136297) (lf 62129722712109) (lf 128653061865496) (lf 66524279136297))) (node (node (lf 82209907429036952849072136) (lf 15638077641) (lf 1711438235534524476) (lf 1876163)) (node (lf 1417385) (lf 12617996333166656897094) (lf 3506491) (lf 136355683172466)) (node (lf 3288719405) (lf 106994141370980030466244642) (lf 3252619) (lf 3288719405)) (node (lf 21072674866) (lf 1925327) (lf 15435874332) (lf 21072674866)))) (node (node (node (lf 1543626759) (lf 1441222253529661472) (lf 63228563054643) (lf 15704342563)) (node (lf 100615582834823) (lf 52232238784583) (lf 3293443) (lf 133054732320846)) (node (lf 8486285992611741450374) (lf 53332287234073) (lf 3457359) (lf 8486285992611741450374)) (node (lf 100067639189666) (lf 1044962122311188646) (lf 83572547584016) (lf 100067639189666))) (node (node (lf 1122313) (lf 1745101) (lf 68727597867093) (lf 11677769774)) (node (lf 10738647182) (lf 62128917192781) (lf 3178785) (lf 131956428636256)) (node (lf 15637749897) (lf 136903761928345) (lf 3408231) (lf 15637749897)) (node (lf 1396146124410372118) (lf 1925227) (lf 138548129792016) (lf 1396146124410372118))) (node (node (lf 43433863536651) (lf 118211393151111) (lf 13872528070710125199448) (lf 128655075131446)) (node (lf 319523) (lf 7852466261) (lf 3424565) (lf 128658296356966)) (node (lf 15906218125) (lf 12987084341976450662480) (lf 3375473) (lf 15906218125)) (node (lf 3825541145) (lf 68727060930605) (lf 138548666662936) (lf 3825541145))) (node (node (lf 7674638256168252850316) (lf 15638012041) (lf 1056863) (lf 15705071722)) (node (lf 1876141) (lf 119311441649815) (lf 3408193) (lf 1876141)) (node (lf 7583703087) (lf 8929278099347788546210) (lf 3449251) (lf 7583703087)) (node (lf 499765) (lf 1695919) (lf 16643981340) (lf 499765)))) (node (node (node (lf 4764917767) (lf 614467) (lf 1666395090623021106) (lf 16241279011)) (node (lf 14429905047) (lf 12322785372643846045710) (lf 3449251) (lf 14362124374)) (node (lf 7046766631) (lf 136903762043093) (lf 3490135) (lf 7046766631)) (node (lf 7852204085) (lf 62129454243881) (lf 100065222246416) (lf 7852204085))) (node (node (lf 9740205152083657170950) (lf 1630279) (lf 112434676543674628493180980) (lf 131953073193006)) (node (lf 53328528777241) (lf 132506252353743) (lf 3227941) (lf 15435874405)) (node (lf 7181033515) (lf 1843413) (lf 3539303) (lf 7181033515)) (node (lf 101167352037526) (lf 1630362445917470762) (lf 100065759117336) (lf 101167352037526))) (node (node (lf 9731956871) (lf 1646665) (lf 136905641107641) (lf 138550679928886)) (node (lf 1368227) (lf 1745045) (lf 3473719) (lf 138553901154406)) (node (lf 25841409253391) (lf 15101272273) (lf 3506545) (lf 25841409253391)) (node (lf 101717107974297) (lf 139104396091565) (lf 12214255644) (lf 101717107974297))) (node (node (lf 46731190542357) (lf 12175202411205714526218) (lf 8658067553) (lf 16241942642)) (node (lf 30239724216359) (lf 118761685827734) (lf 3522881) (lf 30239724216359)) (node (lf 7583703057) (lf 958565) (lf 3375485) (lf 7583703057)) (node (lf 8389107741) (lf 62129722695729) (lf 12214255651) (lf 8389107741)))) (node (node (node (lf 13355786375) (lf 1859779) (lf 134156727894194) (lf 16912449571)) (node (lf 84628054252200188107210760) (lf 114363102445710) (lf 3227913) (lf 131955757547606)) (node (lf 89464347826477860678582280) (lf 136903762043081) (lf 3408225) (lf 89464347826477860678582280)) (node (lf 16443154611) (lf 66528037642281) (lf 117657408552976) (lf 16443154611))) (node (node (lf 900812294652502150) (lf 56630687883271) (lf 139104933028021) (lf 12214362166)) (node (lf 2214797329) (lf 132506252353737) (lf 3162407) (lf 16107044965)) (node (lf 1417261) (lf 2072781) (lf 3391851) (lf 1417261)) (node (lf 66524279136309) (lf 129758144512170) (lf 117657945423896) (lf 66524279136309))) (node (node (lf 13892706439) (lf 14027399367) (lf 136904768684216) (lf 14362894422)) (node (lf 10773348927599370633250) (lf 48934106587159) (lf 3359035) (lf 138554169589866)) (node (lf 1360112928808026126) (lf 1859683) (lf 3424627) (lf 1360112928808026126)) (node (lf 833265998702641304) (lf 1974503) (lf 14362001436) (lf 833265998702641304))) (node (node (lf 47830433718291) (lf 7315497035) (lf 1056889) (lf 16913031292)) (node (lf 56628540203047) (lf 53332287348809) (lf 3227973) (lf 56628540203047)) (node (lf 3691421747) (lf 2007269) (lf 3539325) (lf 3691421747)) (node (lf 16912982196) (lf 13577380161132188991536) (lf 13825761358) (lf 16912982196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1652376c37507a1 0xa52377c17702de 0xe1a378c2a90692 0xe22379c2150436) (w 0x8d237ac0cf01aa 0x160c29646f784ca 0x1aac1c986b28df3 0x1bf618885c48df7)) (q (w 0x172237fc58309d9 0x1c0637186af0622 0x1aaa27bc49b09ed 0x15b237ec6d50dfa) (w 0x1c0e278856d8ade 0x1312382c1770421 0xe4c22747078b06 0x12742c084708e13))) (q (q (w 0x1c362c185688e17 0x1602387c5830a39 0x11c428e87118b06 0x137a38ac3550e27) (w 0x126429947178b06 0x15a238dc38d0e33 0x1c7623887118e22 0x1342262c6ff0989)) (q (w 0x6ec0da470d8e1a 0x1c862c1854e8e3f 0x159c2a447238b02 0x129a1e8c3d1096e) (w 0x3fc0ac44a78a46 0x1c9e0b782108e4b 0x17aa394c58b08e1 0x224057472b83e6)))) (q (q (q (w 0x1cbe04682f48e5b 0x100a398c13702b5 0x8441aa8733889a 0x1cd6276851d0a9e) (w 0x133239bc0cb015d 0x37c0c584b30ae6 0x13360e281a88317 0x131439cc1f50415)) (q (w 0x14b239dc16f02b2 0x1c5c276473d8e42 0x1d06190845e8e7f 0xd723a1c43b0839) (w 0x15ec28f47458656 0x234057451f8af2 0x197c301800a8e8f 0xc7404680a28e93))) (q (q (w 0x1d3624e85768e97 0x13d43a7c5230a41 0x143a3a9c3530ea3 0xafc1ae47558aaa) (w 0x144629185108eaf 0x13ba26ac49709a9 0x83c3acc5790af6 0x1d762bd84e08eb7)) (q (w 0x2a3afc4790d69 0x2a3b0c6210cfe 0x140a303c6070cc6 0x1d8e25e82210926) (w 0xd043b2c2b50469 0x1d923b3c35d0686 0x161c23847658672 0xc941a182348b0f))))) (q (q (q (q (w 0x1d9e3b387698656 0x1dae1a183410469 0x5743b6c4990991 0x3243a5476f89e6) (w 0x181c1a387488e97 0xd241a586948ee3 0x18ac1a3862c8ee7 0x1826304800a8eeb)) (q (w 0xd2c3a44777846a 0x1dee2c184d08ef3 0x13b23bec70308a5 0x1e060d6877f8ef6) (w 0x2a28ac56f0a29 0x16223c1c6410bf2 0x11c426487858aaa 0x132a3c3c15d0993))) (q (q (w 0x71435144cb8936 0xcfc11a47898c8a 0x191418086548f17 0x15ec2bc478d8c8e) (w 0x191c0e286b28f1f 0x136c2ba84b48f23 0xcdc11a44db81be 0x1a6430180f28f27)) (q (w 0x1b3431080f28c07 0x37c24984bc8c43 0x12f621d845c8927 0x1e561bc837f0835) (w 0x6e23cbc751041d 0xbe23ccc0d701b6 0xf4406f479b843a 0x1e763ae84d287a3)))) (q (q (q (w 0xd4a3cfc43b0835 0x160c28647a1868e 0x1e96298838a8f47 0x1e923d3c43b08b1) (w 0x12043594497892e 0x11fc35947a588f6 0x6ec22e47a9890a 0x95610e82548f57)) (q (w 0x1eb60fa81f30be1 0x11c410786ff0b01 0x179a3d7c1fb0dff 0x7cc2f647b183e6) (w 0x17540fd863c8f67 0x1ede1c9838a8f6b 0x75239ec73d0805 0x2a26dc6c709b6))) (q (q (w 0x2a3dcc5f50c4e 0x1ea3ccc79b0f32 0x17fc005407b85ae 0xd8435642d78cb6) (w 0xde41bf84188bff 0x43e06b810e8f77 0x1e94357847d0dc5 0xdec1bf845a8f4b)) (q (w 0x1efe24c85528f7b 0x1f0631583010c75 0x7a229ec5830a79 0x1f160fb87c3826e) (w 0x8423e3c16d0421 0x1f26237816d0ede 0xbca2afc56f0abd 0x17c00547cb843a)))))) (q (q (q (q (q (w 0x119c3ac820c8f9b 0x1f2607f87c88f9f 0x156a3e8c53d0aed 0x15a422a455b8e9a) (w 0x15ae3c7856a8e9b 0x8323e9c1870355 0x1cfc0f347d589da 0x121a3ecc20d0faf)) (q (w 0x1425987db8ae6 0x109c22947dd81be 0x1f862bd855c8fbf 0x114a3f1c70d0351) (w 0x842386c1ab0e1a 0x15ec29747e582ca 0x121c00247e78aba 0x1d7429744878912))) (q (q (w 0x14be3c785508913 0x6ba20ac4250829 0x1db40ac45518f3a 0x1fae2bd84c68fd3) (w 0x7142e647ed89c2 0x1cfc0f447ef8386 0x188a3f9c20d0fe3 0xd2434747f5838a)) (q (w 0xd2432147f78d62 0xd2434847f98c8e 0xd2435a47fb8d66 0x61c0f547fd8d26) (w 0x126e24d84e88fff 0x16fa274c42508cd 0x3fc1c648018386 0x3741bc836c9007)))) (q (q (q (w 0x201602f80ae86db 0x1a02403c49909ad 0x842404c683068e 0xe4c22a480b838a) (w 0x1436390850c901b 0x1f62390c49909e5 0x154a407c46f03e6 0x1e740d445538e42)) (q (w 0x1e760e2867a8e43 0x1e2a408c187082d 0xd2432d433d867a 0x1dcc40448138cc6) (w 0x8343bf81aa8ee7 0x15763f5855c8eff 0x150a3f5c2450679 0x201c29948098aaa))) (q (q (w 0x1ffa403c38d0352 0x79a244c38d0912 0x15ec29f4815830e 0xb5a40bc4d30a7f) (w 0x79240cc6070692 0x1f343fc481b8936 0x1a222fcc6410bf2 0x1fea3e6c6ab0692)) (q (w 0x15cc284481d838a 0x1426110827709f6 0x2a40fc4250d25 0xcdc3b248218cf6) (w 0x17c03087b88ecb 0x1cb602f872c80c3 0x16a2382c46f0e09 0x1152411c63702da))))) (q (q (q (q (w 0x5bc4114825860e 0x1bbc411482782a6 0x2036237880c9047 0x8d2414c3c308d1) (w 0xbe417a8245062a 0x9c01582f89057 0x20be1e18400905b 0x8d2298c56f0a61)) (q (w 0xb4411a48318672 0x8c015829e9067 0xc5418c8234906b 0x93e12782f8906f) (w 0xffa41cc3290469 0x78241dc4690a5e 0x68c220483d81ce 0xeda0d1c45908be))) (q (q (w 0x150c1ff81590706 0x125424c854f098e 0x137c27084e5093a 0x11bc0fb83c303d2) (w 0xcdc4184383826e 0x126613082f4892b 0x39e0bd80e702f1 0x11620bcc24505e1)) (q (w 0x117a0bdc3910846 0x77a263c1bb0722 0x4b41d644df833a 0xe0a270c45908ba) (w 0x2b414f454382e2 0x189c2a1866e907f 0xfac1f783e70cd6 0x166c19d85db0cfe)))) (q (q (q (w 0x20fc15b86730572 0x16c14f4543843a 0x48c087483f8572 0x2a420c1b9036a) (w 0x13ea2d9c5bb0b66 0xc411080050fb6 0x27c03b8075006a 0xdaa01ac0b3013a)) (q (w 0x1f7203ac3ed07d2 0xe2203bc17f030a 0x11bc1c980ff0e7a 0x386070800a813b) (w 0x68a15fc2bf0469 0xbe227dc45906fe 0xa141ae473d804a 0x210e3f687fe8fb7))) (q (q (w 0x211634c834b0d0d 0x37a423c77905ad 0xd2c32d47638ec6 0xce411a865b8cbe) (w 0xd2c34e4849866e 0xd2c2ce484b8d16 0xd2c315484d8b3e 0xd2c346484f8c52)) (q (w 0x3fc31c48518d3e 0x6ac0d681870da6 0x844276849d09a2 0x5b4427449d88de) (w 0x134641183e1109a 0xf842ce816d0c51 0xde41b548539046 0x1a2c1a486ac86d7))))))) (q (q (q (q (q (q (w 0x18a41a4862c90ab 0x1e5e3cb835090af 0x83a42cc5230aad 0x4b422e47d78fae) (w 0x126417c412d88b2 0xa14144806c8933 0x11c4388845280db 0xd4242dc4250e23)) (q (w 0xc6c17a485d8e26 0x11e40fd820c90bf 0x11fc3be820c90c3 0xf6e14383da8efb) (w 0x8d2431c3c30769 0x20e2192c32b064a 0xaec15f43238646 0x1bc00d803e8577))) (q (q (w 0x31c057403f80e2 0xafe42c852080df 0xcae1a9820708d1 0x161241cc58508e1) (w 0x11c42bcc5790af6 0x140e28182208af7 0x14ca2c2c57708c9 0xe4c1c384710f0a)) (q (w 0x2442da45338c6e 0xcae19584008f0b 0x1c3e2c0870f069d 0x11a228bc5230a2d) (w 0x16322bcc4710af2 0x11c40f588598936 0x136627c84d890cb 0x13e623881ab0b1a)))) (q (q (q (w 0xbd2433c0810392 0x2172434c2f10052 0x7dc0f3486b8182 0xff415f834e90db) (w 0x148c2be846890df 0x94c178457d8a42 0xaa4200487190d2 0x1c7638e870890e7)) (q (w 0x6cc0da8027021d 0x1c8e391847090eb 0x88243bc393070d 0x215c23844ff89fe) (w 0x1484291858b069a 0x21c415482fb069e 0xd341f3862910ae 0x21c22c5c6370c4e))) (q (q (w 0x162c316831b07ce 0x1dac316458b8c4e 0x18c423a84810c7a 0xe403548798c4e) (w 0x1242da85950016 0xa6c18180b10176 0x1474287834f0f42 0x16042c485830aaa)) (q (w 0x11c41a386270bea 0xf9c314823d0552 0xd1c14482850baa 0x18dc3188627046a) (w 0x18b201cc6330c56 0x189c11a80390672 0x18dc43c858b0c62 0x1ae09383ac8073))))) (q (q (q (q (w 0x882093c42308cd 0x146c11d85018a02 0x37c1af84bb070e 0x10bc21881190832) (w 0x1c2422a84030846 0x148c2b885350aae 0x21bc1a783cf0a42 0x466154839308f6)) (q (w 0x18a442b887105f6 0x17cc312862d07ce 0x8d413d86330c5e 0x18ec31b86310c4e) (w 0x67c221423b8072 0x8ea287c4190842 0x18c431382350672 0x213c3e081188477))) (q (q (w 0xce41f3862d0c52 0x18bc2f986250476 0x189c11a827b0c66 0xe431d86370c62) (w 0xe419e863c8073 0xe8a01cc6310c4e 0x45e1c3838d022e 0x175208cc70f08e1)) (q (w 0xf7401c423b817a 0x1486193845c8073 0x155e1ee82d109c1 0x155a2b8c85908e1) (w 0x155e01c843d0c62 0x18ca2c0c71d0c6d 0x160431945338a66 0x162e16a80388b03)))) (q (q (q (w 0xd3a2fac2d10071 0xcdc31687c10552 0xe1c29685830a3a 0x18dc3158393047a) (w 0xf9c1ee862910e2 0x18ec01c86330c4e 0x162c20c835f0aae 0xc54438452d8bea)) (q (w 0x160e3138857109e 0x160a2c5c0b5101d 0x14b601c852d07ce 0x1e122b8c57103cd) (w 0x18b22c1c7f503a6 0x11cc23e863d0682 0xe42ab863b0a5a 0xd06168835c8073))) (q (q (w 0xe2296c23d0a65 0x70c108403987ca 0xdb610f836c8aaf 0x6421b5c0dd06d5) (w 0xdfc220419181b6 0xdbe06e836e8883 0x4ea09cc0d90271 0x874129413b81b2)) (q (w 0x63e06d818e84a7 0x4f2221c37f0885 0xdec1d640d981b2 0xeb61be83d8827b) (w 0x1c2203ac0dd00e9 0xddc21b43d988f6 0x9e610b8278886f 0xe8213bc21704ed)))))) (q (q (q (q (q (w 0xdcc1d143a186e6 0x10e61bb84388747 0x40a21ac3770869 0xdd41e94103819e) (w 0x41e067810687a7 0x90a082c0cf0209 0x8541204243842a 0xd9606a83648483)) (q (w 0xd9a1b1c0d506c5 0x1874410436781aa 0x62e069818a8beb 0x1cea26dc61b09b5) (w 0x1e6c415461d8906 0x1c3e24287968e13 0x1cd238ec4790f5d 0x123c002473588fe))) (q (q (w 0x12462488004891f 0x12245c48b0009 0x12cc06f4005891a 0x12ce25a80de891b) (w 0x37a25ac4b701bd 0x12ec06f44b78972 0x47e261811e81bf 0x8820cdc4cf0335)) (q (w 0x1634238422189fa 0x11c62c484708973 0x66a08fc56f023d 0x1554252419b8ade) (w 0x12b629184ac894b 0x12a225dc5730a4d 0x15cc25f44a98ae6 0x122e2ba848a897f)))) (q (q (q (w 0x882259c5750965 0x159c24f42218aea 0x162b38004893f 0x13fa25ac5670969) (w 0x153425b44c38ace 0x128e28d84a2896f 0x123a255c51b0955 0x146c280448f8a36)) (q (w 0x137627584dc899f 0x2a248c4eb0921 0x39400540d781ae 0x37606e800a81cb) (w 0x2a06dc0db0015 0x183400540e381c6 0x13f630c800a89d7 0x2a27fc6150015))) (q (q (w 0x184400545018ba6 0x2e2c9800a8a37 0xd92003c00701e5 0x86c1b140f38436) (w 0xd9610d836686c7 0xd8a079c37101e5 0xdc41b2436386e2 0xd9e333860886cb)) (q (w 0xdba291c21f06d5 0xde403a436f86f2 0x37610f80dc80eb 0x13f2275c66b09d5) (w 0x19cc27f44fd8cee 0x14062ed850089ff 0x2a28dc66f0a35 0x11e439c400b8b36))))) (q (q (q (q (w 0x119410184508a4f 0x1efc3c7856907fe 0x153623888390e16 0x155631386310f25) (w 0x8322b3c0230371 0x15ac1ec456f83e6 0x15ce38584ec8ad7 0x15522bac0f5036d)) (q (w 0x202423845898672 0x163631a863710c6 0x164e0fa8553041d 0x11922cdc7bf0801) (w 0x15cc10845d38a5e 0x84438184548c13 0x18dc1e185788c1b 0x5f438f45798c6a))) (q (q (w 0x18560fa820c8c23 0xbe230cc4230831 0x133c29c471f84a2 0x1ce6248853a8a73) (w 0x1d1a39dc057015d 0x24c05747478192 0x1e4e212863c8f0b 0x1e5e1e783cd0ec5)) (q (w 0x1ebe0e981f50ef9 0x100a3fac3c307f9 0x20ae10888218aa6 0x1062410c821041d) (w 0xaa408c485986d6 0x21be249854a8233 0x118a43cc0c10419 0x10c13c487b8786)))) (q (q (q (w 0x1c7a43ec29b052a 0x8ec42e471f8132 0x2206249853a90ff 0x147e233851f06a1) (w 0xc442da82fb0e5d 0x220e31d887f0f82 0xbec442c8690f71 0x2226212887a910f)) (q (w 0xbda048c09105e9 0x13b4108488b84a2 0x7dc2bd8466911b 0x18e4212888f8baa) (w 0x792448c63b0c7a 0x106c1c3817d0762 0x18cc1b5823d0732 0x10bc281849307be))) (q (q (w 0xf2c1e484230862 0x14c43c7846908ce 0x12e42c388390936 0x18bc31383dd0c6a) (w 0x18ac31d85f30c4a 0x17540fb858904ae 0x18f4441862d1122 0xf9429686328763)) (q (w 0x10bc267852906ca 0x1e3c2348467079a 0x18dc2bc83af1072 0x18bc2ea81f70762) (w 0x18ac31e863b0c4a 0x22442c482570816 0x1bfa1d8c8830c5a 0x112c23343c983ea)))))))) (q (q (q (q (q (q (q (w 0x1754377871c8897 0x15e60b980de8a5b 0x224615283cd07f9 0xc64449c25f05e1) (w 0x162418c835d0b12 0x2256441862d0762 0x160c44bc57310c1 0x18f431d82f50baa)) (q (w 0x2c41d885890632 0xcec441862d112a 0x1e821d8c8830c5a 0x18dc15487290e9e) (w 0x160e316823b07ba 0xaa4389c71306a5 0x18dc44381188f43 0x18b42c1862b07ba))) (q (q (w 0x220e29c83a08b07 0x15f60fb857d06a5 0x6e40db819d0321 0x2266049810d112b) (w 0xe3417b823d0c55 0x24c0dc80f50056 0x226e0be81870c46 0x227615483df0c6d)) (q (w 0xf7c31b83c30655 0x1ca43c787bf0e9e 0x227431a883908e2 0x226c436432b8c7a) (w 0x217417d87b90baa 0x1d742c385310c7a 0x18cc1b0823b1072 0x1172195c6350656)))) (q (q (q (w 0x21740dd886d85f6 0x1f94204489b841a 0x116422f846b0376 0xaa417d86370752) (w 0xec41a9885d0542 0x12e427b87290e9e 0xcac19e85d5017a 0x18e431886270b06)) (q (w 0xc5c11a432b8c5a 0x2644454583863e 0x222e17e834e8fcb 0xc9e19783270469) (w 0x1bda44ec2d50345 0x68a37bc2d1050a 0x83a44fc22b0752 0x76422d48a183ea))) (q (q (w 0xff431b48a3887e 0x14b2452c3910752 0x68a296c0b10196 0x18da0d1c22b04ce) (w 0x68c44f835d0a5a 0xce42aa863d0c62 0xcac19d83b10656 0x14b619c83228347)) (q (w 0x18c4313832b0346 0x8bc2aa41a38762 0x164c201422f8456 0x164e15f83528657) (w 0x8d2453c0c106a9 0xc0c45348a9850a 0x1fd2453c1dd0b6a 0x21fc31647f58552))))) (q (q (q (q (w 0xcfc2c1487f85f6 0x22b643f88849157 0x18ca01cc3a90071 0x142c43e823d07ca) (w 0x224444582ff0986 0xe431b82a90232 0xec4312862f075e 0x14740d1863d0c5a)) (q (w 0x1ca4288870b0a9e 0xe61c888ad0c56 0x119a43ec4190345 0x21f4456c4230f6a) (w 0x1fd431b83a506d6 0x189c1c880390c6a 0x153c31e862d0762 0x116201cc70b0aee))) (q (q (w 0x1c2c2bb8039115a 0xe631e887f0762 0x7b411d87530419 0x2f42c9423b8376) (w 0x11b41e085d507fa 0x117431682a90476 0x21fc21d84590722 0x8ee1d880390346)) (q (w 0x21622c9c3d708d9 0x8ec31b83a507ba 0xe421d84590c4e 0xe61d881a310fe) (w 0xd7405888970ba9 0x11740dd82670c7a 0xec401c85890652 0x68c211888e8347)))) (q (q (q (w 0x223c31e41a38c7a 0xca40d184590846 0x68e1d880390b12 0x8ee1b284bb0919) (w 0xe601c833b0345 0x68e01c83e70c51 0x14221d2c0b70ba9 0x118c1db842b008a)) (q (w 0xac4157858d008b 0x18cc31b83610786 0x14fc1a783eb07c2 0x1c2c41c851d0aee) (w 0xe431486250c5e 0x68c31a863905f6 0xcf21d8c62d0c7a 0xe9442e432f865e))) (q (q (w 0x189c19785b505f6 0xcbe1d8862d0c62 0x229c1d2c1870c45 0x104420b842308ba) (w 0xe41f586288763 0x16260ba84928a13 0x18aa3f5c7eb05e1 0xf0c02247f5910a)) (q (w 0xe4312862f0b1a 0x20e429f870b0aee 0x2292022c6370c6a 0x2ec1a9487d84fa) (w 0x175402d85950566 0x147401c8629053e 0xe1c2cac2370e16 0x161c29883610722)))))) (q (q (q (q (q (w 0xfec108487f8c72 0x1c2c28e84ed06a6 0xe1c2ea80bd0376 0x117c2c385310b2a) (w 0xd841f0863710fe 0x18a431983e70c6a 0x104a1fdc6390072 0x117c21188a7074a)) (q (w 0xb741c3839108b2 0xfec150834f0762 0x161c28e85310abe 0xf9c31a83610e16) (w 0x18a428486330fea 0xcbc31c862d0072 0xb9c00b824285bb 0x1414120424385d2))) (q (q (w 0x109c1c482210032 0x16041c982b1055e 0x189431786370a66 0x161c29886330072) (w 0xe4314834f07c2 0x18cc385851d06c2 0x18e444382d90c76 0xffc0a083b685d3)) (q (w 0x133c08980df078e 0x109c21484550712 0x16041c982b1055e 0x17cc312862f0c6e) (w 0x1c2c2b4854f06c2 0x20e429f85870a62 0x1f041a783e10c66 0x147401c862905d2)))) (q (q (q (w 0x18e431a863b0e16 0xb7431681a30a12 0xba60b9858885bb 0xcbe1cc80fb0711) (w 0xd3e26785630869 0x1c2c2bb861908c5 0xf0c1f5836b0733 0x189c31e81a30c6a)) (q (w 0x18dc16e80390c52 0x189c1f58858874b 0x68c21d80390c52 0x68e16e863b074a) (w 0xdac20c84230b01 0x189c0d1850907ce 0xb7616e80390c52 0x118c0cc82cf069d))) (q (q (w 0x189c3f5434f88d2 0x11143e083a50c62 0x18a416e82fb0346 0x18a20d1c62d0072) (w 0x68e0d1803907c2 0xff416ec2bf06a9 0xec62128580874b 0x18ea1fdc4250ef9)) (q (w 0x189c17d852d0762 0xfac31c81a30c62 0xe431483e10c7a 0x13ec43e80448763) (w 0x22242aa863b04ae 0x1e3c3df83b10672 0xd8441c84710b1a 0x18cc0d1822f0c72))))) (q (q (q (q (w 0xf9c31a83c307d6 0xe431483e10c6e 0x18dc1e183990c7a 0xfac1f0863506d6) (w 0xe4314863d07ce 0xe60d1833b0c4e 0x8d2022c43f08b9 0xca43b541a385aa)) (q (w 0x126c0f4422f86ba 0xdae242803885ab 0xe423c833b0c79 0x6ca01cc36b0c5a) (w 0x22c057436b8322 0xec63c884508733 0x1cf2213c1d30ca9 0x15cc29344358042))) (q (q (w 0x14260fd865689f7 0x119a299c1f708d1 0x7e60fc820d032e 0x15560b3816b0919) (w 0x16060fa87f11141 0x16260f781cb0419 0x16360b3816b01bd 0xd0e1a185090bad)) (q (w 0x20c2284c0070f05 0x192c284459585a2 0x5bc1c9860c8a13 0x4bc137803e8bab) (w 0xc842e0403f80e2 0x1162097c1c30f22 0x1f9c208426f913a 0xe240aa83b68823)))) (q (q (q (w 0x1efc38c880907fe 0x1fc410745f388de 0x11bc0e1877e8c1b 0x842314c1f30c33) (w 0x67c0c7462f8f02 0x8320c7c4210832 0x7cc0e186358f02 0x25440c477f88de)) (q (w 0x20623c0c773015e 0x1f9e3c087c180ba 0xbd4129c26104a5 0xfbc3e047eb85f2) (w 0x1fc61f788188f83 0x5f40c384210d61 0x10640cf84208feb 0x21660a187dc9063))) (q (q (w 0x21f617c824b0679 0x2024200828d10c5 0xf0c0f384e50f7e 0x1ff2146c46f03ee) (w 0x92c0b2828d067a 0x1aa441682f902c6 0x17841f186af0d06 0x63c3fb83610fea)) (q (w 0x1f043f88095034a 0x215433180750ee6 0xfbc1f687cd07d2 0x5f40dd880e851b) (w 0x42c3e0c1b9036e 0x1f9c058828d0ff2 0x1dcc3f880950bc2 0x28419a428d87de))))))) (q (q (q (q (q (q (w 0xbd416984570496 0x6dc0c8841905f2 0x1ff2125c0950372 0x20241db887d0786) (w 0x7ac1b087fd89ca 0x1fe40c787f50fee 0x58409d80ed0496 0x1fc404a828d0262)) (q (w 0x1f3435788550fce 0xfb41f183e90ee6 0x1aa433183ef00ea 0xd843fe87fe82c3) (w 0x1f3434688550fee 0xfb41f183e9031e 0x694409868700ea 0xd241a38681012a))) (q (q (w 0x17720f5c13102c2 0x5841a4828d83e6 0x20b40b181650fae 0x7ac0c787f7030e) (w 0x1a04237805d00ea 0x204c0b083470692 0x20640d287e70162 0x6dc0ce824a83d7)) (q (w 0x1d440c810b0372 0x1fe404b87e71026 0xd1c1a4868103d6 0x1fbc31a416182c2) (w 0xfbc0b0419d88de 0x7ae0e1862e82c3 0x92e09b83e70d59 0x83a31ac0b50efd)))) (q (q (q (w 0x191a3bfc1f30172 0x2fc382412f825e 0x1e1602f87848fcf 0xfac35547f18c0e) (w 0x191c0b0862d01fe 0x18d42e047fd8fe2 0x17c057807d0112 0x1fc432386070bc2)) (q (w 0x4d424746358ffa 0x126c10581e90b1a 0x14dc0c2817f09ee 0x3fc237838d100e) (w 0x1fd439081e68fe3 0x1f3407f87f106be 0xbd411b8251025e 0x1814353866105f2))) (q (q (w 0x1fe43b981610c5a 0x10d440c4721801a 0x18d631a87810ee6 0x1ffa3f8c84302b5) (w 0x20622a8c1870aa2 0xd241a386810e7a 0x13f239ec0ad0c6a 0x17e409b81710fe2)) (q (w 0x1e6428d84ff031e 0xf84005877101ba 0x18402d805f07ce 0x18602480ad0e7a) (w 0x7cc3f940ad815e 0xf9c34e846f026e 0xd1c0b0862b0ee6 0x20022fcc635016e))))) (q (q (q (q (w 0x177a39ec635068e 0x2242df873d0bf2 0x24c3228635068e 0x2b431a83470e92) (w 0x4dc2a884fc8bf3 0x146c27580ff031e 0x1e0c06e83e707d6 0x25404b807d0f72)) (q (w 0x18d612482348aa3 0x2b42fc85510f01 0x1222030c06102c2 0x146c056c13706c2) (w 0x93427580ff07ce 0x63c27e82f9046e 0x1ee406e87990f06 0x2b607f80ac849b))) (q (q (w 0x48c244c1910369 0x154644a810f01d2 0x17e60b0816f0c59 0x18b608080f90fb9) (w 0x18405481610499 0x7ec3ad8828849b 0x2a4127824c8e7b 0x174c1ff424d80c2)) (q (w 0x117c22e83910846 0x18be237862e8ba7 0x2723adc7bd0d91 0x132c0ac409d82e2) (w 0x1e060c381a88ee3 0x5622abc16f0aad 0xd2435444c5898a 0x1dec0d447dd8d0e)))) (q (q (q (w 0xa3410747f189da 0x1c823f9c16f0162 0x6942f0881903e6 0xb412887cc8e43) (w 0x93442b80f501fe 0x934390402d82c2 0x1fd60c787f68e43 0x1f023fec82d1129)) (q (w 0x1f0641680610162 0x20642f087210ff2 0x5841f84721849a 0x17743e088189003) (w 0x1f0612687210692 0x215429180ad0fe9 0x8dc12887cd07ba 0x1fe40b0885705f2))) (q (q (w 0x20743f1880c815b 0x5c43f447e38ff6 0x1b43ff859d09ca 0xefc09881390296) (w 0x61c3f18583050e 0x215c40987f706da 0x1f3417d87dd02c2 0x13dc3f94139849a)) (q (w 0x63c1af838d0a6e 0x1f34400802d0272 0xbd411b8251003e 0x215c030846f05f2) (w 0x1fe4056868d02c2 0x1c841a488190f82 0x2a4030402d849a 0x108c3d5402d805a)))))) (q (q (q (q (q (w 0x9412940ad88ce 0x225209cc2f905ea 0xb20a5c5510046 0x1dd2016c0610156) (w 0x1062055c02d02c2 0x24c3a441618876 0x4dc1f3869c849b 0x83c276871703d2)) (q (w 0x2c423785df03e6 0x2ac1a3816f0ee6 0x1782128c02d00c2 0xdb6128825383e6) (w 0x1832272c71703d1 0x18405882510bf2 0x1dcc125846f06da 0x18612880ab005a))) (q (q (w 0x6dc0d9809301b5 0x1a7c1a386ae8157 0x1aaa030c061005a 0xf843b9424b81fe) (w 0x116a016c061005a 0x2040f5406185a6 0x18a20f5c0bf08de 0x11bc4124251830e)) (q (w 0x956130825486db 0xc1c10887031019 0x100a29bc46f03a6 0xaa41d24583855a) (w 0x92c32343a58902 0x17e624186e48497 0x7d4314c81b0971 0x1b1400384fc8e07)))) (q (q (q (w 0x1dce02e80ae8e43 0x12ec1b247758112 0x1cbc05080ae8f57 0x31e063873a8143) (w 0x48e094812302c5 0x4a615582b30d19 0x2820b1c0c9015d 0xace02e80a18116)) (q (w 0x10623e0c0970f31 0x2a3e6c2f508ae 0x6e23eec05d00b2 0x207c34747e38216) (w 0x1fce21286da8fd3 0x1fd62d784250b55 0xf743fbc3df0a45 0x1fee21d846c8ff3))) (q (q (w 0xd723ffc3610c99 0x1fc4105480185f6 0xaf416082348fe3 0x1174135806a857b) (w 0x1ac22f480788b6 0x201c22082d30456 0xb4e154835280d7 0x5bc220c39307fd)) (q (w 0x20660ed845e9027 0x1392208c411070d 0x4dc1db44e5826e 0x7fc07682009037) (w 0x806242875e83ff 0x1d7e1f083eb0279 0x1c6e1b0871b08e1 0x20762d983070be9))))) (q (q (q (q (w 0x170240fc0d70155 0x1aca412c301060e 0x209641285cd0606 0x210e34a83110b7d) (w 0xd743ed82670345 0x209442186a28347 0x16f418186809087 0x215e3cc874890ab)) (q (w 0x21c22adc55b08c9 0x1ac243ec2f104c6 0x1d5a43fc5cb0606 0x220a442c229064a) (w 0x8e61b982150472 0x220e32882a90c85 0x1914443c3190b29 0xb432586410696))) (q (q (w 0xdbe10f836e9113 0xb203ac21f00e9 0xdf41ed45438a86 0x93604b824c87b7) (w 0x20ba447c4791141 0x11cc274482f88ea 0x20a623a882889d3 0x1f8a063c089018d)) (q (w 0xd1c44547e38132 0x225e116889e9117 0xb4a1d2c3490749 0x11ec40942d38902) (w 0x21e624288789027 0x942287c7bb0a1d 0xdec0d14251816a 0x201e3de88068347)))) (q (q (q (w 0x216a11cc23d0471 0x120408c485b88e6 0x1f3e23c87ce8233 0x1e5a195c4750655) (w 0x11e40fc479786ea 0x18b6067862c83f3 0x1532435c48510d5 0x11d42e9454d88e6)) (q (w 0x222e23b888a8ba7 0xb4a448c4751121 0x11e42c042d38692 0x155e24185568b03) (w 0x15f208cc3490231 0x11e41e4434988ee 0x15f623c87028793 0x1bfa2eac4830ba9))) (q (q (w 0x13414d470383e6 0xaae1a3823d0556 0x1f3a1a3c10b1129 0x5243b1489d83f6) (w 0x22861b08388913f 0x1d8e1e383c50ec5 0xe2a00cc0190205 0x8f436b48a5847a)) (q (w 0x67c0c848a78d26 0x25c3f548ad836a 0x1b5c1c986ea915f 0x12e02580669163) (w 0x12221d0c8810741 0xdac090810f0126 0x2ac08580d6821f 0x168415686828243))))))))) (q (q (q (q (q (q (q (q (w 0x1cde02c87368913 0x220636983930dcd 0x22ce36480070be9 0x243a4824d0f35) (w 0x1a8421286a4916b 0x1b1421286cc916f 0x11c0a846c58d92 0xab434743ad875a)) (q (w 0x109437048b98b56 0x109432a48bb8dca 0xe4c22848bd8ca6 0x20a4297882e917f) (w 0x23063df882e8a5f 0xbe43cd82611065 0x840db483385ea 0x99422f40238046))) (q (q (w 0x91c14f48c384ce 0x11cc2bd84e8848f 0x61c2ad84128af7 0x20ea2adc47903ea) (w 0xe4c1e181fb02de 0xf841f785c90b6a 0xf9c2e385c508e6 0x20ee2df834b0b7a)) (q (w 0x2c406586ef0e79 0xf9c1ae85c90b8e 0x16c423783e107de 0x2316016833b0b9e) (w 0x2314191883b0b99 0x16ec2e185b107d6 0xb419d85cf0672 0x20ec41b81789077)))) (q (q (q (w 0x170c19b8339046a 0x208241dc02d0b76 0x11bc05c81fb02ee 0x170c3b2883a9043) (w 0xbc241dc02d0b76 0x16fc2dd85c3106e 0x7ec3f787ce918b 0x8d412f88c4918f)) (q (w 0xb42e18339066e 0x20ec2de834b0b76 0x231e05888c6918b 0x108c0dd80b11139) (w 0x232622c845f06ba 0x3fc20c80750b69 0x10940fd819d0b96 0xd7405888c70846))) (q (q (w 0x16dc46485cd005a 0x98c03e80970b8a 0x231417882f50492 0x16c411a88370b9e) (w 0xcdc19c833b0b7e 0xb441d85bd0696 0x16ca0cec5bb0b86 0x1dbc1054263812a)) (q (w 0x1a1c00382d68edf 0x1a2407f86429077 0x104c2ae8158918b 0x231e21d845a8abb) (w 0x6a2464c5390745 0xd8407f881b102e 0xb3429c4817830e 0x96408d83a304fe))))) (q (q (q (q (w 0xe341dd84170826 0x4dc40b81590712 0x202438c876d06c2 0x6a426987e109ae) (w 0x1a3a269c0ff030e 0x4dc32744d7809a 0x205e00386068a73 0x205a465c47d0e29)) (q (w 0x1c27548178d52 0x1dc425c48cd8d72 0x195407f86d48ee3 0x97c13282f0919f) (w 0x99623a847084bf 0x5740ac804110b1 0x23460b7820e90b3 0x117a469c185035d))) (q (q (w 0xcb422e81a38346 0x21b246bc0c911ab 0x1a401e486d8846 0xdec22c403d84d2) (w 0x149c36f406986fe 0x13ee23c84fa91b3 0x182246dc3c31035 0x89c2874609838a)) (q (w 0x8f414d48dd843e 0x1d16064874491bf 0x8ea076c0ed1079 0x21e211dc4250862) (w 0xf3c11d483d83a6 0x15b43df83d907fe 0x8ee1c984f109e6 0xf3e184830d099d)))) (q (q (q (w 0x66421b82e90ac9 0x83422a84510612 0x232c1e283ce8333 0xf3e23887bf07fa) (w 0x41a1b5c40b06d5 0xff60ac815b0022 0x124a00ac0150209 0x1192082c1c7037e)) (q (w 0xff20dfc3ff0892 0x21720e3c48d097e 0x641c443fd8612 0xeda00cc39310ee) (w 0x2f42ef48e19012 0x15dc225885c91c7 0x112e38587d50e16 0x992472c32d08b9))) (q (q (w 0x12e2473c3c311c2 0xae41ae48e985aa 0x23b6064835c91d7 0x1d22477c1770b05) (w 0x148c21048f180ba 0x23d61f683e911e7 0x61c0fa84790fb1 0x1a5247bc6450d42)) (q (w 0xbec1968391074a 0x156c211845d08b6 0x1a0434e83c306c2 0xf8c1f783e90d3e) (w 0x6ec3c481c30b7e 0x1a6c32286a111ee 0x16fc0e187d2874b 0x1de4271877509aa)))))) (q (q (q (q (q (w 0x2bc03e857103ce 0x2c41f788f10d02 0x61c0fa8479074a 0x23d41f686450d42) (w 0x156e15e835c874b 0x7d423c817d0ae1 0x1d2247ac34d005a 0x1f6247bc0c90eea)) (q (w 0x1a5447b85bf0386 0xe940be864511ea 0x36a3ecc1f508f2 0x6aa47ac65f0eea) (w 0x135447a85bf0386 0x2bc03e81e709c6 0x19143ec80b111e2 0xe960fa83a502fa))) (q (q (w 0x123221cc2cd0871 0x1e8434044e3897e 0x1a5405e83ef0f43 0xf8c34f47d9805a) (w 0x1a9419d85df0fb2 0xcec34a47d9874a 0xe9435287d9090a 0x1f661ef869e874b)) (q (w 0x57c1c6813706c9 0x12a4043800f002e 0x5fc0c285550976 0x3fc0d481ad0f02) (w 0x5bc1ee869e802f 0x23c647183c90953 0x7d447887c30d39 0x1f0e23c84b90936)))) (q (q (q (w 0x226e25c84f71135 0xe241c682590745 0xe8e0c2857084b3 0x1a92478c16f0a4d) (w 0x5bc3ec47c38f86 0xb43e186948fb3 0xcba3e1c3a50c56 0x123c246852906ca)) (q (w 0x4d4099800f090e 0x1dec37c8159035a 0x61c0bf81850e0e 0x149c3f8876f09da) (w 0xcbe07f81f508f2 0xcbc47ac3e50d35 0x1a5c32e83af0952 0x1a9431586450c02))) (q (q (w 0xcbe3c486a3074a 0xf6a47bc4c50a4d 0x9b42048071029e 0xb141ae859504d6) (w 0x5b42cf80718196 0x187434f88f702ca 0x1a9432f869901fe 0x13b20a7c69d026e)) (q (w 0x9b60fa852709ca 0x1a740a7869b0fb2 0x18ac3228789065e 0x53e1d286a50f86) (w 0xe341cd82930481 0x14a428383650712 0x121c2478491091a 0x1dec37c81ad001e))))) (q (q (q (q (w 0x4cc0c3817f030a 0x1fc43b784ed026a 0x11e427d852711ee 0x8d20c2c0ff03ea) (w 0x1f6c1ae83371186 0x70c2df80c9065a 0x1a5c32e81850376 0x1a9432f86010d32)) (q (w 0x23920c2c4a9075e 0x235c2df41a38346 0x23d2120c1bb0386 0x10220c2c645030a) (w 0xcb41438289007e 0x32c162835d0646 0x5bc0b6869f0b3e 0xfe32f869902ca))) (q (q (w 0x1a7401f824104d9 0x197c3e1814f030a 0x1a941d2862b0c8a 0x61609b8628829f) (w 0x82a120c3230ead 0x1364298883d002e 0x12e42c384f70996 0x1a5c3518789090a)) (q (w 0x191434a802d0c02 0x82c43c801684db 0xd7c0b04017890a 0x10ec22d83910712) (w 0x19142c3853101fe 0x3c254815c850f 0x4d409980df091e 0x6140f281af0d3a)))) (q (q (q (w 0x6f414386a1030e 0x14c400b81bb0382 0x1d7427b84cb09b2 0x20e425c85870746) (w 0xb430086970cba 0x191407f8695090a 0x53c1d2862b04da 0x9b61f2869c802f)) (q (w 0x21c007815f026e 0x59c0bf80df0956 0x82c26681ad02d6 0x13dc26584d9107a) (w 0x180434b84b90746 0xb41d2862b0c8a 0x7a2007c695090a 0x1d7427b820b02aa))) (q (q (w 0x121401688390972 0x21e1d2862b0d2a 0x3a0bfc1550415 0x1a8c3c4869b010e) (w 0x1f640ac400f802e 0x5841b4869d026e 0xa1e34d84b90996 0x21c0d3818504d9)) (q (w 0x121434d82870c8a 0x18ac0a7802d0d2a 0x10e420b4087874a 0x15941b1826d8826) (w 0xa1e24684930976 0x6a2144c1c1037a 0x794099828902fe 0x1d743f084f709b2))))))) (q (q (q (q (q (q (w 0x61c0c288390972 0x180434b80870d42 0x11841d2862b0c8a 0x1a54242802d029e) (w 0x3e00b800f088a 0x3c00bc1f30bbd 0x21e1e3881a801f 0x3a0bfc13302b1)) (q (w 0x832007c14f0676 0xb438584ed11c6 0x1a940fa8695090a 0x167c02b8856829f) (w 0x112c05880c3015e 0x7d434a8485005a 0x16fc352800f0116 0x53e351814f03a6))) (q (q (w 0xa260ec81db0c05 0x88611085190625 0xf22149c13703c9 0xcbe315831382de) (w 0x15dc24281271135 0xb40fa84850e16 0x238c0a786a50d2a 0x66410841278d2a)) (q (w 0x53e24284ed0ad2 0x5cc0f784e30031 0x844106836102ea 0x161c276814f0a62) (w 0x1a5c34d83930e16 0x121400781a50c02 0x9ac22e40198d46 0x4f6451843f027a)))) (q (q (q (w 0x114422a82cf086d 0x66643783d2829f 0x1bfa167c27f07a5 0x5c37f439b82de) (w 0x9fc2a583d28747 0xe9640d83bb0926 0xe8a1e3c56504d9 0xeea1e9c69f02de)) (q (w 0xf6e1b088390a7e 0xf741f387a10d3d 0xf3c2bc4439890a 0xe4c37f81d1039a) (w 0x1a6c34080190552 0xf8c1f683ef0d3e 0x180434b865d0c56 0x23a200cc6a3090a))) (q (q (w 0x5c00c8137090a 0x1a5421c869d08c2 0x5c1074019805a 0x121438940178ea6) (w 0xfbc340869f0552 0xf3e34a802d07c6 0xd440dd82fb0979 0x1c5c3a784ed041a)) (q (w 0x1e7c0be81e509ce 0x962225c1ed090a 0x14c431684930a76 0x161c13a81890306) (w 0x1a841b083db030a 0x1a7c1f086810896 0x1bfc0b7816b02ce 0x1a5c32e869b0a46))))) (q (q (q (q (w 0x6422284850c02 0x1a741e7862b026e 0xb434a81270872 0x5bc306425983da) (w 0x7b412c83df0d3e 0xf3c3158137090a 0xb434a84390d3a 0x101414488c684b3)) (q (w 0x9d621d87fb0b26 0x14fc0c181991035 0xf6c41c818504e6 0x7cc13a86a106c2) (w 0x1a040b581670bbe 0xf4c1f983e10746 0x3c30086970d36 0x9d634e813708c2))) (q (q (w 0x1a040b782a9002d 0x9d41ef83eb0d3e 0x641e7862b04b2 0x1a54242802d0872) (w 0x5e34a88e3024e 0xf0c44785531025 0x5ec232401982de 0x5ee0458162824f)) (q (w 0xb5212cc5530881 0x1a7425c8275826e 0x11e41f183dd0c56 0x20a434e428983ea) (w 0xc4c2bb862b07d2 0x11e4144869f0e16 0x32c2cf428983ea 0x59403884d08747)))) (q (q (q (w 0x18ac34e81370b02 0x197c34c83e307ba 0x6434e40718d4a 0xfac1f3862b0d36) (w 0x964447401987de 0x24c3bc425988f2 0x9640bb859f0e6e 0xfa434d869d0786)) (q (w 0x1a0400b800f07da 0x200411d42598032 0x57443b80cb01f2 0xa84148828f0b3e) (w 0x1a6c1c9832b0b06 0x1c1c37c87bf07ca 0x4dc27684f30d3a 0x18ac0b78581111e))) (q (q (w 0x1a7c00c868104b2 0x1a5c351828900e2 0x1a9423c80170c02 0x8ee29e88da8033) (w 0x1a7409b803f0b01 0x5c1f183dd0c56 0xd7201fc6a50032 0xcdc15e42598a5a)) (q (w 0xa262cf80cb04b2 0x20a2147c3e9065d 0x7d444784ef0f1e 0x1a7c352828f0d3a) (w 0x5dc144428f807e 0xfc34f828f0523 0x6400b865f0d32 0xab41d18258807f)))))) (q (q (q (q (q (w 0x1a0434e882f0542 0x197c34c83ef07d2 0x1e40c0819a84b3 0x1401b81cb0866) (w 0x142c24f84b50986 0xe14141829704f2 0x10041ca83970202 0x23bc0ae806700ca)) (q (w 0x7d423c804d055a 0x13b43d1870709e2 0x223c27984a50f7e 0x160409a81330512) (w 0xf9c1f286810d36 0x1a6434b865d0d3a 0x964315865f0c02 0x20a444784f30f7e))) (q (q (w 0x7d444784ef0f1e 0xfc038869f0522 0x197c34c86a50032 0x1600b833b002e) (w 0x4dc39887ed03d1 0x167c15e87448033 0x8d405a80b90b7e 0x1a6419b83390bbe)) (q (w 0x230427940378cbe 0x1961608744807f 0x160028037002d 0x16a200bc23d1005) (w 0xde094859d0552 0x116c168826b0661 0x109c2db407188ba 0x1c8c20140798fde)))) (q (q (q (w 0x4a607f87868203 0x6062d681c50b2d 0xb4a0cdc16f10e5 0x1b9212cc19b057e) (w 0x1a5213cc5eb03f6 0xdcc2274283890a 0x6ec0db428986ee 0xa3e0ae821101ea)) (q (w 0x1822148c0070015 0xe6a14bc47f02de 0x61c2b842bf8906 0x2f406185908657) (w 0xe1607f88a4865f 0x12140e2830108a9 0xe6e11e838c872b 0xe8e34583c30d19))) (q (q (w 0xf3e32181c50d21 0xf4e28481c51165 0x1772202c0070a01 0x2f43814427817a) (w 0x22fc36e4433890a 0x1b7221cc6cf0db2 0x4dc36c444b826e 0x114611e86d0889f)) (q (w 0x127e2de83110d21 0x1c02148c5a30521 0xd441a9849f0552 0xe8c34944a9869a) (w 0x1a4c1d184688957 0x1396135875e8987 0x6dc17c802b0fd5 0x141e154871489f7))))) (q (q (q (q (w 0x1426372885b0dc1 0x1b8a28cc1370dbd 0x1c2c3a645098a12 0xbe413083348a53) (w 0xe4c294433585ea 0x5c439185828a77 0x4061c9810082e3 0x1fca0c8c19110e9)) (q (w 0x1794202453d8786 0x1724181869e880b 0x16c418185de8aa7 0x207c08680aa8af3) (w 0x160e049873a8b03 0x13ac2fa853b09fd 0x16b402686908b27 0x135e26b85aa8b3f))) (q (q (w 0x98a01ec01b0079 0xd2c46f4263811a 0x180624188ee8b7f 0x1c9a30ec2231109) (w 0x11ec22046298906 0xe861b983a08883 0x1da0ccc3750331 0x1ef4035407781a6)) (q (w 0x34e116861c80d7 0x18220cdc4830335 0x120c12c460988fe 0x6c607a81b084b3) (w 0x1a3211bc23704e1 0x1e62155c6d10556 0x187604b80af0046 0xd061ae83410665)))) (q (q (q (w 0x22c2315c81d0b25 0x16fa316c52910b6 0x1b542cf8691055a 0xc1c2e4465d8b5a) (w 0x14a431688808d2b 0x142c13b45098a12 0x20dc4384277896a 0x6ec30e450b8672)) (q (w 0x18b60e985d48c3b 0x1a5e27584ff0b66 0x1f7234fc1d30b65 0x1a7c31547018186) (w 0x1a7e0fa84668c57 0x2c40458701015d 0x1b9445d869e8e07 0x24604880048d3f))) (q (q (w 0xe6202cc05900dd 0x2f42f5406f80b6 0x1316262820e8e0f 0x227a16ec2dd0805) (w 0x1bd40e881cd06ea 0x18a440982af0de6 0x13b42a787350a62 0x5bc3858587057e)) (q (w 0x1ec438746f38726 0xac41fe86f28deb 0x1e621fec16f0202 0xc04126c005049a) (w 0xff40b786f48de7 0x24437e46f58072 0xff437a82fb0602 0x1402048c039069a)))))))) (q (q (q (q (q (q (q (w 0x13fc04883fd817a 0x1bce379885c8123 0x1bcc04887030c55 0x17ba048c5f5049a) (w 0x15cc3e3424d817a 0x37406d84208ae7 0x5060a0818a8c57 0x62e06180c10b1d)) (q (w 0x6c2379c3fd0de5 0x18440f341b18376 0x139e27a84e7041a 0x1bd6016831b0fc9) (w 0xd2c2ee858b0b79 0x7740dc800502fa 0xfac2c080930376 0x162e004810d0dea))) (q (q (w 0xeb237ac8ad08b9 0x764003833b03fe 0x36400483230dea 0x39c44a810907ce) (w 0xfbc04988050196 0xe0c3664007805a 0x179435e81fd08da 0xdf431886c10d72)) (q (w 0x1c078837f01de 0x162c1f088530672 0x32c1f383ef0516 0x1e0168093100a) (w 0x3662c583e711e5 0x1eb21c1c46f0fad 0xb41c183ad8676 0x214c06c817d0deb)))) (q (q (q (w 0x201405880cb000e 0xb41f7828b0126 0x47c1cb8850800f 0x6ec06f803307ba) (w 0x4cc0da848f1096 0x60c0c48137026a 0xe0c26284f102fa 0x16740f9816d041e)) (q (w 0x1a242ee85fd0d1e 0x2c406586850cb2 0x58c057834b0b7a 0x22540a5800501ea) (w 0x162c006802d08de 0x36003884f0126 0xce01680cb0b05 0xb94023827b0069))) (q (q (w 0xef41c6815105c2 0xf74073842106be 0x4dc09a81ff1096 0x20ec2de833b0262) (w 0x6ec0ee81d903d2 0x1c5c37c80f50212 0x13b425681b9036a 0x1bd43bf84e702fa)) (q (w 0x7cc2ce88530172 0x196434485dd0bfa 0x34002834b0d0a 0x162c016846f109e) (w 0x3600380330126 0x214405881770de9 0x6e41f180af02fa 0x34426810b00ba))))) (q (q (q (q (w 0x1e00380930066 0x13cc3c781270be5 0x7ec1e1820f09de 0x361b0816f08de) (w 0xb4003809910bd 0x1c5c0be8292800f 0x83c07a84ed0372 0xd609b846f098a)) (q (w 0x16f40be856702c5 0x134442885370706 0x24c01683e907ba 0x1c1a586910066) (w 0x14dc0b185bc808f 0x21441f8817700ba 0x3661a58689005a 0xf8c42784d10069))) (q (q (w 0x2e4023884b01b2 0x1a442ee868903e6 0x24c00380050696 0x203a023c033109a) (w 0x141a585dd0172 0x16040dc81bb02fa 0x24c0048047021a 0x1b62023c033109a)) (q (w 0x1b7436785c70a6e 0x17ac29b85b081b3 0xd43d881f30bde 0x1426883e101b2) (w 0x18da01ac02d02c6 0x16d41f088230a6e 0xf9c01a863b0c66 0x2c40b18033000e)))) (q (q (q (w 0x11c02f8005100a 0xfbc1f5802d0126 0x14dc2e74035808e 0xb8420840478dd6) (w 0xcec22140e785b6 0x21a44188419062a 0x47e01a8007005a 0x24016883710d1)) (q (w 0x54604c824e824f 0x2641a34189806a 0x47c04c87fc83ff 0xd438f80350a46) (w 0xce43dd8126823f 0x3d444a424f805a 0x18042ac84cb02ba 0x168c3438393009a))) (q (q (w 0x1b2431886b90d82 0x7fc4118189000e 0xcc01a8099049e 0xce3d68382800f) (w 0xb40038339024d 0x1c7c08f83dd006a 0x8a43b54007806a 0x47e3d68292806b)) (q (w 0x150c00380db11e5 0xcc05c85008313 0x87441f833b0016 0x1ee427f80db02de) (w 0x1c420817d005a 0x1c423818907de 0xce003884707ce 0xb404b83390e11)))))) (q (q (q (q (q (w 0x62600388af0f76 0xca0ffc7ad0f9d 0x74c41540338312 0x1a20c4c46f0726) (w 0x74c0ff424f8636 0x87610e82f083ff 0x16f213dc33b0059 0xd2c34842db8a6e)) (q (w 0x22c0f042e18d46 0x35c06d881f0372 0x15aa070c0e501c2 0x118c1c9836101ce) (w 0x13ac27e84250786 0x13fc3a485f50a36 0x1a42073c46f0ec2 0xb6e1a5868905b6))) (q (q (w 0x15da172c007108d 0x1ee40fd88290476 0xd841f3851b07de 0x146c27584fd0a02) (w 0x8ee1f3876109fe 0xce13d8033000e 0x1c01988af05ca 0x1c3e0403387c2)) (q (w 0xb9601982e48707 0x22ba1dec3370575 0xfac01982e5000e 0x130a003c007108e) (w 0x7ec38284ef0f1e 0x16f42ee884d03a6 0x11bc05880c90196 0xd2c3498851005a)))) (q (q (q (w 0x1e1c180068067 0xc64364867b0469 0x3431142e58636 0x19542eb864d0c9e) (w 0x1c32886570ca6 0x20dc0bc8234801b 0x9e43be43838f76 0x6221f8c0b11176)) (q (w 0x165c2db8177055a 0x194432186550c9a 0xb406580b1000e 0x104607f84cc8313) (w 0x13cc15681770b35 0x1df410687e90fea 0x2e42c7444388de 0x134604a873a898b))) (q (q (w 0x139e00388890c85 0x15660fd80b50ef9 0x159e36686c50bca 0x19fc28084250ab1) (w 0x159c2ca80090cee 0x1566016833b05f6 0xcec46e87bb0b29 0xc740ce81c90ab2)) (q (w 0xb418a833905ca 0x1e218ac4e705cb 0x139e003802d11da 0x7ec3be853d0885) (w 0x110e01680cb0162 0x1f7c20084290ec5 0x1efc1cf839d08a6 0x13c4279882b0ada))))) (q (q (q (q (w 0x1a4c0bb87e7055a 0x187c33e86cb0b5e 0xfc422186e90dbe 0xb406580b108de) (w 0x1f9c156803e87e3 0x16442d885e902ee 0xfe2f585f10bba 0x1f3c05a872f0b85)) (q (w 0x179420c81fb0d8a 0x8d41bc837f0d9a 0x139c0168339066e 0xb419d8315043a) (w 0x10a60468058862b 0x2122221c1770a6d 0xc540168453908a 0x139e0bb82da862b))) (q (q (w 0x9e229bc34b0d25 0x119c21c84630786 0xb4064807908de 0x2fc2c84439800e) (w 0x150c3cd4463816a 0x32403c88608a7b 0x1566003802d0162 0x104632884110da1)) (q (w 0x1642262c4c50b61 0x15ae3fa85af113a 0x1b343f786c51139 0x3241c185e50c96) (w 0xce419b84950162 0x1c016827b06ba 0xb22c5c3150a7a 0x162c18a853d0b2a)))) (q (q (q (w 0x1654172864a8b2b 0x1a5a172c0070b16 0x189c1f0881d07d6 0x2432f83ef0cf6) (w 0x107a2c5c2e5062a 0x7ec30c856702fa 0x1b342f28081060e 0xdfc34c86c90c96)) (q (w 0x9ec2c5849506f2 0x2c40648079033a 0xb94003802d06ba 0x159e46e8494883f) (w 0xd64016458b805a 0xc9400480e68b2b 0x162c19c85950682 0xb41f083eb07ce))) (q (q (w 0xcec20f82e5062a 0x1cb41b340e7805a 0x39c11983330192 0xb9418a802d083e) (w 0x8b4114812681cf 0x18ba093c2230c56 0x1c32a863b119e 0xb960bb852e8447)) (q (w 0xc5615681fb0a5d 0x12aa199c7930c71 0x1a7c22083930c02 0x1efc277878f0ad6) (w 0xd06237821109e6 0x1a9220fc04d0f91 0xfc0bb8681062a 0x213406488510066))))))) (q (q (q (q (q (q (w 0xce425802d0196 0x177218ac5370d49 0x1a3a255c5df0696 0x2272297c6a10696) (w 0x14de05885dd0fd2 0x1094199841f0da5 0x1ed420f85e68667 0x15ac19987cf03f6)) (q (w 0xcce01680cb0162 0x1c2eb88bd1139 0xf7c199458b8162 0x1efc300459587c6) (w 0x1f3c27984471176 0xfc0fd855907e2 0x15ac29b858b0b2a 0x32c058800700f2))) (q (q (w 0x107c36b403f805a 0x195c1f183df0c7a 0x49401d43f1800e 0xe3c17b8271004e) (w 0x20ac36b83910492 0x1b940bb82ad0682 0xdbc01f869307e2 0x1e42b5819d08de)) (q (w 0x49c06580b1000e 0xb43a2831904f6 0xccc29b402781ce 0x1a4c45886008077) (w 0x1e3c3df869f0076 0x208c10884ef09e6 0xf941ee83e90312 0x1e4237856b004e)))) (q (q (q (w 0x49c06580b1000e 0x39c016874504f6 0x1b542cf87c8804f 0x2c41f183df0c76) (w 0x32c2d680070caa 0xf9436a403b805a 0x18043cb86dd072e 0x11a401d86e31052)) (q (w 0x10ac216878f0f7e 0x15643e784ef09e6 0x1b9c2d685ef03f6 0x1a4430d86790dd6) (w 0x11bc13d8127004e 0x39c3a2807904ae 0xb406580b1000e 0x190c46281a8804f))) (q (q (w 0x1f2434d403b800e 0xec1a5804d0c8a 0x1fe4427841b02fa 0xee00383e307be) (w 0x213c340841f0d35 0xf941f482db0312 0xec428803302ee 0x1c03c87cf0846)) (q (w 0x32c42682e10162 0x1564276877b03f6 0x1d1401684ab062a 0xce016802701ce) (w 0x1e3c01984e90a5d 0xc540fd855909de 0x9e01384ab05c2 0xce1f282db0d35))))) (q (q (q (q (w 0x9e016833b004d 0xb419d87f90a1d 0x2034019884a8077 0xec42883f71052) (w 0x1e3c2b6846908aa 0xfec27784f10a5e 0xc5405a87ad10c2 0xcec0ce82e10956)) (q (w 0x9c1ae82fb0632 0xb4237874500f2 0x9e073822b000e 0x914016831905e1) (w 0x179a019c0e7004e 0x7ec13c85df0886 0x32c0fd85910162 0x5dc023403b805a))) (q (q (w 0x16bc01fc6d70dca 0x4960408250808f 0xdb2093c1fb1051 0x22dc45d856d1102) (w 0x8343e784f1084a 0x1e4058846f0076 0x626003802d0192 0x15ac0c4803f0d49)) (q (w 0x32403c80cb0162 0x11a01fc007005a 0xb406580c90162 0x6262088636808f) (w 0x62206cc0d90d39 0x108c414841b02fa 0x148c00384390076 0xec02386a48077)))) (q (q (q (w 0xb4064833b033a 0x13bc3c784ed0ef6 0x1e410884f10ada 0x214c06c846f000e) (w 0xf9c1f7828b0196 0x32401383e107d6 0xee01980b1005a 0x19542e680810445)) (q (w 0x11e00380790d46 0xb4064803f0339 0x214c023803b07c2 0xfac1f7828b0196) (w 0x2c401680c9004e 0x9a019c27b0066 0xf84013403b87d6 0x148c19d850e807f))) (q (q (w 0x39c115802d07ce 0x9a01dc03b004e 0xcc1ae8261053e 0x8ea019c0e7005a) (w 0x9c1f5803300be 0x9e13d803b007e 0xce178821d0c69 0xc54428873d1095)) (q (w 0xfb441180330956 0x2c423783df07ca 0x20ca019c02d0196 0xd6419c80690152) (w 0x108c3e7403b805a 0x2c422f84590376 0xfa4462884e807f 0x190c34084c303d6)))))) (q (q (q (q (w 0x13dc410857f055a 0xea44288177041e 0x8d40fd803f0722 0x196c255884d062a) (w 0x67403480330076 0x11bc1ac8339066e 0x32c06480b1000e 0xd2c3214033805a)) (q (w 0x9a01dc0070c8a 0x21ec2f440338066 0x13bc0fd82790f1e 0x2c423782110f9e) (w 0xce429e8382807f 0x106a023c02d066e 0x17e22e812d09be 0x19440fd83c30ba5))) (q (q (w 0x6ec0e1864f0bae 0x7aa01fc007007e 0x16bc36b863d01fe 0x108c01f86570d4a) (w 0xfac429852300be 0xd640ce804707c2 0xa2c06580c9000e 0x9c01683ef07ce)) (q (w 0x77c3de40338066 0xca01fc0f101d6 0xf9c291403384f6 0xe9c43e404787d6) (w 0xfc137821d092a 0xb406483590676 0x1804328405f800e 0x7aa054c6430b2e)))) (q (q (w 0x1a24340879701f6 0xab423486590bfa 0x13bc0bb88210f1e 0x834428842b085a) (w 0x95c44b83a70f9e 0x14bc24a81fb0386 0x12ac42683150076 0x9bc1c8805f0cb6)) (w 0x2c4003846f007e 0x3240ce83590196 0xcc013802d0676 0xbf)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1753174),(3,1499231),(5,9664774160),(6,343044839871536195212227809144121244172320),(7,14362787926),(10,10847144907794660253719),(11,108202661326189092844003375),(12,481918148699086862),(17,101167351849095),(19,16644702303),(22,1835103),(25,133604622737503),(26,1139536065151475906),(27,1080977169931051089),(28,11677712430),(29,117661569376310),(30,114910240563337),(31,136904567079064),(34,1139547609419415733),(35,1859791),(37,673463562802440916150167601159),(44,96217536315537),(47,114363035033695),(48,1121523865128444088),(50,123708548259985),(52,16711983320),(53,623997044361407791257462669479),(54,923334690366144648),(55,932345738918305937),(56,9187577550176100221080),(58,1859759),(59,247607957162471252242194317318),(60,136351656902713),(61,1474709),(67,13355951674954057375789),(72,614090803521052000414520320094),(78,2454451367624186462040841685164049),(80,968375636992401550),(84,111230030769542853118722102),(85,106664977424550),(86,114857140314786375599095865),(99,10268844167),(105,1085491218744606873),(107,13020487814),(109,13020586118),(110,1859718),(111,14905419600110310195234),(112,136352462463110),(113,13020536966),(114,13020602502),(118,136351858401432),(121,194621209362531),(128,38690090848697360352673840),(129,10846928735012546469894),(130,123617129618052973334986786),(131,10847144912192706764806),(135,73148498417721920294625454),(139,7302553858654636807934968194465862),(140,62128917250127),(143,1414268828640493615),(144,106664977424559),(145,833262149740863630),(146,4243179026750244102169),(147,1711436585461702685),(148,38689426680315922522431502),(151,8265118744350733107257),(156,1035946125620854927),(157,15704883371),(158,626472924366146514227314466984),(160,2312442299146564760276648040136722),(165,8929260060206710309007),(167,7627107077052457967525339045756980),(168,118211393020039),(176,139104933011682),(177,123705327009934),(184,38689795660254835544285201),(188,118761685901513),(189,123707340300430),(191,1360113478899441702),(192,1116992772810154000),(194,4722848419710847303727),(197,83572548182049),(199,16309305526),(200,73148498417721920294600872),(204,307042983687456028022492430370),(205,13577312604388260962351),(206,10201325592),(209,75263934278728019912949913),(216,824256598410469415),(223,63145794043468081231188187460934246448),(227,411078048925814595148352666896638757109794),(252,1711543788650274848),(255,9297722029631273697305),(256,16913268865),(270,14497276099),(272,2434136767347830231678982132613144),(279,76473745596118426715701408),(283,8560262142083443261511),(284,297137346941367964621597106216),(285,9298249016216269742214),(288,616566985757479877998930313376),(289,6937391252185562137352696987500616),(291,936862535436583047),(293,8486511180284925698087),(294,136347495702561),(295,136904567431383),(297,15033172029),(298,1035947225669755014),(300,4169450602749730611232),(303,14430118089),(305,14429642776),(306,233104854622302),(310,921139219441970303187357696050),(314,238051448553519),(315,2028434101983653380217992707850250),(316,138554572144701),(321,123159664664662),(323,4125806661722910743014263376384913609589063714),(324,1693423836756484184),(326,13825065021),(327,6491118844266153752427700827717646),(328,810742502202146832),(329,1414189110893363247),(331,4464621024276342235168),(341,6774919088359350094986369808326673),(345,7932933218243229982855),(349,8892357587952331268290),(350,8412728724089973784721),(351,508958438966288416),(359,13429788193594314154028),(361,1585329197751590944),(362,29058629674),(363,13825523790),(366,2596428235151942711924782415609888),(370,4612194984014522056721),(372,15089945614031377539106),(393,563012082136899616),(394,1135024767666978911),(401,9187505493132019597506),(402,8412728726838417309849),(403,9187505488733100589209),(405,576523980530745399),(407,9664471073),(410,9150593985088196903062),(414,139103523373250),(417,1013422628314521654),(419,1089971726882881671),(420,37782916796577929243131933),(423,517250467903357363642553964614383215116354),(433,194620672491619),(434,194621209395299),(435,1876102),(437,828762948831068275),(450,108202698242195238399959087),(458,13872496536165609562167),(460,100616052613262),(461,13208332681419566997542),(464,297137347494716228791800496162),(465,8855491110951476633678),(466,4036603679599397980529884248872991224387403810),(470,1843261),(472,7626800096939074717809861051875424),(478,1085492869623062722),(483,1010270902270517682980094640178),(484,68725785362464),(487,1117005969499996217),(488,2515288693821595256373964144181282),(489,9150404814659709632569),(492,13872496542763753201752),(493,38689869460746878073782314),(510,8993382433),(514,98967590600732),(522,13651153631026661179442),(531,113256207859745),(532,118209245290641),(537,53332622573597),(538,14429577351),(539,13724936101522781667380),(544,13577348635934797389872),(549,1117021358501781547),(551,1080992560945946667),(552,8855473044873370263623),(553,1013427577728598111),(561,9663946777),(568,28455207006),(579,14351864145614343323654),(580,8265069165717538734161),(581,14499438098204019736582),(582,14315123789751604543522),(583,14942159955973048975366),(584,15089733908562725388294),(585,15089887040847405711394),(586,125359426699458),(587,1896072624640409638),(588,14430052502),(589,3547451),(590,4908912629093553804363881246883862),(591,9150512885652569923662),(593,3318031),(594,3481873),(595,3514641),(596,7140022271288023457899419850752032),(597,117661569376284),(598,3514649),(601,14499591230488700059682),(602,14647165183078376472610),(603,14794739135668052885538),(604,28992077918),(605,3187043),(606,1139547611231617208),(607,3186983),(610,83572547657752),(611,136903694032953),(612,20335034462),(613,3547439),(614,1396182408629731366),(615,14942313105852063088706),(616,118208238592135),(617,19940752691209069401735408180477222959),(618,3449143),(619,8929151952371149299727),(620,3547447),(621,614054529363309102598229131288),(622,3350841),(624,75264635363109006095352008),(625,10884029392041627942946),(626,128107668955304),(627,5030607096388973569376172651053073),(628,1711436585998639164),(629,15436136550),(635,3547457),(636,4722789852024635015190),(637,8486470661088325591190),(638,16241442930),(639,16107225200),(640,1097756),(641,15052993570294320398402),(643,38689795628729638756933664),(644,41875712504042078660114793304267882552),(645,69521647356566916585554114),(646,3023183),(648,3514703),(650,3449175),(651,3514711),(652,1135035757279698987),(653,15704572010),(655,316950433269001833483308859424),(656,1121530461929537689),(657,15705358563),(659,175930249510960),(660,4722911475605470642232),(662,1121521666642092226),(663,1089988771393192031),(664,3449191),(665,1711438235534458909),(668,1053942371987087403),(669,38690090848697360352739384),(670,118211393118303),(671,3416427),(673,113812540940383),(678,37783396497502685851615326),(680,8929260060206710308998),(681,8855401009271242760281),(682,14315123789751940145186),(683,11806425144171730042905),(685,68917073725761113021481105),(686,287236849347309189185243791398),(687,3449203),(691,9298276039463167336648),(695,1441222253261094941),(696,70375052902450),(697,4722789852024097996817),(698,101167351906343),(700,963853889651286044),(701,563016481593081916),(702,68725785378858),(704,127006613635255),(705,100616052547719),(706,15200693646216236204092),(707,28186771550),(708,1441222253059768345),(710,14905419600110645796898),(713,614090803520831320731962507320),(719,9150512881256066572303),(729,10201645080),(735,12322888959833724805134),(746,36574175471422334782791712),(762,16644096120),(764,138554572284028),(767,8634085096041432768608),(768,1657386792259280913),(769,963869287847886934),(771,15033483360),(772,544987235649716256),(774,576493740873826336),(776,100615380738099),(778,1441222257891803168),(782,118209782218809),(784,1135006073687965820),(788,1441214006924009504),(790,36574175471422334178689049),(813,117661570195551),(814,6774938895399978805198602399047727),(842,8855121769051915493463),(843,594280737700024120413256015904),(866,1135043461781430389),(886,13429788191944845393964),(887,95667176218673),(888,12322934001327489499206),(889,6752111883704628682846),(891,125358889902274),(893,9150621011627119288416),(895,576512433376854048),(896,96216864792609),(899,131948912320545),(901,27717009502),(902,316949224343141665564552216598),(903,3579091737047164387360),(904,4722911482202540408888),(905,576514084926259232),(906,4722803383716452892704),(908,3481959),(909,38689869460746878073749542),(910,563001633689305117),(911,127008022913159),(912,1089970077414260850),(914,11142297321521979711530),(916,28723642462),(917,16107044925),(920,1360145914559586318),(921,911162559004888571988586995760),(923,123706803404945),(924,13318846477486608433158),(927,2629947),(928,1121523864993988761),(929,139104933011634),(931,123709487784078),(933,1013428123927216264),(935,3514721),(936,2892097),(938,3481935),(939,1085491219751575712),(940,3121473),(941,15369437304),(942,3416379),(943,128106997809320),(944,16912531580),(946,1026944424126046402),(947,76472970819346635487969433),(948,9335079445721695928473),(949,1139536065151434946),(950,3481903),(952,4722789847626051567654),(953,96218006077575),(954,96218006102151),(955,954875284611940486),(960,1396179110161997862),(961,12214911030),(962,113811735707783),(965,1139536064279019714),(966,9150593984536427307062),(967,3416445),(968,1117015865104793657),(970,16309330098),(971,2535581007851665260734022372622370),(973,14430003350),(974,136352528539703),(978,136355549806721),(979,1139547611231748312),(980,16644833409),(981,213862662881379),(982,2064445),(983,4612231017759879987225),(984,15435874365),(985,16241279037),(987,13208413754460270542886),(989,1990885),(990,16711983288),(991,3481969),(992,14429905030),(994,1414199009652105245),(997,118761685803158),(998,9187573047676051595414),(1000,3121515),(1001,1396179110161997846),(1002,1855553419247812640),(1006,11745222672),(1009,968374537145409671),(1012,9298248997517256466510),(1013,1035946125620854918),(1019,16175153379),(1020,1974499),(1021,1139547611231781052),(1023,8486321992267675230262),(1025,13208332681418425950255),(1027,9187577558973266985127),(1028,3481963),(1029,11806492734450561318944),(1032,1666395090623021111),(1034,172631043571767),(1035,1008905284121591904),(1036,1121523865061089449),(1037,1630362445917470767),(1038,1116976279464910935),(1039,106664977424518),(1041,131953073455153),(1042,1117015863091470423),(1043,131951059410991),(1044,1711436585461702716),(1046,14429773959),(1049,125358755643542),(1050,114363102191751),(1052,27918336094),(1054,1441218407722090521),(1056,8486326530506415587462),(1057,1117015867252736089),(1058,125908444364895),(1061,1053959974374162527),(1062,963883579619401744),(1064,1080981572138434655),(1065,95667175931953),(1066,7896134288640320413774),(1068,3367548648892260790728930442054176270729756678),(1070,576514084926324768),(1071,136904298913942),(1073,13356005721448725102666),(1074,70375052820522),(1075,38690090763120168722120729),(1076,14497276039),(1077,53332622901273),(1078,136901546647641),(1080,8486475169637231820994),(1082,8486331036855090659496),(1083,13208413754460270772294),(1086,8597218685024632160450),(1087,8929233021562488823895),(1089,8855364996965891448886),(1091,1026944424662982850),(1093,12987070831177098764368),(1094,1855553418979311648),(1095,175930249445408),(1096,13577366650333038239821),(1097,118761685917897),(1098,133053189243030),(1100,133056410607751),(1102,563013728854081565),(1104,13208386729564038815782),(1107,9298194954321929101383),(1108,1026937277300408514),(1109,9335174022963138322626),(1112,9298276032309361516649),(1114,13087727702),(1116,8929151952371149840465),(1117,9298249016208954138736),(1121,136903225057464),(1123,1139547611231748280),(1124,2434166482744992868098160277864488),(1125,4464548966684519170080),(1126,1035926881885814886),(1127,9150620988537844391975),(1128,11806492730052850343968),(1129,1396146123604934675),(1130,9187491965288492302489),(1132,11807051242930184847408),(1134,138555110088899),(1136,1914089222441812010),(1139,4612194984015730294826),(1140,70375052902442),(1141,1013428677307007121),(1144,1441220607819055151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400742,get4 s2400742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0038125001d 0x5e424a403b8a5e 0xfc1ac805f0a7a 0x1c013802d0192) (w 0x3c040849c81b3 0xfac00681c301b2 0xcec00383e707c2 0xcc013844506b2)) (q (w 0x214c05880c9033a 0x17c1f7828b0196 0xc6c229400d805a 0x9c006835d0652) (w 0xfc24a4033805a 0xd741968329000e 0x36013802d001a 0xf841f5818f0475))) (q (q (w 0x1c006821f0012 0x36019802d0676 0x1d2c052812b0079 0xd5c1ad808d0e8e) (w 0x1f2a013c00d005a 0xa8404e40338a86 0x97c2b3403d801a 0xb201fc00d005a)) (q (w 0x227202fc00d077a 0x17ac2d4809d8172 0x340168337057a 0x194437181c51176) (w 0x1eba052c00700be 0x1094162800b017e 0x19dc33982fb04c6 0x2410e867b0f36)))) (q (q (q (w 0x34016803f014a 0x168c04e85e4814b 0xf4c20c82c50d8a 0x3ac1bf80ef0d82) (w 0xb405280f106f2 0x1b9204ec00d000e 0x27433f86cd00be 0x61c0e4870c80bf)) (q (w 0xbec03e8263084a 0x19ec3cd86770f06 0x1c2378009043a 0xd5c4498494813b) (w 0x366006802d014b 0x362073c1fb09d1 0x36201fc03f013a 0xd9a01fc03f0cfe))) (q (q (w 0xb1c01680cb09a2 0xfcc01f822d0462 0xb419d800d00be 0xd5c0198494807f) (w 0xfc006802d056a 0xf41f786308067 0x1c841f586b906c2 0x1af436085a30832)) (q (w 0xdfc07786c90c96 0xcc078837901d6 0xb401f82b70572 0x32019c00d000e) (w 0xc6c10e8069014a 0xce019803d805a 0x213401fc1fb05c9 0xc5415d82bd10a2))))) (q (q (q (q (w 0x196c255884b108a 0xcec00680330542 0x8d2019c02d066e 0x140202fc6c10ce6) (w 0x19fc337800b007e 0xae419d82a10012 0xcc15b82b500be 0x34142802d066e)) (q (w 0x1b3401f85e4813b 0x2743b286bd0b46 0x17c15c833b0542 0xcdc01982b7056a) (w 0xce0068285005a 0x139a01fc21f031d 0x2134231800f07ca 0xaec15e825f10a2))) (q (q (w 0xcc0068007092a 0x17e0168337033a 0x17a04ec007007d 0x12aa02fc09d0f76) (w 0x2d40ff403b8076 0x1b2436686c50bca 0x109405a889c813b 0x19ec33f86770a02)) (q (w 0xec04e80d90012 0x674003807900be 0x6ec211889c8077 0x3413388c308b2) (w 0x125415e884d0166 0x196c42283150956 0x67401d8337007a 0xee006802d06ae)))) (q (q (q (w 0xee01d83e70065 0xbcc03d802501c9 0x2343e58163004e 0x9e01d802d063a) (w 0x28c05381a100f5 0x125413482d70112 0x3240068339064a 0x211432d802d0076)) (q (w 0x1c013800f0696 0xb419d803307ce 0x3623184c4800f 0x9e23d84730dc9) (w 0xb634180c30b39 0x171a019c0c30b4d 0xcc356403b8182 0x170405f85a08067))) (q (q (w 0x13240af403d8316 0x206202fc00701fe 0x1a427040898756 0xee01d86ac813b) (w 0x1c1a052c16f0415 0x1c42e84270232 0x36603c82108167 0x39623c847f0dd5)) (q (w 0x20a207dc75911a1 0x3ec41441258fa2 0x4ae23c85f881f7 0x4b636880ff0ca1) (w 0xb040b1c0cb06b9 0x17ac05e86ae82f3 0x62e3f486908313 0xd520cec00705cd)))))) (q (q (q (q (q (w 0x1c1a841c9800e 0x7ae003835283bf 0xbb20ffc00705d5 0x1c14c4223800e) (w 0x916003829a8477 0xa72124c0070529 0x1c38e4251800e 0x986003885c84bf)) (q (w 0x13e2131c0070e1d 0x1c433426f800e 0xa16003870a84f7 0x1532145c0070e21) (w 0x1c25c4295800e 0xa6e00385868533 0x1ca214ec0071071 0x1c23842b5800e))) (q (q (w 0xaee0038864856f 0xe215ec0070691 0x1c1214039800e 0xb0600383c88487) (w 0x15f2163c0070e29 0x1c38d42db800e 0xb96003886a85c3 0x15ea173c0070e25)) (q (w 0x1c2b842eb800e 0xbc6003860885db 0x99218ac0071195 0x1c4734265800e) (w 0x61600381848633 0x1bfa189c0070625 0x1c1ed4325800e 0xcde00387708667)))) (q (q (q (w 0x23a2094c0070251 0x1c2544341800e 0xd2e00384328693 0xafa14bc007052d) (w 0x1c19542bf800e 0xd4600385088657 0x5c21a9c0070a75 0x1c2c94171800e)) (q (w 0xd5e003852886ab 0x1bca16ec00705b9 0x1c2b94359800e 0xd9e003851e86b7) (w 0x141a048c0070121 0x1c080436d800e 0x40610f8418800f 0x1b321b7c51703fd))) (q (q (w 0x11e433f437988f2 0x1a4c02685ae8707 0x5b400c438f88f2 0x11e436f85af0f5a) (w 0xf8c01c80cb071e 0xca43ab83e107ba 0xde61c18379092a 0xe0e185830f0a05)) (q (w 0xabe157851d03d5 0x17b209fc13f0e41 0x44c0ac438f83f6 0x4dc44786ec877b) (w 0xe8608e83a08793 0xa3a1dec3bd038d 0xbd2147c4f70996 0x7bc10543db8642))))) (q (q (q (q (w 0x4d424780df037a 0x56c07b80fd0266 0xfc627b84cb02ba 0x17b203dc07b0145) (w 0x13f21fdc5ab0172 0xfee1fd8411818e 0x17b220fc78f0539 0xfee1fd85cb016a)) (q (w 0x2342212c1370575 0x48401c442783f6 0x10ae0ae80388243 0x80407283790255) (w 0x4ae242881681cb 0x80624284830d5d 0x1ab435884d30c8d 0x121435386610d56))) (q (q (w 0x3ac077812a86f3 0x1214331442d81e2 0x39419d87a88867 0x110e24286aa8873) (w 0x1ac2223c4850d59 0xedc1b08453890a 0x118e22381370886 0x802237c4850c8d)) (q (w 0xf84238c0e50676 0x76c0ec812a88e7 0x1214341447f86f2 0x1214353447388e6) (w 0x12761f18038890b 0x33c10c82c90e71 0x67408b804f0022 0x1454298873102b2)))) (q (q (q (w 0x118c2a385410996 0xfcc3d48445026e 0x114c1b084850402 0x11cc221823d088e) (w 0x6ec20c847e822f 0xfcc3d4844508b6 0xe43fc83dd07be 0x11ac164c20107c6)) (q (w 0xf5e10080e507ae 0x1fec0a6c14d0591 0x10240b281170876 0x9ac18f828307ae) (w 0x1ea417d80e504ae 0xf8c01c83dd07be 0xcf407241178402 0x45e08b8433085a))) (q (q (w 0x10b4204826b0f15 0xf0416882010866 0x11b212bc0e5022e 0x80420380e5029a) (w 0x3fc0c3855c829b 0x9ac087846e84d7 0xd840b28039026e 0x10ec22b844308a6)) (q (w 0x108c07287a9087e 0x95c08b83c1029a 0xf7c1f183dd088e 0x10cc37b410f8402) (w 0x392087c10f085a 0x43e08781178676 0x3320a6c1790ed5 0x7405782710586))))))) (q (q (q (q (q (q (w 0x24c44a814b0056 0x2240ee812b01c6 0xe421f81bb06f2 0xf741f1845908be) (w 0x1e9c22283f307be 0x10cc216833d0752 0x10e408b80e5021e 0xa14446401d88e2)) (q (w 0x742b785e0819b 0x39614287d481c7 0xa1428e410f803a 0x4ae00e82e6822f) (w 0x16f20a5c0931129 0x1efc15b420183a6 0x9ae0bb840084af 0xadc06687bf0e65))) (q (q (w 0x88e28b822284e3 0x1612141c809056d 0xb0e1e18475050a 0x1d9a164c3270979) (w 0x1943b5431f8192 0xde615481c8864f 0x11a21ebc16d0649 0xbfc2814407883e)) (q (w 0xa9428142ff85fa 0x5dc19242a5854e 0x10b60f9841f803a 0x7cc219c01d0649) (w 0xad2221c0b90873 0xb021b7c23d06de 0x74163444782ee 0x101e0fa840688a7)))) (q (q (q (w 0xaea141c2830775 0x5bc0ac4457830e 0x44c08a809e88b7 0xed4336409f820e) (w 0x58a083c2170436 0x17fc3554115858a 0x118e00e82b482c7 0x1aba234c5530d5d)) (q (w 0x156a01bc0370912 0xab4122406980d2 0x774196845e88d7 0x956177825488df) (w 0x64446384e50979 0xc040ef42ef87d6 0x11ce063851a88e3 0x234223fc4790c29))) (q (q (w 0x12041bc44858906 0xd6623e835886f3 0x109a01ac2310069 0x120415744278906) (w 0x11f610e8870855f 0xb7210ec21d10f9 0x11dc1b342dd8902 0x3ee23a80fa86cf)) (q (w 0x1a23ac47704c1 0x5141e4400788f6 0x2ce00e80b2828b 0x23aa013c02706a1) (w 0x2bc1f5802904aa 0xae402d829f0196 0x83e00e820e84ab 0xd4a01ac2250069))))) (q (q (q (q (w 0x11e420342b988f6 0x4f60ec813c86a3 0x9a0ecc48106d9 0x1342d44027888a) (w 0xaa41e182bc86a7 0x1acc37d83b0857b 0x1b8a1b6c7a50d5e 0xd221d8c651038a)) (q (w 0x71423f4117822e 0x1a4424f862c8693 0xf26344868d0b7a 0x8420cec23d0339) (w 0x37c1748407839e 0x88611084cf0a06 0x1682228c4510d19 0xcbe19785e10172))) (q (q (w 0xe2a23bc8230649 0x1434201438b8aea 0x1b7223cc3930b7e 0x21da23dc64f1016) (w 0x8da240c23d06c2 0x19c2358391005e 0x1efc25287550c02 0x28a017c177055a)) (q (w 0x1daa051c0a70342 0x1daa0d0c5e50bb6 0x4dc3454237874e 0x120e09b834088d7) (w 0x1aca135c2ad04d5 0x2f42e685ad064e 0x1b2433d80b50172 0x1acc06185ac8913)))) (q (q (q (w 0x12960e985b0893f 0x7042aa817f0919 0x13c02f417f837a 0x20c469405f826a) (w 0x9f414083b48953 0x13b40d38526876b 0x4dc1428185066e 0x2f42e044ab83ea)) (q (w 0x2d42f044b98b62 0x13163ff864e8987 0x1c92163c301058d 0x19424a44c9826e) (w 0xd5c17181ac89a3 0xe241b2852b020a 0xa6426c82b70e32 0x12f41918070820b))) (q (q (w 0x1692164c43b0592 0x2d405c85c509a2 0x1692171c6b90cd6 0x1692269c04d02f2) (w 0x2c4269802f0196 0xbc1f38688805f 0x1ae4335832306ba 0x109c07d84f30d9e)) (q (w 0x1b5c0fd835d0162 0x1ae433583230bce 0x108c3c78466805f 0x99c213845909de) (w 0x7ec00e802f05c6 0xc8c2f3833b0dae 0x1ae433584950672 0x16940b6825e805f)))))) (q (q (q (q (q (w 0x1d5c05886d702f2 0x179c191802f0da2 0x19ac19d8339092a 0x2c43c2402f8d72) (w 0x7ee12b840281f7 0xdd413f814904ed 0x97e41a81b684af 0x97a014c29f0052)) (q (w 0x1702010c0290042 0x32c3c240298c5a 0x77400480aa84bf 0x2446188a884ef) (w 0x1ac21e80210f7a 0x6d4403819f05de 0x9dc086810907c2 0x861f7808f03ba))) (q (q (w 0x67c17787ad05d9 0x21d40be801d08ba 0x1ad2035c3eb07de 0x91a047c6af0626) (w 0x1d7c03041b59186 0x8c03581b50662 0x5bc39540218042 0x18600e80e5019a)) (q (w 0xfbc01081bb0072 0x2aa010c0fb07c2 0x24010810903b6 0x1abc12982be8043) (w 0x2ae1f7882280d7 0x7405583ad0649 0xf843c280b104be 0x2ac0a880208157)))) (q (q (q (w 0x2ae0b782dc8043 0xb0417383f906a1 0x3ee0b780cc81cb 0x4260b782710629) (w 0x546314875106f1 0x11f20dac1770b4d 0x13fa0edc22b062e 0x12a115c7610626)) (q (w 0xf0c1a840318062 0x1252123c6dd0097 0x90424a40d381a6 0x7413042418672) (w 0x172c18882e484a7 0xabc0f8822084bf 0xc2c43f830f09da 0xafc13082850396))) (q (q (w 0x1b0c33a861701f6 0x3041a6801d0c72 0x101c24942218b96 0xd3c0fc83cb0b1a) (w 0x18e436186750c2e 0xeac09f41f9803a 0x72c22f80450926 0x1b0c30b81bb039e)) (q (w 0x16340fc82110dd2 0x19d430b8383099e 0x30400e86390d86 0xc3c18582fb0dce) (w 0x9f414083b8808b 0xf7436d8137008a 0x20243c784ed0b12 0xadc14e828505ce))))) (q (q (q (q (w 0x18e411086e104c2 0x97c2e580c1003a 0x59c0f88324808b 0x33209fc01d0c72) (w 0xd6a0fcc16b039e 0x740664221803a 0x97e1108638819b 0x26c35085bf013d)) (q (w 0x57403e8097097e 0xa3c246803100ce 0x129c25685110eda 0xad415b8299027e) (w 0x70c0e781cb0ca6 0xf9c34784d704be 0x5b400e86c30c2e 0x172c2d580bf0c72))) (q (q (w 0x22e41ee86e08063 0x1b82018c3e70062 0xfec31c83dd01f6 0x160c27e4067803a) (w 0x19c0e186530196 0x172c02286b10062 0x4dc3d981e88063 0x1b6c00e82990936)) (q (w 0xc620886390062 0x16aa022c16d0885 0x7431c803107ae 0x1134464403187f6) (w 0xb9a033c11d04ba 0x1ecc018409b87f6 0x27e14083d08063 0x1a3a04dc01d0135)))) (q (q (q (w 0xf8c37082a907de 0xc204dc09b0062 0xe3c414413f87c6 0x26c19d86b0839f) (w 0x26c0e786e88137 0x1b8400e82850aee 0xc41f486db027e 0x26e41387308063)) (q (w 0xc209fc1f705d5 0x8dc3d341cf8832 0x7d4056847e846f 0xd041038336815b) (w 0x5860b0803084bf 0x61c3c0815503c9 0x986210803082ab 0x982122c5130489))) (q (q (w 0xc2138c35f081e 0x8241ab42778e86 0x153c1ce82a70806 0x6fa13ec01d050a) (w 0x82c0e681d10f2e 0xa7e28182e9003a 0x292040c0810971 0x740fd40a5803a)) (q (w 0xa9e1a9868c83f7 0xc20c6c18d0061 0x107401842b58836 0xb8e1b4803085bb) (w 0x82a108c01d0421 0x740e4420b803a 0x77e00e81de8393 0x1152172c43b0061)))))))) (q (q (q (q (q (q (q (w 0x7420042e7803a 0xc2e00e83fe85df 0x7aa187c01d08c9 0x7423341eb803a) (w 0xc5621e80308623 0x100a106c01d0419 0x741374317803a 0x9ee00e827a84df)) (q (w 0xa2a142c01d0509 0x7414c428b803a 0xa6e00e829a8533 0xada14ec01d0539) (w 0x7415d42b7803a 0xc9620588988577 0xc2198c01d0b11 0x102c2a8418f831e))) (q (q (w 0xd3e20588948673 0xb821a8c7cd0061 0x1fec01842e1803a 0xd6e46e803086a7) (w 0x612176c01d05d9 0x12f40184185803a 0x53e00e814e86d3 0xcda199c01d0665)) (q (w 0x741444337803a 0x4a600e81288513 0xcaa1a0c01d0681 0x102c013432b803a) (w 0xe3e00e8532804f 0x5c20c8c40b0321 0x741aa4171803a 0xd5e00e835686ab)))) (q (q (q (w 0x362048c01d0121 0xfc01840d9803a 0x62e205818a807f 0xa3a0a5c40b0295) (w 0x741f8428f803a 0x40608080308757 0x115a1dcc7a70061 0x742b743c3803a)) (q (w 0xdbe00e836e8797 0x11c2141c01d0505 0x1e5401843d1803a 0x45e00e811687af) (w 0x11e21f8c01d08ed 0x7413543f9803a 0xfee00e842484d7 0x17a1ffc01d08f5))) (q (q (w 0x740fc405f803a 0xb26164803083f3 0x3ea200c01d0905 0x7407240fb803a) (w 0x42600e810881cb 0x12aa1a3c40b068d 0x740824403803a 0x101e00e860c820b)) (q (w 0x6fa163c01d058d 0x8dc01841bf803a 0x2b600e80ac8063 0x10aa00ec01d04bd) (w 0x1bec30042378dde 0x102e14284ec84bf 0xa6a207c1f3021d 0x70c087441189aa))))) (q (q (q (q (w 0x106e3e087828833 0x2382208c4110359 0xf1a20ec2b706c2 0x3a409e42e985d2) (w 0x4f60c383fa81d3 0xf1e16e84230515 0x11d2210c0bd04a5 0xbec21040b7816e)) (q (w 0x31c3c144218bae 0xcec32344258b2e 0x192c29644218842 0x2ec21244278c82) (w 0x191c05b84750b6e 0x195c2eb82fb084e 0x39c2eb40b78842 0x2dc32a82850aee))) (q (q (w 0x134205bc4210cae 0x165c05a85b70c82 0x175c05e86470172 0x5f416e40bb8c96) (w 0x195c0fa810e81cf 0x10e42f742dd8176 0x109638c82b68843 0x17ba213c7f9031d)) (q (w 0x2d42dd442b8912 0x103c2ee443b8bb6 0x10f63c880e2881f 0x560d580150351) (w 0x5520d5c3010571 0x3042614155840e 0x113619d82b98972 0x101614880b90809)))) (q (q (q (w 0x179a22ac33b065d 0x39a22bc6ab017a 0x7dc1b381e70846 0xcf42eb86570176) (w 0x191c1bc85250936 0x190c320864b110e 0x106a073c0bb05f6 0x39c1148833012a)) (q (w 0x11c213864b0ca2 0x21a43c14047831e 0x1c043034047808e 0x157c14d40e780ba) (w 0xd9e03e81fe8453 0x106e00580c30c0d 0x1a0a213c1f1050d 0x13dc105446590aa))) (q (q (w 0x1e3c14e420b8532 0x3c40fe44679052 0xdf41bf846d01de 0xdfe058861c83fb) (w 0x11b60b78433014a 0x7d40f981a10d99 0x102c23641a1845a 0x5dc22185e48817)) (q (w 0x102c01c87370b46 0xa42205c0970342 0x5940b68409058a 0xdec07780eb01e2) (w 0xdfc219429186fa 0x1b0424e82910416 0x1b021bdc1a10816 0x1274148c16f0522)))))) (q (q (q (q (q (w 0x6ec3de83d286fb 0xdfe07780eb01e2 0x7141e9c1a1021d 0x192a127c24f0d92) (w 0xf4a127c24f06f6 0x1a1a1bdc1a506fe 0x1d6c3db823d07de 0xdf41b586c101ea)) (q (w 0xa6c21981bb0a62 0x192c1f688cd021e 0x93c30181a106f6 0x93e07580f101de) (w 0x93c01c82910865 0x5f4176424f8342 0x93e0d0824f07ae 0xfa435e81270bc9))) (q (q (w 0xcec310829d0f1e 0x1b0407880ef01d6 0x684105412787c6 0x49c01c829106fe) (w 0x10142c18776824f 0x3bc075822d01e2 0x2c433382330462 0x1af2093c127049e)) (q (w 0xf8c01c83dd0802 0x3c4075862103ea 0x17920d0c1fd01de 0x2641a3422d817a) (w 0x49c07286a88133 0x7f431081a10d82 0x8b407880ef01d6 0x118a075c1270d52)))) (q (q (q (w 0xb9404e40ef8446 0x3c60dd81b2813b 0x8d2093c4cb0531 0x3ac3b541a181d6) (w 0x88e075833c83fb 0x22aa116c0eb0645 0x3ac117423181d6 0x8ce075850a845f)) (q (w 0x53211ac0eb0929 0x3ac18f414d81d6 0xa460758326849f 0xb2218fc0eb0ed1) (w 0x3ac06942c981d6 0x906075824081a7 0x1342018c0eb0061 0x3ac443432381d6))) (q (q (w 0xe409b828281d7 0xfbc193c21b042e 0x86410d8810867b 0xd1e171818e8433) (w 0x862069c0c901a5 0x1d5415b42198452 0x3fc212838c8453 0xf7c33483e30c4a)) (q (w 0x200a1bdc21b042a 0x19821bec21b042a 0x32c117437f8676 0x13433082a10b32) (w 0x85412886f10492 0x19f2109c213042e 0x144413286f106fe 0x19a41be85350e32))))) (q (q (q (q (w 0x85c10a818f05c6 0xdec3388625034a 0x86610c83270cda 0x19b410c83e70cb1) (w 0x9961f78219864e 0x9241fa83e9020d 0x14c43aa8809070e 0x85c10a829b056e)) (q (w 0x99432c82190436 0x41e1bd86710cd2 0x41e08383ed0431 0x1eb4338812510c5) (w 0x85c19d83df0cfa 0x4961f2866d0436 0x19f210cc3270cd9 0x86c10b88630676))) (q (q (w 0x128c02942658cda 0xe341cb81030982 0x410d8215070e 0x94415681070006) (w 0x151429885110492 0xfbc32c82650a82 0x19c40a98217042a 0xfa4092866907c6)) (q (w 0x85421288768003 0x19f2001c6690436 0xadc3aa82130626 0x19e431285d9016a) (w 0x196409280010006 0xe4423785b907ce 0x19a410a8425070e 0x49400186790436)))) (q (q (q (w 0x19c2001c1070c7e 0xc9a001c00307ba 0x6001866d0002 0x85c10a82290de1) (w 0xf9c19e866c8007 0x433080030cb2 0xf8c10c40018ce2 0xcd2000c00107ba)) (q (w 0x662001c2f505a2 0x14e0a3816f02d6 0x1b8a081c0b50795 0x41e37286510692) (w 0x13b424283b1021d 0xf3c07d4125850a 0xd0c0d041478d1a 0x2a4165824b00ca))) (q (q (w 0x1c1c982a50552 0x1904324864d0926 0x44c467814305e2 0x1efc0ae815b019e) (w 0x4940ca82b70eda 0x3ec03c814702de 0xc8c32340658002 0x195432680070552)) (q (w 0x1e03c816f0c82 0x1e414883130dd5 0x44c16987908227 0x60400382970f3a) (w 0x1d3c07d8065009a 0x121a003c14708c6 0x1460008051009e 0x155402881e302bd))))))) (q (q (q (q (q (q (w 0x6a417880730326 0x4b437183b1035a 0x1c35f86130ca2 0x1db414d84d5028e) (w 0x117a003c125056e 0xe6c3054065843a 0x1a42039c0cf01aa 0xc0c0e44113858e)) (q (w 0x51e395810e8287 0x40a0aac20902a9 0x4247415f8386 0x64e00084908303) (w 0x140a0ccc001099d 0x424341c98002 0x856000848a8427 0x216210bc0010f2d))) (q (q (w 0x403b42198002 0x86e000838280ef 0xbfa114c0010755 0x403342498002) (w 0x6000829e80cf 0x194401c812d0821 0x94605c85ea8497 0x56a033c37300cd)) (q (w 0x119c32b426582da 0xa8638f8522853f 0x56e0b6804d02b5 0x73a152c4251141) (w 0xd020e7c3d90846 0x4c428082c783e6 0xb2e0c386508263 0xde40ca825d0741)))) (q (q (q (w 0x13b428e820f0422 0xc5c177814905a3 0xbbe1f6803885c7 0xd04099813500ed) (w 0xbfe14c849b03ce 0x98606e80db04c1 0xcba193c31d00f5 0xc9c197433580ae)) (q (w 0x2c404a801b00ae 0x28c18e8334864f 0x6c04a80b1064e 0x169406186aa8147) (w 0x2c405180ae863b 0x25417940a3812a 0xbcc00480ea85e7 0x28c02b803d004a))) (q (q (w 0x9604a80b1015e 0x2ec0c781f30655 0x943e080dd0a02 0x15e3d6832a804b) (w 0x2563cd84990341 0x1722051c2470dd5 0xbec09785bd03b2 0x6ec012845f0e82)) (q (w 0x41424b829a81d7 0xec2398032820b 0x4cc0d381e48067 0x8a4028848d02fe) (w 0x8240e081bd040a 0xe9c111403b8996 0x7d420c412f8772 0x91e0be82708343))))) (q (q (q (q (w 0x9c607f8017035e 0x83a179c1f10779 0x10fc038432783e2 0xcd6101881480e3) (w 0x11fa158c2b108a5 0xa1427682c1066a 0x194219ac29d0eba 0x190c2eb864f057a)) (q (w 0x193c0258650857b 0xb4c1e88690867b 0x5627180148687 0x64e1b281930a55) (w 0x40a1a4c2890d8d 0x814137410383a6 0xc5a1bcc1870656 0xe2168c2a905a2))) (q (q (w 0xdd4185437b87d2 0xa8c0f5437d86e6 0x124c10d81de83d7 0xb420e5c1eb0396) (w 0x77e27683270a9e 0x86e1e883430dc5 0xa8e067845b0c25 0xb52168c3130d25)) (q (w 0xa64372844f03ea 0xec40e280a2864f 0xedc16782828687 0x152c2b2826d03c6) (w 0x157c0f781f10926 0x44415242cf8536 0x43c06682cf0236 0x4dc1d2411b86c2)))) (q (q (q (w 0x179c2e885e306c2 0x52404f42a58bd2 0x7441018441062e 0xafc07d8393039a) (w 0xdfe19d85e0813f 0x53e2498565029d 0xc3a1c1c3ef0071 0x8ca187c37706ea)) (q (w 0xc1413e42338932 0x84213ec025000a 0x148a108c1c102ea 0x1162182c16107d2) (w 0xb94118821d843a 0xe8614682be8463 0x1b5a1d2c4c7070d 0xb8c21942db85b6))) (q (q (w 0x3aa171c2850a9e 0x1e041c481c30722 0x135406780d50c16 0x187a1c4c29b0a62) (w 0x34406a860f0632 0xc5618a85208633 0xac20c9c0d50325 0x85425042b1861a)) (q (w 0x10a401b405580aa 0xb4a08bc1170256 0xc3623182158e9e 0x64c042827101dd) (w 0x8f400b805f0952 0xa6426c83af01fe 0x63a138c29b0a62 0x21b418843a78fee)))))) (q (q (q (q (q (w 0xa142bb81f708ea 0xc46228880283ef 0xe21d5c0850325 0x17401c410b8216) (w 0x18e0a9806280bb 0xce203ac0750071 0x54c420433982a6 0xef63ba8038876f)) (q (w 0xe2159c2b30071 0x1f8c01c41238246 0xf463ee8038879f 0x21d21e9c7370071) (w 0x54c0c843d782a6 0xf6621480388323 0xfc202cc0590071 0x54c11b43e382a6))) (q (q (w 0x39e0738038846f 0xe20a9c1530495 0x45c01c424b8ee6 0xc161828038822f) (w 0x4c201cc0990071 0x9400240998012 0x5c02f83aa804b 0xeae06384ea8263)) (q (w 0xfa60d2800706f5 0x2c412580590835 0xfb407f845687db 0x1f41f480250102) (w 0x136426681c504de 0x2061f381870532 0x1b8c359830d0d21 0xf741f380810856)))) (q (q (q (w 0x4cc0b481588103 0xe4c14c81050996 0x7bc0a7410581fe 0x43c2b4817502e6) (w 0x53e0e2828505e2 0x141421b82cd0485 0x56625b84b30ac2 0x29430581f103de)) (q (w 0xc040d5839d073e 0xef41aa416986e6 0x5d60d2800682e7 0x5a20d5c37b07ce) (w 0x4c20b4c3010232 0x4b434681530952 0x136429881690da2 0xd5c145851709da))) (q (q (w 0x118c14282990536 0x4c618081c5034a 0xdec0d5802508c2 0x5a61d7808107ce) (w 0x1a9c35581050d5d 0x6ac01281690c0a 0x2061bd8081075e 0x14c42548193002d)) (q (w 0x41614c829b09b2 0xdec040842b02e9 0x492040c3dd07ce 0xe0c0d2829704f2) (w 0xb4c34941698102 0x5d628e86e50d6a 0x714087828503ea 0x6020b4c08102d2))))) (q (q (q (q (w 0x37c254805f010a 0x1b44096868d02a6 0x2940b3816b0c26 0x4c40fa85270862) (w 0x9c145828902e6 0x69406083010972 0x71401280b1075e 0x15a4276808102d2)) (q (w 0xf9c14c84d9050a 0x10bc21880008183 0xdb413e889103ea 0x1abc34186fb0d6a) (w 0x15dc06086050d4e 0xa14276854f0ad2 0xf9c0408169034a 0x1b8c189837a8003))) (q (q (w 0x12a401d40c18dd6 0x1acc12680c081bf 0x200a000c0810002 0xf74000408186ca) (w 0x6b404282fe8003 0x5ac14c84d901fe 0xbfa060c1c50416 0x6b4105808502d6)) (q (w 0x2098c29909b2 0xa5c1bd41538676 0x5a41ee810682d3 0x54c0d2828509da) (w 0xb7c20a86d682d3 0x1e040c387d301fe 0x157c14c84d9004e 0x29434640278536)))) (q (q (q (w 0x7409a81e3020a 0x6a40d6808507ce 0x136414284ed01fe 0xebc0e280270532) (w 0x5a4012815306f6 0x1b4447886d6803b 0xa1427681c5003a 0x1e0200ec37b02a6)) (q (w 0x72013c0ff038a 0x93c06c401d87ba 0xdec0b7842b000e 0x1b8c33d8001034a) (w 0x600e828509da 0x6bc401818706c9 0x12ec10980850026 0x4d4012817f0952))) (q (q (w 0x116c18980a502ba 0x7d41bd88cf02de 0x136429880010dd6 0xa6414d84ed0996) (w 0x186c1d781a5050a 0x7437186d50d8e 0x1f41bc400187ba 0x21410c4007815e)) (q (w 0x1c940d784a901a2 0x2be0f1801d81fe 0x7c400e860b050d 0x84407d8195030e) (w 0xa14276816f057e 0x157c14c84d90996 0x6ec164401d8536 0xdc420940d981f6))))))))) (q (q (q (q (q (q (q (q (w 0xe2425a410586ee 0x52414086ed0a92 0xe440fd830b06ea 0x153c23081a501d6) (w 0x3ae0ca816f050a 0xdcc35b83850d09 0x3ec075800f003a 0x6942ab82bf0422)) (q (w 0xa142768461088a 0x192075c29b0a62 0x21410941498642 0x52400784a9010b) (w 0x17c0dd81c30b92 0xb2c3c081af02fe 0x1afc368812d0d1a 0x132c0d280eb0c26))) (q (q (w 0xd4a02fc29909b2 0xafc06c81ed07aa 0x3ae18886d081b3 0xd7c118800f01b2) (w 0xf9c02f8161007e 0xa6c29883af034a 0x1e0202fc00106f6 0x3dc14340d981fe)) (q (w 0x61c0f8878103de 0x52605280d90c16 0x54e0f28133050d 0x4140d780850919) (w 0x6f40c384a90266 0x10406880d90382 0x5bc07f81290e4a 0x7040de8152810b)))) (q (q (q (w 0x1adc0c38149040a 0x11141d780850c16 0x21601284610002 0x4b434680df0f01) (w 0x21430986bf01bf 0x132c14284ed034a 0x157c14c849b09b2 0x17c012837b0536)) (q (w 0x30c02a408587ce 0x17f411f80410952 0x200c09487250d06 0x136426580ff002e) (w 0x9414d85310532 0xd7c0b78457002f 0xd7c075800102c2 0x941f3808502c2))) (q (q (w 0xdec14d853100be 0xc6c03240418002 0x3ec00e81bb001e 0x157c0828445034a) (w 0x9a4117405f8536 0xcb406480a703fa 0x6ec0e1807d0b92 0x19cc0968781035e)) (q (w 0x6941f3818700be 0x13640208461075e 0x17e000837b0532 0x4140a4820503cd) (w 0x184c06f4065830e 0x61c08283e700ca 0xebc0d2805f004a 0xa142768461088a))))) (q (q (q (q (w 0x157c14c849b09b2 0x17e000837b0536 0x99c11780b100c1 0xda404e83b90376) (w 0x17c01f8035045a 0x40d2804106f6 0x6bc03e82f4806b 0x106190829909b2)) (q (w 0x173c02fc0ff001e 0xc4c2ab86d7003a 0xa142768445034a 0x61c14d855f020a) (w 0x2160fa832a80c3 0xebc1bd80610dca 0x1b92030c0350002 0x136414284ed00ca))) (q (q (w 0xa6c2af82990936 0xebc030837b010a 0x18601a8001088a 0x5d2042c1f503cd) (w 0x2341ed409d850a 0x1a342e48271001e 0x27418981a10da2 0x1840d2803507ce)) (q (w 0x1722046c00106f6 0xf8c20c809d8646 0xfc01a87ad057e 0x184046837b034a) (w 0x1b5c1388692811b 0x5fc3d58016814f 0x9c409885fd0412 0xa6426583af01fe)))) (q (q (q (w 0xf9c05381f5061e 0x184046802506f6 0x5e1428577006a 0x8e4041825d03fd) (w 0x7040de803b042e 0x2944458317079a 0x1a240b782a90336 0x5c30586ab0da2)) (q (w 0xf9c05381f5061e 0x940308035088a 0x153c28e84ed011a 0xa6424d82850aee) (w 0xdec00084630a2e 0x12ec0098080802f 0x34409a817f00aa 0x4c410487250252))) (q (q (w 0x132c01280ff0952 0xa6c298829909b2 0x4e01283af04e2 0x9c400980b90bb9) (w 0xc3c1bd802f004a 0xf9c1bd80a703ea 0x18401a82850aee 0x400b808d004a)) (q (w 0x6540e080ae8003 0x132c21980cd0e4a 0x2009c29909b2 0x1eb420c400187ba) (w 0x33c00a40178b9e 0x1e040f881ef0222 0xa6426c810f019a 0x61c14d855f020a)))))) (q (q (q (q (q (w 0xbe1488454802b 0xf0c10381570451 0x1e0408280cf05da 0x9bc26c855f0106) (w 0x61c01282990536 0x61f28000806b 0x1a3201dc16f0615 0x2641df405585a2)) (q (w 0x6f42134061843e 0x20607d82bf0422 0x1ab436c82d30d15 0x3a046c2850a3a) (w 0x69421e81170436 0xe0c142851d09da 0xb7c0cb87d28133 0x8742b1800f04da))) (q (q (w 0xed412d82fb0332 0xb34211812b04a6 0x13640d284170826 0x41414e853f0532) (w 0x118414d855f030e 0xeac2d240a7888a 0x77c0e181770b8a 0xd8436880150d12)) (q (w 0x111414280a701aa 0x10e40de82e8802b 0x1abc0b1837f01c6 0x111404680150c0a) (w 0x41414284ed0132 0x414d855f030e 0x5602b838308c2 0x1e05880e7000d)))) (q (q (q (w 0x17a200ac33b002a 0x1692046c5c702be 0x15a04cc6d7088e 0x7402f4015802a) (w 0x69436c86cf0b8e 0x542af8187020a 0x1b7422280010536 0x13b436c82970aae)) (q (w 0x760008015050a 0x3fc26482030f01 0x1ec402fc187030a 0x132c0c3801d030a) (w 0x118400a829909b2 0x1b3c0138064803b 0x136414284ed0db2 0xa6c2af82990936))) (q (q (w 0x7423080150002 0xb6a00ec015027a 0x9e0c3813700be 0x61c01380850dbd) (w 0x136424d8015003a 0x5600082990996 0x5200ec1f30bdd 0x344151402785de)) (q (w 0x1b640b783fe80cb 0x13b40d2813d010b 0x20436c40a7850a 0x61c082828509da) (w 0x132c032829b0abe 0x29c222813d0532 0x9c00a84610702 0xcd436f40158002))))) (q (q (q (q (w 0x126c0c38015023e 0x5600080270532 0x206000813d0065 0x29e00a80270676) (w 0x20601380810029 0xd0c0e188d50b8d 0x69433788d90376 0x2c4000828509da)) (q (w 0x4f404080a7002a 0x126c00a8155004e 0x56013829909b2 0x85427a402782c2) (w 0xf0412c4081890a 0x20604081ed06a6 0x13415683b30475 0x63a053c15b04d6))) (q (q (w 0x54057c1a50a46 0x33617780c38002 0x112c22d81a707f5 0x132c14b80fb010a) (w 0x334142829909da 0x51a042c001034a 0x2160d280850762 0x12ec25a80f3010d)) (q (w 0x142043c4af0962 0xe740ac40518106 0xc041ca83490516 0x118c28b82850ad2) (w 0x10c12b4083838a 0x14ac079881b0776 0x14fc04186a70926 0x3dc0b78731053a)))) (q (q (q (w 0xa64265813708b6 0x71405281f103de 0x462041c28509da 0x9ec06240cf8602) (w 0x33c353808700ee 0x7c404180a7009e 0x3dc07e81f303de 0x5bc22d80a50e62)) (q (w 0xe042308065038a 0xa142a784ed004a 0x118c28882990996 0xcc09b829d0a7e) (w 0x5406180cd0856 0xf1a041c001010a 0x126c103829302fa 0x14413740878532))) (q (q (w 0x622028c077091a 0x148a041c0850106 0x4041802705de 0x9c1f58522814f) (w 0x1782061c0010106 0xafc1d081f30102 0x4bc17d80b2818b 0xfc06180c50d5e)) (q (w 0x9c2918015034a 0x2ce00080a70106 0x7b4149817d04ed 0x14fc40d83c106a6) (w 0xcc013835f053a 0x29c05982990936 0x20e00a80830002 0x11fc36588b1029d))))))) (q (q (q (q (q (q (w 0xc6400a83430146 0x69414284ed020e 0x12c35a40a38002 0x2ce0fa8340814f) (w 0x146422d81a70575 0xa6407d83130996 0xc9c06680010106 0x30e00080cd0106)) (q (w 0x2f42f8804b0311 0x29c35740bd8066 0x40418033017a 0x29e19d80838186) (w 0x28e05382ef0145 0x6842e3804b0b91 0x43c0dd81a2817b 0x324056867f0f5a))) (q (q (w 0xa142bb84ed065a 0x30c05e80168187 0x28c00080a70106 0xc419481fc802f) (w 0x694013803f0a46 0x40428083002a 0x1b6418986de804f 0x5c3d682be8063)) (q (w 0xc54034403f804e 0xcb406481bb00d3 0x7d405e847f07c6 0x20c00a803f0dca) (w 0x5c042828509da 0x19ca01fc0270002 0xc401f867f0096 0x5e0008017004e)))) (q (q (q (w 0x9e2d380b90bd1 0xc62d780bf0b9d 0xfe33f804b0cdd 0x1a2042c2510b51) (w 0x1dc15d4069865a 0x14ac07982830086 0x116c00880f70926 0x1b2c28c84c90e62)) (q (w 0x149c46c81ef03e2 0x13b400a816f014a 0xa642658065050a 0x10e0668001014e) (w 0x29c0d28343064e 0x23203bc0cd0002 0x1a603485cf0806 0x235401884030b8d))) (q (q (w 0xa1427680b100d2 0x10c0dd81c3007e 0x29c041801502de 0x1dc0668001002e) (w 0x17ac05a809c802b 0x1b9436c8403104e 0x33405380150ce6 0x560008083002e)) (q (w 0x3643d84017893a 0x13640e28043821e 0x5c00a83df0532 0x1de180825280d3) (w 0x40d28069074d 0x7cc2004069802a 0x403486dd0bde 0x21c1054069802e))))) (q (q (q (q (w 0x3043554083838a 0x9404183010d4e 0x3dc02840838066 0x1adc3448011009e) (w 0x132439883370c16 0x20c10381f103de 0xa6426581c5004a 0xd41f08033026e)) (q (w 0x5c0008069002a 0x10ac00a83df038a 0x10a008c33b00d2 0x10e00b829909b2) (w 0x3c009820303cd 0x3fc02f85c70082 0x126c26c84cb034a 0x157c0c381050532))) (q (q (w 0x1b3a007c1c30536 0x61c021800f07f6 0x58400b80110002 0xf7c00880010a46) (w 0xd4003400f802a 0x6140034013801e 0xcc0c38013040a 0x58419d800f0002)) (q (w 0xf7c00880010a46 0x1732003c057002a 0x1c057400f81a6 0x600a83df0002) (w 0x1e2d380bf0b8d 0x4636f81b50581 0x94a009c313013d 0x191c15881c90612)))) (q (q (q (w 0xec249824f078a 0x7c432b80790a9e 0xa141c980f903de 0xc4c0b780fb066e) (w 0x1954326864f024a 0x190405d86510a72 0xe0c00085f70c92 0x4c367401587ce)) (q (w 0xa142a786bb0db2 0x4e14c84cb00ca 0x108200bc81d0d2d 0x116a019c6e302de) (w 0xfea01ac0fb0362 0x25c020c3b702fa 0x12402d809a8087 0x4e00986dc809f))) (q (q (w 0x1abc35588430051 0x10c00b80048053 0xf9c00980410116 0xe0c01980150706) (w 0x7cc01a85ea802f 0x4dc1fd840102fa 0x24c00982990996 0x541f38383002e)) (q (w 0xe6412a80068027 0x16c01340078162 0x32003c6ad000e 0x2c41cc860704aa) (w 0x13c00a80130122 0xa642658091000e 0xe0c1f380150026 0x5400980b10f0a)))))) (q (q (q (q (q (w 0x40c11085908027 0x5614284ed03a6 0x5e22582650b59 0x4a013c3590be9) (w 0xa040a2401387c2 0x104c224803b03f6 0x78c295854b06c6 0x132c2af81c70926)) (q (w 0x7c40e884ed0a9e 0xa1414c829b03de 0xce0b782bf01f6 0x3ec26581ef05e5) (w 0xd60b78299057e 0xd2009c3eb0025 0x1ab4357803b826e 0x10600086a70c0a))) (q (q (w 0x2c4197806f0571 0x37406d82b48087 0x13e17281010042 0x19440b784390bad) (w 0x15e1c180518002 0x3d422d81370a35 0x13fc07d81bb06d6 0x132c02b80e90042)) (q (w 0xf9c00983830532 0x84115838280b7 0x16c00980570043 0x1944189865680af) (w 0x58432b405b8002 0x4328831300bf 0x148c02b80130706 0x13c009406987ce)))) (q (q (q (w 0x13c0108012809f 0xf841f5805700d2 0x8604b885e8027 0x1402027c1dd11a9) (w 0x1e14003840103e6 0x10c1f3834d0162 0xe0c00980010176 0x4e085814a800f)) (q (w 0x1c00082bd0cad 0x4441812a8087 0x1c3f54057800e 0x1a602b80970072) (w 0x1c15480e50d25 0x1a6177806880df 0x94a02cc08b00b1 0x4ac01b805908ca))) (q (q (w 0xb4c003806900ae 0x1f02034c2850a3a 0x11a41b740398072 0xd3c041c07d0116) (w 0xdec36c82e101ea 0x1c34686d108a2 0x15c0348039000a 0xe4323406985de)) (q (w 0x74c17340878002 0x168402c88250b82 0x236359825f0df6 0x181a04dc1bb0241) (w 0x8f417080f50296 0x191c00386830d56 0xdec17786ad0002 0x1a60348087000a))))) (q (q (q (q (w 0x5bc07d84c703f5 0x220c0848655016e 0x4328800700d2 0x3ec0dd84fa810f) (w 0xc943e0409d812e 0x21c003809d013f 0x1c235409d80d2 0x29614782448147)) (q (w 0x44c1e480c7006d 0x274002800700d2 0x136a053c0870122 0x4740ca830303e2) (w 0xafc0ec810903f6 0x405382a901f6 0x1a40b7809d000a 0xd409b8032814f))) (q (q (w 0x434885fd0d0a 0x186c1714033800e 0xd6154816f0212 0x1a405383810066) (w 0xafc003828c8067 0x13740ea40a780d2 0x50c1718249072e 0xabc15481d903f6)) (q (w 0xdf407d82bf032a 0x2be0b782850a9e 0x1d3c2658065014e 0xcc22284630532) (w 0x1a4000809d000a 0x1cac41e85c88067 0xbec129409d818e 0xce401582f7014f)))) (q (q (q (w 0x21c04b834f00d2 0xbb2015c087013e 0x11a4395819d048e 0xce407a80c7071a) (w 0xaac2d48083069e 0x144434686d108a2 0xa6c29884630a2e 0x13fa04fc007000a)) (q (w 0x1a4015809f064a 0x292015c033010e 0x1a0c01b85a1009a 0x1aa019c6af02de) (w 0x11c015c0690056 0x4023404d8002 0x78409d812280d3 0x4840c682b301da))) (q (q (w 0x24402e837b079e 0x17617782d9116a 0x1fac1a8837b0541 0x1cfc106406b89f6) (w 0x25c003806a810f 0xbbc015804d00ba 0x1dc00e810e809b 0x24400481210376)) (q (w 0xbbc02b804d000a 0xc14037812a803b 0x136177802b003a 0xbec0dd81510791) (w 0xbd421a84fb0142 0xac0348091012e 0x98a02bc007009a 0x8c417a82fb0f5a)))))))) (q (q (q (q (q (q (q (w 0x1c16c88b5012e 0x1a402b816f00bb 0x1e3202bc04d0056 0x220c229805b0102) (w 0xac00380010c86 0x2aa02dc057009a 0xc041c980c7006e 0x1a634883c90d12)) (q (w 0xc0442180c70b3d 0x24c11e80a508a6 0x1a401a82a902de 0x14003804d0122) (w 0x15202dc05b00ae 0x1560158007018a 0x1d3c2658065015d 0x15400084630532))) (q (q (w 0x1402d8055888a 0x1f0202bc04d00ae 0xa34203405b8e3e 0xf940b780070146) (w 0x13401a8057009a 0x10a01ac0570702 0x432183470102 0x13402b8035000e)) (q (w 0x10e02b805b0056 0x10c00280550069 0x25c0354035809a 0x774033838a8087) (w 0x11a417e847f03d6 0x94c38c84f70a3a 0xadc14c82850dca 0x1418284510106)))) (q (q (q (w 0x194434686d10086 0x1c00e802b0002 0xa3a00ec2ef006a 0x13dc04e8827054e) (w 0x43288093000e 0x74371829909fe 0x7c0364043806a 0x4e404a8165104e)) (q (w 0x7402e82f90fd6 0x401a8651012e 0x1c021802b03b6 0x10cc03f8140803f) (w 0xcc41b7834105da 0x1724234872b03f2 0x1b4435f802b018e 0xa6427b80010d1a))) (q (q (w 0xadc3aa82ab0b52 0x1c00f8005003a 0x7e01a84ff006a 0x6ec395808703d1) (w 0x19cc1f2844f0b02 0x7400080350ca2 0x40c2e0401d803e 0x168400283d90bc2)) (q (w 0x13dc2b4825f011a 0xadc14c82850f7e 0x1a0c00086470d66 0xdec356401f800e) (w 0x7c18286b50096 0x7e00e86af0056 0x13ec17d81bb0ba9 0x31c303403585ea))))) (q (q (q (q (w 0x14014823d0066 0x1c34186af006a 0x7c35580010c8e 0xa2019c01d0d66) (w 0x1acc01980970116 0x7c00e80010c8e 0x1c062808e8053 0x7c00e86af0056)) (q (w 0xa6177801f8052 0x7c1c0801d0081 0x7600f83e50052 0x2a4274814d0cad) (w 0xe4c2a7857703e6 0x193432a82850bae 0x43208651016e 0x17ba00fc007003a))) (q (q (w 0xe8c14a40298886 0xe4c240818b0d26 0x1baa015c2b70e32 0x4401585ad088e) (w 0x741bd833b0132 0x7c01c8005000e 0xb5c40e836e8057 0x16403e809309d6)) (q (w 0xe4002802b07a6 0xae00f801d000e 0x1f4045869506dd 0x1b6417080f5069e) (w 0xe4002845106f6 0x1b44003868d003e 0x195a00fc02b0dc6 0x13b42bb833b015a)))) (q (q (q (w 0x418d8039050a 0xe92015c01d003e 0x8f41bd83cb098a 0x405b86430bae) (w 0x13dc15b8719000e 0x103407740338532 0x1d8411e82ed0586 0xcec16b851b0f5a)) (q (w 0x1c1e9807d0126 0xb0419d8692806b 0xe6003859d02ee 0x16442d783f7071d) (w 0x10cc1b08177070e 0x8f419d87ad0022 0xcc1bd80350072 0xadc38c8005003a))) (q (q (w 0x7c01582850aee 0xf4c04984ea8023 0x5dc3d88432803f 0x193400f802b8b4a) (w 0x4600e80010022 0x1c2ce828d083d 0x194400984fe803f 0x8ca008c0010022)) (q (w 0xb640238097116a 0xa7a009c0070002 0x175c32781f30676 0xce00e800106f6) (w 0xd61e9809301c1 0xe62d6842d0bdd 0xc1c1e8817b0b1d 0xe41c981cf0c02)))))) (q (q (q (q (q (w 0xa1400f87bf0ad2 0xd40028523056e 0x44009803306f6 0xcc01a802b003a) (w 0xcec1ad4013803a 0x4e00e80110026 0x7e339809b028d 0x4e00080130ca2)) (q (w 0xae000833d00bd 0xcec3d6809b021d 0xcc19d803e8067 0x1d4015801f06f6) (w 0x4400e801306f6 0x4e049824a8023 0x38200fc0510021 0xce065802b8b06))) (q (q (w 0x36c27f80f101f5 0xd6065858301ae 0x7401a83ad07c5 0x7e00f8011006b) (w 0x19cc189833b0cfd 0x4600e8011003e 0x7e028801d85de 0x7201cc58309fd)) (q (w 0x8d200ec01f006a 0xca411a401f82f2 0xec337401f803e 0x199433982ef07ca) (w 0x441c0801d0bf6 0x24430340118002 0x5bc1fc401d8b06 0xdc1cc804901ce)))) (q (q (q (w 0xb401e849f063a 0x2ec01280b1000e 0x2c400e80010022 0x7600880010176) (w 0x400880bb0066 0xbe017800c805b 0x2ec058801301c1 0x52a009c0110002)) (q (w 0x12411b806301ea 0x2ec05880070732 0x5c201ac0010022 0x17142c785bd0726) (w 0xd4018852703a6 0x1db43aa84ed0cba 0x9401782b7050a 0xb44138011000e))) (q (q (w 0x16ba012c01d0026 0x149c458869302e2 0x6ec003828509da 0x2c41cc82610046) (w 0xcec00680010176 0xb44138011004a 0xaa009c01d0026 0x400880bb0162)) (q (w 0x741978010803b 0x9618f807a8047 0x82c0fa83fb0dbd 0x6e41f2817d004a) (w 0x6ec0eb810d0036 0x22c1cc858100c6 0xbbc41380070162 0x405d80130046))))) (q (q (q (q (w 0x42009c01d0022 0x4e009801d001a 0x4405d80b10071 0x4c00880850002) (w 0xae40ee881e8027 0x2ec19780b10b06 0x4c00f801b8002 0x13c006401d8022)) (q (w 0x2c4009801b003a 0x4e00080110176 0x7600483fd0cc5 0x1efc3c783c1037d) (w 0xadc14e820b00c2 0xcec00c867f0cde 0xe640b781f30092 0x2c421d85db00b2))) (q (q (w 0x4c00e867b0ce6 0x6600880010176 0x2400580b90bb5 0x3d4093815c8017) (w 0xe640b781b70092 0x10ec0ee808b00b2 0x4c339800b0032 0x400880b10176)) (q (w 0x460fa84e88017 0xb0423f81670395 0x6624e800a8027 0x14a00ec0110d69) (w 0xf2c1a58023839a 0x206c1dd827f0bae 0xf74262864f0a72 0x13b42bb88090022)))) (q (q (q (w 0x191c32a8285056e 0x4600580010bee 0x2a012c0c7004d 0x7e4009402787ba) (w 0x186c34885cd0dd6 0x40c2e340138d8e 0x7e4152402d8bd2 0x60c0f881f30b62)) (q (w 0xfcc01683fb0802 0x202414284ed0016 0x83a017c461056e 0xeec167827300a6) (w 0xd8420e81f90662 0x1b542e686dd0896 0xbc363861b0d22 0x13b400583f308c2))) (q (q (w 0x1c15b8809050a 0x1004016402f804a 0x4c14284ed0f5a 0x118c3a78025005e) (w 0x4e003828509da 0x178407180230871 0x9cc00e860508c2 0x1ab440d81370776)) (q (w 0x13b434186b302c6 0xadc40482850aee 0x1142f4401d800e 0x1142ee40238b4e) (w 0x18440f2402f8b3a 0x56c2c881f30796 0x13b40118137005e 0xa6424d84cb050a))))))) (q (q (q (q (w 0x167c00b402f800e 0x24c0174017800e 0x74009801706b2 0x4401382990996) (w 0x4600583df0032 0xb141ae8033016d 0x2c00880010196 0xce4416834e8027)) (q (w 0xcec008401d812e 0x129409f85ce8063 0xc43d6810f03a6 0x46008800b01a6) (w 0x16b400c816d0051 0x103a008c0130022 0x163a009c0070402 0xac197402982b6))) (q (q (w 0x4015c0bb0162 0x34c00540318022 0xbac3b040358062 0x4401a844d0f5a) (w 0x36069800c806b 0x2ec058800b0b06 0x2d400740378002 0xc401b80350bde)) (q (w 0xdba007c00b0022 0xb5c2d984eb0606 0xc608d85e88023 0x7dc1d482230cad) (w 0x6ec05b800b08be 0x3c2eb81f3021e 0x191a01ac0010176 0x5b42cb8035022a)))) (q (q (w 0x2dc2eb81f30866 0x6400580010176 0xf5c0cf8190806b 0xde005808908ba) (w 0x7600c801d0069 0xccc13f818300a5 0xd2c1b0881b030a 0x1774146868b0146)) (q (w 0x202434185fd0d12 0x1c201cc007056e 0xee0db836b0116 0xf2c2f180310bcd) (w 0xadc404828509da 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,55),(1,1117015867319845014),(2,1753174),(3,207),(5,240),(6,1085491218274713633),(7,16644587635),(8,69520835371020363030519830),(9,83571004522528),(10,648584869949210649),(11,11142950441880682168367),(12,46),(13,136904231632929),(14,126458267189363),(15,136904298741905),(16,136904298913975),(17,128652524994607),(18,1116993323170668641),(19,235),(20,91279507839664690599116824),(21,1117015865909755937),(22,1441280533820547178),(23,8633900467700915101728),(24,4746653337153690298736838663487520),(25,1117016415666626705),(26,13020610675),(27,75264118746163259382849583),(28,70730646958604207084126255),(29,626472923775778646274570764403),(35,118209714733110),(57,1612415116274950179),(60,136351656902713),(80,968375636992401550),(83,14563418144),(89,1024042),(93,12214255649),(105,132506252230809),(113,1441275032503779360),(130,203417369485362),(135,4026990624),(156,1035946125620854927),(176,139104932872306),(177,8634112177563386011744),(229,58488060295680909584238072413102014489),(251,9187307279764779434013),(288,1121528813467484320),(297,6510280736),(314,238051448553519),(322,413),(332,432),(333,420),(347,424),(355,344093),(356,76473745533056486120816754),(362,29058629674),(366,138550679371830),(368,517972787932479526),(412,8486326515110568157231),(424,9187496480433058791538),(428,100614307520609),(435,1540314091594899526),(439,463919145969901590),(461,13208332681419566997542),(485,175925618802717),(537,4026925088),(561,428),(570,68725987016736),(589,3547451),(590,1974318),(613,3547439),(637,8486470661088325591190),(651,3514711),(652,1135035757279698987),(668,1053942371987087403),(687,3449203),(700,963853889651286044),(908,3481959),(966,9150593984536427307062),(982,2064445),(992,14429905030),(994,1414199009652105245),(1020,1974499),(1057,1117015867252736089),(1107,9298194954321929101383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xf635581630735 0xdc01d80f5014e 0xe403980310376 0x1c6422283f308c2) (w 0x140058027056e 0x1a0c23a86928063 0x4140e586aa8073 0x22c0be836f0b8a)) (q (w 0x6ec0db81b300fa 0x1b7c45382e08077 0x11d401e403f8dae 0x1cc01d80f5007e) (w 0x6ec01b82fb0072 0x10cc087816b02ce 0x7400280310f5a 0xadc38c82850a3a))) (q (q (w 0x9c003829b0abe 0x760078019006a 0x8601a8021001d 0x8f401782fb06cd) (w 0x6ec2d2859d006e 0x1eb4219810f02da 0xf7401080050676 0x7401a800b003e)) (q (w 0x6400784630a2e 0x90400d401d800e 0x2c007801d0162 0x94a007c00b07be) (w 0x432380470f1a 0xcec16e401d801e 0x7400580d300f2 0x284001401d8002)))) (q (q (q (w 0x7404b84fb0272 0x9400b4003800e 0x94c00283011086 0x12741ee82990996) (w 0xe00e80030016 0x178435681f304e9 0x2c24e83dd0006 0x4dc01440038532)) (q (w 0x5c009802d002a 0xa1414c84ed0996 0xf7424e80d30066 0xe0058003003a) (w 0xe00183df0015 0x32009c0010056 0x2ec00580130066 0xb1a001c0010006))) (q (q (w 0x2c013849d0a72 0x13ea006c0010bae 0x94a009c09706a2 0x77407183cb0af2) (w 0x6c19f82c90376 0x1c1ef87f90026 0x3c006828509da 0xb52006c0030016)) (q (w 0x3e00583dd0a32 0x4dc35681f70bd1 0x43c0dd800f0166 0xf7414c800d0f5a) (w 0x2c001849d0036 0xa6413a8022801b 0xf7400f833b0f5a 0x2c0018019001a))))) (q (q (w 0x1f404580108007 0x243e08005000e 0x1600180010c82 0x1419c81610689) (w 0x2410f83590cf6 0x643318225044e 0xf7c00080030c82 0x1f142ed40018016)) (w 0xcec1ee867f0cde 0x414c849b0016 0x190006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h79 h95 h96 h101 h105 h109 h119 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have good : Claims4 f s2400742 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z2883 u55 55),Z3995⟩,⟨Z522,(R u34 Z1917 34),(R u63 Z3272 63),Z4103⟩,⟨Z936,Z2229,Z3639,Z936⟩,⟨(R u29 Z1241 29),Z2594,Z3880,(R u29 Z1241 29)⟩⟩,⟨⟨(R u65 Z125 65),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2964 u105 105) u123 123) u125 125),Z4016⟩,⟨Z610,Z2011,Z3384,Z4121⟩,⟨(R u82 Z997 82),Z2259,Z3762,(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2671,Z3909,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1768,Z3016,Z4037⟩,⟨(R u32 Z796 32),Z2055,Z3505,Z4146⟩,⟨(R u18 Z1077 18),(R u110 Z2367 110),Z3805,(R u18 Z1077 18)⟩,⟨(R u32 Z1399 32),Z2753,Z3931,(R u32 Z1399 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1827 98),Z3177,Z4085⟩,⟨(R u82 Z901 82),Z2175,Z3591,Z4162⟩,⟨(R u119 Z1168 119),Z2499,Z3847,(R u119 Z1168 119)⟩,⟨(R Z1446 u96 96),(R u127 (R u119 Z2840 119) 127),(R Z3952 u78 78),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1623 32),(R Z2911 u128 128),Z4004⟩,⟨(R u79 Z543 79),(R u110 (R u98 Z1949 98) 110),Z3318,Z4108⟩,⟨Z951,Z2235,Z3661,Z951⟩,⟨(R u29 Z1254 29),(R (R Z2616 u55 55) u59 59),Z3884,(R u29 Z1254 29)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),Z2969,Z4022⟩,⟨(R u79 (R u77 Z751 77) 79),Z2019,Z3422,Z4134⟩,⟨(R u82 Z1007 82),Z2266,Z3773,(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2690,Z3914,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z300,Z1780,Z3086,Z4042⟩,⟨(R u79 Z810 79),Z2080,Z3540,Z4150⟩,⟨(R u18 Z1094 18),(R u63 Z2390 63),Z3813,(R u18 Z1094 18)⟩,⟨Z1404,Z2761,Z3936,Z1404⟩⟩,⟨⟨Z386,(R u98 Z1838 98),(R (R Z3201 u46 46) u61 61),Z4091⟩,⟨(R u82 Z907 82),(R Z2193 u59 59),Z3596,Z4166⟩,⟨Z1186,Z2525,Z3858,Z1186⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u127 (R u119 Z2847 119) 127),(R Z3956 u78 78),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 (R Z1631 u31 31) 32),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨Z548,Z1967,Z3327,Z4112⟩,⟨(R u18 Z971 18),Z2242,Z3686,(R u18 Z971 18)⟩,⟨(R (R Z1286 u73 73) u93 93),Z2647,(R Z3896 u78 78),(R (R Z1286 u73 73) u93 93)⟩⟩,⟨⟨Z146,(R u98 Z1740 98),Z2978,Z4027⟩,⟨Z777,Z2028,Z3471,Z4138⟩,⟨Z1023,Z2271,Z3787,Z1023⟩,⟨(R Z1388 u95 95),Z2707,(R Z3918 u78 78),(R Z1388 u95 95)⟩⟩,⟨⟨Z319,Z1792,(R Z3093 u59 59),Z4046⟩,⟨(R u18 (R u1 Z836 1) 18),(R u110 (R u98 Z2154 98) 110),Z3572,Z4154⟩,⟨Z1126,(R Z2458 u46 46),Z3827,Z1126⟩,⟨(R u32 Z1412 32),Z2778,(R Z3941 u78 78),(R u32 Z1412 32)⟩⟩,⟨⟨Z405,Z1850,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4095⟩,⟨(R u82 Z914 82),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3616,(R u82 Z914 82)⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),Z3863,Z1192⟩,⟨(R u32 (R u29 Z1502 29) 32),(R u119 Z2855 119),(R Z3960 u78 78),(R u32 (R u29 Z1502 29) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2959 u105 105) u123 123) u125 125),Z4012⟩,⟨Z558,(R Z1982 u55 55),Z3335,Z4117⟩,⟨(R u18 Z981 18),Z2254,Z3726,(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z2656,Z3904,(R u18 Z1306 18)⟩⟩,⟨⟨Z172,Z1751,Z2991,Z4031⟩,⟨(R u32 Z791 32),Z2046,Z3493,Z4142⟩,⟨(R (R Z1070 u69 69) u93 93),(R u110 (R u109 Z2357 109) 110),Z3799,(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3926,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1802 34),(R (R Z3118 u123 123) u128 128),Z4079⟩,⟨(R u82 (R u65 Z862 65) 82),Z2170,Z3579,Z4158⟩,⟨(R (R Z1151 u31 31) u55 55),(R u110 Z2474 110),Z3832,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1424,Z2800,(R Z3947 u78 78),Z1424⟩⟩,⟨⟨Z475,(R Z1877 u45 45),(R u63 (R u32 Z3268 32) 63),Z4099⟩,⟨Z924,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3620,Z924⟩,⟨(R Z1232 u96 96),(R u98 (R u82 Z2577 82) 98),Z3874,(R Z1232 u96 96)⟩,⟨(R u32 Z1513 32),Z2875,Z3984,(R u32 Z1513 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1617 32),(R Z2884 u55 55),Z3996⟩,⟨Z528,(R u34 Z1924 34),(R u63 (R u32 Z3273 32) 63),Z4105⟩,⟨Z938,Z2230,Z3641,Z938⟩,⟨(R u29 Z1242 29),Z2598,Z3881,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1730 98),Z2965,Z4017⟩,⟨Z613,Z2013,Z3388,Z4122⟩,⟨(R u82 Z998 82),Z2261,Z3763,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2673,Z3911,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1769,Z3017,Z4038⟩,⟨(R u32 Z797 32),Z2056,Z3510,Z4147⟩,⟨(R u18 Z1081 18),(R u110 Z2369 110),Z3806,(R u18 Z1081 18)⟩,⟨(R u32 Z1400 32),Z2755,Z3933,(R u32 Z1400 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u98 Z1828 98),(R (R Z3198 u46 46) u61 61),Z4086⟩,⟨(R u82 Z902 82),Z2179,Z3593,Z4163⟩,⟨(R Z1176 u95 95),Z2511,Z3848,(R Z1176 u95 95)⟩,⟨(R u29 Z1452 29),(R u127 (R u119 Z2841 119) 127),(R Z3953 u78 78),(R u29 Z1452 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u32 (R Z1628 u31 31) 32),Z2912,Z4005⟩,⟨(R u79 Z544 79),Z1958,Z3319,Z4109⟩,⟨Z960,Z2236,Z3665,Z960⟩,⟨Z1259,(R (R Z2619 u55 55) u59 59),Z3885,Z1259⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),Z2971,Z4023⟩,⟨(R u79 (R u77 Z752 77) 79),Z2020,Z3428,Z4135⟩,⟨(R u82 Z1010 82),Z2267,Z3774,(R u82 Z1010 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2691,Z3915,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z307,Z1781,Z3087,Z4043⟩,⟨(R u79 Z812 79),Z2117,Z3543,Z4151⟩,⟨(R u82 Z1103 82),(R u63 Z2399 63),Z3817,(R u82 Z1103 82)⟩,⟨(R u32 Z1406 32),Z2762,Z3937,(R u32 Z1406 32)⟩⟩,⟨⟨Z401,(R u98 Z1839 98),(R u110 Z3220 110),Z4092⟩,⟨(R u82 Z909 82),(R Z2195 u59 59),Z3613,Z4167⟩,⟨(R u32 Z1187 32),Z2537,Z3859,(R u32 Z1187 32)⟩,⟨(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u127 (R u119 Z2849 119) 127),(R Z3957 u78 78),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1659,(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨(R u79 Z555 79),Z1976,Z3328,Z4113⟩,⟨(R u18 Z972 18),Z2247,Z3688,(R u18 Z972 18)⟩,⟨(R u18 Z1293 18),Z2652,Z3899,(R u18 Z1293 18)⟩⟩,⟨⟨Z158,(R u98 Z1742 98),Z2984,Z4028⟩,⟨Z788,Z2031,Z3488,Z4139⟩,⟨(R u29 Z1025 29),Z2273,Z3789,(R u29 Z1025 29)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2710,Z3921,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z321 u15 15),Z1795,(R Z3094 u59 59),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),Z3574,Z4155⟩,⟨Z1129,(R Z2459 u46 46),Z3829,Z1129⟩,⟨(R u32 Z1413 32),Z2779,(R Z3942 u78 78),(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1855,(R u63 Z3265 63),Z4096⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2218 u105 105) u111 111),Z3617,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1197 32),(R u34 (R u18 Z2557 18) 34),Z3866,(R u32 Z1197 32)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z2859,Z3981,(R u32 (R u29 Z1503 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z585,(R Z1983 u55 55),Z3339,Z4118⟩,⟨(R u18 Z983 18),Z2255,Z3756,(R u18 Z983 18)⟩,⟨Z1311,Z2657,Z3905,Z1311⟩⟩,⟨⟨(R Z188 u66 66),Z1752,Z2992,Z4032⟩,⟨Z792,Z2051,Z3495,Z4143⟩,⟨(R (R Z1074 u69 69) u93 93),(R u110 (R u109 Z2358 109) 110),Z3800,(R (R Z1074 u69 69) u93 93)⟩,⟨Z1394,(R (R Z2726 u55 55) u61 61),Z3927,Z1394⟩⟩,⟨⟨(R u79 Z335 79),(R u34 Z1810 34),(R (R Z3119 u123 123) u128 128),Z4080⟩,⟨(R u82 (R u65 Z864 65) 82),Z2171,Z3582,Z4159⟩,⟨(R (R Z1153 u31 31) u55 55),(R u110 Z2476 110),Z3833,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1429,Z2804,(R Z3948 u78 78),Z1429⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1905,(R u63 Z3269 63),Z4100⟩,⟨Z926,Z2223,Z3632,Z926⟩,⟨(R Z1233 u96 96),(R u98 (R u82 Z2583 82) 98),Z3875,(R Z1233 u96 96)⟩,⟨(R u32 Z1516 32),Z2878,Z3990,(R u32 Z1516 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1618 32),(R u119 Z2886 119),Z3999⟩,⟨Z532,(R u110 (R u98 Z1942 98) 110),(R u63 (R u32 Z3274 32) 63),Z4106⟩,⟨Z940,Z2231,Z3644,Z940⟩,⟨(R u29 Z1247 29),Z2604,Z3882,(R u29 Z1247 29)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1731 98),Z2966,Z4020⟩,⟨Z614,Z2014,Z3395,Z4123⟩,⟨(R u82 Z999 82),Z2262,Z3764,(R u82 Z999 82)⟩,⟨Z1341,Z2678,Z3912,Z1341⟩⟩,⟨⟨(R u1 Z213 1),Z1777,Z3071,Z4039⟩,⟨(R Z799 u15 15),Z2057,Z3536,Z4148⟩,⟨(R u18 Z1083 18),(R u110 (R Z2381 u78 78) 110),Z3808,(R u18 Z1083 18)⟩,⟨(R u32 Z1401 32),Z2756,Z3934,(R u32 Z1401 32)⟩⟩,⟨⟨Z377,(R u98 Z1836 98),(R Z3199 u61 61),Z4089⟩,⟨(R u82 Z903 82),Z2188,Z3594,Z4164⟩,⟨Z1182,Z2512,Z3849,Z1182⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R u127 (R u119 Z2843 119) 127),(R Z3954 u78 78),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z88,(R u32 (R Z1629 u31 31) 32),Z2922,Z4006⟩,⟨(R u79 Z545 79),Z1960,Z3321,Z4110⟩,⟨Z963,Z2240,Z3680,Z963⟩,⟨Z1265,(R (R Z2620 u55 55) u59 59),Z3886,Z1265⟩⟩,⟨⟨Z139,(R u98 Z1737 98),Z2972,Z4025⟩,⟨(R u79 (R u77 Z761 77) 79),Z2021,Z3437,Z4136⟩,⟨(R u82 Z1011 82),Z2268,Z3784,(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2696,Z3916,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z310,Z1789,Z3091,Z4044⟩,⟨(R (R Z829 u78 78) u96 96),(R u34 Z2125 34),Z3553,Z4152⟩,⟨(R u82 Z1113 82),Z2435,Z3823,(R u82 Z1113 82)⟩,⟨(R u32 Z1407 32),Z2767,Z3938,(R u32 Z1407 32)⟩⟩,⟨⟨Z402,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨(R u82 Z910 82),(R Z2196 u59 59),Z3614,(R u82 Z910 82)⟩,⟨(R u32 Z1190 32),Z2538,Z3860,(R u32 Z1190 32)⟩,⟨Z1500,(R u127 (R u119 Z2850 119) 127),(R Z3958 u78 78),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨(R u79 Z556 79),(R Z1979 u55 55),Z3331,Z4115⟩,⟨(R u18 Z973 18),Z2250,Z3719,(R u18 Z973 18)⟩,⟨(R u18 Z1299 18),Z2653,Z3900,(R u18 Z1299 18)⟩⟩,⟨⟨Z159,(R u98 (R Z1745 u66 66) 98),Z2989,Z4029⟩,⟨(R u32 Z789 32),Z2042,Z3489,Z4140⟩,⟨(R u29 Z1037 29),Z2275,Z3791,(R u29 Z1037 29)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3922,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z322 u15 15),Z1796,(R Z3096 u59 59),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z2160 98) 110),Z3575,Z4156⟩,⟨Z1130,Z2460,Z3830,Z1130⟩,⟨Z1418,Z2787,(R Z3943 u78 78),Z1418⟩⟩,⟨⟨Z460,Z1868,(R u63 Z3266 63),Z4097⟩,⟨Z917,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3618,Z917⟩,⟨(R u32 Z1200 32),(R u34 (R u18 Z2560 18) 34),Z3868,(R u32 Z1200 32)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z2871,Z3982,(R u32 (R u29 Z1504 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2961 u105 105) u123 123) u125 125),Z4014⟩,⟨Z588,(R Z1984 u55 55),Z3341,Z4119⟩,⟨(R u18 Z985 18),Z2256,Z3758,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),Z2664,Z3906,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1763,Z2994,Z4033⟩,⟨(R u32 Z793 32),Z2052,Z3496,Z4144⟩,⟨(R (R Z1075 u69 69) u93 93),(R u110 (R u109 Z2361 109) 110),Z3801,(R (R Z1075 u69 69) u93 93)⟩,⟨(R u32 Z1395 32),(R u119 Z2727 119),Z3928,(R u32 Z1395 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),Z4081⟩,⟨(R u82 (R u65 Z866 65) 82),Z2172,Z3587,Z4160⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2486 u111 111) u128 128),Z3835,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1430,(R u127 (R u119 Z2834 119) 127),(R Z3949 u78 78),Z1430⟩⟩,⟨⟨Z512,(R u34 Z1906 34),(R u63 Z3270 63),Z4101⟩,⟨Z934,Z2224,Z3633,Z934⟩,⟨Z1235,(R u98 (R u82 Z2586 82) 98),Z3878,Z1235⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R Z2880 u55 55),Z3993,(R (R (R Z1547 u78 78) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1620 32),(R u119 Z2892 119),Z4000⟩,⟨(R Z534 u15 15),(R u110 (R u98 Z1948 98) 110),Z3317,Z4107⟩,⟨Z941,Z2233,Z3651,Z941⟩,⟨(R u29 Z1248 29),(R (R Z2615 u55 55) u59 59),Z3883,(R u29 Z1248 29)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1732 98),Z2968,Z4021⟩,⟨Z616,Z2017,Z3397,Z4133⟩,⟨(R u82 Z1000 82),Z2265,Z3765,(R u82 Z1000 82)⟩,⟨Z1343,Z2681,Z3913,Z1343⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1779,Z3085,Z4041⟩,⟨(R u79 Z808 79),Z2060,Z3538,Z4149⟩,⟨(R u18 Z1089 18),(R u63 Z2388 63),Z3809,(R u18 Z1089 18)⟩,⟨Z1403,Z2757,Z3935,Z1403⟩⟩,⟨⟨Z378,(R u98 Z1837 98),(R (R Z3200 u46 46) u61 61),Z4090⟩,⟨(R u82 Z906 82),(R Z2191 u59 59),Z3595,Z4165⟩,⟨(R u32 Z1184 32),Z2513,Z3854,(R u32 Z1184 32)⟩,⟨(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R u127 (R u119 Z2846 119) 127),(R Z3955 u78 78),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 (R Z1630 u31 31) 32),Z2932,Z4007⟩,⟨Z546,Z1963,Z3325,Z4111⟩,⟨Z966,Z2241,Z3684,Z966⟩,⟨(R (R Z1282 u73 73) u93 93),(R Z2644 u123 123),Z3895,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨Z141,(R u98 Z1739 98),Z2977,Z4026⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2025,Z3469,Z4137⟩,⟨(R u82 Z1012 82),Z2269,Z3786,(R u82 Z1012 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2700,Z3917,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z316,Z1790,(R Z3092 u59 59),Z4045⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2131 34),Z3566,Z4153⟩,⟨(R u82 Z1121 82),(R Z2456 u46 46),Z3826,(R u82 Z1121 82)⟩,⟨(R u32 Z1411 32),Z2768,Z3939,(R u32 Z1411 32)⟩⟩,⟨⟨Z403,(R u98 Z1841 98),(R u63 Z3235 63),Z4094⟩,⟨(R u82 Z912 82),Z2205,Z3615,(R u82 Z912 82)⟩,⟨(R u32 Z1191 32),Z2539,Z3861,(R u32 Z1191 32)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R u127 (R u119 Z2852 119) 127),(R Z3959 u78 78),(R u32 (R u29 Z1501 29) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R u79 Z557 79),(R Z1981 u55 55),Z3333,Z4116⟩,⟨(R u18 Z974 18),Z2252,Z3722,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),Z2654,Z3901,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z165 u2 2),Z1746,Z2990,Z4030⟩,⟨Z790,Z2045,Z3491,Z4141⟩,⟨(R u29 Z1038 29),(R u110 (R u109 Z2356 109) 110),Z3792,(R u29 Z1038 29)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3923,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z331 79),Z1799,Z3113,Z4049⟩,⟨(R u82 (R u65 Z859 65) 82),(R u110 (R u98 Z2161 98) 110),Z3577,Z4157⟩,⟨Z1141,(R u110 Z2472 110),Z3831,Z1141⟩,⟨Z1423,Z2794,(R Z3944 u78 78),Z1423⟩⟩,⟨⟨Z472,(R Z1874 u45 45),(R u63 Z3267 63),Z4098⟩,⟨Z922,(R (R Z2221 u111 111) u123 123),Z3619,Z922⟩,⟨(R u32 Z1202 32),(R u34 (R u18 Z2561 18) 34),Z3873,(R u32 Z1202 32)⟩,⟨(R u29 Z1510 29),Z2872,Z3983,(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2963 u105 105) u125 125),Z4015⟩,⟨Z590,(R (R Z2006 u101 101) u111 111),Z3353,Z4120⟩,⟨Z995,Z2257,Z3759,Z995⟩,⟨(R u82 Z1323 82),Z2665,Z3907,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1766,Z3004,Z4036⟩,⟨(R u32 Z794 32),Z2054,Z3498,Z4145⟩,⟨Z1076,(R u110 (R u109 Z2363 109) 110),Z3803,Z1076⟩,⟨Z1398,(R (R Z2751 u101 101) u125 125),Z3929,Z1398⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z4082⟩,⟨(R u18 (R Z900 u2 2) 18),Z2174,Z3589,Z4161⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z3837,(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),(R u127 (R u119 Z2837 119) 127),(R Z3950 u78 78),(R Z1441 u96 96)⟩⟩,⟨⟨Z516,(R u34 Z1911 34),(R u63 (R u32 Z3271 32) 63),Z4102⟩,⟨Z935,Z2228,Z3635,Z935⟩,⟨(R u29 Z1236 29),(R u98 (R u82 Z2587 82) 98),Z3879,(R u29 Z1236 29)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z2881 u55 55),Z3994,(R (R (R Z1549 u78 78) u93 93) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
