import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482797626) (lf 90119) (lf 90119)) (lf 3825639475) (lf 118211661586583) (lf 3293443)) (node (node (lf 44531361882121) (lf 136354877866086) (lf 44531361882121) (lf 44531361882121)) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 1269903) (lf 1035945575865450695) (lf 1941613) (lf 3424633)) (node (lf 129205167038635) (lf 13893198023) (lf 68727329415221) (lf 14630469660))) (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 31339772796951) (lf 16711885013) (lf 3522845)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 1892455) (lf 3391835)) (node (lf 1417385) (lf 15638077641) (lf 139104127393965) (lf 3441023)) (node (lf 7315234829) (lf 1080978823360118984) (lf 9298262528114529304756) (lf 1335363))) (node (node (node (lf 13422895238) (lf 119861129461846) (lf 13422895238) (lf 13422895238)) (lf 100617260679318) (lf 120410684874907) (lf 3162419)) (node (lf 14429642887) (lf 1441222253529727024) (lf 62129454243913) (lf 3228009)) (node (lf 100617059360903) (lf 120410282221707) (lf 62129722695761) (lf 1875984)) (node (lf 1450033) (lf 133605361344659) (lf 136905573990584) (lf 16241680498))) (node (node (node (lf 15944059559947) (lf 138553095848026) (lf 15944059559947) (lf 15944059559947)) (lf 101717040857256) (lf 16980353243) (lf 3473729)) (node (lf 50029725442059) (lf 47834058006599) (lf 9150634525732254580904) (lf 3457393)) (node (lf 11342766217) (lf 14027432139) (lf 1666395641519816786) (lf 14630469656)) (node (lf 63225610002451) (lf 16443482325) (lf 1056863) (lf 16241770610)))) (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7852236853) (lf 118211594469526) (lf 3449251)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 103366643761306) (lf 1053968771944571042) (lf 3490127)) (node (lf 319523) (lf 1035945575865442438) (lf 68726792478765) (lf 3539321)) (node (lf 6862972516324592599178) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 15704342556))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 11437260579666835947542) (lf 52233044189267) (lf 3260709)) (node (lf 46731190542357) (lf 103916332548268) (lf 1612345848116297766) (lf 3539291)) (node (lf 1876141) (lf 8560262142083443769480) (lf 1974507) (lf 196624)) (node (lf 12685025453) (lf 63228026216531) (lf 66528306077753) (lf 14362632278))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 3825655849) (lf 120960977551514) (lf 3359031)) (node (lf 31337759301653) (lf 811075) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 8486285992611741450374) (lf 981897982156300426) (lf 13577380161132188991536) (lf 16241278992)) (node (lf 7583703081) (lf 1089990970819895442) (lf 14020102025498824900700) (lf 16912769148))) (node (node (node (lf 13691363466) (lf 15705350250) (lf 13691363466) (lf 13691363466)) (lf 1531963) (lf 16980353229) (lf 3178821)) (node (lf 14698111123) (lf 47834057990151) (lf 58830516477995) (lf 3359091)) (node (lf 15637815465) (lf 15906513101) (lf 134706483716307) (lf 16107044888)) (node (lf 102816619602099) (lf 52232775721031) (lf 8658067577) (lf 12214362166)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 12685058227) (lf 66526426882073) (lf 3293455)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 4094124077) (lf 827491) (lf 3342675)) (node (lf 1368227) (lf 7047028807) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 8633913991695749628042) (lf 62127843434513) (lf 136905641320661) (lf 16912449564))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3211559)) (node (lf 47830433718291) (lf 516155) (lf 128108608643271) (lf 3309923)) (node (lf 56628540153895) (lf 58829979639883) (lf 1925351) (lf 1425424)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 13872528070710125068344) (lf 1876131))) (node (node (node (lf 5033517067) (lf 138552827412566) (lf 5033517067) (lf 5033517067)) (lf 3825639449) (lf 51133398294557) (lf 3359035)) (node (lf 48932092846089) (lf 1679561) (lf 136904835915977) (lf 3539307)) (node (lf 3825541159) (lf 1679437) (lf 16175145169) (lf 286744)) (node (lf 131953275027628) (lf 7852466261) (lf 139104664527069) (lf 13825851470))) (node (node (node (lf 1215980696489771014) (lf 16242221170) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 32439015923739) (lf 6376054863) (lf 3293509)) (node (lf 120409073868947) (lf 118211393167559) (lf 1630361895557480490) (lf 3506547)) (node (lf 1400875) (lf 43435743043599) (lf 134156727894194) (lf 286748)) (node (lf 133602810945683) (lf 12617996333166656897094) (lf 1056889) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 13825065027) (lf 1105927) (lf 1105927)) (lf 16443187381) (lf 136903762043093) (lf 3424537)) (node (lf 14161207443) (lf 68723570860061) (lf 1876195) (lf 3473751)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 139104127639757) (lf 3539325)) (node (lf 7315234859) (lf 14027448521) (lf 139104933028053) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3424553)) (node (lf 12282159251) (lf 11806492702015303909424) (lf 15503777959) (lf 3424615)) (node (lf 100617059377319) (lf 99739700883462732043010058) (lf 1892527) (lf 13825064976)) (node (lf 11745452199) (lf 120410819158163) (lf 136905641107641) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 8120639513) (lf 68725718556701) (lf 3350935)) (node (lf 1269787) (lf 1876173) (lf 136904835670185) (lf 3285391)) (node (lf 7046897705) (lf 6241787981) (lf 1990771) (lf 12482723864)) (node (lf 32439284441139) (lf 16443416787) (lf 139104597409980) (lf 1876142))) (node (node (node (lf 13892706439) (lf 16913309820) (lf 13892706439) (lf 13892706439)) (lf 11584834533905444192282) (lf 1777873) (lf 3162443)) (node (lf 10478020865789331144716) (lf 127007083520135) (lf 15772442827) (lf 3342709)) (node (lf 10994736873683535806474) (lf 12322848423038629232654) (lf 68727597867123) (lf 12482723868)) (node (lf 133603213598867) (lf 12617996332616565440534) (lf 3195139) (lf 131953610063926))))) (node (node (node (node (node (lf 548871) (lf 113262180548666) (lf 548871) (lf 548871)) (lf 4094074931) (lf 118761685926086) (lf 3326211)) (node (node (lf 10035244958226898321416) (lf 138553901154406) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3408207)) (node (lf 1237135) (lf 963883583378350214) (lf 68727060930667) (lf 3449251)) (node (lf 102816082649227) (lf 113813078204559) (lf 68727597867093) (lf 827420))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 34638441930775) (lf 16711885001) (lf 3178789)) (node (lf 15944596496403) (lf 8389107741) (lf 57731273482279) (lf 3440987)) (node (lf 1482921) (lf 14027399305) (lf 9298240007368016167116) (lf 3473791)) (node (lf 11879686315) (lf 1728595) (lf 9298276040562678857908) (lf 13825064995))) (node (node (node (lf 13423149193) (lf 14362124374) (lf 13423149193) (lf 13423149193)) (lf 1515577) (lf 120960977617098) (lf 3195187)) (node (lf 14429905047) (lf 581699) (lf 62129454243881) (lf 3309929)) (node (lf 127005875364007) (lf 129207314800843) (lf 62129722695729) (lf 15435874320)) (node (lf 3288702993) (lf 1089990970954121427) (lf 136904768684216) (lf 16643981347))) (node (node (node (lf 24740957888523) (lf 15435874405) (lf 24740957888523) (lf 24740957888523)) (lf 136351858475188) (lf 139103053766869) (lf 3506497)) (node (lf 50031738724379) (lf 56630151028807) (lf 9150666052578913616040) (lf 3482023)) (node (lf 15637749927) (lf 14832738507) (lf 1666395641519816754) (lf 1875992)) (node (lf 92484965266054652776169490) (lf 1761367) (lf 1056831) (lf 16644423800)))) (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 7852171285) (lf 1777753) (lf 3482023)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 102816283967642) (lf 1089997568963535010) (lf 3539279)) (node (lf 352291) (lf 1646665) (lf 59930564993069) (lf 3187075)) (node (lf 8633913991695816810658) (lf 1712209) (lf 112434676543674628493180980) (lf 16107044892))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 11437260579666835849238) (lf 52233044189259) (lf 3309861)) (node (lf 14228553877) (lf 138551150198964) (lf 1612345848116068390) (lf 3318163)) (node (lf 1876149) (lf 1663051) (lf 1974503) (lf 229392)) (node (lf 15906250925) (lf 50033618214931) (lf 66527500640313) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 3825655833) (lf 120410617757850) (lf 3408183)) (node (lf 48929945346069) (lf 598083) (lf 108807751456828358694338600) (lf 3441003)) (node (lf 8486322021408760414342) (lf 1053955576194228362) (lf 13577380161132188794928) (lf 16643981328)) (node (lf 7583703057) (lf 6241820755) (lf 14020102025498824900668) (lf 12215238710))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 33539064487979) (lf 1135028616763703500) (lf 3195205)) (node (lf 12550627467) (lf 56630151012359) (lf 1630362445917470794) (lf 3391859)) (node (lf 12416524425) (lf 15906611405) (lf 134706483585203) (lf 16241279000)) (node (lf 100617462112403) (lf 52232775720983) (lf 8658067569) (lf 113261912113206)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 16443154611) (lf 66526426865689) (lf 3375377)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 4094124061) (lf 860261) (lf 3359063)) (node (lf 1400995) (lf 7047094345) (lf 110016824881924623227781164) (lf 3416479)) (node (lf 1417261) (lf 62127843418129) (lf 136905641320629) (lf 1425443))) (node (node (node (lf 13355901063) (lf 15369617486) (lf 13355901063) (lf 13355901063)) (lf 101717107859607) (lf 12765570287955625000986) (lf 3260711)) (node (lf 30238247673863) (lf 516151) (lf 15638257863) (lf 3342691)) (node (lf 56628540137479) (lf 50033081278475) (lf 1925327) (lf 12214255632)) (node (lf 11879702695) (lf 133605092925651) (lf 13872528070709319761976) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 14630559834) (lf 10403029131) (lf 10403029131)) (lf 8120639541) (lf 68725718605901) (lf 3391803)) (node (lf 10330573028832560988180) (lf 1745097) (lf 136904835915945) (lf 3244397)) (node (lf 7046766631) (lf 5436448843) (lf 132507057856721) (lf 1335320)) (node (lf 131953275027624) (lf 7852499029) (lf 139104664527037) (lf 14362722390))) (node (node (node (lf 11745222795) (lf 16643981413) (lf 11745222795) (lf 11745222795)) (lf 11584834534455804051498) (lf 14832836817) (lf 3342661)) (node (lf 120409073868939) (lf 113812943986823) (lf 15906726115) (lf 3539315)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 134156727763122) (lf 1335324)) (node (lf 102816619585683) (lf 12617996333166656897046) (lf 1056881) (lf 15369420854)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 16443220149) (lf 14564384969) (lf 3522841)) (node (lf 12013756563) (lf 4094074909) (lf 1908965) (lf 3490135)) (node (lf 1384611) (lf 14564270279) (lf 139104127639725) (lf 3359103)) (node (lf 4094042157) (lf 16174948559) (lf 139104933028021) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 101167352135830) (lf 121510733439179) (lf 3162411)) (node (lf 14429642899) (lf 1441222253663977528) (lf 1044962122311188646) (lf 3457383)) (node (lf 96218610196615) (lf 99740291233316286277107722) (lf 1695919) (lf 14362001424)) (node (lf 11745452175) (lf 133605361377491) (lf 136904835801273) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 66524279021593) (lf 68725718491165) (lf 3375425)) (node (lf 32437539397651) (lf 1876181) (lf 9150666052579048063176) (lf 3375473)) (node (lf 7046766601) (lf 7315529805) (lf 64329148555347) (lf 548888)) (node (lf 63225610018867) (lf 14832836821) (lf 139104597278908) (lf 15436464230))) (node (node (node (lf 13892968591) (lf 128658296356966) (lf 13892968591) (lf 13892968591)) (lf 103916399648939) (lf 14765719760) (lf 3244363)) (node (lf 10478164998020038606868) (lf 127008023109831) (lf 15772442795) (lf 3252619)) (node (lf 102816082665643) (lf 114912858300615) (lf 66528306159701) (lf 548892)) (node (lf 6863008549520194945170) (lf 119311441748167) (lf 3227907) (lf 133053121708086))))) (node (node (node (node (node (lf 548875) (lf 117660227125306) (lf 548875) (lf 548875)) (lf 7852171315) (lf 118761685926038) (lf 3350935)) (node (node (lf 10035389090457605750792) (lf 131957099724906) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 10335993998) (lf 1035941177416278150) (lf 62129722712141) (lf 3473785)) (node (lf 129205167055019) (lf 13893197967) (lf 68727597867061) (lf 1875996))) (node (node (node (lf 10134560903) (lf 15704342595) (lf 10134560903) (lf 10134560903)) (lf 30239992635415) (lf 1117012018962530504) (lf 3195173)) (node (lf 46732801122323) (lf 139100906021045) (lf 56631493189671) (lf 3473755)) (node (lf 1876137) (lf 15638143177) (lf 9298240007368016167084) (lf 3506559)) (node (lf 12684992683) (lf 50033618231379) (lf 2039929) (lf 13825761358))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 3825655861) (lf 990912328639266970) (lf 3277107)) (node (lf 118209782145159) (lf 614467) (lf 66528037642313) (lf 3342697)) (node (lf 127005875298439) (lf 120410416439435) (lf 62129454063665) (lf 15704342544)) (node (lf 7583703085) (lf 981902380739747986) (lf 2072701) (lf 16644333688))) (node (node (node (lf 24740957921293) (lf 15436914790) (lf 24740957921293) (lf 24740957921293)) (lf 136351858475176) (lf 139103053766861) (lf 3522881)) (node (lf 50031738707987) (lf 56630687899719) (lf 1925227) (lf 3506545)) (node (lf 12416589993) (lf 15906480331) (lf 1666395641519685682) (lf 15435874328)) (node (lf 92487031301390908245950482) (lf 52232775721043) (lf 778303) (lf 16912859260)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337364) (lf 48934106603545) (lf 3547567)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 1548349) (lf 1089999767986790562) (lf 3162451)) (node (lf 417827) (lf 5436416071) (lf 68727060930637) (lf 3219847)) (node (lf 8633859947400709554314) (lf 62127843434573) (lf 112434676557187076642734132) (lf 16241279004))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 11437260579116744491030) (lf 51133398278219) (lf 3326245)) (node (lf 1237015) (lf 138551150198956) (lf 1612345298024710182) (lf 3514795)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 1974479) (lf 286736)) (node (lf 12684992653) (lf 63228026183699) (lf 13872528070710125199448) (lf 14631067738))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 8120639543) (lf 1810525) (lf 3424567)) (node (lf 31337759301641) (lf 630857) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1384489) (lf 1053962173263995018) (lf 13577380161131920359472) (lf 16912449552)) (node (lf 132503030849709) (lf 7852433491) (lf 14020102025498824769596) (lf 12483674170))) (node (node (node (lf 43431850270731) (lf 16108003440) (lf 43431850270731) (lf 43431850270731)) (lf 33539064487963) (lf 6376087639) (lf 3227973)) (node (lf 14698111115) (lf 56630687883271) (lf 1630362445917470762) (lf 3424627)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 133605898215603) (lf 16643981336)) (node (lf 133602945179827) (lf 52232641470487) (lf 1056893) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 12685090997) (lf 66526426767385) (lf 3457297)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 8389107771) (lf 893029) (lf 3408215)) (node (lf 1466531) (lf 7047159881) (lf 139104396091627) (lf 3441021)) (node (lf 3288703019) (lf 62127843385361) (lf 139104664576213) (lf 1425571))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3309863)) (node (lf 47830433718279) (lf 4228341815) (lf 15504007367) (lf 3359079)) (node (lf 10846928731713944436742) (lf 58829174300683) (lf 1925295) (lf 12482723856)) (node (lf 11879702671) (lf 118211795902611) (lf 136905641238745) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15369715802) (lf 10403045515) (lf 10403045515)) (lf 3825541145) (lf 51133398229021) (lf 3440955)) (node (lf 10330573028832560988168) (lf 1876169) (lf 136905372803273) (lf 3309933)) (node (lf 3825606697) (lf 6241755211) (lf 132506789224625) (lf 1425432)) (node (lf 131953275011240) (lf 14564368595) (lf 139104664395965) (lf 14631157850))) (node (node (node (lf 13892706443) (lf 16644874360) (lf 13892706443) (lf 13892706443)) (lf 11584834534455804051482) (lf 1810649) (lf 3162439)) (node (lf 981886983751221386) (lf 127008023060679) (lf 15906726091) (lf 3277173)) (node (lf 58827831861259) (lf 12322848423588720623630) (lf 133605831098546) (lf 1425436)) (node (lf 133603213631667) (lf 12617969311018801217558) (lf 3162371) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 14630469699) (lf 2617368583) (lf 2617368583)) (lf 1499191) (lf 16711885015) (lf 3375389)) (node (lf 14161240211) (lf 8389107765) (lf 1941733) (lf 3539287)) (node (lf 1417379) (lf 15638012103) (lf 139104396091597) (lf 3383707)) (node (lf 7315267629) (lf 16174948557) (lf 9298276040563618513076) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 136353267253326) (lf 40133852274697) (lf 40133852274697)) (lf 828762948696850582) (lf 121510733439131) (lf 3244331)) (node (lf 118209782145171) (lf 1441222253663977520) (lf 1908841) (lf 3506535)) (node (lf 100616656707719) (lf 120410416455883) (lf 1080992568866095278) (lf 14630469648)) (node (lf 11745419407) (lf 120410953375891) (lf 136905574121688) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 136901614297269) (lf 14832853205) (lf 3408193)) (node (lf 50029725442067) (lf 125358554317000) (lf 9150666052579048063144) (lf 3408241)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 64329148555315) (lf 13825064984)) (node (lf 32439150206995) (lf 16443449557) (lf 139104060407996) (lf 15704899690))) (node (node (node (lf 927837190347636870) (lf 131956831289446) (lf 927837190347636870) (lf 927837190347636870)) (lf 103916399648923) (lf 1859683) (lf 3342667)) (node (lf 10478164998020038606860) (lf 118211393151111) (lf 15772246187) (lf 3375481)) (node (lf 96218878664843) (lf 14027448523) (lf 66528306159669) (lf 13825064988)) (node (lf 8929043885775664726162) (lf 119311441748119) (lf 3260675) (lf 136351656640566))))) (node (node (node (node (node (lf 548883) (lf 119859250413626) (lf 548883) (lf 548883)) (lf 7852204085) (lf 118761685827734) (lf 3416479)) (node (node (lf 10035389090457605734408) (lf 133056611369066) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103366643826842) (lf 133606435250403) (lf 3457359)) (node (lf 1335331) (lf 1035945575462789254) (lf 62129722712109) (lf 3506553)) (node (lf 129205167022219) (lf 13893165199) (lf 66528305913909) (lf 15435874332))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 11437260579666835947558) (lf 1794139) (lf 3227941)) (node (lf 29139004497941) (lf 139100906021037) (lf 1612345848116297798) (lf 3490139)) (node (lf 1482925) (lf 14564270217) (lf 8855504637150434525356) (lf 3539327)) (node (lf 15906218155) (lf 63227757764691) (lf 66528306077785) (lf 14362001443))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 31339772813337) (lf 120960977617050) (lf 3391797)) (node (lf 963870385950048390) (lf 680003) (lf 66528037642281) (lf 3359083)) (node (lf 6715398561535624495238) (lf 129207314768011) (lf 13577380161132188991568) (lf 16107044880)) (node (lf 3288670225) (lf 1089988771796639890) (lf 68727329366109) (lf 16912449571))) (node (node (node (lf 11543879818) (lf 15704342629) (lf 11543879818) (lf 11543879818)) (lf 136351858458792) (lf 16980353237) (lf 3547567)) (node (lf 12550627475) (lf 56630687948871) (lf 59930564976683) (lf 3539313)) (node (lf 11879653513) (lf 14832771277) (lf 1666395090623021106) (lf 15704342552)) (node (lf 92487031319405306755432466) (lf 48934106587159) (lf 210015311609918) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 12416622771) (lf 48934106505241) (lf 3383707)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 4094124085) (lf 1876069) (lf 3277139)) (node (lf 811043) (lf 5973286983) (lf 68727060930605) (lf 3375485)) (node (lf 8633913990596238000266) (lf 62127843434569) (lf 139104933028083) (lf 16643981340))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 101717107957927) (lf 52232909840411) (lf 3162407)) (node (lf 30238247673875) (lf 138551150149804) (lf 15638257891) (lf 3162467)) (node (lf 1368103) (lf 58829979623499) (lf 1974447) (lf 1335312)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 13872528070710125199416) (lf 1876003))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 66524279136281) (lf 68725718605909) (lf 3522871)) (node (lf 48929945346057) (lf 11953940565911115726914) (lf 136905372803303) (lf 3506539)) (node (lf 3288670247) (lf 1053962173398212746) (lf 16175177937) (lf 229400)) (node (lf 97318457409704) (lf 6241853525) (lf 14020102025498287898684) (lf 1425475))) (node (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 33539064422427) (lf 6376087631) (lf 3260741)) (node (lf 14698373275) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 3473779)) (node (lf 8560118009301034123400) (lf 1695823) (lf 134156727894226) (lf 16912449560)) (node (lf 133603213615283) (lf 47834326425623) (lf 8658034801) (lf 119858981978166)))) (node (node (node (node (lf 89070240874630) (lf 138550948364346) (lf 89070240874630) (lf 89070240874630)) (lf 12416622741) (lf 14564384981) (lf 3522833)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 68723570860085) (lf 958565) (lf 3424599)) (node (lf 1859747) (lf 7047028745) (lf 132507057873101) (lf 3473789)) (node (lf 4094009387) (lf 14027448525) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828762948696850582) (lf 12765561280206010400794) (lf 3326247)) (node (lf 47832447000599) (lf 4094107697) (lf 15504007335) (lf 3408231)) (node (lf 10847144904496058220550) (lf 58829979607051) (lf 1892559) (lf 548880)) (node (lf 96218744414351) (lf 133605361361107) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 126458467762266) (lf 11476787339) (lf 11476787339)) (lf 8120639529) (lf 68725718605853) (lf 3522875)) (node (lf 10330573028832560971784) (lf 1745101) (lf 136905372803241) (lf 3342701)) (node (lf 7046832169) (lf 7315497035) (lf 1085497268139327664) (lf 12214255640)) (node (lf 1466419) (lf 14832804051) (lf 139104597410012) (lf 1425509))) (node (node (node (lf 11745222791) (lf 16912449637) (lf 11745222791) (lf 11745222791)) (lf 11584834534455803985946) (lf 1810641) (lf 3211591)) (node (lf 51129237069837) (lf 118210990497927) (lf 15906726059) (lf 3309941)) (node (lf 10994520700901422022666) (lf 12322848423588720590862) (lf 2007157) (lf 12214255644)) (node (lf 133602945163411) (lf 12617996333166656798742) (lf 3187075) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 827459) (lf 4764852231) (lf 4764852231)) (lf 31339772796967) (lf 136903762043081) (lf 3391773)) (node (lf 14161436819) (lf 4094009373) (lf 2007269) (lf 3359067)) (node (lf 1482915) (lf 14564335817) (lf 139104396091565) (lf 3408255)) (node (lf 7315365933) (lf 16174948553) (lf 9150688575524852891828) (lf 548899))) (node (node (node (lf 11275411590) (lf 138552290541646) (lf 11275411590) (lf 11275411590)) (lf 101167352037526) (lf 121510733373595) (lf 3309867)) (node (lf 12282159239) (lf 1441222253663944752) (lf 66528037642343) (lf 3211625)) (node (lf 127005875314855) (lf 129207314784459) (lf 1974385) (lf 827408)) (node (lf 792729753094504590) (lf 133605092909203) (lf 136905574121656) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 136901614297257) (lf 14832853197) (lf 3440961)) (node (lf 32437539397643) (lf 1630279) (lf 8855486620552901755048) (lf 3441009)) (node (lf 12416524455) (lf 100344827939109294114947084) (lf 63228563054643) (lf 14362001432)) (node (lf 63225878470707) (lf 14564368533) (lf 1139544861982818492) (lf 16107552880))) (node (node (node (lf 44533509398543) (lf 133056342933606) (lf 44533509398543) (lf 44533509398543)) (lf 103916399583387) (lf 63229100089443) (lf 3440973)) (node (lf 1269911) (lf 127008023044231) (lf 1062978719843958954) (lf 3408249)) (node (lf 102815948431499) (lf 14027448519) (lf 68727329415253) (lf 14362001436)) (node (lf 8929061900174174208146) (lf 119311441649815) (lf 3285391) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc244cc3bb0805 0xb24253489b8396 0x43c254489d8586 0xc7c16e489f8212) (w 0x228e0e5874a9143 0x1ad2452c89b0a99 0x1c7432d48a78e3a 0x199630686649153)) (q (w 0x1c02455c0d9050d 0x22be32f88ad8e06 0x22c638087030dbd 0x1f2a459c1cb057d) (w 0x12fc2d648b58566 0x183c38d85e6916f 0x22ee38e86fc9173 0x1bf245ec71d0e35))) (q (q (w 0x22dc25388bf914e 0x1c7432848c1897e 0x19c4355862a8ca3 0x1aea461c2cf0232) (w 0x231e25688c58c16 0x1bf2464c15f0475 0x22dc2f388bd917a 0x22ee45d86489197)) (q (w 0x8ea466c3430885 0xd8445048cf8486 0x234638e86da9143 0x1c942f348d38e36) (w 0x235e149878a91ab 0x236615882b30fcd 0x1f3246dc4bf1149 0x7e400b48dd8562)))) (q (q (q (w 0x1c2c32048df822a 0x4640f286230c83 0x2386061810483cb 0xae2471c24d044d) (w 0x8642d148e5852a 0xc6418f840691cf 0x1ad646886b491d3 0x22c42a448eb8a8e)) (q (w 0x140c25f88ed8b66 0x12e420348ef8bd2 0x22ae14688aa91e3 0x23ce0d281a70bb1) (w 0x5a47ac6510cb5 0x1cc00b48f78f52 0x1c3a47cc7cb0f32 0xac415e48fb8c1e))) (q (q (w 0x23fe371868691fb 0x1ab434449018e46 0x1936304864c8d13 0x240e38887130cb9) (w 0x1c7434f4905857a 0x194e3898652920f 0x1c3a3d6c7ad002d 0x1f2400b4909920e)) (q (w 0x1e763ce80169217 0x243622f839905b9 0x1824487c7210bcd 0x11a423382dc9223) (w 0x119419e84489227 0x11bc2388840922b 0x127c15485d8922f 0x2466094812b093a))))) (q (q (q (q (w 0x1fba48dc39705b9 0x215248ec7ed08da 0x5a48fc84508da 0x3b400b47b18f62) (w 0x1c74324492181d2 0x249645785b09247 0x8ac493c9230cb5 0x24ae0eb82749253)) (q (w 0x24b624e849f0bad 0x1a4a497c7030d2d 0x1e6400b49318e3a 0x24ce37187228f33) (w 0x213a49ac92f0d09 0xb7249bc7ed049a 0x1c4c388493988ca 0x24f60b1812c9277))) (q (q (w 0x191249fc8a90d25 0x79e31481e70bfe 0x17fe42287a90259 0x17623d4c669059d) (w 0x4b24a0c49d093e 0x18b23e4c8790f92 0x1702302c1190c0a 0x164c49e462d8b1e)) (q (w 0x4442e085c3093e 0x250e24f8570927b 0x4124a2c0570515 0xef4202494781de) (w 0x1d403987d09293 0x44408a82409297 0x3ac07387ac929b 0x1cc082494f81de)))) (q (q (q (w 0x5a4a9c0eb12a3 0x4124aac0eb01ce 0x194c325495780f6 0x256e2c7857092b3) (w 0x1a824aec71d0d01 0x258634a895f8e26 0xe7423d49638866 0x166426a891305ba)) (q (w 0x22424b2c5c10b86 0x16f24b3c83f0736 0x1c0c34249698b1e 0x25b61a2844292d7) (w 0x25be43f83a910ad 0x25c614a82930f21 0x179c15e88a90e35 0x1e1a4b9c2a31153))) (q (q (w 0x1f924bac80d0526 0x222a4bbc7750546 0x12aa4bcc7890546 0x1e5400b497b897e) (w 0x25364a6801692fb 0x15ba3d2c7a5002d 0x10124bfc499093e 0x4440a443b5876a)) (q (w 0x260e35687249303 0x261624d849f0b7d 0x1b824c3c1f30475 0x1c7436349898c16) (w 0x16ca4c5c6fd0d8f 0x48c131498d9162 0x1c0c376426384ca 0x1ba232ac65504cb)))))) (q (q (q (q (q (w 0xd8c1a546ed8e3a 0x1ec4c7c4470896 0x264e0b281ce9323 0x1c3a4cac9030575) (w 0x1b6a4cbc4eb0d8e 0x23ec37449998dda 0x266e37e85b291f7 0x1c042e686090e29)) (q (w 0x30405d80168c13 0x83c10a8286933b 0x268649d86fe933f 0x9d24d1c5af0b92) (w 0x269615d88f591ea 0x188c4d3c70b0be9 0x16c24d4c1190012 0x1c4c375457b8af6))) (q (q (w 0x26b637686fc9357 0x192c2d883eb0451 0x1bac30786070dfa 0x192e2f285e10dd2) (w 0xf9411488bb0b61 0x1784325856507da 0x1adc25643ed8bca 0x1c4c35b46078c0e)) (q (w 0x159c256864b8dd6 0x22ee12688888dd7 0x17d62fb85f50011 0x172a2fbc93b0db9) (w 0x15e42b246dd8aee 0x92c126876c935f 0x26ce12687ca9363 0xa2a4dac0ef088d)))) (q (q (q (w 0x183432b49b780be 0x26e605681048c1b 0x122e08b84990915 0x26ee0ef857907d9) (w 0x1a024dec4bf0b65 0x182c330468191a2 0x23462bb85d68c17 0x17942f082931349)) (q (w 0x182e30586e0934b 0xa342ed46e1857e 0x89a4e0c577137f 0x77c4d249c392b2) (w 0x24e62318938938b 0xef422549c78886 0xf742cf49c981e2 0xaec49382289397))) (q (q (w 0x234628088d0939b 0x1b8c36649cf8ac2 0x177410d85d693a3 0x175c10d859e93a7) (w 0x77c13a49d58bba 0x276628085d693af 0x1762364c7130d91 0xf641e349db8aee)) (q (w 0x277e306827293bb 0x1a324f0c3e10bb9 0x278e334868d8e16 0x129a4f2c2cf075e) (w 0x1c2c33c49e7897a 0xb3c19c86690cf3 0x27ae2bc883e93d3 0x11ea486c45d1219))))) (q (q (q (q (w 0x1ec4be49ed8736 0x11dc22449ef80f2 0x17942f088b293e3 0x27ce20885b29167) (w 0x26f24fac89b0fbd 0x140c2e749f78bc2 0x27ee49886da93f3 0x2aa4fec2af050d)) (q (w 0x286050821707be 0x1014178841705b9 0xc6c18240ab8812 0xf7e2048405042f) (w 0x27fe20d82f1080d 0x152a500c3bb0895 0x1c0c35c4a038a06 0x23264648980940b))) (q (q (w 0x110a503c45f05b9 0xd42044a0988be 0xf6c16e4a0b8062 0xb401a8388941b) (w 0x28460748104941f 0x11ea0eac12703a9 0x106c16e4a1386fa 0xbf42044a15882e)) (q (w 0xd8418c82dc942f 0xb7250cc47b080e 0x4841334a1b8846 0x287e1b18446943b) (w 0x1592510ca15080d 0x26b62bc85b1135a 0x1ba630786e90ac1 0x16f42e182190b41)))) (q (q (q (w 0x289610882a89447 0x16c2513c45d140d 0x4840e84a298822 0xdec20141d183a6) (w 0xdee4e784ea83a7 0x273e12184bd0b85 0x137a515c20f04c1 0x28b62de85c102da)) (q (w 0x265e2f089970b9d 0x25f248dc3991235 0x1e403d807501d2 0x1eb423688f6945f) (w 0x28ce46482409463 0x25f23a9c753002d 0xdfc2014a358a76 0x20cc2378854946f))) (q (q (w 0x183c38785ce9473 0x28f623787d49477 0xb3c00489a70cd1 0x28c01e80390cd3) (w 0xe606980d50152 0x14e44d3ca3d0fa1 0x14e429a8488947f 0x175410d85a29483)) (q (w 0x20f4237885e9487 0x46e08d8016948b 0x291e3d6846f0f49 0xb72524c46f0fa1) (w 0x127c5114a4b873e 0x11bc3f54a4d8b7a 0x11bc3b04a4f8fde 0x11f42b84a518eba))))))) (q (q (q (q (q (q (w 0x29560fa824094a7 0x245c417846d1059 0x296629d87d294af 0x11c44194a5b94ae) (w 0x11c43e94a5d908a 0x298629a8a5f8fa2 0x298e3d2847111ed 0x175a532c1f50515)) (q (w 0xf542214a6787ba 0x20dc238884894d3 0x1cec238873894d7 0x212c238883894db) (w 0x2104071877e94df 0x8a40ef87e094e3 0xafc32d860f0c92 0x297a307c5e50bc2))) (q (q (w 0x1f42324c9f50a5a 0x29d64fa8a738a5a 0x29de423846d10ad 0x29e63e9846d0fa9) (w 0x29ee3af846d0ec1 0x8a43e5824b0ea9 0x115c2e74a7d8bca 0x216a53fc5e10a06)) (q (w 0xaba540c84b08da 0x1222541c5d50436 0x26406344898932 0xc0a542c44b1402) (w 0x57c09643038636 0x8ec12082150302 0x2a1e0fa82870516 0x2a26232833f0891)))) (q (q (q (w 0x111c545c3e10add 0x23d447e4a8d876e 0x23743ba829311eb 0x3643ca89550f9a) (w 0x2a3e23085da92ab 0x2a462de816d0b81 0x2a4e204831b0809 0x249e1148927057d)) (q (w 0x112a0f3c1e70231 0x7d42ba4a1f943e 0x2a5e0f5823a952b 0x22f62f388bd0b61) (w 0x257c38f4a998af2 0x179c54ec4311537 0xcb41998668953f 0x2a8e20e84049543))) (q (q (w 0x111c221805d0695 0x17b415182ba954b 0x84c2b5859e954f 0x17c449282ba9553) (w 0x2aae0778286924b 0x2ab645a85f30bcd 0x9c627882710acd 0x1a7e2188a3b0d3d)) (q (w 0x19a251dc50309d5 0x286a557c3ab074a 0xe745254a1b8842 0x1b3437186a49497) (w 0x2ac627884310d9b 0x2ace109821b0509 0x2ad616e83b10691 0x1a9c2b086ad0de1))))) (q (q (q (q (w 0x2ae612c85b2956f 0x7d42b84abb8eaa 0x2afe0eb8572957b 0xa22560c2870f99) (w 0x14543f24ac3851a 0x2b162f785e90fbe 0x1a6a563c18714c9 0x179a564c5e71306)) (q (w 0x1c4c38f4acb8e3e 0x2b3e2f38acd8e22 0x19cc1674ad18b92 0x179c49986ba8ce7) (w 0x24ce3ef84bf094e 0x16ca569c38b08f5 0x1f7c25f84a7117e 0x1d40824ad58fb6))) (q (q (w 0x23ae47584a695af 0x15ba56cc5530b79 0x1ab434d4adb89e6 0x179c56685ce95bb) (w 0x2b7e1d0847a959b 0x115c3ba4ae18a52 0xf741f08ae095c7 0x14cc56d8ae585ae)) (q (w 0x2ba61c5837295cf 0x9e4575c60d0e4d 0x1e544904aed8bce 0x22dc45885469243) (w 0x2bbe3ed87df097e 0x193a578c665154d 0x8a4393864f8cce 0xa643ba4af38bce)))) (q (q (q (w 0x100c019840495eb 0x2b962998ae495ef 0x1f4257cc4f30ae9 0x10443aa4afb85ce) (w 0x2bfe14c827495fb 0xa3414c82850f99 0x2bdc18284029603 0x2c1612f85c29607)) (q (w 0x11ea583c41d1459 0x1c945564b09883a 0x2dc1fb869b0d5a 0x2b8c2e44b0b8f96) (w 0x179c38d871d0e1e 0x1d5458581f511ba 0x11ec3e9840b05ce 0x15dc10985a31612))) (q (q (w 0x11bc3f285eb0fb2 0x1f443ed87df15b6 0x145c1b583690a66 0x2b9c3ec82dd0a32) (w 0xc44c04adb8a02 0x2c3e11c823b161b 0x2c3256dcadb15f1 0x2be611c823b0246)) (q (w 0xd9456d84430fa9 0x1f6457382dd06d6 0xf645164adb8a62 0x2c3601a830495cf) (w 0x2c461b5836908f5 0x2c4e1d9841d05ba 0x179c04e8a6511b9 0x17ac21383c51616)))))) (q (q (q (q (q (w 0xfc434d86ad0e4a 0x1b7258ac3a30fa6 0x7d43ba85711602 0x17ac58585e711ba) (w 0x1c74356870f0e4a 0xfc43aa86930d36 0xda43f2847b0816 0xe8c280851906d6)) (q (w 0x297c27b84f30fa6 0x286c57346938a66 0x2bec34946dd85ba 0x1f7c36e87d30a66) (w 0x1f6c3ec8adb1626 0xf5c56c847a8d27 0x145c16e8a1b07b2 0x145e56d87d90d26))) (q (q (w 0x2acc38088dd1221 0x1f642bb85a3116e 0x1c8455646938fc6 0x93c2d987010e06) (w 0xe4439849118f96 0x1c7436d854715f7 0x7d446e85e70e36 0x11bc34985711222)) (q (w 0x12fc1dd87d50eaa 0x2c0620582d70fc6 0x13dc23d87d1084a 0x2b6c28084f30a66) (w 0x146416b87e3158a 0x179a27bc36906d6 0x226c2a448d391a6 0x2c342034ac58db6)))) (q (q (q (w 0x23740fa80c30482 0x2c2e3ef85e7155a 0x1f6c28b84f70fbd 0x145e2998ae089ef) (w 0x13dc16e83d507ae 0x13de2948adb0fb2 0x8ea56dc4bf094d 0x7b42b84b0d8132)) (q (w 0x19b41674b178b26 0x2c6610d82868cdb 0x16f227bc53109ed 0xf642de4b1b899e) (w 0x2c7e2c785d6963b 0x2c8620e85331605 0x2c7a591c5b90475 0x1f642f587e51226))) (q (q (w 0xfdc05b8754964b 0x25dc57185cc964f 0x2c9c2058a2d0aee 0x1c3c17385c50fb2) (w 0x1c0c34b871b0e3a 0x22d43ed85e70e42 0x297c3e887cb0fa6 0x1f7c5928b210a66)) (q (w 0xcfc5044b2789ee 0x2c9c594c7d51413 0x2c7a593c7d905ba 0x2c9c595c7e508d2) (w 0x2c9e27b87d905ba 0x170c596c16309bd 0x2a8426088a4965f 0xfdc1d583a50036))))) (q (q (q (q (w 0x1c6c38e86db07e2 0xdcc39087030d2e 0x1c8c371868706ee 0x15dc2e643ab85ce) (w 0x102c4bb8a2d0d0f 0x1e4c3e78afb0756 0x1c3c2e287d90fae 0x1f6c2f3871b0e3a)) (q (w 0x2b8c27b87df164a 0x164c0f685728757 0x1c4409786068d2f 0x15dc07f85cd14aa) (w 0x13ec2b989770516 0x237454a81f508fa 0x171427b87df164a 0x2c9c1d58ae30fb6))) (q (q (w 0x14cc3e882e714be 0x2ca43ed8b210fa6 0xb7459587d905ba 0x129a1d5c4f70fb2) (w 0x19c4167460788fa 0x2bee12c87548e23 0x129c2bb847d0add 0x1c0c37e86b9116e)) (q (w 0x17bc38d87210e3a 0x84c2d14b21897e 0x2b52593c56f0aea 0x1f7c3f185ef04b2) (w 0x1f642e28b2708fa 0x102406189109657 0x17bc2378b2b05be 0x1f6c3ef87e3097e)))) (q (q (q (w 0x2c0c20587551652 0x1f6416e85330fa2 0x2fc0a44b2b8756 0x168c11d82390246) (w 0x23740fa857311ce 0x1b8c39185e7116a 0x1f4417384a70d76 0x17bc3ca846d0a66)) (q (w 0x1f6c3ef87e3097e 0xeac2e28b2708fa 0x2ca459587d30fb2 0x2372594c7d905ba) (w 0x1024182803514aa 0x1c842f38aad0186 0x102c2d687010e06 0x14cc3e88b0308de))) (q (q (w 0x13dc48985d70aee 0x1f8c25f85ef0fb2 0x1f943ed87df0756 0xcfc4e34b2b9652) (w 0x11f454a88dc938f 0x2c8446085e7155a 0x1f8c57e87e30bde 0x175c17385770fa6)) (q (w 0x29e429989130fa2 0x271c3ea8b2b0fa6 0x1f6c27b8b290fca 0x1f7c1d587d905ba) (w 0x12b40a984cc8757 0x107458148c1894e 0x278e4f182ce938f 0x1a9a1d5c5290755)))))))) (q (q (q (q (q (q (q (w 0x14a45164aad8d5a 0xb5c3ec8a1b1653 0x112a595c3ab0b22 0x2bac2f34b3181e6) (w 0x232e46587de95d7 0x1f6a499c9330fb5 0x2cce57e88cb9196 0x11ec59ac2d70741)) (q (w 0x2b9657283aa966f 0x237259cc4170755 0x93c59dc7cb03ea 0x2b5459085e70eaa) (w 0x14a43e887df05ce 0x11f42b987db0a66 0x2ce43e9840b0ade 0x2c865728b2b0fc6))) (q (q (w 0x2b541fb82231675 0x129c35d86e30d32 0x2bf43ed87df097e 0x1aec37187230bce) (w 0xb9c3ef84bf094e 0x88e3f187db0fa6 0x15ca56ac4670bad 0x14a42b7847d0446)) (q (w 0x14cc58185330fa2 0x88e5908ae51656 0x297c572c4171605 0x88e1d582230a66) (w 0x2c8646e81f51169 0x22d2575caeb04e9 0x2b6c3ef4b398186 0x3bc46e4b3b8fb6)))) (q (q (q (w 0x25ae4b586b8967b 0x2cfe53c845d1199 0x17a43f2859515a9 0x2d0e2eb87e49683) (w 0x2cac3f18b410445 0x10ca111c4f70756 0x38c1d5c5e71536 0x2cae48985d69537)) (q (w 0x100a5a2c2e706e5 0x14c41114b4785f6 0xf541eb8ae08447 0x2d26111853305ae) (w 0x274499828b11b9 0x1f6c3e983c505ce 0x1f443ea846f0a52 0x260c5854b4b8a66))) (q (q (w 0x11bc06c84330d4e 0x2a6a353c7d10faa 0x1a9c14587cd11ba 0x1f443ea846f0eea) (w 0x14cc22683a308ea 0x2d2416e845f1696 0x15a459587e50bd6 0x14a43ef87d909ee)) (q (w 0x88c23e856d09f6 0x2374075828a9307 0x1dd422b86a69617 0x1f543ef85eb0516) (w 0x2d3e0608406969b 0x2d3446e893305be 0x1f4423787df0bd6 0x2d363ca80170faa))))) (q (q (q (q (w 0xdb414281ad00cd 0x13e42b6847911ba 0x6b611184f709f6 0x96c12786350269) (w 0x19c42d984a90d56 0x1c0c16786fd0d72 0x1c6c39085830e3a 0x24cc2f388cb05c6)) (q (w 0x2d342058755035a 0x1e4c3e780170032 0x12fc1d187d70f2a 0x260c16e83510fb6) (w 0xefc29987d108de 0x17ac5a487d51696 0x13dc2b48b2b0fca 0x13ec29487df0fb2))) (q (q (w 0x6b6111847d0ada 0x1c6c38e86db11b5 0xe2c585825b8bce 0xb8e23785eb08f6) (w 0x244446e80eb150d 0x14a43ef87d90f2a 0x93c11d87ca8ce3 0x1c7437e85b30486)) (q (w 0x1d5433885e70e36 0x6b4171840b07fa 0x1f443ea846f1696 0x13ec2b6847d0a66) (w 0x15a459587e50bd6 0x1f7c25f84f70446 0x1f645a487db0a52 0x2bf41f841ad9306)))) (q (q (q (w 0x2cec35d86e30d32 0xeec3e98a5f05ce 0x1f443ed83a3035a 0x14a4111847d0a66) (w 0x1f7c58a87d4835b 0xb8e2998a5f0a52 0x117c2248b3d0bcd 0x1a6c356872505c6)) (q (w 0x297c3aa82e707e2 0x1b7420583d50fa6 0x6b43f18a2d160e 0x13ec59587e50bd6) (w 0x13dc3ec856909f2 0x1f443ed82230746 0x6b629487df0a66 0xa1a171c9010bcd))) (q (q (w 0x19c646e81811506 0x8ec120815f0291 0x1a6e03e81048293 0x4404c86ad813a) (w 0x88c5a483c5001a 0x171c54e46b98a66 0x7d446e88cb0bce 0x2c0434989110ae2)) (q (w 0xecc23783a30b8a 0x1f7c3f184bf0816 0xa2a349c7550fb6 0x1aee46e843901b2) (w 0x232a390c2591249 0x1c0438186a30d76 0x2cac2bb856b116e 0x1f8c20586930fca)))))) (q (q (q (q (q (w 0xd8c1b08b0908f6 0xe8c27b84ff0656 0x6b429487df0fb6 0x14cc3e887d508de) (w 0x88c35c83b305ba 0x26cc15d46938fb2 0x38c3e6897703ea 0x1c4c32d86a10866)) (q (w 0x179c38d871f0e3a 0x11a43ba844d1642 0x15ac58387e30d43 0x1f641d982dd0746) (w 0x1a9c33846bb8faa 0x1aec2b8844d0746 0x1f443ea846f0d26 0x1ae40d685290a66))) (q (q (w 0x25dc2e646718446 0x1c74380c70f0d4f 0x52238fc7e50e36 0x5262038241006a) (w 0x1134338871f0bcd 0x1f641d982dd08d2 0x1ae435d85710aee 0x14cc3e887d508de)) (q (w 0x11d40d682230a52 0x2c841c5825a8ce3 0x2ae212dc46f08f6 0x179c38d871d0dfa) (w 0x102c3aa8b210d77 0x2c1c3f184bf04b6 0x11bc3ef87db0ad6 0x90238fc7d90faa)))) (q (q (q (w 0x101c45a8725806a 0x23740c38017133a 0xb7c1bb49018f2a 0x1d5412582be9223) (w 0x524499c7cb1136 0x1c6c38e865b0f2a 0x52406189328293 0x179c38d871d0cb6)) (q (w 0x11bc29487df1202 0x52629987d10faa 0x19a38dc13d0481 0x23741b68181030e) (w 0x232c0a484fd08f2 0x524205841d0fc6 0x19c438f85710aee 0xecc1df82dd0d26))) (q (q (w 0x1f643ea846f0d72 0x1f44294822309ee 0x2bb20a4c1ad0a66 0x75c14087cd11ba) (w 0x1f32338c0d902e2 0x195c077897704ee 0x1c9c3f186670b1e 0x15dc06c85e71666)) (q (w 0x2b241f8465782e2 0x15c459e86568d27 0x117c27f84490ce2 0x1f4c52f82dd067e) (w 0x1f640a483bb076e 0x14a4299822309ee 0x17bc3f14149835a 0x14a43ef8149164a))))) (q (q (q (q (w 0xe2c46d414989ee 0x122608b8488835b 0x51a0ffc11503fd 0x127c2cf41478222) (w 0x167e24f85a089ef 0x7f2246c1170919 0x44c0c441fd822a 0x62e089818a8313)) (q (w 0x6320c7c113031d 0x4440a5418d8226 0x167624f859c8297 0x239a0fdc11503f5) (w 0x127c2d145a1893e 0x64608981908b47 0x1372293c49d0a4d 0x126c26d44dd8936))) (q (q (w 0x137e24d84de89b7 0x148a271c49b09c5 0x12742924523893a 0x138624d84e08a4b) (w 0x272a32bc07513dd 0x45c5204671893e 0x1c7624f8aa88d73 0x5e238fc3e11485)) (q (w 0x17bc45b41798216 0x132624984c88f2b 0xcea2c5c4970b15 0xb1419c433b858a) (w 0x132e24984ca8673 0x1632266c4930999 0x125c2c4458d892e 0x78e08681e28b13)))) (q (q (q (w 0x144a09ac1090269 0x12542884513892a 0xebe16383ae8a23 0x4da0bbc10b02ed) (w 0xb0c17741378212 0x120e087848285df 0x1212240c10f0901 0xac44724485821e)) (q (w 0x238e15988e2916f 0x2a820f2c10d03c9 0xb1c55748e5858a 0x24064c2896491cf) (w 0x22499c5ed12e5 0x180c00446018c02 0x17e62fc80088c07 0x222fdc5fb0011))) (q (q (w 0x188c08c40098bfa 0x188e31281188bfb 0x462312c6270231 0x18ac08c46278c52) (w 0x57631c815c8233 0xb3a106c6470419 0x19bc16746298cd6 0xd7e33f835e859f)) (q (w 0x179a315c7270bcd 0x1c4c30f45e78e46 0x836389820c8c3f 0x57230cc7030c31) (w 0x1b8c30a415d8e06 0x185e33386168c2b 0x188230dc6670c35 0x1c2c35746218cce))))))) (q (q (q (q (q (q (w 0x191e38586748c73 0x18ea317c70b0c5d 0x1c34321463b8e16 0x17e638685f88c87) (w 0x18a2311c70d0c45 0x1bec36046298e1a 0x17ee37d85fa8ccf 0x19b2312c6fb0c49)) (q (w 0x1b64319466b8df6 0x2636c80088c67 0xb3a313c6d90c4d 0x1aac30842cf8db2) (w 0x180635586008c23 0x18da336c6ab0e21 0x196430146378cb2 0x44608880168c07))) (q (q (w 0x5a08fc11f002d 0x41c00b4117822e 0x44e0898016820f 0x5a08ac115002d) (w 0x1e8400b411d823a 0x19be3da80168cb3 0x5a33ac7c1002d 0x1dcc00b467f8f7a)) (q (w 0x1abe3e280168d57 0x5a360c7b9002d 0x3c09640178e5e 0x4e009812c801f) (w 0x120a00ac0150259 0xb24240412d8592 0x120e16484848903 0x1202096c4910259)))) (q (q (q (w 0x124424144818922 0x121624c848c8907 0x1c72246c4990d71 0x127c38f46b987b2) (w 0x1b8e2f688b68db3 0x1f2a37dc5ef11b5 0x102c55d423d847a 0x52629881488e07)) (q (w 0x1f7c2818afd15dd 0x1c2e2f4838b0fba 0x1f44386c3311689 0x179c29688ff0e23) (w 0x1f543e98a790e16 0x17a43ed838b0fba 0x100c1bf8b028e27 0x1f943f18b210e26))) (q (q (w 0x16542c883e108f6 0x15d42b7857707ba 0x1f92389c1490912 0x151c28085031656) (w 0x5243ee87d9097e 0x1f7c36e87e30e3b 0x262438687d10a5a 0x5243ee85e711fe)) (q (w 0xb741d987d307b2 0x1f7a38fc7db0fb2 0x1c8e5a085ef0a9e 0x1b74393c5510b79) (w 0x2c8438f87230fc6 0x29e423d85710716 0xf5c1d983d507b2 0xb740a484890e26))))) (q (q (q (q (w 0x1a0a389c7d50fb2 0xe6c388471f92be 0x38c57f47118716 0x172c15b85ae8e47) (w 0x262449d86fd0a92 0x1cbe2f38acb1172 0x110c55283dd1425 0x1c4c1db845d0ade)) (q (w 0x52424487d905ba 0x1dce01783048e27 0x1e860a484890add 0x15c23dac09f0ae1) (w 0x1ee60a484891642 0x1ef6009800f0229 0x1ed62b787b50789 0xe2c1ce871d0fbd))) (q (q (w 0x1f0607189a48e3b 0x262438e86a108f5 0x255408246a18bce 0xbf43e8865714ea) (w 0x11ec1b183890802 0x11bc3e883970cae 0x27c0eb83a30d42 0xaec4df87e48d43)) (q (w 0x19944d98775154e 0xa4c15d471d8c56 0x1f343ba82590f8b 0x18ac332871d03ea) (w 0x1f7c47787e48e3b 0x29d42968b2b04b2 0x1f4432b838906ca 0x11d43aa871d08de)))) (q (q (q (w 0x1a8420583fb08f2 0x1f642b8809f078a 0xb5c0a487dd0912 0x1f6c3dc87d50e26) (w 0x38c3ba46a18f42 0x1f8a38ec44d0866 0x1c8c3ba46a18d42 0x2b2a45bcacb0ca6)) (q (w 0xcc454f48db92be 0x113429687d112ab 0x29ca4b2c39d08f6 0xe8c4b2897388de) (w 0x1f7438987d9145a 0x28cc3e549658292 0x235456e83f3016e 0x1d540068099013e))) (q (q (w 0x10743e98a79078a 0x1e841d189650816 0x1f5438982d70d42 0x147459546a18f72) (w 0x17bc3d0c7e50fbe 0x1f923dcc7d90bd2 0x2c4c59589658bda 0xb5c3ec809f078a)) (q (w 0x15bc2b887b90fc6 0x1c4c35081490912 0x1f7c12d87d08d43 0x11a423d839d072e) (w 0xb5c3ec8575164e 0x1c4c3ed84890fc6 0xe5c29e425b8292 0x292446547b9873a)))))) (q (q (q (q (q (w 0xafa4c1c39d072e 0x19943aa889b04b2 0x1f7c3ca8709133b 0xaf24dfc40b0fb6) (w 0x12f44e5c5570382 0x22e433286fd0b5a 0x14b43e8846f0c56 0x26fc28e85dd051a)) (q (w 0x2c9c2348b211306 0xb5c24487d90aea 0x1f8c2bb81490e26 0x1f54350825b0816) (w 0x260e4d0879484b7 0x29e420280ad14f9 0x1f340fa87cb1172 0x1c3c327860d0e46))) (q (q (w 0x163c3f287d50e32 0x12242ba8b2103ae 0x26860a486a104b6 0x1dd44d082a30b99) (w 0x163c3f28577089a 0x1c324d0c6a104b6 0x2c0c23787d305c6 0x11ec1c583970fa2)) (q (w 0x1f743ea87db1342 0x1c4c24485751642 0x142427542e38292 0x19b44738119066e) (w 0x91c09984a505ca 0x8b41fb83a502a2 0x1f2c05b83f315e6 0x1b2456e864f03ea)))) (q (q (q (w 0x2b2c46a862b0f9a 0x1f4c53c8755116e 0x2c84171840b083a 0x1f3c3eb857503ae) (w 0xd443ed84890f26 0x5243ee87d50e26 0x1a8412d858f0fca 0x113457a85cc82a3)) (q (w 0x91e02d818c845b 0x168c1438285024e 0x28ca12dc9130db2 0xaba171c00d0132) (w 0x299414384a5834a 0x241c380450981b2 0x1f942c985090866 0x11ec226891304b6))) (q (q (w 0x1f543ec88dd116a 0x17942b583a30aee 0x1a840a882d70f72 0x99a284c1490e26) (w 0x8ec120821902be 0x1c0645a842507fa 0xa1c45bc1a50319 0x4404e89a18516)) (q (w 0x10741e288dd13df 0xb5c0a485090e02 0x1a840a8856b0e26 0x1c0645c865a8a13) (w 0xe2212dc7d904b5 0x14b432b8b3b05be 0x29e427487d1077e 0x22e413b843708de))))) (q (q (q (q (w 0x1c3c3068907114e 0x8b407182990e32 0x1dd43f2825b0f9a 0x11341b1891306ce) (w 0x1f743ea82d70fb2 0x15ac1d185770292 0x1ee423d425b8fc6 0x5440a4825b086f)) (q (w 0x96e38985090d42 0x257c2e688ab0865 0x1f5445c8acb0e1e 0x22ae22687e50746) (w 0x1c6453a86650579 0x22ac23789770b9a 0x22ae22687e50faa 0x1c742378a750579))) (q (q (w 0x1c643878665120e 0x22ac3e6822d0532 0x1f941d187d50eea 0x1c76469854a845b) (w 0x96c2c7822d086d 0x15ac2bb81490e26 0x8b628486a102a2 0x90c4d983fd0475)) (q (w 0x22e437e85b1084a 0x26fc4b987e30816 0x1f5438982d70fc6 0x1a840a8856b0aee) (w 0x1f2a12dc22d0a12 0x2b741f980b705c6 0x29e41e2875511aa 0x102c12d841d0fa6)))) (q (q (q (w 0xe8c2b58509045a 0x1a8438982d702a2 0x8b62f887e282a3 0x8b412dc58f12c9) (w 0x1d520a8c6a102a2 0x2c9c2ee828d0e42 0x15bc2bb87d90fc6 0x1f3414a82748a13)) (q (w 0x297c565865301de 0x14242c78b090fca 0xd941b0847b0816 0x3640eb8b21067a) (w 0x287c2b785750886 0x142622f82d70912 0x3bc350c3410891 0x8ec018897d1157))) (q (q (w 0x22d421285b90472 0x15c43dc847b11ba 0xb5c0a484891642 0xf041dd871308be) (w 0x109423d47b982a2 0x10de22f843692e7 0xe5c3e882e70d25 0x26ce32b83888d27)) (q (w 0xb7c17387d1067a 0x1a4e3498ac907e2 0x75c05b82410f95 0x1944498827507ea) (w 0xa4c50788fd0cb6 0xb7c18387750f9a 0x36407780ff0c92 0xcf432b84490712))))))))) (q (q (q (q (q (q (q (q (w 0x1d543498a5f072e 0x1f4c3dc84370816 0x14241d183bb0782 0x54422f81490fb6) (w 0x10de11681518e26 0x1f642f985ed0f41 0x1c4c0a8843704b6 0xa1c1a088b682a3)) (q (w 0x2c8446e84490516 0x193c114425b967a 0x142649a8378886f 0x15d2349c3d71515) (w 0xf12389c57107b2 0x258421c47a193de 0x22de29b87d08f73 0x28ec4dfc52b0fbd))) (q (q (w 0xcc42f389d11427 0x1f5423e87e5116e 0x29062b98b210fba 0x11bc53c8b470fa1) (w 0x1a4c3ea8a411487 0x117423383d707c2 0xf7456f4a4187b6 0xdbc2958b210ae6)) (q (w 0x5443ec82dd1482 0x3940bb4a498292 0x2b5450987e481cb 0x179c4e884eb0a02) (w 0x2cda509c33108fa 0xdbc53ec1510a56 0x1f545248a1307ba 0x29043ee836f154a)))) (q (q (q (w 0x5240a887d905ba 0x28ec4e885e69427 0x152a524c7dd0fbe 0x2a2e36d8a878396) (w 0x284e0a88a13116d 0x15bc52083dd14f9 0x1f6416e81511426 0x284e0a885370292)) (q (w 0x54453ec52b0741 0x18fc07285f4953b 0x6641ae866d0f52 0x10e402482e905c2) (w 0xdcc27584f10862 0x23fc4e88aad06ea 0x1f3c3eb85e711aa 0x11ea072c3310f26))) (q (q (w 0x290450983d5153a 0x5240a887d905ba 0x176c0d785269427 0x284a54fcad5153b) (w 0x1dd2509c1510a6e 0xba4023860101ba 0xdd41b984390d62 0x39447f8aad025a)) (q (w 0x1e4c3e785e711aa 0x2a943ea40e58662 0x1f4452f846f0766 0x5245208a130a6e) (w 0x284e3ec82dd02a2 0xe2c520c89b0a95 0xa8615086049543 0x45a554c5911635))))) (q (q (q (q (w 0x151a557c0bf0172 0x26242a548d391a6 0x226c38b83911573 0x17144bb85cf0e62) (w 0x1f443ef850315c6 0x5243ee85370a56 0x2641e2471782a2 0x4b430186b29577)) (q (w 0x2bb602b818c95ab 0x152c577c5f70b95 0x2bfe38082be95eb 0x25f2580c331116d) (w 0x2c2e0098015001e 0xb02589c3a30ae5 0x226c12c85b1115e 0x17742088577051a))) (q (q (w 0x11ec1b487551656 0x1f7c50984690fb2 0x1f8c21281510a56 0x2c5650987d305ae) (w 0x237459087a10ae5 0xb5c0a48b150b1e 0x11443ba47a19426 0xb8447380e50862)) (q (w 0xdd41b9801f00da 0x2354198895f0d12 0xe5c39887d11596 0x1e4c3eb847b0716) (w 0x109423487dd06a2 0xb5c0a884a10ab2 0x1e843e98a130292 0x7e21387170fca)))) (q (q (q (w 0x152c29b83910fa1 0x226c15e86611312 0x147414687df0e62 0x163c58f85db0a02) (w 0x109c0a887a1003e 0x284c38b87e508d2 0xa142908246803f 0x39623485dd050e)) (q (w 0x295411d813f04cd 0x2c8407282a50186 0x5440a488b511ba 0x1e86061840681cb) (w 0x1f7c146889b1151 0x2bfa58ac5dd11cf 0x9643ef8b259136 0x284c3aa87e301ca))) (q (q (w 0x14ac00f87170fca 0xda458440e582a2 0x11a400f80e5163e 0x7e50987170fca) (w 0x294a072c1731185 0x140c566471783ae 0x8ea529c7dd0fbe 0x233a566c1f70172)) (q (w 0x52412d48cf83ae 0x131c0f2425b88be 0x16b4110808b0402 0x22e437e83f3117a) (w 0xae42d588d515ba 0x17742bb828d04ea 0x140c28387e51656 0x196c36d854b0a9a)))))) (q (q (q (q (q (w 0x1f3456588b90ca6 0x1f5c3ec889b01de 0x117c0a487dd0ab2 0x284c00f87d504b6) (w 0x140c38e420181b2 0xeec10087d28443 0x110c22487df0746 0xe2c1b08369073a)) (q (w 0x284c00f87d508be 0x27d445442018fc6 0x11ec16b84248573 0x7c3ea820108be) (w 0x14ac52445ab9426 0x1f643f28b2708fa 0x15dc14689248e3b 0xd9438e8b2b0bba))) (q (q (w 0x1d5422182590656 0x11ec20585ab0776 0xb5c0a881490fb2 0x7c3ea825b08be) (w 0x52610087e31426 0x80627680510671 0x16ae12c8aa70ee9 0x111a38ec9770571)) (q (w 0x14ac38e4b338746 0x2cee1b08442966f 0x14745a0c8e70bb5 0x52459b8b1f0b1e) (w 0x7c3ea845f04b6 0x22da00fca1302a2 0x297a0a4c7d508de 0xbfc204425b8a6e)))) (q (q (q (w 0x3a44be80c1116f 0xeec50f84430682 0x7c0a4845f04b6 0x26fc2f981511426) (w 0x24ec2e6401f82a2 0x96e13286848293 0xbae03782eb06ed 0x1f724dfc71f0861)) (q (w 0x2c0c3e985290e22 0xe6c3e8846f0fb6 0x22b457d85ae9427 0x11344bb85cd0e2a) (w 0x1f9400f87e10af2 0x12fc3ec82dd08ce 0xaea59bc7db0fbe 0x14a43ee4b458cca))) (q (q (w 0xaea5a4c56108fe 0x2ac57dcb3915f6 0x2d241d487d31606 0x1c6438786650dda) (w 0x15e41eb89770b9a 0x1f943ed801f0fc2 0x113422e87d508ce 0xb741ed87e3166e)) (q (w 0x24242184b378fb2 0x1f4428183310b92 0x2d2629885370fba 0x10125a5c5310fb9) (w 0x2d241d487d315f6 0x25dc2e687190cca 0x1f8c22687e50af2 0xf6c3ef801f0fc2))))) (q (q (q (q (w 0x119c22e87d507ae 0x2bee59b87d905ba 0x2bea521ca430fa9 0xf6c59b8a430a56) (w 0x1f6416e845d07ae 0xf841ed8a2c95f7 0x2cde57d87d905ba 0x1b962188aad0dc9)) (q (w 0x1a7e28183310d3d 0x14c429b87dd0fa2 0x12cc2014b4992ee 0xea45a44b4d8fa6) (w 0x2cdc2de8b4d0fca 0xf5c23383db089a 0xb7422e87d507c2 0x2bec00f87e10fb2))) (q (q (w 0x290c5834b378fbe 0x11741ed8b3714f2 0x1f6416e83e107ae 0x2ab435e4a4395f6) (w 0xcc417384a70862 0x1f743e8847f166f 0x2d261d485290a5a 0x1f4c5a6c52d138d)) (q (w 0x1f842de84bd1692 0x1f541eb844d003e 0x290c58d87db08ba 0x1f6416e83e107b6) (w 0x1c0415d4b4995f6 0x2d245a68a7896a3 0xf6c57d8a431636 0xb7422e83e107ae)))) (q (q (q (w 0x23fc1bc4a438fb2 0x2d2633282c095f7 0x2e44be4b4d8e32 0x290c56f4b53817e) (w 0x1bec12c898c96ab 0xe8429b87db097e 0xe2c3aa87df0822 0x2d541bf87a0931b)) (q (w 0x290c23d898d0fa6 0x14dc3ed498d916a 0xe2c5aa86fb16af 0x1b6c3ef8a4308f6) (w 0x1bee3f1898d1172 0x16c24c6c2591531 0x15e422b82a30c12 0x22b44de87da8c13))) (q (q (w 0xb04293865f0a62 0x176c2eb828d035e 0x96444d86090fca 0x2d425aac7df0eea) (w 0x2d6e2ed8b59851a 0x102c1ee8b550ea9 0x290c3ec82dd0df6 0x2d5600f87e10fc6)) (q (w 0x15825aec5770ac1 0x2d6c3f24b5f9356 0x2d86304877496b7 0x2d8e3aa841104b2) (w 0xb9c388893507e1 0x14a429587dd0fb6 0x1f443aa841108f6 0x1f6a388c3a913da))))))) (q (q (q (q (q (q (w 0xb7c3d04b658a56 0x158437788ff06e6 0xf642eb87e50af2 0x2c0c198847f0746) (w 0x14ac2a787dd0fb6 0x7c3f088b50a52 0x11ec1c589ed0fa2 0x144433686d48a9f)) (q (w 0x1b562958b028a23 0x1f4c1d18a4313da 0x7c3f08a430e22 0x2da62e2897696cf) (w 0x14542b0847f0fb9 0x1f942ed85dd0aee 0x26ac15d828d16d2 0x2d9445c8acb0cb6))) (q (q (w 0x153c5b3875504b2 0x1f6416e87110fa6 0x153e00f87e11486 0xfc427589d10d31) (w 0xea419882e708fe 0x14ac3ed8a730e23 0x175c28085150fba 0x1f845218b630fca)) (q (w 0x1f4c1ee840b003e 0x1f6416e854f082e 0x9644c68b5a8a9f 0x1f8c2a78b54931b) (w 0x110c1c084028a9f 0xdf422143818762 0x14cc29b870a94e7 0xd0c224470b8af2)))) (q (q (q (w 0x175c0d780ef0a4e 0xf6438587e5151e 0xe841c087d314e6 0x7c3f088dd08f6) (w 0xe0652187d905ba 0x28ea385c5310fb5 0x15e423f87951316 0xf5459e84469317)) (q (w 0x1f6416e838114e7 0x153c3ea87e31486 0x2cf61d88b028703 0xcac5aac0ef0891) (w 0xfc434c88ff06e6 0x104417389b50746 0xe2c3aa8b3d0fa6 0x27b423d87d111ba))) (q (q (w 0xe04539852b0fb6 0x1f8c52187d905ba 0x16aa1c0c54f0faa 0x2544be45ab8e02) (w 0x111c02e840515ee 0x29ce1d887018886 0x290c4f685291549 0x1d54208898c96b7)) (q (w 0x1f6416e8b5b07b2 0x2d6e521801f0fc2 0x1bec5ad8a730fa5 0x1f8c52187d905ba) (w 0x1bee1c0854f0faa 0x16ac3f28b59151d 0x1bec1ee875504b2 0xb742a787d50702))))) (q (q (q (q (w 0x1b821c0c7e30fb2 0x1d540d6889b04b2 0x27b43ef85e508f6 0x1f445ab846f0fa2) (w 0x297a0d6c7d508de 0x6b4221837d14e6 0x14045a1454f88f6 0x26242d88aa10af2)) (q (w 0x22cc32f8661115a 0x1cc43ef82590822 0x1f4c52f89ed0eaa 0x11ec2a783d90762) (w 0x13aa0d6c7e1035a 0x15e436387e513b2 0xaec492855d0cb6 0x1f8c12c8293134a))) (q (q (w 0xcac2f2801f0fc2 0x3bc3ee87cd0eea 0x111c59f875501b2 0xf7453c8a5f0886) (w 0x6b4205841707aa 0x1f6416e801f0702 0x1f920d6c7e31486 0x143446143818af2)) (q (w 0xa54492454f8a1e 0xa8c39045ab84b2 0x108452185168dc3 0x145e0d687d905ba) (w 0x1f4c34183a916bd 0x15dc1ec89c71426 0x15443ed85bd08fe 0x1f8423d83a10a56)))) (q (q (q (w 0x1f6416e8421003e 0x2a2c1d486e88df7 0x100c23f85770fa6 0x140c3ed86dd145a) (w 0x1f7c1c5853706fe 0x1f8437d89ed08f6 0xb742108a43003e 0x1f5439881ad0fb2)) (q (w 0x1bea374c5170fba 0x176c0d7852713da 0x1ba43f285990bae 0x290c3ea85170fba) (w 0x6b43ec82dd0842 0x15462a88b1c8a2f 0x11ec57083a1154a 0x1b7422146e98842))) (q (q (w 0x1ba44f6853706fa 0x1084521851708f6 0x6b63ec82dd035a 0x166428bca9d0bad) (w 0x1ba62cc85d68dbb 0x22a237dc5770b81 0x182c2a64721852a 0x29fa4f6c2bf13b3)) (q (w 0x284e2f282a3120a 0xb8a4ecc9d90579 0x24ec35342e3813e 0x86c27b46a79596) (w 0x29ce13286a29487 0x102253fcab70861 0x290c2ee4a8b805e 0x1f645854a438bae)))))) (q (q (q (q (q (w 0x2a86173870a953b 0x1a2a55bc42d0ac1 0xf6c5334ae18cca 0x3640718ac094cf) (w 0x299e5338a429617 0xf2259fc5030b91 0x2d0e20384030132 0xde25abc3310fb9)) (q (w 0xba617483f70036 0xdca5acc5970ae1 0xd2a5adc35906aa 0xeba5b1c05906ca) (w 0x2d962b185610126 0xddc1b9804b0675 0x22de06288b68677 0x2d9e1ae835509d5))) (q (q (w 0x1b4a380c3bb0e01 0x1b430146678cce 0x2da630286c48da7 0x2dae29585290911) (w 0x2d925b6c2f50805 0x15e459f49e393c6 0x25f40a2824096df 0x2dce0d28a9c96e3)) (q (w 0x2dd614582a70319 0x2dde2ed856b050d 0x2be62d185a115f1 0x7f25bcc2ff080d) (w 0xa2c1448b7b8422 0x2dfe17b840696fb 0x8a25c0c2f705b9 0x93c1144b8383ae)))) (q (q (q (w 0x2e160eb81f50f96 0xf1a5c3c65b057d 0x28245c4c449013a 0x2e2e16b845f067e) (w 0x111c2b980d91255 0x2e3617383f09257 0x1d5412c89770575 0x2e3e31586650fc6)) (q (w 0x4b24f7c09f13dd 0x71408c4b918c72 0xe3428685469727 0xe7c1ce81ac972b) (w 0xc645a14b9788f6 0xbd45a14b9985a6 0xb4c2354b9b85a6 0x2e5c38e4b9d85a2))) (q (q (w 0x2e861d18564973f 0xafc336857d1725 0x131c262857b117a 0x1f3c3eb8ac504b2) (w 0x243c45688b90f26 0x2752562c62b0cca 0x150c15f4b938a3a 0x102c56282590e06)) (q (w 0x199448788ad0eaa 0x262452047038c56 0xd2c2244a418bce 0xf1c008809d158b) (w 0x15dc45e4ba3954a 0x102c3aa898d04b2 0x18aa4c6c7e3172e 0x26343ef899d933a))))) (q (q (q (q (w 0xaea4c6c7e30fc2 0x13c412c81711586 0x1f6c3e6847f0eaa 0x10d45cd80d901c6) (w 0x2ab436486650fa6 0x2354565862b0752 0x11343f1833112aa 0x1dd423a87d91226)) (q (w 0x2e3c4c684610faa 0x26743f1498d8fc2 0x26343ee85290fbe 0x26760fa8238931b) (w 0xaea561c2a71539 0x9644e0c8bd1382 0x1f8c5d2c62b0cca 0x2e5c3aa840b171e))) (q (q (w 0x29042808b14974f 0x1f7c5c7847b0716 0x2e943aa4b15974e 0x2e3c3f18b150816) (w 0x25541d2858a962b 0x14a431387dd0dea 0x55c4fa81c30412 0x22f42d982bf0576)) (q (w 0x1d54398841104b2 0x15642e287930fae 0x199448788ad089a 0x1f544c687e30c56) (w 0xe965c78b1508c2 0x10142ba80ad1709 0x1f7424489550746 0xa4c3e6852b0a52)))) (q (q (q (w 0x96415f82bb13ea 0x11d422687e30eaa 0x1f4c23087d50eea 0x1994487864d074a) (w 0x2e3c4c68b150c56 0x189431e8178874b 0x26360608b788c4b 0x2ad44be82f7169d)) (q (w 0xc745114ab5868e 0xcec33c87a8962b 0x2a241de8ab48677 0x19e63ec84470892) (w 0x1bee2e682430df5 0xdea55ac51d0bad 0x111c22483a30656 0x8fc10781fe86f7))) (q (q (w 0x2fc0a28b4f8482 0x101c0358910970b 0x106416e4911820a 0x16c0c44419883e) (w 0x2e3e0628b788313 0x2c6c5d2c3e11445 0x13545114ba7899e 0x2e242214ba985a6)) (q (w 0x2eae14a82ba9713 0x51a5d6c29511f9 0x12ec018815f0466 0x9742df4147880e) (w 0xa9c2ee4baf8b36 0xa942ed4bb18a36 0xcac5c44bb38b36 0x177413f84fe976b)))))))) (q (q (q (q (q (q (q (w 0x2ede19f8a890a32 0xa14144809b03f9 0x13542a387de9773 0x14c42454bbb897a) (w 0x1dd444d8932977b 0xb4c1908a22977f 0xdcc1698bb49783 0x1f4c5c582e7035a)) (q (w 0x2ea45df87de976b 0x117c0d687e50fb2 0x2e7e1d287d5173e 0x18ee2fe863b02ed) (w 0x2efe25384bd1499 0x2de40d2848b09fd 0x3bc49080ff0552 0x17742cd833f1716))) (q (q (w 0xe9428c8a890bae 0x2f0e3ea8b9f08c2 0x23543448bb50e15 0x2e7c230847b0716) (w 0x3fc33c4bb58faa 0x2f0c0d68bb511d2 0x2e7c230847b06de 0x2de429e46798faa)) (q (w 0x11245c480ff1242 0x11ec1b782d706c2 0x1f545cf8461172e 0x9942b049218cf2) (w 0x1f6c23f8b79921e 0x16f42e18577028e 0xc8418c83a31746 0x24840d68aa505a6)))) (q (q (q (w 0x11ec33c87dd090a 0x1f841b78b9f08c2 0x279a33cc7d5074a 0x1f6c2ab82e708fe) (w 0x1c74499852b0382 0x1f744878a050eea 0x2e2445083650fca 0x286c5c5845f0842)) (q (w 0x10743e987d50fb2 0x1c763f083a50cf2 0x16d414689cb0571 0x22841b285d70bba) (w 0x22e432d871d1712 0x286c210841d08be 0xe943ec87d50cf2 0x19e60f982408573))) (q (q (w 0x167a38ec25d0b81 0x134c58248a18436 0xb4c16b81ac9243 0x19cc20687549397) (w 0x279e3e787d7071e 0x279c1bb806b0209 0x8430180ad01b2 0xfc41fc84ab0112)) (q (w 0x13c29887db05ce 0x2e5457184330862 0x1a2456e8aad140a 0x22e446a890f0db6) (w 0x14a451187df097a 0xe943c987cf0fb2 0x1f841d487e51396 0xd8c584404f8572))))) (q (q (q (q (w 0x48c2cf408986c2 0x14c458389e789be 0x288c5a1831d0a52 0x109c3ec804f0fa6) (w 0x13e4e583a50572 0x2e563aa80b70f95 0x2e7e2cd85c104ba 0x146c0d684d91539)) (q (w 0x89411e4bb58a32 0x15dc2db856503ae 0x13fa11ec12f015a 0x2a7421888f30656) (w 0x8f42eb8a91089a 0x12ac1d48b9f176a 0x97c5ca423d897a 0x38c1958438972b))) (q (q (w 0x6943ba87cd09fe 0x2ed628d85dd1762 0x17542198b0b0ee9 0x2e5454e8bb5089a) (w 0x170c2bb856503ae 0x8f41d48b9f0b7a 0x2ab4502826507f2 0xb9c46a890f15ba)) (q (w 0xea429887db0916 0x13c1d287e10572 0x1b6c0e5854c847b 0x2c241c587311172) (w 0xc7429489130fbe 0x2d0c02787d9097a 0x1f4c4e582b9084e 0x2c92027c3a5047a)))) (q (q (q (w 0x1f7c1d285c30486 0x1722027c04f0a52 0x1c3c57189550ab6 0xcc43f088b91492) (w 0x1f743ef85030572 0x1f6451184cf009e 0x8f63f289cb074a 0xb7c1738b430fa5)) (q (w 0x243c5028bbf0ab7 0x109c11e87db08fe 0xae402787dd0fc2 0x229211ec9cb074a) (w 0x1f6411e891315a6 0x13443ef88b90db6 0x22961d284bd099e 0xaec146826d1581))) (q (q (w 0x10e42b280d903ae 0x90c2de85770752 0x2ab445c865b0b86 0x1f8446a890f04ca) (w 0x1f7415c8331114a 0x2c22136c3a5009e 0x51c48982df15d2 0x1a2413687d31736)) (q (w 0x121421387d911aa 0xae402787dd0662 0xe9445285c3047a 0x23043338512828f) (w 0xc4c1ad85410332 0xdcc25384eb09e2 0x2b2c3448a050d92 0x11fc2ad88d5121e)))))) (q (q (q (q (q (w 0x8f42e281470fb6 0x13c3ee83311396 0x109c1d285a50fae 0xc0a027c7e10572) (w 0xea45c641478066 0x1c2c136cac9047b 0x13c205841d0fa6 0x156e1d287e10572)) (q (w 0x1dd407084510cd1 0xfc421c80b105c2 0x2b7455682e907e6 0xcc44aa88d50d12) (w 0x1d541d4855b0fba 0x286c20e83510fa6 0x1f8415c804f0816 0x1e4c3e787d70fb2))) (q (q (w 0x2c8c2b8404f874a 0x88c18e84028573 0xba62c9871c8447 0xa122adc9950b99) (w 0x15d2333c1f50302 0x6bc2ed470b8782 0xdac1b284428e3b 0x2b062328b1e914b)) (q (w 0x2b261dd88a50831 0xa1a574c36705b9 0x23142534b0b83ea 0x10645648ac09647) (w 0x2b2607782889583 0x2b41188af30f95 0x147c2ec4b2583ae 0x2b0e10a8ac2971b)))) (q (q (q (w 0x1dd445c865b154d 0x108c2e082430fca 0x2e561d2804f003e 0x1f945ca85770d4d) (w 0x2e560fa8b0e8d4f 0x1a9c3f28ae30fa9 0x7c2118b9695c7 0xcec22c8774972f)) (q (w 0x2354520868906ba 0x1f9418587cf0fae 0x2a84272838b084e 0x2b8c38087d308f6) (w 0x1a9c2268b970fbe 0xe94027801f0846 0x1f742818a408677 0x1f7c23d838b0676))) (q (q (w 0x1f94353844d172e 0xe94027801f0846 0x16f418e87a08677 0x7c211833b0b1e) (w 0xa2a353c3a5009e 0x36407187cd09f6 0x2ab40eb84330ae2 0x1a9c3e588d515e6)) (q (w 0x88c20383a3015a 0x1dd42e08243063a 0xc8423d84610faa 0x7c211858f0b7a) (w 0x88e19d83a5009e 0x53c24186390bf9 0x12ac253829f0536 0x196c50282bb057e))))) (q (q (q (q (w 0x1f4c17388b9121e 0x15643c987d70446 0x1f6c2e08243097a 0x163c2de877509a2) (w 0xe94027801f0846 0xdbc29e84e50676 0x163c2de84d109aa 0x13c00f84230676)) (q (w 0xc8423d844d074a 0x108c19d858f0b7a 0x13e1d2804f003e 0x88e46683d51711) (w 0x27a219dc5770b7d 0x1724276857f00a2 0xe961ea88cc80a3 0x2e22241c3650bad))) (q (q (w 0x53c46146a7867a 0xb4c2cc8a2c8e03 0x159c102858c8f43 0x1b7416e48cd8ac2) (w 0x27a616b86a68dbb 0x1f5c524850300a1 0x22e4387804f0f9e 0x1f7c3ee8acb0d92)) (q (w 0x24e437482dc80a3 0x29061a98bba8dd3 0x2a8616e85191485 0x2b8e16982f11685) (w 0x17321d2c3db0749 0x18a433b4b978af2 0x7140e486048cef 0x2ed64c0823e973f)))) (q (q (q (w 0x2eee33686f70b11 0x1ed25dfc3631419 0x80451d4bc38aee 0x2f1629987dc8403) (w 0x2f1e1df80bd0809 0x10125e4c5910add 0x15dc2b94bcb877e 0x2f3e32281e2979b)) (q (w 0x11125e8c1d70ae1 0x111a5e9c4090706 0x77c4e643b98772 0x2f5e0ba84f097ab) (w 0x2d1a5ecc3d50791 0x2f6e17d84070132 0x15925eecadd0de1 0x14745214bdf8aee))) (q (q (w 0x232c3f14be185ae 0x149a5f1c5770b1e 0x2bac3e64be585ae 0x149c48a80d904fa) (w 0x15c414681af03ae 0x13c3e885d70bb6 0x2f9e244852d17c6 0xfc25f4c3a907e5)) (q (w 0x15e44654beb8752 0x2fbe2bc892497db 0x2fc617883bf0805 0x2fce218896107f1) (w 0xb942bf80b10cd1 0x2fac2b083f30046 0x10743e987550752 0x1e4c3e787d70816))))))) (q (q (q (q (q (w 0x15fc186870085cb 0x12a42a48209032e 0x294c2e48547094e 0x11ec526844d097a) (w 0xcdc19784ed05ca 0x994364893b1312 0x179c5248add140a 0x11fc46a890f1596)) (q (w 0x1e4c3e787d70fc2 0x1f6c3ec89cb1236 0x14cc3ee85030a6e 0x13c3e8852d0fbe) (w 0x11ac23d41978fca 0x7c168842305cb 0x1f644e5891b032e 0x65e3ea804f0fa2))) (q (q (w 0x15e45b78ab71491 0x1f5429687df08fe 0x2b2c49d890f04ca 0x14dc3ed81970fc6) (w 0x13c3e885330fba 0x2f0c465430d8fca 0x14b44e5840b0836 0x1f4429985370912)) (q (w 0x7c0cb87e3009e 0xb44172830d0fc2 0x246c18687e1003e 0x13c3e887d91396) (w 0x107422f8b88832f 0x2fb43f142e59436 0x272c3ec840b05ca 0x11fc524832b032e)))) (q (q (q (w 0x1f7429b87db0fc2 0x1f4429687e50a66 0x2904028430d809e 0x6b43f1830b149a) (w 0x11ec226845f16de 0x292449d8989061a 0x1f8423f8acb0bce 0x1f6c3ec89cb1236)) (q (w 0x14cc3ee85030a6e 0x13c3e8852d0fbe 0x1460cb84270fca 0x1f8c3aa84bf0d75) (w 0x14dc3ed840b0846 0x13c3e8852d0fbe 0x100a028c051003e 0x294a0cbc3bb05e2))) (q (q (w 0x14423d844d12ee 0x246c3f285330a5a 0x1f6402787d11396 0x15842bb8b4080a3) (w 0x1f743ed826508fe 0xea42998537121e 0x108c20e89130fa6 0x1443ec804f0fa2)) (q (w 0x1aee4898aa0861b 0x6b41a887030fc5 0x75c11c47018fc2 0xea412785670f96) (w 0x1c0420d87d30eaa 0x12a42d9812f0486 0x994456847f097e 0x243c3ee87db140a))))) (q (q (w 0xc343f185330a6e 0x1f8402787d10fbe 0x1f44296840b0faa 0x239c143430d809e) (w 0x36407181d70f9a 0x11fc1d484330ace 0x1f6c3e98aad04ca 0x2b8c46a890f0fba)) (q (w 0x11343ea85330a6e 0x11ec3ba87e11226 0x1f644e5891b061a 0x14b4028804f0fa2) (w 0x186c04f0fa2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(15,16309092526),(28,3122240455364105195389349438561857214248787978),(39,783696710215524414),(40,1135002772199686206),(68,136903627743435),(80,65591974179868388673896595),(85,8412683686994054316182),(114,145657470096019569166547312004427082432546),(131,80273610948643),(136,91819019944070),(137,94018043199622),(138,98416089710726),(139,124804368777350),(140,14905419600110310195234),(141,92918531571846),(142,95117554827398),(143,99515601338502),(150,194621209362531),(154,1324087979945549830),(155,1324114368224616454),(163,977398780709626007),(164,15385161086953331589180),(165,1035927981128999046),(168,133606099452078),(174,127243279689435022388150280),(187,1342104577746755594),(188,1342130966025822218),(196,837765199746654363),(197,1053944579064430763),(198,1053937981860438154),(199,1053944578930204810),(200,1053944579064422538),(203,8966104026902922125513),(214,112163609231488),(232,16107577518),(233,7969961829225159319755),(234,131953543487656),(241,11289668611578937106450),(242,282280554095039643588122443794),(243,2312442300355490579888528234397714),(253,837769598330101906),(254,1089971177462849682),(255,1089973376486105234),(256,60154260313955814260865013033078472780),(262,126034796609696959604080660),(267,1035947225132884102),(272,316950433158366405036788400176),(273,599234011523580212577161568458),(278,16644423809),(286,846785747288966696202599587919),(291,1053937981860438171),(301,3039567),(305,16644513974),(306,3449203),(310,2596433186609757704566984049025086),(312,7505387856700126030729720984199195),(336,123617277192007761833295906),(348,75264598406563314047271062),(359,14794739153262386675778),(369,1035943925054292115),(370,75264561522083467676516554),(372,1121529912375042229),(373,100949106390483070995275783),(375,12027664488512367419398),(385,977398780709625990),(390,8929206012060292071486),(412,12175256455500821782538),(413,136904768422005),(431,126941195970631135958482956),(445,7505387898412236316570225952514146),(448,1135002771730112627),(466,1058466323519676623),(469,38689094629935189986885658),(471,12470404365078758055954),(474,972895731307430035),(476,990912328840200339),(495,8486470663288824971398),(502,299616552599009877521965965362),(524,1121521666105204940),(539,15975159621799385645078),(576,194620672491619),(577,1139544860908953803),(578,16242262243),(580,15705358563),(581,16242229475),(582,1859759),(594,138551150149803),(612,13282160193960348811304),(613,13282196222757367775272),(614,13282196226605859799080),(621,1117024664621465800),(622,1117024664621465768),(623,1080992019110232232),(624,1117020816129196200),(625,1117024664621220008),(635,1117027414004367540),(644,12654889816365401161742),(648,2271899778577775247328590166507564),(649,13429788193594314162220),(651,9335151511563212128460),(657,1135039063399416012),(658,1135039063399415980),(659,1080994218401956012),(679,20771479616325677961960456857401491490),(680,9187564034979104710865),(685,38690238436154699449598008),(701,113643749955256794804297784),(708,13724918087124272185396),(709,13724936101522781667380),(710,13724936103172250435636),(718,1135043461982863540),(719,1135041812513849524),(720,1135043461982617785),(721,1135043461982617780),(725,37783396497488938868891673),(755,233105055793214),(762,14351864145614343323654),(763,3121521),(764,14499438098204019736582),(765,14647012050793696149510),(766,14315123789751604543522),(767,963869287847886934),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,1612413468148555846),(772,316950433453550337364429570077),(773,3023169),(774,3547451),(775,599215570792424406593122467862),(776,3318031),(778,3481873),(779,3547409),(780,3449113),(781,3547417),(783,3416349),(784,3547421),(785,14499591230488700059682),(786,262473513392650549699564290058),(787,14794739135668052885538),(788,14499591248083033849922),(789,237503102304318),(790,1139547611231617208),(791,3186983),(793,3285287),(795,3350823),(796,3187043),(797,247605539200120032794440384522),(800,3186995),(801,3219763),(803,3187015),(804,117659421892657),(805,3039591),(806,3449143),(807,3547447),(808,3383611),(809,3416379),(810,3039547),(811,13892731023),(812,80273610948675),(818,3547457),(819,8966176069101918019757),(820,2028448957264014187361744988487686),(821,14647165200672710262850),(822,14942313105852063088706),(823,1035908187906162790),(824,1117027414004408500),(825,15052993570294320398402),(826,1089951383434608754),(827,12064621030353373036610),(828,842273746773524627),(831,1080944184179867760),(832,3023183),(835,14020628948305098539068),(836,3514703),(838,3187027),(841,133605831188693),(843,1121529911972389045),(845,7600842269375960531078),(847,21270183513565901537836806884918157372),(848,990912328303329419),(851,73148129640483477639520461),(853,80273610948636),(854,63778437826938865701699718),(855,1116972981198831736),(858,3023207),(860,136355885244595),(861,76473708765686172980248776),(864,1053922586415644778),(867,3383659),(868,3416427),(870,2974043),(873,1012658830855501803807421095942),(874,8892303539259110441160),(876,136355885326525),(878,626472924366164552817562976456),(880,37783396497488938868645913),(881,1441220604195176496),(882,13614120515346264375370),(884,76473745632148873740386504),(885,34760417784597621097512998),(886,3383667),(893,940909693458729988909940834361),(901,1094498968963268755),(902,826976288808761382545797021775),(904,2332744531810993868252225357930575),(905,133605831123122),(907,134156726853683),(909,824256599686299783),(910,1139544862049927341),(911,2842959),(912,4722929484504274264112),(913,94905288935628472513347613),(914,896316943107276935),(915,1121530463808848081),(919,2596457950851521356267744597360702),(937,80273610948632),(953,1035941177416278159),(970,13872496542763753201752),(972,819735405792378934),(974,837749804301860922),(976,76473745650164372365574357),(978,927821796849270862),(980,14315123807345938333762),(982,981864992377716826),(984,125903880405126),(986,9003105606939157643476),(988,12654889822963007832090),(990,8412526043962317013138),(992,3505291234010257047581),(994,11806492702015236800541),(996,1135006073687965820),(1100,1094495120471548102),(1101,11677868081),(1102,196819561537603),(1103,196819561537571),(1104,1135041812513849533),(1105,136347495833649),(1106,130306826453197),(1107,3383655),(1108,576512433511170096),(1109,990912328303599755),(1110,3449209),(1111,3088705),(1112,3088753),(1113,1441214009541328913),(1114,12215238719),(1115,1040449725516931207),(1116,227057741840446),(1117,1117021357562339383),(1118,38690090862203211029659704),(1119,3088743),(1120,7302553858654636807934968194465862),(1121,2028448957264014187371642338213922),(1122,3481959),(1123,1914086473058533414),(1124,69519986937908557633470598),(1126,921139219441970303187357958226),(1127,100615380738099),(1128,139102985822317),(1129,38689795678274732618809406),(1130,235304079048766),(1131,131948912025659),(1132,12483739711),(1133,190773858123838),(1134,12483674175),(1135,1094477525801844870),(1136,118209782169742),(1137,1396182408629731366),(1138,2028466290842674116885172300431366),(1140,118211527385238),(1141,316946806196426614562297086022),(1142,316949224232551299505336025136),(1143,309521583996834513706558095408),(1144,1040450275608158358),(1145,139104596893867),(1146,38687913894181690166083610),(1147,963850593868234838),(1148,819735406127923254),(1149,3121523),(1150,1441222253529751600),(1151,3481935),(1152,1139547611097399480),(1153,3121473),(1154,1715941830933577776),(1155,3383643),(1156,3121499),(1157,1134987379708313724),(1158,1026942225773895887),(1159,230906032537662),(1160,827009236169686802115452338255),(1161,139103523545288),(1162,1139531116141191322),(1163,119861129502799),(1164,16980418746),(1165,125358554357967),(1166,981902378725531702),(1167,125908712865887),(1168,1121523315305275561),(1169,3383607),(1170,4464634531777159331896),(1171,38687913876165092633346070),(1172,11843088949288445984790),(1173,6369280803736156874078513518837819),(1174,16980418780),(1175,3449175),(1176,3383639),(1177,563001634628960285),(1178,2810191),(1179,1117010367546572857),(1180,1139536064883155144),(1181,3416445),(1182,9187573042176412975271),(1183,2810177),(1184,16980418748),(1185,133606032556210),(1186,842270997189091467),(1187,120409073827982),(1188,986407080079573139),(1189,9597706318),(1190,824241204979908742),(1191,102814740168794),(1192,96217603424395),(1193,102816082477195),(1194,316944992291134308760995618878),(1195,113811198787734),(1196,2580791),(1197,1139547611231699122),(1198,3383631),(1199,3416411),(1200,2842967),(1201,12654889823513367691290),(1202,16912859265),(1203,1135022013384884302),(1204,1139547611231748312),(1205,2941263),(1206,990912328639307915),(1207,8929260079443331440723),(1208,16911933499),(1209,9150575970139932065992),(1210,126456320278589),(1211,16912859197),(1212,138554169442365),(1213,13208413754460270542886),(1214,95667310641286),(1215,16309330130),(1216,1035923583082487942),(1217,14056963983500848717912),(1218,16711983288),(1219,842274297670189203),(1220,3481969),(1221,309521584070648513799190675530),(1222,127008090284167),(1223,8634062630277010899082),(1224,70730241067212230855090314),(1225,101716705263788),(1226,1715941830933577784),(1227,309517654766519300482801418300),(1228,3039601),(1229,15200693644016407478328),(1230,1094477526137757862),(1231,102816753819802),(1232,8633918497494601515146),(1233,316950433453554850310979813432),(1234,3505147117172510924826),(1235,119860593279071),(1236,2028404384168011861222355525255174),(1237,3416435),(1238,316950433453550335714759475250),(1239,13651153631026661179442),(1240,16643465271),(1241,936862535504150674),(1242,120960977617083),(1243,914333540640047243),(1244,10335928343),(1245,309521584070567438007828676663),(1246,113643749955255696299327544),(1247,12359741918334014865482),(1248,6490997537324055928356931486859320),(1249,11621728020403931463718),(1250,34760122461037761619271706),(1251,9187514494833246453960),(1252,986406529451647123),(1253,14295613568),(1254,38687913894180041234202646),(1255,136903694032953),(1256,3481963),(1257,139104060407989),(1258,76473708765686722736128212),(1259,94904919870141509616984090),(1260,38689795660247137822146608),(1261,139104060145781),(1262,1103514963975757970),(1263,15975159623998677336106),(1264,1139545411738575036),(1265,503637179181652529255754080857739783372866),(1266,2028463815567242959403672777801746),(1267,623995835435588178280642674888),(1268,8929215044004330725581),(1269,9298086821201158496334),(1270,38689795660247137822113840),(1271,1053958323832209555),(1272,120410550648986),(1273,113643749955250747422998553),(1274,16107552817),(1275,113643491664804369251631160),(1276,114852675792884724251983932),(1277,3023191),(1278,9298001285247925584026),(1279,118211393167510),(1280,1094495120404332698),(1281,111225898334040836727767088),(1282,3449191),(1283,1026942225773920456),(1284,129207314825421),(1285,118211594215559),(1286,1026942225639637192),(1287,936862535503896711),(1288,120406590775438),(1289,316950433158366405587282296861),(1290,125358889951436),(1291,968389382498336903),(1292,68916889258322026401718422),(1293,136904500256972),(1294,136351858458797),(1295,120410617782426),(1296,1026938926232289430),(1297,76171514204269013838266580),(1298,103916332540076),(1299,125359158419656),(1300,113643749955257344492765209),(1301,101717040849064),(1302,75264635363109006095352008),(1303,120410416046223),(1304,8043744266731232739423),(1305,8486326530506415587462),(1306,113809252499590),(1307,972895731106586831),(1308,125908712800351),(1309,13356005721448725102666),(1310,119858445148239),(1311,127008224428127),(1313,9335169527061367455956),(1314,1117012568180719711),(1315,8043708237934213775455),(1317,132506453704913),(1318,9298280542513307254996),(1319,981897980679020598),(1320,119860592631832),(1322,1094477526070509718),(1323,119861130412127),(1324,14362992726),(1325,119861129502806),(1326,125908444364895),(1327,117661570023519),(1328,129206979248223),(1329,7896134285344537362527),(1330,1094477526070542490),(1331,9335169527061367455961),(1332,990912329109119178),(1333,1053959974374162527),(1334,117661569376272),(1335,1080981572138434655),(1336,981902372282785819),(1337,3039579),(1338,11677581361),(1339,1035947775424774239),(1340,119861130149983),(1341,119861129502744),(1342,1040446426713784520),(1343,287236849347507371761057022026),(1344,1080983771698561119),(1345,134705007009964),(1346,73450324125320197769977990),(1347,13577380161132188794897),(1348,1139539913039519898),(1349,968389378673074311),(1350,1094498968963555482),(1351,139104597270716),(1352,136905573990569),(1353,118211594494102),(1354,1094498968359362743),(1355,828762948898046099),(1356,316950433453550339013697060920),(1357,316941063208429076372567580701),(1358,98967724851368),(1359,76473561182725833756418252),(1361,136903627784342),(1362,8634067138824709456076),(1363,1441220604396503069),(1364,9187573055923462799573),(1365,120409141239986),(1366,3514715),(1367,124806851911818),(1368,264948790558054204299589271594),(1369,134702725243050),(1370,1139544862318362829),(1372,15680308985535077679152),(1373,981902380739747991),(1374,1099011914909311159),(1375,134156727762995),(1376,76473745663674071132086487),(1377,9334903784443359903912),(1378,70730278001249820706291850),(1379,8966176068551893532811),(1380,120409141239978),(1381,228707009282110),(1382,133603012305043),(1383,209465555796030),(1384,38690238436163497690366014),(1385,14765719633),(1386,282281160218219458583758716934),(1387,113809789468811),(1388,9187577559523492823249),(1389,13208413754460270772294),(1390,3514711),(1391,8855428066059688181960),(1392,2744641),(1393,8929206035155875651785),(1394,8486470664938361307336),(1395,616566683599825468033232167112),(1396,1026942225304133832),(1397,38689094494810157191938074),(1398,1053937981860438159),(1399,13614273655877214765116),(1400,1950127362289369117),(1401,38689094494807957900247062),(1402,316950433269073898773391310896),(1403,118761685926023),(1404,623996742240588306150480822446),(1405,15680155844453767626766),(1406,95665632518231),(1407,576512433511137328),(1408,1040427178615595083),(1409,8486475169637500305608),(1410,1121523865061089449),(1411,75264635363109006095343816),(1412,136903963369680),(1413,1094478076094898330),(1414,950360688727310483),(1415,8486331036855090659496),(1416,15906570445),(1417,134156727500883),(1418,623997044361353740367232049351),(1419,1121529913046130869),(1420,1103484725191131290),(1421,1121530463808970968),(1422,1121523865061335251),(1423,1139547611231781084),(1424,133602676686911),(1425,1914087023150121030),(1426,458091920386165507937953890360),(1427,76171477315282266889027794),(1428,75264635340591007958499528),(1429,1139544861982884040),(1430,8855486620552901755047),(1431,616566683599825468032359530663),(1432,986403780672577675),(1433,120960977158227),(1434,1080981022584717512),(1435,17780534069267299817583672046115242063),(1436,118209178165311),(1437,990912328639324365),(1438,69521315274641193637101768),(1439,114852675792886373922201692),(1441,8929206035155875692742),(1442,1950129011556843576),(1443,1040450275608510671),(1444,1950129011422593072),(1445,15503573098),(1446,1715941830799327280),(1447,8929061901822569136274),(1448,576512433511170104),(1449,100616992120970),(1450,120960977551547),(1451,1053937976423866443),(1452,1139544311555596466),(1453,12322848430735546228806),(1454,1666466560019808338),(1455,1878064824006230098),(1456,430841823909771021008811786296),(1457,1067481768373346447),(1458,916177787583101432530488442964),(1459,1630361895557636173),(1460,13318999609771288756258),(1461,1974499),(1462,1040450275608510665),(1464,69822218392812213786263690),(1465,851279297297866920),(1466,626468389012561405766419038346),(1467,76473524199153047258488986),(1468,38689906390261073732845630),(1469,1089975025887764626),(1470,8929066404872709161106),(1471,972895730502123655),(1472,8412683688093364576391),(1473,11437787504121840328726),(1474,8929264565456209068167),(1475,1855553419382030384),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,1139544862318100653),(1479,1040450275608289415),(1480,213862662848611),(1481,626472622208528150652499165389),(1482,73450729886136926427529384),(1483,114852675792889122835365948),(1484,8929206035155875668169),(1485,8929264583050610270409),(1486,138553297944777),(1487,15089945614031377539106),(1488,1666447868389384242),(1489,599233709292125307270466224332),(1490,623997044472097264001439473880),(1491,623997044361412295409798979800),(1492,76171514204273961640591561),(1493,11806492736650054426680),(1494,1441222257891827760),(1495,1139547610493149365),(1496,1139539913106481325),(1497,1139547609687875765),(1498,69520023853914703256535174),(1499,76473229078274415552733371),(1500,8929070911221921120426),(1501,2434178864865468816033824912195636),(1502,16242270435),(1503,1026942225639629000),(1504,76171514204266814009647305),(1506,13892960362),(1507,1094493471136735379),(1508,1121529913046376658),(1509,1094493471136465043),(1510,133604757094517),(1511,14757656497436332810258),(1512,134156727894067),(1513,544759813907237043329574289551),(1514,316947408962037784519926800406),(1515,13355924648406880313355),(1516,1089990971155439762),(1517,1040450275608486035),(1518,3039575),(1519,1666466560019677234),(1520,9335169527061703000269),(1521,42041805158762262267994427325997056062),(1522,1080994218402029740),(1523,2821375060959355355268197540169270919103709246),(1524,103367400751576146292432918),(1525,103367400751576146292432966),(1527,37783396492985339241529400),(1528,8966090515553747280019),(1529,232760536037201907819716591638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc2448be30f69 0x1f44205841b0a66 0x7c02889cb009e 0x2c944ff4701861a) (w 0x17043da85710486 0x7c02889cb0b1e 0x14dc2448701061a 0x1c0e02787d10a66)) (q (w 0xe8c218832b1365 0x232e1788bf10806 0x1f4c3da8afd17c5 0x1f8c46a8aad1196) (w 0x14cc29b84890e06 0x246c380847b089a 0x1f6402787d11396 0xc3400f80510faa))) (q (q (w 0xc3602787d10a5a 0x49c0d784f7151d 0x118450d8a430a4e 0xfec51783888e03) (w 0xcf448a8b890886 0x1184299847b0e02 0x272c48d8051061a 0x14b402787d10fb2)) (q (w 0x2f9a380c04f0fa2 0x14cc20587010a6e 0x144186846108f6 0x13c3e889cb1236) (w 0x166c2e0404f8fb2 0xc362f6804e80a3 0x1c32380c5f3009d 0x175a381c331137e)))) (q (q (q (w 0x292c2cc84670aa6 0x1a2436745538fb2 0x16642a985bc9197 0x1a522a9c7d91496) (w 0x11fc2bb88e796be 0x1f6c3ee85d7047a 0x1f7c29585290a3a 0x1f4c3f083a90be6)) (q (w 0x286c20e8475003e 0x1f9402787d90846 0x13a48ac40b061a 0x1f543e88915045a) (w 0x10140618260922b 0x29fc1d183a90fa6 0x1f842ab847f02ca 0x15dc2c7859b0ba2))) (q (q (w 0x1f6c3ee85bd0662 0x14ac294890109aa 0x244c22687010fbe 0x1f9448a847b0fb2) (w 0x8b43ea87d1061a 0x183413b4701809e 0x24562f987de9203 0xc343f284790aa6)) (q (w 0x13c116804f0e02 0x154e29687de861b 0x17cc2a947018bd6 0x154a186c30d009e) (w 0x2a922a9c7e30bde 0x145416e89b387aa 0x27c1e34a2f8a3a 0xaa407784470516))))) (q (q (q (q (w 0x1f7c2ab81a9031a 0x175c2cd85b50be6 0x2e241b283410bba 0x1074210801f1716) (w 0x11843ec84231436 0x13c18685ed0fca 0x7c5178a668b6b 0x8b2517c4610fb2)) (q (w 0x2e222dac04f0b6a 0x286c20e842106c2 0x28bc2f787de9483 0xc7c00f8a410fc6) (w 0x17b43f284610b6a 0x16d6186804f0fb2 0x1084230801f0d4d 0x1f942118a1b083a))) (q (q (w 0xc3402787d90e02 0x13c2da85530b6a 0x11ec23089648aa7 0x16d62a9830d009e) (w 0x13a380c965009d 0x2b643744915922a 0x292c1ce839f0b32 0xc343ec8701122a)) (q (w 0x13c11685b50aa6 0x8b61ee859e809f 0x8e411f80b903fd 0x154e2f18af4861b) (w 0x4422dac0e30865 0xa22374c0310132 0xe0c22547018306 0x1ff21c1c3bd0812)))) (q (q (q (w 0x614145491584b2 0x28be0e587f892cb 0x44a520cb490d15 0xa8c3ff4a4980b6) (w 0x2a8614c85ce94a7 0x2ade26284c70a9d 0xa2a57ac50d0a95 0x182c5014afd830e)) (q (w 0xaec10385cc8c17 0x94415d4b25853a 0x3bc2254b41851e 0xa24108828a9693) (w 0x54009879896bf 0x294c3bb4b6f8fe6 0x3c5b74bc388d2 0xf741ea856e96df))) (q (q (w 0x2f9e1ea83c497c7 0x258e5f583a912c5 0x88a0f2c09303c9 0xf6c50342238686) (w 0x112404e84428687 0x2aee1ea8aba940f 0x8f25f6c9311335 0x8f2284c2e70a12)) (q (w 0x1e623dcc3a90f72 0x2dba5f8c0eb01ce 0x22fc2554b6f8fe6 0x96425f88bf8b66) (w 0x7bc2c9857097eb 0xa2404d828497ef 0x10de056843697f3 0x111a5fdc16b0085)))))) (q (q (q (q (q (w 0x2e942de49399272 0x288c4f38a2c974b 0x2ff6325856093cf 0x101a5ffc21303f9) (w 0x158a374c4030dd2 0xf6c223464b8c96 0x2ec50843db85ba 0x178412589cc9803)) (q (w 0x84415749cd8bca 0x2732602c1a91807 0x8d41454c078526 0x249e12589269813) (w 0x101a605c929057d 0x25c08a4c0d97b2 0x11241eb8ae8981f 0x84c0fd4ae98896))) (q (q (w 0xaea608c5750ade 0xa4c12589299252 0xf7a609c5e50bc2 0xeec2ba4c15877a) (w 0x15bc1098574982f 0x7ec2ba4c198776 0x2df260dc3bb1832 0x17844934c1d8306)) (q (w 0xc6c1ed49278bca 0x307e2048405143e 0x2eb21edca1f07b5 0x24a2305c1cb0c16) (w 0x24a62f285e11362 0x23f2605c24b1815 0xf542034c218526 0x2732611c2fd142e)))) (q (q (q (w 0x270c13a4c2583be 0x309e1c2844a9387 0x30a63af80bb0ea5 0x159a615c2f505b9) (w 0x7fc11d4c2d8746 0x2d3c4c0812302be 0xa8c48289f8985f 0x30c623f8560920b)) (q (w 0x152232ac6550ac9 0x170425e857715de 0x19dc1774aef8b86 0x26ac2b246778586) (w 0x30d60ef82269867 0x183a61bc53710c9 0xc742034c398496 0x1b2435b4c3b864a))) (q (q (w 0x122261ec4ad09e2 0x8541304c3f896a 0x2282620c5c11522 0xbc10b4c438baa) (w 0x2d3a10bc409080a 0xf6a622cc2f005a 0x311e204840505ea 0x159a26dcc3b09b5)) (q (w 0x2640824c499356 0x163c2b74c4b81d2 0x2fc05c88f6989b 0x2dd65ba8286989f) (w 0x31461e383d70891 0x440634c539662 0x313c0824c558016 0x8e405f8c0e98af))))) (q (q (q (q (w 0xa5c1394c59847e 0x302a14bc2b503b2 0xad62f285e1016e 0x28c262dc5210bb9) (w 0x2182518c0bf0172 0x301a62ec85d0af2 0x17844f94c5f83be 0x318618e830693e7)) (q (w 0xc1a631c5030b95 0x22bc4fb4c658636 0x178412c8411057e 0x14ec53c4c678bca) (w 0x26a2635ca5718d3 0x3ea030c06100ca 0x158a032c0dd0146 0x163c55e49a988fe))) (q (q (w 0x31be173837698db 0x1122638c3910a99 0x31d619f8c7388be 0x14c4211853502a1) (w 0x31de2f9889082a3 0x15c45488a2b0b81 0xde20a8c1511457 0x31e641c887d05ce)) (q (w 0x277e14a89df0c55 0x31ee3e58a950fc1 0x31f60bb86010c7d 0x202c009800f0f39) (w 0x3206077828a98ff 0x52e0df85390295 0x31fa38fc71f06e9 0x60c0894c83802a)))) (q (q (q (w 0x321e0758288990b 0x322621e83d70791 0xa8c22b8b4d13f1 0x15c438985a0969b) (w 0x323607381049917 0x112a647c09b0481 0x14e445a4c91813e 0x325610a82849927)) (q (w 0x2ee264bc8c70d49 0xf5c1e24c99854e 0x27864f084f69937 0x175a64ec077037d) (w 0x6044f7471d8e3a 0x14d44074c9f8516 0x328e03b81049943 0x1212652c5390cdd))) (q (q (w 0xa2a653c4bb0a62 0x32ae04f8ca98376 0x6fa64ac20f1929 0x1672656c16502be) (w 0x14bc408459d93c2 0x32be20e826693c3 0x9040a1853b0609 0x1024202831b0136)) (q (w 0x32c6061894d013a 0x90465884b91465 0x253404e84090136 0x50c03e44b98186) (w 0x15c2659c2171963 0x32de10c8cb5891a 0x113423d4cb9995e 0x2c244b4846a9977))))))) (q (q (q (q (q (q (w 0x32f465b8266997b 0xb4c18c8c3b0792 0x44203830505a2 0x23740a183df02be) (w 0x12e407680c3045e 0xf5465c83c8996f 0x3b400883df196e 0x50c0af80c30972)) (q (w 0x237429d822f11ba 0x32e629d83de996f 0x6ac2ec8b4d102d 0x31fc40788110352) (w 0x15ac1588779100e 0x14bc29d81c107be 0x32b429a81bf0a72 0x9045a7820f11ba))) (q (q (w 0x15402d80ed196e 0x90c2f184b90022 0x6f412040558186 0x253403d8217013e) (w 0x15447080c300e6 0x231425540558a72 0x15446e44ab8d4a 0x504107824080ab)) (q (w 0x63a25cc8dd04ce 0x237403b81bf0a6a 0x2c090816502be 0x32de20d801e98ff) (w 0x15463f80c30971 0xdc20f8bfa8973 0x16e42b74c7f880e 0xeec07a4cbf880a)))) (q (q (q (w 0x2d3c082848d197e 0x12e446e814100ee 0x30c02a800b001a 0x12e629c8cb880ab) (w 0xdca65cc0b30071 0x32b40a54cbf8662 0x15602a88d89983 0x330e03b8073002d)) (q (w 0x98410782150505 0x5c0c18cc5995a 0x15406080c301fe 0xd46064cc79986) (w 0xacc3994cc99416 0xbdc57383c89997 0x1d046578c7f080a 0x32b429c852f04ce))) (q (q (w 0x2954120820f0502 0x3bc665894d0282 0x330c663810501d6 0x6dc1454ae780aa) (w 0x101263fc1f30482 0x31fc66540a18142 0x2b9c07380bb020a 0x3046514ae780aa)) (q (w 0xef44c88c0098ff 0x60c0778c7f0226 0x6ec0824991830a 0x60c63f81130176) (w 0xacc3fb4c0180aa 0xb7c57d86a4998f 0x30c4a64afb8862 0x25341598bf0999b))))) (q (q (q (q (w 0x23fc1b94ccf81ce 0x1fe421c83910d4a 0x14bc1d182df0662 0x14ec20284070fd6) (w 0x98c66387ef083a 0x26440c28ae70bca 0x504120499180aa 0x2b9c159899095cf)) (q (w 0x3fc06c8183199e 0x264602a8c010502 0x101c01b832717f5 0x1dc15988f8864f) (w 0x1cc4708cc491f3 0x32541304c0181d6 0x1544c888f9195a 0x137c58e83c8998b))) (q (q (w 0x14e429782f7080a 0x7d41938caf04ce 0x50464a8cad01de 0x253403b8c7f15ce) (w 0x26446008cc50186 0x4041444b1d80aa 0x346598678998b 0x32cc20e82629967)) (q (w 0x1ec4c88c01080a 0x2ec02a80e7020a 0x27c1454c01963a 0x2c740738c011967) (w 0x101a4c8c0551322 0x39c4a68035083a 0x3254145826701d6 0x30c02a815f045e)))) (q (q (q (w 0x11ea58ec991116a 0x253403a830514fa 0xf541eb8407005e 0x29541e482d305ae) (w 0x15413e81050cf2 0x264445a80c30482 0x11245b189d49803 0xabc23085370a62)) (q (w 0x2d8e1338121024a 0x101c15384b31499 0x2d8c12f841d153a 0x90413e820f14aa) (w 0xc743b94b63916a 0x101c1538a4d070e 0x295412f841d153a 0x1dce45a8241041e))) (q (q (w 0x275450c83651429 0x49415784610892 0x2d8c3b982670242 0x90413e820f14aa) (w 0x41460083b1116a 0x154061824104fa 0xde23b9c991116a 0xb04580865b12ba)) (q (w 0x27d43ee87d50fa2 0x14ac29885e50bc6 0x16403a8b31060a 0xb7c18d802f129a) (w 0x1ac3b984050812 0x90c146827d020a 0x30c12080550cf2 0x33143b9c991116a)))))) (q (q (q (q (q (w 0xf22580c055163a 0x19e407785e31396 0x2d8e45a80c314aa 0x1f943ea8b610fc1) (w 0x19c42ed85e30fc6 0x10144e3840b08ea 0xbf417b82ff16c6 0x3ac077894d064e)) (q (w 0x29541218b0111c2 0x90410780550cf2 0x1dcc4c888b50186 0xbc4a64327963a) (w 0x282c120477380ae 0x23840758281129a 0x2c0606184090ee6 0x2c0407381f30141))) (q (q (w 0x267c54e40a18186 0x57c45a81f3193e 0x28406180e70cf2 0x1544c888b5064e) (w 0x63463a8a149603 0x83c6578121024a 0xf5452a82410792 0x1dcc4a68407005a)) (q (w 0x284061810500ae 0x1544c888b5064e 0x13ec2b847739602 0x99c0938219031a) (w 0x2a740c08488963b 0xf2458e825d0572 0x57c01a840707aa 0xa044a68241028a)))) (q (q (q (w 0x2c043b980eb01de 0x22d406183270142 0x41202ac99100aa 0x7f414340a1805e) (w 0xc9e607869a8573 0x14f2050c0c10141 0x26fc1bc469b8976 0x267c15c47738bca)) (q (w 0x26464f5883a8573 0x1d224dfc579110d 0x17624f5c74d0af2 0x11fc3fa4b018b1e) (w 0x2d8629b8488963b 0x1fd25b1c36b0a4d 0xacc5b74c018566 0x33161598776993f))) (q (q (w 0x1fba589c5771625 0xacc3ff4ccf8566 0x17645b185da99a3 0x334e29787f896c7) (w 0x16fc2e083251659 0xf741698b2e965b 0x1522597cb2d0b3e 0x24d41b94cd5897e)) (q (w 0x13542ab4cd787e2 0x336e48985dc99b3 0x13862ab852b09c1 0x10d266eca4b08f5) (w 0xf6451b4cdf8662 0x2ff65fe84a699c3 0xf245a1800d0609 0x17ac28188d299c7))))) (q (q (q (q (w 0x339648986dc91a7 0x16ec0b6832509c5 0x16ee32085fc89c7 0xb72320c44d0bb9) (w 0xec4614ce789a2 0x49c156403d807a 0x231c2f342ab8556 0xea45f942ad88fe)) (q (w 0x20542088758918f 0x1ff4208875699d3 0x2fc0a0803699d7 0x44462c4ced80ee) (w 0x33c604f81fe99df 0x154a679c2130ad6 0xb4c59a4cf58a06 0x2e94511847b166b))) (q (q (w 0x3a4076811099ef 0x33ee109823899f3 0x111247dc8fb0b95 0x2c0a67ec45f0682) (w 0x159a67fc403063a 0x34061d48be917ba 0x238407580e71299 0xc742e14d038186)) (q (w 0x2e44c34d058806 0x4440758104930f 0x39c0884c8d991a 0xacc3f54d0781d6) (w 0x11fc64b84389a13 0x342264bc5e50662 0x60c6074d098a76 0x1fb2685c2870512)))) (q (q (q (w 0x106c1a14d0d8566 0xdbc2388a4f0fda 0xf8c6354d0f8fe6 0x2aee1fe8aba98d7) (w 0x3222621c3e11885 0x30c6274c89813a 0x2eb62f68bac989f 0x1ef2501c5eb1405)) (q (w 0x17a45cb47bd802a 0x27e62f589f8972f 0x22d25f4c46d17d1 0x31457348f991f2) (w 0x1c36237870c95cf 0x8f25ccc31f1731 0xb545d4423d88de 0x2d061588b409753))) (q (q (w 0x341262bc8e118ad 0x25fc5934d05883e 0x18262f48608964f 0x2e123d0c2db0f41) (w 0x125c5dd4b85801a 0x9b6237826c9777 0x31f2305c5f30c15 0x26145964c7d8216)) (q (w 0x2a662f48a98965b 0x156a509c5eb1425 0x12542a7455b8bda 0x1ee623787b88a9f) (w 0x2ada5f9c46d17e5 0x17b45924ab78926 0x2bd62f58af4964b 0x302a390c2b10e41)))))))) (q (q (q (q (q (q (q (w 0xac44ef4c0b8566 0x2fd62f88bf493bf 0x335a5a6c5f31699 0x10841724cd788e2) (w 0x2cde2388b3685cb 0x2bba397c5e90e5d 0x11b45f54aef8bd6 0x107e20f8ae297d7)) (q (w 0x3072232c465176d 0x11bc4aa4bb78022 0x258e236896292ab 0x1c0a284c4710a11) (w 0x17b4390470388e2 0x277e2f689de8e43 0x231a5a6c1cb1699 0x11c438848c788da))) (q (q (w 0x307620e8cbc8e23 0xd3265ec2931151 0x320a1a6c05d087e 0x168c2b84c839016) (w 0xac5454d118e26 0x344e0a08b4e9517 0x205c68ac2a30ab5 0x26e603589b89a2f)) (q (w 0x230a68cc47f0951 0x2a5a68dc5070a0a 0x14bc46e4a978172 0x347e19885089a3b) (w 0x220a690c09b03fd 0x8ea691c83f05ce 0xc142034d258422 0x34a6015823e9a4f)))) (q (q (q (w 0x2cb2695c93b13f1 0x7dc1204d2d8286 0x84c6904d2f8172 0x2f12690c1050476) (w 0x34b411f4bc588fe 0x34ce03b867e9a63 0xb9c25f8bed07ed 0x225a5f6c5e50bc6)) (q (w 0x2b7a69ac883097e 0x2b7e16982d707ae 0x132a69bc6310269 0x13dc2ec44cb96d2) (w 0x34e625b857096d3 0x34ee62c81410221 0x34f62df82130475 0x34fe43f84bf1125))) (q (q (w 0x350643d84bf1111 0x3c00980150d5d 0x323c0824d4390ea 0x2e40da81b3191f) (w 0x351629d883c836b 0x351e426857910a1 0x8ea6a4c33109e1 0x2541434d4b80aa)) (q (w 0x353e0fa8c8a9a9b 0x2e326a8c3a90ac1 0x19da5c6c51f0b3a 0x15e443c46778826) (w 0x6c26a9c87510e2 0xa12291c52300d2 0x45a6aac1bf045e 0x12640078013002a))))) (q (q (q (q (w 0x35660f487bc9aaf 0x167a6adc0150221 0xe4441d4d5d87b2 0x15e44464d5f8e92) (w 0x286c23d4d619122 0x14e42444d63867a 0x33ae67587ec9acb 0x16ba6b3c3e113cd)) (q (w 0x32441434d69897e 0x29c0304c9181e2 0x3f607e80fb0146 0x2bda6b5c3bb0add) (w 0xd1c5984d6d8776 0x27e42fb8a029663 0x35be4c48a028bef 0xa125decbbd09fd))) (q (q (w 0xc411d4d7183ea 0x8ea6b9c1f5133a 0x35d6018813d1ab2 0x28322cec59d0bb1) (w 0x283620284090636 0x2d8c2ce8be509ed 0x158a6bbc21917cb 0xb469449999332)) (q (w 0xc8418f85c29a53 0x35ee17983889af3 0x167a6becbdd0ac9 0x12a26bfc1f503d2) (w 0x254145464b8c96 0x2f940d5859c9b03 0x34de3118d369b07 0x8ea6c2c3a9166d)))) (q (q (q (w 0x50c11c4d87817a 0x362e4988be89b13 0x8ec11f813f1ab1 0x10cc58985cc9b1b) (w 0x22e4556870f1627 0x8b42e14d8f91aa 0x77c1144d918b7e 0x23ee47d85629b27)) (q (w 0x365612e825f1aad 0x8b42cf83d915ed 0x365e15282868b3f 0x280258ccb191579) (w 0x1d526ccc05b00be 0x72c4ec4d9b8a76 0x27662f285e10546 0x367615189b10ab5))) (q (q (w 0x1d4c08280730ea9 0x117416e82f70802 0xef421e876308be 0x1d74238875f14a2) (w 0x15e46ce4d9f9b36 0x27626d0c5e50eda 0x12f43b48da38722 0x1ca46d08a231752)) (q (w 0x367c20380c30eae 0xb743a783bb0ed6 0x2854230876f08ba 0x1d7c3b18a5108be) (w 0x11346cd875d08e2 0x15dc1218d149b3f 0x1d526d0c5bd0b86 0x15e43b58d6b091a)))))) (q (q (q (q (q (w 0x1db42f28d9d0aee 0xc7406187571b42 0x1dbc6cf8403080a 0x1d7c3a782dd142a) (w 0x11c422e845f08c2 0x17946cd875d14a2 0x30a26cdc44d0ec6 0x1d4a614c3e30182)) (q (w 0x1d4a6cec0b9017e 0x3c3b18013002a 0x195413c4d9f8ec6 0x112422180d90746) (w 0x3c08942798562 0x3c3d24655802a 0x368641980150026 0x36126d2c8dd009d))) (q (q (w 0x12f419d4d8588fe 0x369e2c785be8677 0x20344038d1f1009 0x369268fc80f1026) (w 0x77c4074da98a5e 0x30d61588c349b57 0x19ba6d6c013002d 0x21940098015001e)) (q (w 0x307e1dd8c1e9b5f 0x36c618e83251131 0x36ce18c831f1131 0x25c08a834519fd) (w 0x35b444c85730962 0xb745df83e10d26 0x287c60f8a011b62 0x179a1f0c3bb088e)))) (q (q (q (w 0x2baa258c2b10bd6 0x15dc38b4a018562 0x28142d788e30952 0x2d6238bc8ad0c9a) (w 0x2e469d48e383de 0x127c24d85bc95d7 0xb9c198887a977f 0x223a6d8c37706ea)) (q (w 0x2bfa6dac5f30be2 0x14d40c44aff849a 0x15ca0c4c4ff08ca 0x261c69d446583ea) (w 0x123427d818c9b6f 0x28760938a1c89f7 0x1be214ec29d0541 0x81c2c482a1973e))) (q (q (w 0x36ee2ac830c9b73 0xb3a09bc021026d 0xf2c4f24dbd871e 0x16ec0f143cb8852) (w 0x16ee4e884ec8853 0x16fa4f1c6ed13c5 0x16ec25849e5899e 0x240431545bb8a06)) (q (w 0x36fe297884a9203 0x9d405680d912ad 0xac449186511b26 0x3640824dc183be) (w 0x37160e58c709b87 0x24ec425857718c5 0xaec32e852f196a 0x201414a85ed0562))))) (q (q (q (q (w 0x1d7a631c5351092 0x1fb46318dc78496 0x15d438983c498c7 0x263c23f8c2c9b93) (w 0x1cc29a8c2d9092 0x295c05680d9020a 0x22e46e08d9304ea 0x196c49186510dda)) (q (w 0xa542f682b10576 0x211c3f6884d03be 0x14e440287ed1b8e 0x139c21a4c6398c6) (w 0x257c58944e78b9e 0x117c3534b139276 0x6640bc46a785ae 0x263c22684e50b9e))) (q (q (w 0x1cc47b809f088e 0x4144ab863d00ee 0x8a401080ad0bf6 0x1dfc53880db044e) (w 0x75c15887a71036 0x9d4139804d01b2 0x197449186511276 0x1d7c12582bb0cb6)) (q (w 0x318c0eb87ed0562 0x8640282950bda 0x152206dc539108d 0x5e625f85af11a2) (w 0x36fa2fdc2b11171 0x246c23d463d8be6 0xf361e6858c91a3 0x36a2c6c62f0bf9)))) (q (q (q (w 0x84c2ed40db88fe 0x6bc5124c638422 0x2e862bb8ba0944b 0x32d26e5ca8f088e) (w 0xac44eb4dcd8b1e 0x373e0e58cbc93af 0x289458f4dd18562 0x72c0bc884f1b9a)) (q (w 0x211c297884b0e76 0x22b401088510a72 0xaec33089890cbe 0xac43f6875f0496) (w 0x5e6402877f0526 0x14e429a8c2d108d 0x364538810500e6 0x37046c989d7015a))) (q (q (w 0x1bb40bc884d03be 0xaec32d89230ca2 0x1fb4158875f0496 0x5e6402877f0526) (w 0x16bc25f8cdd1095 0xaec205865f115a 0x163c4278937124a 0x176c42385770b2a)) (q (w 0x214415888450a72 0x20143bf82930042 0x3646e5493782f2 0x22e46e089d714ae) (w 0xaec32d86510dda 0x21346e381df0562 0x21443f68179126e 0x20143bf82930042))))))) (q (q (q (q (q (q (w 0x24de2c785da82f3 0x373a0bcc63d02f1 0x14bc29d884b14ae 0xac43bf84610e76) (w 0x5e40108851100a 0x196c32889d68043 0x8631e802082f3 0x12a425683110999)) (q (w 0x270e15889c28c7b 0x159a010c0210fa5 0x7ea1e6c563079a 0xa4c3bf41fb813e) (w 0x29c6645823a944b 0x30b612e825f0bfd 0x2cba645c52f0fa5 0x17626e0cb2d0426))) (q (q (w 0x159a6e5c219042a 0xc942e04dcd88fe 0x2ebe5d7859b09be 0x162a6e7c1ed16b1) (w 0x374e2d785b307a2 0x13c2289c3570a25 0x375623f8acb0d92 0x8e26ebc4bd1b4d)) (q (w 0x23da6ecc211042a 0x3a40768c4f1a26 0x7dc3854ddb8042 0x377609c830c8e17) (w 0x1cea6efc3d91549 0xe4439d4de18396 0x14d441688491406 0x19844c487d30a76)))) (q (q (q (w 0x322c4258de1175a 0x1dfa6f1c80510a2 0x14bc42585f3197a 0x378440287d30562) (w 0x37963e9852f1096 0x15226f0cde11095 0x371439d4dd79bae 0x199451282bc9bcf)) (q (w 0x20b425f8de70dce 0xac429c853b108e 0x322c42587d30bc2 0xdea6f4c8051bca) (w 0x36e4268ddb01b6 0x163c6d3871d1859 0x14d406d884886f7 0x379c25e837b0fa6))) (q (q (w 0x198436386ed1312 0x20b451288fd0cb6 0x11846f4884f14b2 0x2014645884b14b6) (w 0x37942f08de30042 0x3784297864881b7 0x198206dcde501b6 0x15e43c8437b9ade)) (q (w 0x22d40274a258f1a 0x30b60d482ae94b7 0x129614384a50515 0x322e16182c707f1) (w 0x1df26b7c1c7057d 0x15dc0a44ddb8546 0x310c2e041499596 0x26c448a87569bc3))))) (q (q (q (q (w 0x19560098654922b 0x1cca6f1c58f0f69 0x1f6a6f2c74b049a 0x1f543e887e1047a) (w 0x1e2c15188909bcf 0x20744aa88249bd3 0x90c2e14deb858e 0x37be0eb8a009bdb)) (q (w 0x37c624b84930b59 0x3722267c4cf0b85 0x35646cb4df3822e 0x546d64df58026) (w 0x16642e04dad801e 0x37e6149872a9bef 0x17026fdc3131775 0x77c5004dfd9afe))) (q (q (w 0x380617384ac9bff 0x380e41b85031071 0x1fac702c24d1079 0x2dbc1268d429c0f) (w 0x3c00a867e9a87 0x20744614e098026 0x230a705c8530f56 0x38363dd886b104e)) (q (w 0x1baa707c3630bb9 0x28ea375c2e708fe 0x24242e44e119196 0x20446b488149c27) (w 0xd1c08d4e15901a 0x38264368e089c2f 0x14270cc2e710f9 0x1d046d6405184ba)))) (q (q (q (w 0x386e701883e9b5b 0x387641f8e030b9d 0xf7a70fc7bd12b5 0x388611f8409006a) (w 0x22325f1cbe3164d 0x2532711c8911532 0x30ba712cb4f028a 0x389e1718b4f006a)) (q (w 0x356a711ce23111d 0x266a6adc013001e 0x2aec2b7499b9172 0x2cb2714c58f0c5a) (w 0x12fc4cd4e2b8b1e 0x13dc2908dde9c5b 0xc0a6efc5db0bba 0xc321ffc03307fe))) (q (q (w 0x26a2186c985165e 0x38be44688851ac2 0x33ba4dfc503137d 0x27e442d4e31868a) (w 0x33bc0a28c589c67 0x3b44bf8c1e9c6b 0x15b425d4e378776 0x38ee02c807c9c73)) (q (w 0x2e147128bdb0d59 0xd32356c0c3080a 0x30c6a5434d86c6 0x2f6e68488b4970b) (w 0x9d21f0c49b07c1 0xac413b42758562 0x9ce158827284ef 0x31ba391c2b10e45)))))) (q (q (q (q (q (w 0x11bc65f4c6f88e2 0x34262f98dc4997f 0x353269ec25d1a79 0x7a458c4d4b812e) (w 0x33562f78cd49633 0x2f0254fc467153d 0x8546924bc185aa 0x132e24984ca9a4b)) (q (w 0x2b7a5c6c1271719 0x42c31d4adf87aa 0x144624a85108c77 0x36c21e5c2c70795) (w 0xacc57f4d4d88da 0x2406158890095ff 0x32f2597c985165d 0x26146e04cbd8562))) (q (q (w 0x24ae158892a9b63 0x337a6c9c2b11b25 0x165454f4cdf88de 0x2a7e18f8bc08b2b) (w 0x2bfa236c46d1a01 0x17ac1104aff8be2 0x62628c81888443 0x44a5e0c05918a5)) (q (w 0x21f2680c0bf0172 0x2b126e0c88f1c5e 0x263c1e383d705ae 0x212c6b08a28958b) (w 0x340a6e2c769111e 0x30c08080ef1992 0x2a2c0178c0c9993 0x8ec6788e209517)))) (q (q (q (w 0x33c60088bc0981b 0x11b2712c46108f5 0x14cc1a44e2f88fe 0x33a44024e3d977a) (w 0x38fe0718790900b 0x390640384570ef1 0x390e4cd8a991a69 0x2fa4722c2e710ad)) (q (w 0x140c66a4e4787ee 0x392e1c88c6e9c93 0x1d9a726cc8b1035 0x215a727c8490822) (w 0x1e52728c78701c6 0x452729ccd51162 0x245e74e5583e6 0x2f3e20887688013))) (q (q (w 0x266e4cd8e431a7d 0x390e42384110ec9 0x13a72bc5351b49 0x266c7114e598a5e) (w 0x388e1ca866c9337 0x2142d780d10b59 0x1b9c36f8617115a 0x340a068c39118e2)) (q (w 0x8fc69d814100e6 0x30c5c2805503e6 0x15e423f88fa8b5b 0xf4c2c088c291f7) (w 0xa6455085cb16ce 0x388e1c98e229cb7 0x2c0a72ec3bb088d 0x397e1dd8a09142a))))) (q (q (q (q (w 0x36926eec1231bb9 0xeec2214e618a72 0x138c71c82409cc7 0x2db65b682dc9c73) (w 0x832732c457105d 0x11842214e67814e 0x39ae0f98d869cd3 0x11224a4c0bd1291)) (q (w 0x2aca736c34501da 0x353c688899d0372 0x6e60fa848d196a 0x39be0fa88c914a9) (w 0x39c61a383450a79 0x39ce0f980bd1465 0x39d63db88250a9d 0x39de120809f169d))) (q (q (w 0x23260f988c90cf1 0x2af46e485d50891 0xa1c145848900be 0xa9c6fa4e79958e) (w 0x7d473c4e7b8512 0x39ec0bf8df49cf3 0x39e60088e789beb 0xa2414381f30225)) (q (w 0x39f60fa8dc89cf7 0x253273fc0e70d55 0x374a740c0e9189e 0xaec15f82090542) (w 0x8fc2ac82430b5e 0x2b6c0978491169e 0x22b425f889f12f6 0x1b6c36f8665114e)))) (q (q (q (w 0x44c14542098dce 0x1cc47042a1822a 0x3a0e05c89568dbf 0x3a1607380eb0d5d) (w 0x349a743c2e71075 0x349e1e482d307aa 0x21fa6e6c3a91b99 0x3a1e5f483f71d0e)) (q (w 0x35ba693cd2707bd 0x196c4e0425784ae 0x4462949c19172 0x35be5648e7b00be) (w 0x314a380c7011cf5 0x2dd2744c011068e 0x27c5864b75822a 0x3a2e2978a32961b))) (q (q (w 0x3a061f180ed1d01 0x15d2746c2150551 0x3522747c09b013a 0x15c4704e9188fe) (w 0x2e3a749cd6f1592 0x14dc52b4e95883a 0x26944014e979d2a 0x75c74cc4710efa)) (q (w 0x3a6e121824101b6 0x3bc29b8e35017e 0x2c0a28e951d2e 0x170274ac0d9001a) (w 0xaac2914e979a42 0x1b741cc847a8a47 0x974007852308c2 0x14cc0c88a1b1d2e))))))))) (q (q (q (q (q (q (q (q (w 0x345a7813d0016 0x14ec05f807903a2 0x14ec29686a70fb2 0x110448d8a0e8323) (w 0x12242ba82410e26 0x23d2291ce950a66 0x24da47ac5e50bc2 0x23d4146897108c2)) (q (w 0x35c04080f89d2f 0x2eec121840b0416 0x12f426085bf0b7a 0x280c1ac83d30aee) (w 0x26244fc85cb0a92 0x198430f893b0c32 0x140c15e865d0cbe 0x16942f285e10546))) (q (q (w 0x1c7415485da8103 0x82e2c7846101af 0x12242b8849f0a45 0x205a291ce950a66) (w 0x1de43ac87350102 0x2044400880d101e 0x82c29181d71d2e 0x156458b852d14ea)) (q (w 0x2fc29984890322 0x14ec1b78e9501b2 0x200a0c8ca5f0103 0x36c0e584711d2e) (w 0x90429781d714de 0x6445368141169e 0x3640068081017e 0x2c4466d408181de)))) (q (q (q (w 0x64666e82dd13ce 0x902291c00d169d 0x2efc0c8852304fa 0x10f41d8803505ee) (w 0x10742028d6d080e 0x20674a8081018a 0x11ec489834d1af5 0x283a291c7a11236)) (q (w 0x8ec12085b90906 0x14846ba8c588907 0x9f42ed85dd0b72 0x11e423a8a1b0906) (w 0x2a0450988510a46 0x3a5429d852d0c92 0x21243bf8841123e 0x28c403c80db0a66))) (q (q (w 0x2046358a570016 0x3400580f48907 0xf643938b0681eb 0x295464483c91612) (w 0x2efc01a82f701ea 0x31420e8405080e 0x3474a80810906 0x1dc03c8a5e8103)) (q (w 0x120e04080bf020a 0x1122290c33d1435 0x2c56245239ac6 0x2246394649801a) (w 0x2efc1d882f705ba 0x31420e8405080e 0x315a393c0810906 0x31420e8407005e))))) (q (q (q (q (w 0x2043938c6b0906 0x319c3ae40818016 0x20d453781cb0907 0x14bc52f472788e2) (w 0x11c441e87271463 0x1c9e536808101b6 0x38d2583ce9901b5 0x36439381451d36)) (q (w 0x1c9e05f800d0016 0x31ce082807714bd 0xf1a393c0bf0e4e 0x3bc6394cdd95be) (w 0x2212393c0bf0e4e 0x222443d876718ce 0x27d463387de98e7 0x1f8c3ed87550a5a))) (q (q (w 0x41407780db0102 0x14dc05f872700f2 0x1dba393c7270a76 0x2ff26b1c89718ce) (w 0x35ca1f2c3e507d2 0x28741544d4f9a9e 0x168c45285dd18b2 0x105c20d8a150686)) (q (w 0x35ac54a897f1416 0x2c1dd8d6d1832 0x6b260cc7270102 0xec45c04d7b8bc2) (w 0x3a5650a8af7080e 0x238423c84410711 0xbf450b8079080e 0x238217ec727018a)))) (q (q (q (w 0x50403b8b4f01de 0x14f4220c0c5001a 0x122460c872705fa 0x3a5e1518bee85fb) (w 0x23ea74cc2671819 0x1dac3b3876f12e2 0x1e3247dc5e10eb2 0x1e4274dc813134a)) (q (w 0x3a6c4d68817134a 0x23ec3b249ad8bc2 0x2fba47dc9ad04b2 0x3a6e3f087e512ee) (w 0x23ec0eb823b0486 0x13845f085010fc6 0x49c09581cf1d2a 0x11e4205841b1d32))) (q (q (w 0xe8c20380d9087a 0x4f4505803511c2 0x342f28b4f188a 0x122460c80c50102) (w 0x1c9c17e852f0a5a 0xd2c1b2855691f7 0x11e4133844902da 0x28744c9899f08ea)) (q (w 0x4140508d29080e 0x14b429788fb01de 0x314040800b05fa 0x138c11f42fd8e4e) (w 0xeec24284bb0a56 0x51445b8b8f05fe 0xbf639380c505fa 0xeec504897f1d29)))))) (q (q (q (q (q (w 0x138c22087d889c7 0x23ee39380c505fa 0x26b247ac97111e9 0x23d440a875904b2) (w 0x1f8c2f28e9a91eb 0x23d40eb823b0486 0xe8c71384070816 0x282435d80d901de)) (q (w 0x3a5416882d718ea 0x20422089f511f6 0x1c9c06282fd09c6 0xbf429882fd0a52) (w 0x129c33b85b285fb 0x196c32f88a7115a 0x27b44598393072a 0x17942f084bf0396))) (q (q (w 0x14b4540444184b2 0x39f4426847f0882 0x64006848914ee 0x210c040884f122e) (w 0x14cc4248a7b0e76 0x295c03c8c5701ea 0x14dc17e8c6b0016 0x2e02271c2fd14ae)) (q (w 0x285457b84070766 0x19dc168801e8cef 0x2382393c4e3018a 0x138c17e80f581ea) (w 0x215c237883491eb 0x1dc52a80f491f7 0x19dc168801f0282 0x3d627180c505fa)))) (q (q (q (w 0x3461183c9142d 0x138c062853d122f 0x34545499385fa 0xa04656800e935b) (w 0x34ec5738a1d03d2 0x26b447088f51326 0x204006800b01ea 0x264e27180c505fa)) (q (w 0x1e448b8abd11e9 0x12244c9849f1472 0x264e27180c505fa 0x285e42d846f1071) (w 0xbf407a85331471 0xb5c1e440f59326 0x102c2808af71c7a 0x22b44c489f719aa))) (q (q (w 0xa0415f865f0cc2 0x316412089f50486 0x238447a8cc90a6a 0x26b452288fb142e) (w 0x17844c980f5122e 0x204006800b0bca 0x3d627180c505fa 0x287409e8597001d)) (q (w 0x35cc52a8abd1a9e 0x138c062808111ea 0x264e237873c8b2f 0x12242cb80770e4d) (w 0x1c9e2968a388b2f 0x29ee4c8846f18b9 0x2bdc28e840b1d35 0xb5c1ce83c90aae))))) (q (q (q (q (w 0x14bc01b82f71af6 0x1ef40b6816b02ca 0x90450e824303d2 0x238447a8cc918b2) (w 0x165c48b89ad148a 0x3400585e50e4e 0x138c06282fd0102 0x20607a852901ea)) (q (w 0x3140058e391c69 0x105c1e482ff028a 0x22dc00682fd171e 0x20429584e30102) (w 0xd1403a83888103 0x99c212811b0636 0x1b0207ac2190b72 0x178433f890b167e))) (q (q (w 0x179468b877885fb 0x25c42ad87e485ff 0x299218dc5e505fe 0xbf4009831b02fe) (w 0xafc12f865d1276 0x113423089f50b42 0x86407a847b01fe 0x2042f285e10486)) (q (w 0x15dc389891b0172 0x168a07ac4890ae2 0x11242308475127a 0x2c3c67c81230242) (w 0x20407a82391c62 0x12242b887130172 0xafc49f83f481eb 0x17942f082590822)))) (q (q (q (w 0xe242e082df0fc6 0xe8c2b58d9b08ea 0x112c22489f51236 0x3b41a28075151a) (w 0x7d408a823101b6 0x2b4244808101ea 0x27c41c440f58172 0xc1c076834500ea)) (q (w 0x3d217ec2d50f62 0x20405c82fd0a76 0xbf60768ad681eb 0x14ec17e808112f9) (w 0x3d6244870b01ea 0x20462784710f49 0x20fc70185ca860f 0x197458b820b1276))) (q (q (w 0x319c1498c21107a 0x20d43ae877d1006 0x72c2f080db08e2 0x3d4537848914da) (w 0xfd60c1828a8637 0x297c2b885770636 0x1224385830701da 0x1a8450d44e381ea)) (q (w 0x319c41e85c108ea 0x11c42bb88350eba 0x7d411880db0636 0x3b453681cb09c6) (w 0x2974244870b060e 0x297a18dc0f514de 0x3b44a844e381ea 0x3d418d84e314c6))))))) (q (q (q (q (q (q (w 0x3d604084890e16 0xfa4303431b8a66 0x90c11880390ae2 0x14342de85c1097a) (w 0x18642e685cf0aee 0x197c50d88a71276 0x2eb441e865b0cba 0x20fc3be8c6712e2)) (q (w 0x20643d188351006 0x36c0e584711062 0x29b422684611b36 0x3b463a8449158e) (w 0x2e41838045068e 0xc1e52e85e1015a 0x7dc1f4c5351465 0x240c55044e38102))) (q (q (w 0x20fc3be8501175a 0x15b423884ff1006 0x28cc226846101b6 0x112456380571136) (w 0x3b408289510896 0xc1c2718a63068e 0x178407a831b14de 0x341416e40f58102)) (q (w 0x118422f845d164e 0x2041188e310886 0xeec2ba870b12fe 0x45422f896c860f) (w 0x25fc04083070156 0x2ae1dd85750e16 0x20405580c307bd 0x25c42ad40ab8776)))) (q (q (q (w 0x30c202430785fe 0x2ac2448a09142a 0x2ae07a83bb12fe 0x122405c8e7d01b5) (w 0x3d66358a570a66 0x20429d8e6f01b5 0x3d66358a5701ea 0x27b218dc0ab0186)) (q (w 0x17942f084bf04b2 0x165e489847a89c7 0x15d22d0c5330911 0x7a2d1c1f7077e) (w 0xc6c4ff86078a76 0x1cd2389c0ab01ea 0x1c9e15d88b31bf2 0x17942f0853d12a6))) (q (q (w 0x27dc38486650f63 0x10745228a5104b2 0x253450b88fb0816 0xc6c07a83df077e) (w 0x1c2605587130102 0x4bc11f8cad04cd 0x1ec432d88a712f6 0x16c6e78a4504b2)) (q (w 0x1cc4a88b9d183a 0x23ec23d853d1b36 0xefc4a683b3142e 0x30ec16882df07be) (w 0x1c4c3848407060a 0xc6c05580f50102 0x4bc50e823e8e13 0x229c2ec897b0552))))) (q (q (q (q (w 0xafc66a865b0a02 0x307452282590412 0x2e741688c3b0b8a 0x101c23d82df060a) (w 0x15ac52889f5196e 0x14d47378a3303da 0x285c47d85e50bc2 0x3d41ef83bf0766)) (q (w 0x2ac38980810636 0x11e420341ed8e12 0x3d40f688e9060a 0x2ac38980810636) (w 0x12242b683e883db 0xc6c07a83df03da 0x2ae05587130102 0x314a07ac9dd0a2d))) (q (q (w 0x30ba0f6c01101e6 0x314422542098a76 0xec41fe88d08637 0x74c22143e98886) (w 0x15b629d82e283a7 0xfa422480f30411 0x24b40088081068a 0x6bc6ef43e988c2)) (q (w 0xec45218527024e 0x1f62384c461154a 0xfc19447138a76 0x2efa26ec4dd0f63) (w 0xd0422148b7883a 0x23d61d18c3091a3 0xc1e2f28259060d 0x27aa49ec41b15c5)))) (q (q (q (w 0x96427185af0396 0x2a3a49fc4bf0bc2 0x299c09381af0ce2 0x88c29349f188c2) (w 0x1a9c2308a6713e2 0x178429d89ca8447 0x2ac111847b1236 0xee2545c461125a)) (q (w 0xe0c4a643b981d2 0x30c74083e918ae 0xe0e055808107c6 0xdf45c443e99516) (w 0xfa450d87a108f6 0x24b405583830d4e 0xd945c4438388c2 0x3b453143e985ae))) (q (q (w 0x149a353ca070636 0x299c4f883e909ea 0x2ac23083830d4e 0x11c43ae49f18102) (w 0x290c27a8ba29517 0x27c423d8361166a 0x2ac23083830d4e 0x11c441e44f58102)) (q (w 0x2532571c84f13e3 0x41422483bd00b2 0x2c3e0618e8107be 0x16e40748b0d131d) (w 0xd941a085d714c6 0x1a9c4968a1b1716 0x28425c0c08108c2 0x14d4531807d0172)))))) (q (q (q (q (q (w 0x1e841b08ba3068e 0x1a9c27a8b8108f6 0x2042308383161e 0x15b422343838156) (w 0x99c67744f581d2 0x13d4508c11f0236 0x260a27ace6d0102 0x172425f847f07ca)) (q (w 0x19bc33a85790a06 0x19fc47b86af0d82 0x309a1f2c5e11216 0x3a4741810505c6) (w 0xd1418d49838172 0x260c1f28b8181da 0x2ac1c185330102 0x2f4a1f2c4f5089a))) (q (q (w 0x2534171894908ea 0x3a0417e8957020a 0xf9604083e50186 0x3b40558cdd088d) (w 0x13d604083e514c6 0x11c441a84831079 0x12fc6a380d08907 0x211c427882d0ebe)) (q (w 0x1ac53681cb0906 0x178405c80e9020a 0xf9453783830156 0x36c1578d6e81a3) (w 0x137424181230242 0x2ac23a84770396 0x29b453783090706 0x117422f82dd01da)))) (q (q (q (w 0x2040688a6309ea 0x2ed2068c3e514ba 0x3a4c6018121143a 0x284436f8c2f1466) (w 0x30c74083df077a 0x2ac04083e501a2 0x2e0451a40d18706 0xf964c180ab0102)) (q (w 0x107417e89491299 0x34404083e50186 0x380c151899685fb 0x20ec41f877d08fe) (w 0x276442843e5906a 0xf9423883910efe 0x1134195834714d6 0x3b453784470636))) (q (q (w 0x13d654f83a087cb 0x286c67b84bd07c9 0x3b45368cdd19fa 0x39da1f2ca5d14c6) (w 0x14d40de898f0cf2 0x2e4074810500fa 0x2ac04083e50022 0x1f617e80d10706)) (q (w 0x101c1d88b150609 0x30c20e83df177e 0xe0c06882fd00fa 0x31a403ec0ab0102) (w 0xe1c04d88e081a3 0x15b429d84091466 0x2fba17ec0c30102 0xe0e441887f12ea))))) (q (q (q (q (w 0x30c04082fd1299 0xf644f342fd81a2 0x1d46818208870f 0x34406182fd0022) (w 0x1c9a068c0ab0102 0x2382104c5e50bc2 0xb8c04e8241037a 0x30c1ef8d27013e)) (q (w 0x2ac03e80d114ae 0x964304407d8102 0x346296807c8157 0xbf60688a3100f9) (w 0x24921f2c0ed0d41 0x15e4370456d8546 0x20fc41e875d0efa 0x179406d84711076))) (q (q (w 0x36c20889f08c13 0x36c54586098c12 0x1b8605e8c148d43 0x6bc2ab831d0609) (w 0x11d46018c05080e 0x2b245198b0f08c2 0x253402b8073188a 0x3a0437083bb11c2)) (q (w 0x20406183df00fa 0x201a393c0d105fa 0x349a4c1c80308de 0xf7c29782e3003e) (w 0x11ec20d80810186 0x1f4068872705fa 0x2184237883e932f 0x200c22b8aa093e3)))) (q (q (q (w 0x200a545c82f0efa 0x28f4417877d0f82 0xc742de8a4504b2 0x11d45288407060a) (w 0x75c6938e6f0ad6 0x1f42978e8b05c6 0xbf404080c307be 0x1c9e4cb872701a2)) (q (w 0x28542398b0f1471 0xe7418280c3080e 0x34417e8727073e 0x14dc03ec08100fa) (w 0xbf629c8a5e81a3 0x1f06068872780fa 0x1ac433d812d0401 0x280c22d8e230cd6))) (q (q (w 0x1b1c49d89891c3a 0x197433084c50b06 0x2fbc47689250cb6 0x104415181cb1166) (w 0x1d743be8a6d04b2 0x295c21385e50bc2 0x29ac40c883114de 0x4b6238883f1c06)) (q (w 0x1122100c8d11549 0x2384335c5391c76 0x1f406887c11d02 0x494133467b8102) (w 0x23c416e823f0256 0x117423a840705ea 0x1f4061867b08be 0x22645d2467b8f82)))))))) (q (q (q (q (q (q (q (w 0x117416e82f509a2 0x2efc584846108be 0x1f0403e867b083a 0x1f429c8cb68cf7) (w 0x1cf2358c7c108f6 0x1f44468c46f0722 0x29ec53385010a96 0x22b44c485b10d62)) (q (w 0x27d415f865f0cc2 0x285c2f285e10a72 0x294412c807d0816 0x1f045848a4508f6) (w 0x1ce2358c0d10cf6 0x380c54548ed9326 0x216430588069327 0x264e4c9846f0722))) (q (q (w 0x101400889ef0d59 0x32c412046ad8186 0x7d40758944932f 0x17844c949459a06) (w 0x28f64818993942e 0x2384008809f132d 0x101464483d70792 0x30c03e808108ea)) (q (w 0x1ac43e080d10cf6 0x1c643328208932f 0x251411f89930486 0x23b42988a1711e2) (w 0x2044cb8bc7148e 0x101c17a891313e2 0x1f43e080c308ea 0x34433d86b11472)))) (q (q (q (w 0x1df4237878081a3 0x1ac6553872a8cf7 0x3422d5c5e50b55 0x299a068c07d0a56) (w 0x1f0620e8a1506d2 0x246c50a83b3168d 0x19aa4c9c4a1186e 0x11e423b840705f6)) (q (w 0x3440408e8111c2 0x342335c07d0186 0x14ac03e499788f2 0x1ab459a83c894cf) (w 0x101406885390a62 0x1f4061866b132e 0xbec510466b94ce 0x30c3358397186e))) (q (q (w 0xbee068807d0942 0xd8459a85311745 0x1f40408a670d4e 0x11dc17d8a5701a2) (w 0xbee03e853701a2 0x2043938e811cb9 0x14dc068847705f6 0x28f44f8466b80fa)) (q (w 0x33cc1218b2b057e 0x23c40e58241047e 0xb7458888ed0a62 0x10144a683b3128a) (w 0x285c0618bc711d2 0x178451c8a57132e 0xbec06880810bca 0x14dc03e8a670cd6))))) (q (q (q (q (w 0x17845ea407d80fa 0x4bc25d40818bca 0x17844ca85ca81a3 0x2cec55242fb8bca) (w 0x290c58887088cd7 0x9e40b88bbc8d4f 0x23a213cc3611622 0x26bc16e86f3086e)) (q (w 0x15e42f281df04f2 0x10de52586a684f3 0x7b219ec33d1429 0x72c4f64345868a) (w 0x1ab66708a2c8d4f 0xdfc28b83d90805 0x2c240e9866a86ff 0xb72384c3bb083a))) (q (q (w 0x1c9e20e841b10ea 0xb72478c07d0f95 0xeec4bf8a15032e 0x10ee21d8388832f) (w 0x28b24cac5e11345 0xe0c44049979ace 0x26c474d87e28707 0x220a4d1c5e511e2)) (q (w 0x288643f87871d2e 0x28545f0852f1345 0x14bc0e74a3d8816 0x494094849d09c2) (w 0x262c33741cf947a 0x1abc36086751216 0x138619583410cfe 0x182a485c40b1345)))) (q (q (q (w 0x1fdc39987e70722 0x262e3fc87ff0fd6 0x17946b08de91249 0x27dc45782089347) (w 0x271440a48af9346 0x290e449878f147b 0x262c4d88383115e 0x1f42f280d901de)) (q (w 0xef403b84e094cf 0x299c50f81050892 0x1386205890b0a72 0xff61fe80ff07b5) (w 0x242e3f08c350f99 0x12f42d98549111d 0x2624485812f0976 0x197c3308923115a))) (q (q (w 0x1f2c4d882bf0cb6 0x17942f0853d13ea 0x138a485c48500fa 0x1d5c533c1cb0722) (w 0x1fac3fe87f50e66 0x2042545c07d0ff2 0x2a86446878b138a 0x21fc3c389c51019)) (q (w 0x2c544fb8a42962b 0x2a84104865f115a 0x242c29c8a8b1362 0x11241fd80d901de) (w 0x27542808365114a 0x102c50a83fd09c2 0x24b46a944e1882e 0x22cc32f88ad0b62)))))) (q (q (q (q (q (w 0x21b443a87411a86 0x138409581250252 0x102c03e85e1039e 0x102461f8c10839f) (w 0xf6c1fe80ef01d2 0x1f40e783bb12fe 0x27c453d856c839f 0x271440143db8bca)) (q (w 0x138651f88fa87fb 0x22cc32f88ad13ee 0x102c1ed8b93142e 0x23b433d8a45082e) (w 0x285403e8a4f1362 0x7a485c1cf1472 0x23447324aa18a5e 0x2c562f0854b0b9e))) (q (q (w 0x161458a85031ce9 0x23b40e582a30b06 0x1ea45c884ea9677 0x32e2215c3d30856) (w 0x2b5427540018002 0x407e842f01c2 0x20bc41b842b00ca 0x152c46888190f46)) (q (w 0x2cac2ed8501051a 0x13142bb8b3b13e2 0x16cc2d88df1098e 0x22b430c898913ee) (w 0x1984363861f1276 0x22cc32d865d0cbe 0x15645508a170396 0x26c450a83511216)))) (q (q (q (w 0x291433d8a5111da 0x17840e78a4f1472 0x2ae2000c40b00fa 0x27ac33083910396) (w 0x178449282bb1322 0x22bc51041cf8bca 0xb6463a8e5f01de 0x14c429a81ad0bca)) (q (w 0x2822215c40b0bc2 0x24b435d8a150776 0x14a4215442f882e 0x3bc51e88928857) (w 0x282463a83bb01b2 0x10ac39387fd0f1e 0x448a8417085e 0x14c447d442b80fa))) (q (q (w 0x197c45689f71217 0x14a450b88b31413 0x93c000840b11da 0x291403e8a4f14a2) (w 0x282455340018856 0x2944127840b0bca 0x27c4522807d149e 0x1f468787ea8857)) (q (w 0x354c2b687849413 0xd0c2b6c5e510f2 0xd0a51ec4610816 0x93c51e83bb12fe) (w 0x105c22f87271b36 0x2ae62378858947b 0x2b5650b8e030a06 0x17942f08deb1031))))) (q (q (q (q (w 0x2adc4fc87b69657 0x2adc5508a16956f 0x16142c183db1656 0x197449d85cf124a) (w 0x22b42d982a3089a 0x19ec2f28aa70cbe 0x102c51c891313e2 0x28f4522824f0bc2)) (q (w 0x2ade0008a091b36 0x2adc2158529142d 0x28f451c867b1226 0x20da000c0011412) (w 0x1f448a442b9572 0x24944df81ce9413 0x346a55bc5e50546 0x16c42bd854b0afa))) (q (q (w 0x22b44c484c7098a 0xe4432f866113da 0x1d3441f81cb1166 0x222c3e3882b10ee) (w 0x17844d18ab7112a 0x2d94443457b8bca 0x18e434685030902 0x169c25f87a905f6)) (q (w 0x357c2a34ab98926 0x17842d789bf0af2 0x2ae64128ab8937f 0x72c459839106f5) (w 0x1e443be872b0f12 0x3fc2234b2b8f16 0x2d1e000847a9677 0x2e061518d530ab5)))) (q (q (q (w 0x127c43c87851ad6 0x117c22e82dd0932 0x28242f28b47089a 0x11844968596971f) (w 0x27aa5c7c001171e 0xbec2d389911a12 0x2cec20241cf839e 0x2e462438bd09677)) (q (w 0x2b545c9c52f134d 0x2a9c32e893b0b9e 0x17942f0867b0546 0x291403e8a4f049a) (w 0x28e4000859713e2 0x65a3844d171e 0x2e3c5a3c535134d 0xedc55240018002))) (q (q (w 0x289c4b94aa585ae 0x25ce0008a5d14ae 0x29b45c7c1cb18cd 0x11c4537812d0eba) (w 0x3bc55f8b06975b 0xf74223891501b2 0x1f423d8973076e 0x452b8a5d144e)) (q (w 0x120c2bb8b90957f 0x10440e58925139a 0x1d7453682a3016e 0x93423885e50efa) (w 0x2e46238883e960f 0x11ec4b982d71365 0x452e8a57144e 0x1fac1fe877c92e7))))))) (q (q (q (q (q (w 0x245401084711076 0xf5422380d901de 0xff652b807d08f6 0xb724d9c4110eb9) (w 0x2afc4b98b8b07fa 0x452e8a57144e 0x34421fec6070003 0x2a9a4b9c115023e)) (q (w 0x2afe03e85e5122a 0x21725dac52d10d9 0x27ac6b08887169a 0x2652512ca250af2) (w 0x1e243c38503097e 0x28942ad82a31bd2 0x4cc25449958bca 0x11fc32d8441114e))) (q (q (w 0x224444188b31a6a 0x21dc3ff888b0e9a 0x366c29b8995112a 0xf8c1b7844d0a5a) (w 0x3a6a512c07d122a 0x289423d840b0a76 0x403e85e5122a 0x14ec3f14a2587fa)) (q (w 0x1f7a512c001144a 0x27dc3ed4bd38a76 0x27d415f865f115a 0x14ec3f185e50bc2) (w 0x14dc296891517a6 0x403e85970816 0x2cc6054a25944a 0x1d040e584410266)))) (q (q (q (w 0x1fcc24785e10ec6 0x1c4c512444180fa 0x2ec5e54a258002 0x216c22b89949797) (w 0x25ca5e9c78b1122 0x23bc3b24973822e 0x1caa477c7670ede 0x17944f5874d1a2a)) (q (w 0x42998a2493d7 0x25ce5e58972944b 0x1fcc43c89b11701 0x117451381970f0a) (w 0x389423d844d08be 0x2894000807d0bca 0xfec0808388832f 0xcf41a184430892))) (q (q (w 0xcf60cb8a250002 0x21a423f84411769 0x14dc43283e306de 0x28f4438856d085e) (w 0x1fcc3b18d6b049e 0xcf424c849f10ea 0x403e81970816 0x4c40ae4197944a)) (q (w 0x72c20a854f0076 0x14b454089f7097e 0x160c2e7853714ee 0x156c49d88ad0b0a) (w 0x2afc151865d0cbe 0x213c39d859710a2 0x247c3d3881b0efe 0x17942f08c6b123a))))) (q (q (q (w 0x245422681970002 0xee23d8d9b00fa 0xa8c4e68bd10ad9 0x21e43c280b70822) (w 0x127c42288750fe6 0xec7128a270932 0x1f423d89151b36 0x31a4000403b832e)) (q (w 0x22bc3f1415d832e 0xf5422380ef0706 0x179423a8425122a 0x14ec1fe840b00fa) (w 0x65c000852d0a6e 0x145a19ec15d0076 0xb5c1d283dd0a5a 0x419e8461084a))) (w 0x60ae803b032e 0xedc54680ef1821 0x11bc42e403b80fa 0x15d9076))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353402126431),(4,1338782651207984607975840436797446),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(15,16309092526),(16,117660227911766),(28,3122240455364105195389349438561857214248787978),(29,8966135553749446443103),(30,16617053857904990317674203731435069449),(39,11677712446),(40,1139547609419407541),(42,14429921343),(48,16616688715103144019930474951534026758),(50,85837127803408787347546131),(62,1499231),(64,34760122465543010581405718),(68,136903627743435),(80,118210855911559),(85,37783396492986990253547545),(104,1044962122311188519),(107,1139544860908798132),(109,14362820694),(114,145657470096019569166547312004427082432546),(122,5132048865247069985325532231336082),(126,3166841946425577600608726120151796729356886022),(131,80273610948643),(136,91819019944070),(137,94018043199622),(138,98416089710726),(139,124804368777350),(140,14905419600110310195234),(141,92918531571846),(142,95117554827398),(143,99515601338502),(150,5111761502069134511094063849791575),(154,1324087979945549830),(155,1324114368224616471),(163,977398780709626007),(164,74051429380880543238307900),(165,55012618834602977764950150),(168,9187577560622870315190),(174,1089990970416447583),(187,1342104577746755594),(188,11843327642267988451354),(196,626468692609219500911581560987),(197,1053944579064430763),(198,1053937981860438154),(199,1053944578930204810),(200,5050919223809927393665385353511100),(214,112163609231488),(218,100617193644179),(220,9298276039460415529135),(231,500937519698341836231370195319592206172216),(232,16107577518),(233,66499000725604620499034319),(234,131953543487656),(241,11289668611578937106450),(242,282280555164959807612756787240),(243,2312442300355490579888528234397714),(246,8929210537655118815371),(253,950361788171845811),(254,1089971177462849682),(255,1089973376486105234),(256,8634067138824709456011),(260,1441254142924021816),(261,9335174031209609511092),(262,126034796609696959604080660),(267,8486470663288824971407),(272,37783101309054662612598832),(273,626472622208523642104868159695),(278,1135041812513890484),(286,103367400792108542938767439),(291,1053937981860438171),(299,11806492734451031023633),(301,3039567),(305,16644513974),(306,3449203),(310,316947410474810426097557692478),(312,7505387856700126030729720984199195),(313,1414163272303001642),(314,1414163272303001626),(315,1414163272302936090),(316,99564828066996069331043672682593621225686531660060471026443026487),(331,11585118260682304167978),(334,15089999657227509891106),(336,842257802512646278),(341,16912982202),(342,316947410622438425180156444710),(346,3505273217412187340825),(348,73146948904731627220058258),(359,14794739153262386675778),(369,1035943925054292115),(370,9187568545176204550346),(372,1121529912375042229),(373,100949106390483070995275783),(375,12027664488512367419398),(381,4612208495364166615096),(382,127007955992671),(383,76169189346986847711477816),(385,977398780709625990),(387,623977999462674756566132686873),(390,5111783787408652625982233968566452),(397,8929210537655118545042),(403,7600864798369482096774),(412,12175256455500821782538),(413,136901546647657),(418,8929210537655454359691),(422,128657693171867),(431,126941195970631135958482956),(445,11843372707404541722672),(447,42041703724425278157083249753500278988),(448,1135002771730112627),(451,41875732793879927379801613683744465096),(469,38689094629935189986885658),(471,12470404365078758055954),(474,972895731307430035),(476,120960977641619),(485,247616723276773655335487995922),(486,921139219441970303187357696050),(493,5111766448993292843431204477141021),(495,8486470663288824971398),(496,1094502817254269082),(498,120960977576075),(500,8929291605748087439565),(502,299616552599009877521965965362),(506,842270998598467723),(511,119310837670039),(524,1121521666105204940),(527,9187568539678377894089),(532,2028384577732141402395546015252498),(533,1053962173397418079),(539,2821381867936002919268140590178967249487536334),(541,66801232157986431163744398),(562,1099011913835569335),(566,34760233285634986286137366),(576,194620672491619),(577,74961887246184567246872624),(578,16242262243),(580,15705358563),(581,16242229475),(582,1859759),(594,1135009922515615898),(597,1562806252214992934),(600,1909594969065898043),(604,968389380350853254),(612,13282160193960348811304),(613,297137347494716228791800496162),(614,13282196226605859799080),(615,1121528813870317752),(621,9150666052579047956630),(622,5030631862445675805811126671048838),(623,1080992019110232232),(624,119860592689247),(625,36574175471426184684109849),(627,517286689427102108695301729244003095109658),(634,76171514204273410609627340),(635,1117027414004367540),(637,124806113878154),(644,284757342233196325944452268046),(648,277331515939597768003812868140),(649,13429788193594314154028),(651,9335151511563212128460),(656,9187505489833484738763),(657,75264044977220606186086554),(658,1135039063399415980),(659,1080994218401956012),(679,2535581007851665260734022372622370),(680,9187564034979104710865),(681,309520072839564486373655674928),(685,4612208486565859000376),(694,623996742129903288074910761016),(701,41875590804630882318746051547897462813),(708,13724918087124272185396),(709,13724936101522781667380),(710,10884029392041627942946),(714,9335147007963584700620),(715,1139536064547520712),(718,9335169527061367193780),(719,9298262528113656627335),(720,15436898511),(721,1094498968694874259),(725,37783396497492788904419353),(726,968376736504209471),(730,104575551798932480008347677),(733,37783101309056862575353898),(755,233105055793214),(762,14351864145614343323654),(763,37783101309053563100954672),(764,14499438098204019736582),(765,227057741840443),(766,14315123789751604543522),(767,963869287847886934),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,16309149896),(772,623996742129835780815851347993),(773,4612194984014522048529),(774,3547451),(775,599215570792424406593122467862),(776,3318031),(778,3481873),(779,3547409),(780,3449113),(781,3547417),(783,3416349),(784,3547421),(785,14499591230488700059682),(786,262473513392650549699564290058),(787,14794739135668052885538),(788,14499591248083033849922),(789,237503102304318),(790,1139547611231617208),(791,3186983),(793,3285287),(795,3350823),(796,3187043),(797,30225285546889652440727562),(798,891425031574052344718489354278),(800,139104060145757),(801,3219763),(803,3187015),(804,73148646149317541103878279),(805,35063091988392191935791142),(806,3449143),(807,3547447),(808,3383611),(809,3416379),(810,1026919682631098536),(811,13892731023),(812,80273610948675),(818,3547457),(819,8966176069101918019757),(820,2028448957264014187361744988487686),(821,8634067138824709480654),(822,14942313105852063088706),(823,1035908187906162790),(824,1117027414004408500),(825,15052993570294320398402),(826,1089951383434608754),(827,8966144558749073981575),(828,842273746773524627),(829,119860592631836),(831,1080944184179867760),(832,3023183),(835,14020628948305098539068),(836,3514703),(838,3187027),(841,133605831188693),(843,1121529911972389045),(845,594281949577737164738304262310),(847,21270183513565901537836806884918157372),(848,76171477310770969337872479),(851,38689795660247137822113809),(853,80273610948636),(854,41377089716631717757987533282516525256),(855,1116972981198831736),(856,1441220604396503056),(858,3023207),(860,136355885244595),(861,76473708765686172980248776),(864,1053922586415644778),(867,3383659),(868,3416427),(870,2974043),(873,1012658830855501803807421095942),(874,8892303539259110441160),(876,136355885326525),(878,626472924366164552817562976456),(879,968374536943911051),(880,69521315270132644193656966),(881,1441220604195176496),(882,13614120515346264375370),(884,972895730300936330),(885,284758551601733291994249576486),(886,3383667),(893,940909693458729988909940834361),(896,6936818045462168944774),(897,264950301641537240492568870991),(900,9187573052074433929431),(901,1094498968963309715),(902,100949254004974105169363023),(904,284758853980834210783664201807),(905,1876175),(907,8539496120686536751460354921783334),(909,824256599686299783),(910,139104597278893),(911,12802463769505168965646),(912,68725785452592),(913,11585118278274758623261),(914,896316943107276935),(915,977399330868134008),(919,309521584107542002496432750654),(937,80273610948632),(953,227808473316528056540720521230),(970,13872496542763753201752),(972,819735405792378934),(974,837749804301860922),(976,9335174029561080512725),(978,927821796849270862),(980,14315123807345938333762),(982,981864992377716826),(984,70125667467947571359842438),(986,9003105606939157643476),(988,284757342233196325944452268058),(990,1026919683100868776),(992,76473487341698646607061201),(994,11806492702015236800541),(996,1135006073687965820),(1026,1117010367815032890),(1100,1094495120471548102),(1101,11677868081),(1102,196819561537603),(1103,196819561537571),(1104,1135041812513849533),(1105,136347495833649),(1106,130306826453197),(1107,3383655),(1108,576512433511170096),(1109,990912328303599755),(1110,3449209),(1112,3088753),(1113,1441214009541328913),(1114,12215238719),(1115,16711983319),(1116,227057741840446),(1117,1117021357562339383),(1118,38690090862203211029659704),(1119,316949223900487379383126261798),(1120,7302553858654636807934968194465862),(1121,2028448957264014187371642338213922),(1122,3481959),(1123,34760011924705551143452694),(1124,69520134534379144305860742),(1125,2974031),(1126,921139219441970303187357958226),(1127,100615380738099),(1128,981846847549743183),(1129,37783101309060161110409278),(1130,235304079048766),(1131,131948912025659),(1132,12483739711),(1133,190773858123838),(1134,12483674175),(1135,1094477525801844870),(1136,118209782169742),(1137,1139544311555645621),(1138,2028466290842674116885172300431366),(1139,1544798451580813394),(1140,118211527385238),(1141,316946806196426614562297086022),(1142,119860592631824),(1143,5111746645576305753665515534286872),(1144,11677720630),(1145,139104596893867),(1146,13651540937845836177511),(1147,963850593868234838),(1148,100065357193279),(1149,1035947774887903327),(1150,1441222253529751600),(1151,3481935),(1152,4722789854223926640666),(1153,3121473),(1154,316950433158366403936068698141),(1155,3383643),(1156,3121499),(1157,1058465773024755807),(1158,1026942225773895887),(1159,230906032537662),(1160,827009236169686802115452338255),(1161,139103523545288),(1162,16644489273),(1163,8929206034605582499975),(1164,16980418746),(1165,125358554357967),(1166,981902378725531702),(1167,125908712865887),(1168,1121523315305275561),(1169,3383607),(1170,4464634531777159331896),(1171,3505129099475332309014),(1172,9150012935513577930774),(1173,777500098112323837167787278395),(1174,16980418780),(1175,3449175),(1176,3383639),(1177,563001634628960285),(1178,2810191),(1179,1139547611231649980),(1180,9335079442422691332250),(1181,3416445),(1182,1089990971021189321),(1183,7626810005897304618777007541059609),(1184,16980418748),(1185,133606032556210),(1186,8966085996559346000006),(1187,120409073827982),(1188,986407080079843475),(1189,9597706318),(1190,824241204979908742),(1191,102814740168794),(1192,96217603424395),(1193,102816082477195),(1194,38689574245281106435366974),(1195,113811198787734),(1196,2580791),(1197,1139547611231699122),(1198,3383631),(1199,3416411),(1200,2842967),(1201,34760011924706101771681818),(1202,1058448728716075162),(1203,1135022013384884302),(1204,1139547611231748312),(1205,2941263),(1206,990912328639307915),(1207,8929260079443331440723),(1208,16911933499),(1209,76171477315275669080457350),(1210,126456320278589),(1211,16912859197),(1212,138554169442365),(1213,13208413754460270542886),(1214,95667310641286),(1215,16309330130),(1216,1035923583082487942),(1217,981897980947456058),(1218,16711983288),(1219,102816686727315),(1220,3481969),(1221,76171182126832593577361462),(1222,127008090284167),(1223,8634062630277010899082),(1224,9298248997517256466510),(1225,8966158069548292104396),(1226,343044839871536195212301375444584097349688),(1227,5111783787408652626005326196048072),(1228,1661892041892446258),(1229,343045836833112708383660386748562493915192),(1230,1094477526137757862),(1231,102816753819802),(1232,8633918497494601515146),(1233,623994928666900496128752156728),(1234,3505147117172510924826),(1235,119860593279071),(1236,13651113095330943262770),(1237,3416435),(1238,8929206034601757237383),(1239,13651153631026661179442),(1240,16643465271),(1241,927808049665204302),(1242,120960977617083),(1243,914333540640047243),(1244,10334953487),(1245,309521584070567438007828676663),(1246,113643749955255696299327544),(1247,511845829245820097465450726435554071404600),(1248,626464155521392693811075334200),(1249,18136064262251954405949466),(1250,34760122461037761619271706),(1251,9187514494833246453960),(1252,986406529451647123),(1253,14295613568),(1254,3505151620222382448662),(1255,136903694032953),(1256,3481963),(1257,139104060407989),(1258,76473708765686722736128212),(1259,11585073225236054728730),(1260,37783101295544413486030865),(1261,139104060145781),(1262,1103514963975757970),(1263,563001634427650090),(1264,102266326351930),(1265,562165746292053944971454513336003915743298),(1266,1121530463808970936),(1267,5111783787408652626005325860470984),(1268,8929215044004330725581),(1269,76171255404841101318094864),(1270,38689795660247137822113840),(1271,1053958323832209555),(1272,1135026966690234463),(1273,113643491624267574021652505),(1274,16107552817),(1275,113643491664804369251631160),(1276,14020088508102268911676),(1277,3023191),(1278,9298001285247925584026),(1279,118211393167510),(1280,4722789854223926706202),(1281,13577366650333239574576),(1282,3449191),(1283,120960977551507),(1284,16643776569),(1285,118211594215559),(1286,8412710711340798935190),(1287,936862535503896711),(1288,1116993322700849286),(1289,37783101309055213106495517),(1290,125358889951436),(1291,1080983771161690207),(1292,68916889258322026401718422),(1293,136904500256972),(1294,16644513965),(1295,120410617782426),(1296,623994928297965609156533010488),(1297,76171514204269013838266580),(1299,125359158419656),(1300,113643749955257344492765209),(1301,9187577560622266253494),(1302,75264635363109006095352008),(1303,1080963969751326737),(1304,132505514131551),(1305,8486326530506415587462),(1306,113809252499590),(1307,972895731106586831),(1308,125908712800351),(1309,13356005721448725102666),(1311,127008224428127),(1312,1508776247940284464),(1313,614091406360364581020833865754),(1314,1117012568180719711),(1315,8043708237934213775455),(1316,94018647244934),(1317,132506453704913),(1318,9298280542513307254996),(1319,981897980679020598),(1320,119860592631832),(1321,1135007165749575709),(1322,1094477526070509718),(1323,119861130412127),(1324,14362992726),(1325,12215238750),(1326,125908444364895),(1327,117661570023519),(1328,129206979248223),(1329,7896134285344537362527),(1330,1094477526070542490),(1331,36574175471426184616812561),(1332,990912329109119178),(1333,1053959974374162527),(1334,117661569376272),(1335,1080981572138434655),(1336,76171477315281164491440278),(1337,3039579),(1338,11677581361),(1339,1035947775424774239),(1340,119861130149983),(1341,76171255841751290015031391),(1342,1040446426713784520),(1343,287236849347507371761057022026),(1344,1080983771698561119),(1345,134705007009964),(1346,73450324125320197769977990),(1347,13577380161132188794897),(1348,1139539913039519898),(1349,9150666050928168919094),(1350,1094498968963555482),(1351,139104597270716),(1352,136905573990569),(1353,118211594494102),(1354,1094498968359362743),(1355,101167352160403),(1356,37783396492988639521259576),(1357,316941063208429076372567580701),(1358,98967724851368),(1359,1135044011537080521),(1360,16309428424),(1361,136903627784342),(1362,8966171583096624423118),(1363,1441220604396503069),(1364,9187573055923462799573),(1365,120409141239986),(1366,3514715),(1367,124806851911818),(1368,264948790558054204299589271594),(1369,134702725243050),(1370,1139544862318362829),(1371,343044839749772381210309884313701099962397),(1372,152221325455680640922420853400898023092285180266398879889012260920),(1373,119861331779735),(1374,1099011914909311159),(1375,1441288228589789213),(1376,76473745663674071132086487),(1377,9334903784443359903912),(1378,599233709255209296722970951818),(1379,8966176068551893532811),(1380,120409141239978),(1381,228707009282110),(1382,133603012305043),(1383,209465555796030),(1384,38690238436163497690366014),(1385,14765719633),(1386,72544183235002223406456927),(1387,113809789468811),(1388,9187577559523492823249),(1389,13208413754460270772294),(1390,3514711),(1391,131955691249870),(1392,2744641),(1393,1117010369157464159),(1394,8486470664938361307336),(1395,968374537145409671),(1396,8412701700842472407194),(1397,828762948495401098),(1398,1053937981860438159),(1399,616559428347343398083389521968),(1400,1950127362289369117),(1401,38689094494807957900247062),(1402,13577366650331427610672),(1403,118761685926023),(1404,623996742240588306150480822446),(1405,492728548786953075409384194062),(1406,1058448728715903115),(1407,66526762164272),(1408,1139547611231781052),(1409,8486475169637500305608),(1410,1121523865061089449),(1411,337600488052839080034555697266544538738743),(1412,136903963369680),(1413,1094478076094898330),(1414,116010826260627),(1415,69521352181640139468365958),(1416,15906570445),(1417,69290938346567771454956415572857290778),(1418,517290346629707933269834021073630450286621),(1419,1121529913046130869),(1420,8966135536155247419546),(1421,1121530463808970968),(1422,8486321992267675230262),(1423,1139547611231781084),(1424,133602676686911),(1425,1914087023150121030),(1426,14020966716625669046325),(1427,9298276039463033012434),(1428,75264635340591007958499528),(1429,76171182126832587469422620),(1430,9187577558973266985127),(1431,623997044361407791257462669479),(1432,1058466323049701515),(1433,120960977158227),(1434,131955691233486),(1435,2170475350252355925755882562535503),(1436,118209178165311),(1437,990912329042026706),(1438,69521315274641193637101768),(1439,114852675792886373922201692),(1440,1441222253462593561),(1441,8929206035155875692742),(1442,1950129011556843576),(1443,129207247683679),(1444,120410617757883),(1445,15503573098),(1446,37783101309053011734274065),(1447,8929061901822569136274),(1448,576512433511170104),(1449,100616992120970),(1450,120960977551547),(1451,1053937976423866443),(1452,1139544311555596466),(1453,12322848430735546228806),(1454,1666466560019808338),(1455,102816485294234),(1456,15705333967),(1457,9335151511563211866284),(1458,916177787583101432530488442964),(1459,1630361895557636173),(1460,76473708765686721662124212),(1461,1974499),(1462,69823878770938177635631308),(1463,819754099772031030),(1464,69822218392812213786263690),(1465,851279297297866920),(1466,626468388938715869480406302854),(1467,76473524199153047258488986),(1468,38689906390261073732845630),(1469,1089975025887764626),(1470,8929066404872709161106),(1471,972895730502123655),(1473,11437787504121840328726),(1474,118209782366271),(1475,1855553419382030384),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,9335169527061702738093),(1479,36574175471426185153683473),(1480,1135020364117303383),(1481,132505782567007),(1482,73450729886136926427529384),(1483,14020088512500852293692),(1484,1089990971021205705),(1485,8929264583050610270409),(1486,138553297944777),(1487,15089945614031377539106),(1488,1666466566462398514),(1489,599233709292125307270466224332),(1490,76171514204269013838307544),(1491,623997044361412295409798979800),(1492,9298280542513911234761),(1493,11806492736650054426680),(1494,623994323983048646373787033687),(1495,626472924366146514227314466984),(1496,1139539913106481325),(1497,1139547609687875765),(1499,8929066404873044705419),(1500,8929070911221921120426),(1501,297140974714950986839901093940),(1502,1090000867967975594),(1503,16711983320),(1504,599229175598796675348692066443),(1505,995408229805039670),(1506,932340788095672419),(1507,1094493471136735379),(1508,1121529913046376658),(1509,133605160050835),(1510,133604757094517),(1511,1080930438539321431),(1513,41875590804630883204626630545072971832),(1515,13355924648406880313355),(1516,1089990971155439762),(1517,12214452287),(1518,3039575),(1519,1666466560019677234),(1521,9298276039463033053394),(1522,626472622208523650349258932396),(1523,981904030141407378),(1524,12618090910408166268950),(1525,12618090910408166268998),(1526,2454451367623817491130021256298518),(1527,37783396492985339241529400),(1528,842273196279382070),(1529,27808651550416138681237526),(1530,36574175471422335722242073),(1531,1121529913046163637),(1532,103366643761299),(1533,13423288457),(1534,35063091988392191936053318),(1535,1103514961828012178),(1536,126456051843135),(1537,138551150141612),(1538,138551150141617),(1539,28714165179373609868795926),(1540,6899906535768877908119),(1541,4722614207239979999254),(1542,4908912641489139218137072927146134),(1543,98416425255046),(1544,8966135548799832473746),(1545,28714165179367012799029270),(1547,1094498968963571890),(1549,73450582456316567458594962),(1551,8966144560948835467414),(1552,1441222253462552605),(1554,34760122465543010514051094),(1556,118207634554904),(1557,8523422700980582056135),(1558,138551150149809),(1560,13651113095330943262802),(1561,1878064824006098994),(1562,11437499272096421175334),(1563,15369625702),(1564,599215570792424406042896703510),(1565,128107534688406),(1566,32342566145363964701524006),(1568,1121530462130905270),(1569,134706416558269),(1571,69823878784448976383066262),(1572,1878064273109434418),(1573,120410684416142),(1574,1139547611231699154),(1575,100615448510550),(1578,117659959222411),(1580,101167352037514),(1581,1139531665762648237),(1583,34760122461037210118594582),(1584,1049465171377447046),(1585,139102986346675),(1586,1035947225669755014),(1588,119861130420319),(1589,14630510679),(1590,9335174031210079281335),(1591,12322888959833724805134),(1592,111225898279992691517685777),(1593,614090803668837606791305682992),(1594,129207314784410),(1595,138554572284028),(1596,6774919088359350094984720541106190),(1597,8338874180054480207926),(1598,19949416044135956002979846),(1599,118209245298823),(1600,120409074057386),(1601,837768498281513018),(1602,842269349062525062),(1603,103366643761291),(1605,1540282755446235158),(1606,842264949606695046),(1607,824250001341440142),(1608,986399381686542483),(1609,15503638591),(1610,102816753819818),(1611,19109822912278910582534009236425588762),(1612,76473487157030168680571050),(1613,995415378779332754),(1614,792729753094504583),(1615,819754099772031039),(1616,102266326302778),(1617,96217603424391),(1618,788210208400785510),(1619,1089998668676251814),(1620,842270998598467727),(1621,7785368268453352464527),(1622,833262149740863630),(1623,977399329055998120),(1625,950362337122140307),(1626,134156727500975),(1629,14497218653),(1630,576512433309745181),(1631,12322906976431257542726),(1632,55919534564749182701256838),(1633,96217066496016),(1634,12214329372),(1635,128655075131455),(1636,73147945028910507017592978),(1637,12214329360),(1638,968374534997622918),(1639,119858981978175),(1640,138550679928895),(1641,100067303096374),(1642,13577348635934797389872),(1643,26599578134329822517215302),(1644,9187564045973885362352),(1645,1139540463399272636),(1646,8929305113247897731218),(1647,12765628834750780792858),(1649,4908912642396202648349303235002568),(1650,76473745650166571388731592),(1651,9187528014429429596364),(1652,1116994968142667834),(1653,1117010367546597430),(1654,891813343278465159),(1655,828762946549137542),(1656,73148092724462484783751307),(1657,134704335896755),(1658,309520072839559982774028304432),(1661,1103483076057931942),(1662,986403780873633931),(1663,8597218685024632193230),(1664,100616790794378),(1665,968376736503939206),(1666,1121514518809747640),(1667,102815545647238),(1668,1657386792259280913),(1669,6936818041062713122950),(1670,117659958689855),(1673,73146875099735434166681735),(1674,4612208486565858967581),(1676,13208386729564038815782),(1678,16174759999),(1679,40213893525859272070707472436092682254),(1680,74055635513298410416554126),(1681,9298194954321929101383),(1682,103916131229846),(1683,599232500292500697545736077446),(1684,101167351849095),(1685,15385147569556775731260),(1686,75264635363083714307678375),(1687,133602945056915),(1688,75264635363083714307678358),(1689,8855225365589321138288),(1690,9298276032309361516649),(1691,247604330274300416515931127814),(1692,1099011915244781735),(1693,828762948495360138),(1694,1121523862846480534),(1695,9150675058121249792105),(1696,9150639029324163661929),(1697,9150404814659709632569),(1698,136351186878542),(1699,9298249001915302977622),(1700,13355924648408021327914),(1701,103366643605651),(1702,827014676888993628745944915982),(1704,13651113095330339184727),(1705,1135043461781430389),(1706,465521978879489530049099808910),(1707,124806650757288),(1708,8412557571359201657000),(1709,1026919682631073959),(1710,1135041812513841332),(1711,1089984367172657233),(1712,9298249016208954138736),(1713,623996737775949259227076943920),(1714,15705333935),(1716,113643749955257346237980728),(1717,1099011914909573335),(1718,1094495120471548039),(1719,599229175598801197092744413318),(1720,1094478076094898346),(1721,1094477526137757831),(1722,68915671629080378624761991),(1723,5132063722038993922395282962063532),(1724,136903225057464),(1726,1544798451580682290),(1727,9298262511619103187123),(1728,842270998262898835),(1729,626472622208523650349258932401),(1730,284758551638698843234070356047),(1731,968375087236792467),(1732,1040432681274720431),(1733,15237528568874922598422),(1734,69823878640316744065187990),(1735,40378910957826702094111176657683841050),(1736,9298280542513306992820),(1737,11437499272096421175318),(1738,1121521114201645228),(1739,1139513522210095258),(1740,1094495120404078731),(1741,14831837208),(1742,100615448510488),(1743,98967590600728),(1744,927840490828922958),(1745,37783101295544413418922001),(1746,12483674206),(1747,1139547611231748280),(1748,16174760030),(1749,8633913959255793655859),(1750,98967590600720),(1751,1035926881885814886),(1752,623997044361407791257462661287),(1753,1094495120404390089),(1754,16644964481),(1755,842274297670393994),(1756,2434178864865948503441732438204450),(1757,6863017558368784269427),(1758,992862067351006255389415669826),(1759,117659489140822),(1760,7505115550093248009750285254524978),(1761,10067492891),(1762,7626810007715158032282966800859192),(1763,117653516001335),(1764,8966135553199758000274),(1765,139104060121269),(1766,111829881547431942942285874),(1767,1139544311555612853),(1768,4722875441308544245777),(1769,7627107077052457967525339045756980),(1770,316947410622438425180424880170),(1771,7464553207068291335794884162191408),(1772,103916131229862),(1773,113258086907965),(1774,8929061902373466005673),(1776,9187568541327712297144),(1777,76473745663672971553325268),(1778,136351656124432),(1779,846824135369770964982606528599),(1780,138554572144701),(1782,136904768684089),(1783,6604510890821396422682),(1785,73450287285873046319087750),(1786,76472970648196653763477643),(1787,1139547609419653304),(1789,2434178864865653283477311055216692),(1790,623997043402050974995499638963),(1791,38689869402176441069002778),(1792,13208332681419566997542),(1793,8855491110951476633678),(1794,1117005962520502327),(1795,1117005969499996217),(1796,1080962878159519856),(1797,539769061058762446553242501160),(1798,594245071879327059109264850984),(1799,1139540461855793340),(1800,12359881541468409315402),(1801,12802616916633994494044),(1802,7626800101776549144912080545464376),(1803,8670956114573656211590),(1804,8855473044873370263623),(1805,9298240005716868702286),(1806,7707939643711617773674649356976188),(1807,626472924476817994559859818664),(1808,69521167673662056447795350),(1809,122407908650548009959440401),(1810,139102919524560),(1812,76473745663672971553079447),(1813,76473745663680668939780263),(1814,316949224232528776009641082936),(1815,284758551601751309691830812694),(1817,940906973449409311594649436220),(1818,1040432681274458250),(1819,1094495120403906699),(1822,73148720008353628869181578),(1823,1134975281925677083),(1824,981886981737521210),(1825,1035945570160394329),(1826,8486484108109022879815),(1827,6937153602757642903437406078885910),(1828,111225787635561995961163824),(1829,100949475365900790123339790),(1830,1540348726613663766),(1831,1053959968669909081),(1832,1035947767908229147),(1833,36574286196933771584536624),(1834,842273747645841542),(1835,15772106846),(1836,16174006334),(1837,19084608424911073897227272737965378333444705984738815713230877),(1839,601709891971126388097375912136),(1840,15503671390),(1841,1094495670428688586),(1843,1032477053826637493076628840473),(1844,139102919475402),(1845,968376736571383955),(1847,73450729886136376067539078),(1848,8855473103705027756171),(1849,69521167570066619963170950),(1851,8929174493463661822102),(1852,626471110608410154864590667915),(1853,6936818045460759527558),(1855,842258351731556380),(1856,986406528176316550),(1858,1116995522328051832),(1859,6937183316948720518830955654995990),(1860,73148683042805687247913099),(1862,103916332589228),(1863,133605830647955),(1864,109412029908202684592807978),(1865,599229174639565999459250823302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5416880c10ced 0xcf620d8973032f 0x8142fa8133044d 0x1bdc146858b00ca) (w 0x140471187a90bb2 0x16bc66a84130aee 0x20643d1882f13ee 0x187c45689891062)) (q (w 0x198446883931246 0x138c32d865d0cbe 0x285c0e588b3097e 0x65c52380451726) (w 0x17942f085591796 0x106c03e8a4f0616 0x1714476867b14ae 0x269c29a88368687))) (q (q (w 0x23444538adb08fe 0x72c45984e30cb6 0x57416f8b93142e 0x28fc47d83431686) (w 0x29442268b9d11da 0x291420d8a0908f6 0xd0e00082d314ae 0x104c28382051185)) (q (w 0x335449385af0726 0x1f5c25f84e313ee 0x1f743e587cf0f26 0x197c456807d0fbe) (w 0x178415f86611312 0x1f6c3f187310bca 0x366c26e8a75029a 0x27fc23d8197015a)))) (q (q (q (w 0xc2c20d82f1127a 0x14cc29b852d06de 0x448a83430a76 0xd0c29d8a7900fa) (w 0xd0e0e585f6832f 0x22446f48d610b99 0xe4e684883e8707 0xe964468c5f1021)) (q (w 0xf761c882a30bed 0x1f821fec9eb0e95 0xe064bb855b0702 0x335425f8d091c35) (w 0x197449d89eb0706 0x178415f86611312 0x72c271442f8bca 0x26445338d608883))) (q (q (w 0x20b41ee88508887 0x29bc5d68b2b0396 0x21421eeca6b14da 0x61452f446f9722) (w 0x11c43be41858516 0x34ac32e44dd8efe 0x11c441d458394de 0x13e45424585909a)) (q (w 0x2c9c17a80ed0912 0x35b444c833d141a 0xb4c168807d0776 0x345219ec41b05aa) (w 0x162e2f2877d1322 0x14bc1c0c5e50701 0x35844c48d088c3f 0x15ec2ad86610b4e))))) (q (q (q (q (w 0x187c59582a3157e 0x24544f585e50b16 0x14bc3f2458b80fa 0xc40b0803e8c3f) (w 0xbd425d84070652 0x10bc4f68883097a 0x187c44881cb0722 0x1784242858b107e)) (q (w 0x1f448a89eb0bca 0x389423d833d089a 0xc600081970836 0xe0441f8d351a11) (w 0x198449d89890706 0x14d44fa82bf0cba 0x27ac01885310a52 0x1f448a85e50bc2))) (q (q (w 0x389423d833d089a 0xc600081970836 0x220201fc52f0fc5 0x153c44484c30a62) (w 0xfc44789f91a12 0x160449d89890b9e 0x156c32e86610afe 0x1d2c3c782a3157e)) (q (w 0x1f0c41488971126 0x113419e8031107a 0x178420d8e2508f6 0x24540cb830b0bca) (w 0xf72018c07d0002 0x1f448a8a3114c2 0x2c1c096403f95c6 0x152c1c887eb105a)))) (q (q (q (w 0x28c453781cb13ee 0x11ec20589250b8e 0x17942f0803f089a 0x29b4571807d122a) (w 0x262432f88ad0546 0x13742378abf0cc2 0x102c65d403f8062 0xfc2c28bef172e)) (q (w 0xa8c55f865d1276 0x1f448a85e508de 0xfe01884dd15c6 0x14c4096c483108d) (w 0x16c44fb85770a2e 0x72c459865f115a 0x1f448a85e114de 0x38942058a3115c6))) (q (q (w 0xc4536803f08c2 0xc6000819705a2 0x100c23d81030875 0xbc420d819713fe) (w 0x1e1a01fc0010062 0xa8c6f4877f171e 0x358a0b0c2a30e56 0xcf644188910396)) (q (w 0xa8c4fc43818e9a 0x22b469f89f287bb 0x197c2bc8d471ac2 0x17840b082bb0ab6) (w 0x10be03e89150bca 0x27ac217833d10a1 0xbea19ec07d122a 0x31cc424442f8546)))))) (q (q (q (q (q (w 0x5844fc87de8907 0x5841c0885082c3 0x58622684611b36 0x1fd41c0c0b7124d) (w 0x1f7c4fb88ef108e 0x15dc2b8851703ae 0x58423d840b0b62 0x12240cb800105a2)) (q (w 0x197c456865d1276 0x178403e8915057e 0xdbc53a84830bca 0x14b429b85330a76) (w 0x366a000c03f0062 0x28820b0c44d067a 0x58423d840b13ee 0x197c456852d1b8a))) (q (q (w 0x178403e8915057e 0x29d43f180010bca 0xc429b853b06de 0x88c7124161807e) (w 0x14ec3f1800102c2 0xfc01881970a5a 0x2c6c2988ad48003 0x15c2018ca57083a)) (q (w 0x83c0188a2d16d6 0x173c2e08a9104c2 0x19742ad893b0aee 0x2c2415d844d173a) (w 0x295c151824b083a 0x19ec52889f1149e 0x1f42f285e11472 0x30ac44c40318002)))) (q (q (q (w 0x29bc4828a6a807f 0x27d401f84dd08de 0x178429585310a72 0x2b2460841618bca) (w 0x46c15784891b32 0x164c13081211c2e 0x341407f85bd150a 0x2f2c4e38a0d19fe)) (q (w 0x58403e83bb1ada 0x11d422f845d177e 0x15dc2ad4161889a 0x17942e185bd0486) (w 0xe445308e1c832f 0xaf433289d90e32 0x12f426a8a6f0396 0x11bc16e82a3032e))) (q (q (w 0x2efc0b084dd14da 0x113423a845f08ba 0x34a0b0c5e50bc2 0x29c01e4223814e) (w 0x1faa01ec0d301aa 0xcf603e87ed08e2 0x120e3ae84710ebd 0x20b45dd80b70445)) (q (w 0x116418983911032 0x27e450185cb0a92 0x28c453781cb0a06 0x102c53685590bc2) (w 0x186432e893b0546 0x2a9c33089890cbe 0x179419e84830496 0x2984535422389ba))))) (q (q (q (q (w 0x11bc50d83510446 0x584584847b14ba 0xc600085a50062 0x37a449d8b3f0f11) (w 0xafc2ad865d0546 0x2bba0b0c5e50bc2 0x1ddc3fc82a30a06 0x584121824b0fee)) (q (w 0x28ac2bb87e500fa 0x14b429b8a750912 0x1f422684751b36 0x429d853306de) (w 0x9844c241618062 0x7a111c12b024a 0x14ec0b0847b0846 0x149a018c0010062))) (q (q (w 0x244c09384d509e6 0x310451582610bb2 0x11a43168a910b7a 0x163c03e822308ea) (w 0x262410a8dd682c3 0x72c07786610416 0x92c53784490576 0x140428e8365051a)) (q (w 0x29b419e84831436 0x11ec58f893714ae 0x17942f081611612 0xc403e80010446) (w 0x13ce29b85a082c3 0x163c03e84751456 0x14760b080310002 0x256a279c4f30f69)))) (q (q (q (w 0x3bc5b0820b0422 0x108427985330a46 0x1474584847b126e 0x88c018858f02c2) (w 0x2d0a018c00100fa 0x11fc25383d705be 0x2b545d388fb138e 0x12f44f8815d0856)) (q (w 0x58651c8a57174a 0x173c0b085311651 0x19742bb88a71276 0xa8c553855b0cb6) (w 0x17942f089f1173a 0x19ec51c8475089a 0x366c03e8a4f0496 0x260c07f8d0a82c3))) (q (q (w 0x26a41d181df141a 0x28e4215853d1862 0x196c37688fb14ae 0x92c4768a171166) (w 0x2d1c6cd807d149e 0x16f42bb85d51726 0x2d0c5cd82f7063a 0x58423484671226)) (q (w 0x11d451c8a5702ba 0x13ce684874482c3 0x178415189f91c3a 0x14741c9874c8a3b) (w 0x1974330893b1312 0x1f44c583a50412 0x228462043939656 0x262c12583928a3b))))))) (q (q (q (q (q (q (w 0x30407f853d1a16 0x2ea42688c3b015a 0x12f46cd844d144e 0x117428e8223174a) (w 0x1f423a816108c2 0x2ea42c182ba8727 0x29ac51382a30496 0xe4c26e846f067a)) (q (w 0x11d422685e50bc2 0x88c0b084611b36 0x3424408439380fa 0x1fe2291c7351006) (w 0x160e3f587331a12 0x183c0eb82870a45 0x19844c48583124e 0x1f42f285e1057e))) (q (q (w 0x368c3fc458b93ea 0x1ffc3f587770e66 0x3fc29a858b0496 0x289c5d48c3b015a) (w 0x88c5d284bd1b36 0x11d4230845d0a3a 0xe4e0b0839300fa 0x20b42a781310569)) (q (w 0x173c40c87a3106a 0x72c4ec893b0722 0x29bc2bf85810cba 0x2ea4268855b0576) (w 0x289c151824b0616 0x29b4237833d0b0a 0x2e9425e839309ba 0x1f42f285e10446)))) (q (q (q (w 0x11846cd8475089a 0x4c6018800102c2 0x11c405b8c5f1005 0x58619e807d0042) (w 0x27c6258ca913dd 0x5840778447078e 0x16142108a1b1716 0x297452b84dd0906)) (q (w 0x40988b0908f6 0xad629681318062 0x165c15a8537132d 0x11d40988031083e) (w 0x296403e80010446 0x100a15acc6b0262 0x27fc17881030876 0xad423a8131144e))) (q (q (w 0xe4e03e80010446 0x1f943078503101d 0x843ef80b70a92 0x1e403a8a351922) (w 0xe4c25e851d0712 0x26245d289e7063a 0x23c412582bf0cc2 0x88c299852d0a6e)) (q (w 0xad4230845d00fa 0x366c018800108ea 0x4c429d836f14ea 0x28ea1c9c5e50bc2) (w 0x2034409881708fe 0x75c14383a5101e 0x41405689270c1e 0xe4c1958385087e))))) (q (q (q (q (w 0x1dd415f865b0d8e 0x14ec53a88f10496 0x14cc28e852d0a6e 0x403e85e50bc2) (w 0x11d4098836f0062 0xad422e84611b36 0x20441ee8816856b 0x4c21c2c779101e)) (q (w 0x415a8b0918d2 0x88c2908b888727 0x1084584813100fa 0xc400082b508f6) (w 0x179468a40018726 0xf5c51f8b028063 0x11cc51c8a5705ba 0x1382098c00106ce))) (q (q (w 0x23b40e58a5109c6 0xe2c098839f142e 0x110215aca450002 0x22ca1c9c0010716) (w 0x27c456a85c91206 0x16f412185770b1e 0xc846bc8a1711da 0xad4098839f1732)) (q (w 0x42f0844d08e6 0xdec459413194ae 0x23b44d882b58396 0x1f452780010716) (w 0x41c582b486f7 0x23b41c984e0856b 0x29445228b93142e 0x2aa41d989c6874b)))) (q (q (q (w 0x15444e3441f883a 0xad450b8a4b0a56 0x23b451c842b0002 0xe94528841d0496) (w 0x10ee03e8a4f14ae 0x10fe2c78c41126d 0x16646208ad90bbd 0x1106000807d1496)) (q (w 0x28fc47d88f5138d 0x12f437685bd0aee 0x72c45989ed0cb6 0x10fc0ae8441142e) (w 0x23b4125843b13e2 0x17841d2841d14a2 0x295c000838b0bca 0x1f45278a390856))) (q (q (w 0xdec50b43a58262 0x302a1bdc001073e 0xe4c0e588fb01a2 0xdec4f885170ad2) (w 0x23a420180ad14a2 0x10ac52b85e11732 0xb44098807d149e 0x285c18c831f0642)) (q (w 0x41d288ed073e 0xad44f840d1948a 0x35e45cc8243087e 0xc7c50b88ed01a2) (w 0x10ac09883a5073e 0x346000807d14ae 0x223a098c39310f5 0x4068839b17a6)))))) (q (q (q (q (q (w 0xad44ca8888863f 0xff40e589ed1a6a 0x17942f08915063e 0x3441cd838b00fa) (w 0x11dc000437b8002 0x41cb8992874b 0xad4098888887fb 0x17840e589ed1a6a)) (q (w 0x2454000838b0bca 0xecc51b413180fa 0x41cb891b142a 0x93c15a442b81a2) (w 0x21a443c886d0e82 0x1f421588750fe6 0x10ae00080d10736 0x1da448a84bf0d4d))) (q (q (w 0x17843b687650e52 0xe6c1c5807d0bca 0x34421583fd0002 0x1d3422b872a87fb) (w 0xc7c1bd81310e7a 0xff429b807d122a 0x26c45a6431f81a2 0x1d9c3ab87290ed2)) (q (w 0x1f43a7876f0ec2 0xc7c00080d10736 0x1654496891a863f 0xdee000839b072e) (w 0x3441cd839706fd 0x423c83a5063e 0x1d041c98762863f 0x246c43a8c3710da)))) (q (q (q (w 0x344000839b063e 0x14dc25f8a76863f 0xe2c2f285e113da 0x72c03e891d049a) (w 0xe6c5408c6b0e76 0xc7c42780d10002 0x3ac33f431f98d6 0x14dc068437f81ce)) (q (w 0x92c151874e87fb 0x1b9c33288b3057a 0xe2c2f285e11406 0x1ab2215c1cb0002) (w 0x246c1cd839907fa 0x34418f841d177e 0x72c50943fd8002 0xe6c54088491082))) (q (q (w 0x3443bf80010e76 0x214221dc3fd18d6 0xff448f843b19ca 0xe5c1cd8399063e) (w 0x3460008c6b01a2 0x11e41dd820112e5 0xc7e068800108ee 0x21405780b30da5)) (q (w 0x54c0e3815b1252 0x19b433986c30992 0x105420985af08b6 0x18542bd8d610706) (w 0x197c330893b115a 0x37a43b48abf0cba 0x1eec413886b0f16 0x14ac41c87f9111e))))) (q (q (q (q (w 0x1f448a838b0bc2 0x11e44c6831f0942 0xec433540858002 0x2143a383839496) (w 0x216068800108ee 0x11e40688d6d063d 0x2cf4525431f8002 0xff60008479073e)) (q (w 0xc432d845b13c5 0x2afc23f84150826 0x223443e857b1ac2 0x209c435878b0ed2) (w 0x109c04283fd111e 0x1f448a83e301a2 0xe0c4424085863e 0x3440008477010a))) (q (q (w 0x11fc2958864810b 0xb3c376868f16ca 0x116422d865b082a 0x1d8c0188abf0ada) (w 0x21b44388d530f0a 0x123c410887510d2 0x1f448a831f010a 0x2161f180d1084e)) (q (w 0x36cc1dd8a270cd5 0x2cea167c0d10002 0x292c5138a150762 0x21e4448839f073a) (w 0x2160688001010a 0x204a18fc3190805 0xe0e3a488870c16 0x143428184591571)))) (q (q (q (w 0x2adc0e78b97098a 0xa8c0688427137e 0x1d2a0e7c53f1656 0xe0c0e788890856) (w 0x1bb4000838b1316 0x22b432e893b0cb6 0x2afc33089890cbe 0x14fc03e89151656)) (q (w 0x2b245bd828a839f 0xd841de834b00be 0x73c0778449088e 0x344000807d08ee) (w 0x221a0e7c08507c6 0x1cd21cec749056a 0x172c50182950396 0x1bfc382893b1312))) (q (q (w 0xe2c2f085790b62 0x1d2a1fec5030002 0x1f448a83fd056a 0x73e16781ce87fb) (w 0x18140ed829b1ccd 0x152c28385050ce6 0x27b44c484c70b4e 0x72c209865d0cc2)) (q (w 0x1d342bd88b3082a 0x17942f087910ede 0x222c29f80010716 0x225443b882b0f8e) (w 0x225c03e87ff049a 0x73e04282cf039e 0x73c16a82d90741 0x21600080850a7e)))))))) (q (q (q (q (q (q (q (w 0xeec1d887c1086d 0x214230892d0cd6 0x2042c0d10002 0xec40e941cf921a) (w 0xe641cb82dd142a 0x3440e7c1cf0002 0x2160428713010a 0x11845138db3153d)) (q (w 0x74e20e8bbf0002 0x3fc222808914f9 0x73c00089c7080a 0x76e20e81d3177e) (w 0x1cd412582950101 0x3fc22442cf8e52 0x76c1d882dd06c2 0x10745df8001153e))) (q (q (w 0x21406881d30e12 0x10dc2598406886f 0x2efc52589e71446 0x454f81db0762) (w 0x107406881d30e12 0x32b434d41db810a 0x35e42cd826102be 0x17c1d085170642)) (q (w 0x100422480890696 0x121403e80ff0206 0x76c33584410e12 0x10745df81cf0002) (w 0x226068808503a6 0x9844c684df0b85 0x86c1548121023a 0xf940778cdb0bae)))) (q (q (q (w 0x286436e844906d2 0x2cd41de808911d2 0x74c0ed84410cd6 0x21420e8bbf039e) (w 0x216068800100fa 0x29b4044c2a30685 0x29742378a4b14de 0x2141c584dd14d6)) (q (w 0x11742308001089a 0x21b416e41cf81a2 0x21e4044878483a7 0xe2c48688690e82) (w 0xe640e98461089a 0x34422e81cf0736 0x4120e7c00106ce 0x298c06381db80b2))) (q (q (w 0x3bc1dc86490636 0x2a94042807d0d42 0x297452580d1039e 0x298a063c0850002) (w 0x192418d81fd136e 0x120c0b080ef054a 0xee44ee8a8f09ba 0x2a942c280c70cd6)) (q (w 0x344000807d1496 0x31e0428a5d039e 0x26c418dc2b514d9 0x31c5378a6b067a) (w 0xbf47214343810a 0x17742bb828d124a 0x26242a585010bae 0x22cc1c981cb0cc2))))) (q (q (q (q (w 0x178424189b114da 0x2b8c19e838b0bca 0xd0c23780c714de 0x31e0e780850002) (w 0x24940eb83b71799 0x104415189cd1346 0x1e2c3b489b1016e 0x21442580d10bca)) (q (w 0x74c03e87f9111e 0x259c1cb83990736 0xbf6063836f0002 0x31c00083990c0d) (w 0xe6c12687f88687 0x20421b3c07d0002 0xfb449c81df01de 0xd9c446857707b2))) (q (q (w 0x74c17e837b0a2e 0x212c436888f0ff2 0x73c04280d100fa 0x31c1cc839b072e) (w 0x26ec40742fd8002 0x8417e839d07fa 0xd9e126807d010a 0x4c21f6c42b0e51)) (q (w 0x26c415a41318a6e 0x33a44dd839c856b 0x8417e8367122a 0x1fda1b3c07d010a) (w 0xd9c1ce8ceb07fa 0xbf4042807d122a 0xad417e43438686 0x1d2c444807d0ffa)))) (q (q (q (w 0x4c417e42b58686 0x1dbc15a80c70e9a 0xdf42244131856a 0x34409880ef056b) (w 0x4c600080c7039e 0x1dac3ac83eb1b25 0x178451485b10eae 0x290c3fe434380fa)) (q (w 0x197c49188ad0686 0x245410480210cb6 0xf6449c80d901de 0x145c48d837b0aee) (w 0xe6417e8131125a 0x73c06383970736 0x214068800100fa 0x223405b8c24818f))) (q (q (w 0x1fe43b488111bd2 0xfb43b3413180fa 0x10ac6d58380839f 0x73c05b82cf0396) (w 0x73e03e80850042 0x1fdc399860b0fcd 0xe2c03e8383039e 0x2dc62f41cf8002)) (q (w 0x1dbc40b88950f22 0x8409881cf0ffe 0x2a92098c07d010a 0x41cf8a4b144e) (w 0x73e0428a5d01a2 0x29ac0e7831b14dd 0x73e042833d0496 0xa540e780810b09)))))) (q (q (q (q (q (w 0x11bc40180b70496 0x84238833d0906 0x28b20e7c07d010a 0x164401d85bd095e) (w 0x11dc23c891b0772 0x41cc839b01a2 0x31c03e8223018e 0x41cd81308077)) (q (w 0x76a01dc1cf0076 0x11241b0834b18aa 0x214000807d08ee 0x2432098c0d101de) (w 0x31c0008473177e 0x3bc09882b501a2 0xee06880010076 0x13740b0843f0b09))) (q (q (w 0x31c000807d08f2 0x120c068803b08c2 0xe6436e4085810a 0x24b400083970736) (w 0x31e0688461018e 0xec06381310109 0x14c41c988fa8077 0x13740b08584810b)) (q (w 0x90c2bb8030818f 0x41908d790b7a 0x285a018c4dd144e 0x28e40008a4b010a) (w 0x2164768a450076 0xb4c1d986d51669 0x295c0008479010a 0x1bb41e589ae810b)))) (q (q (q (w 0x2bc20a849508b6 0xf6c21783070cb6 0x179433d8aa718be 0x29ec12789f118d6) (w 0x1f4527815d03be 0x29440428a451306 0x29c0ec820c810b 0x382c260890a81a3)) (q (w 0x164c130814d01a2 0x16f422b85c708b2 0x2bd428781970b86 0x27640e58b15097a) (w 0x107401d80010716 0x24ec476867b14ae 0xaec33089890cba 0x92c14a85e50bc2))) (q (q (w 0x34603e8a4f14a2 0x285c1cf841f1495 0x28e452b800101a2 0x1284050830481a3) (w 0xe8c35985670902 0x207420284070c06 0x2cc06c80df0212 0x30d439180ad015e)) (q (w 0x2e640ef8081138a 0x194437680d102ba 0xaec33d865b1246 0x21420e824b052a) (w 0x294452b8a4f1306 0x1f42f285e113e2 0x21601d84e50002 0x25fc50a8d6d12e5))))) (q (q (q (q (w 0x398c1dd833f068e 0x292c53740a18076 0x44958b07076e 0x2b8c52e833d0076) (w 0x196c2bb8651052a 0x93c2f28aa70b56 0x13745718411067a 0x84238880308de)) (q (w 0x1f41d280850142 0x2141d280a10906 0x1fe413c888c81a3 0x401d8a4b00fa) (w 0x576298803a8263 0x4c449f827910fd 0xaec32f88ad0716 0xe8c2f285e1052a))) (q (q (w 0x11e459d815d0762 0x159a098c03b0002 0x27640ef8c350946 0x1d2c449878f111e) (w 0x57454581311102 0x2cec1d183b11496 0x18241d280850716 0x248c000847901a2)) (q (w 0xa5415d865b0dda 0x1f448a85e50bc2 0x68406780868263 0x128c288822b0386) (w 0x1a345b28481127e 0xd743d485af0c72 0x248c37688ad0c2a 0xbfc17d8413082a)))) (q (q (q (w 0x2fbc32d865f0cc2 0x204c1518aa70af2 0x202440087350ef2 0x178409888150fce) (w 0x1394000838b0bca 0xf8c04284270076 0x1f448a80d10c12 0x292c22184808263)) (q (w 0xec435985650ace 0x111c30186ed0746 0x2cc06c80df0cb6 0x2044e282bb015e) (w 0x205c44a829303be 0x1f1c415874d0f22 0x178409888970ffe 0xec27280010bca))) (q (q (w 0x34430483a5010a 0x180a098c07d122a 0x2cc4d2867301be 0x104c20a835d015e) (w 0x156c17d80810f0a 0x1ebc24785e50b56 0x1fcc0ef82951042 0x354c405887100fa)) (q (w 0x2454098887510f2 0x26ba040c0d100fa 0x269437680d91666 0xa5415d874f0cb6) (w 0x1db42f285e1122a 0x1dac03e875703be 0x344040876f0eb2 0x2cea040c3a5010a))))))) (q (q (q (q (q (q (w 0xf2057c3bb083a 0x181422c8673062a 0x12f40a9850f032e 0x72c4ec854b15ea) (w 0x197c30c838b0bc2 0x179455386611312 0x29ba01ec00108f2 0x1374536803d0a52)) (q (w 0xec057833d0496 0x2dc6038c1303b2 0x1e8c40c8831067a 0x2bc26e829908e2) (w 0x8423888030906 0xe9403e80af08de 0x642010c081010a 0x2cec0ae82ab0762))) (q (q (w 0xf6000841d153e 0x1c9c2de40af818e 0xb6416d849b14ba 0x120a059c5a5093e) (w 0x84059803d015e 0x861d280850102 0x2c0a01ecb470075 0x2060008db30776)) (q (w 0x72c29883930259 0xedc5258a6f14da 0x111c52e848315c6 0xf407783a50142) (w 0x21601d80210002 0x2dec14581870225 0x304564803b00fa 0x3bc00088e909fa)))) (q (q (q (w 0x27f2050c2dd0076 0x284095812903fa 0xec0778c7500fa 0x112422383bd0762) (w 0x75c0c240af81de 0x2afc32d86ed135e 0x1614571803b09ba 0x111c1d180af08de)) (q (w 0x21401e80ef074a 0x113401840858042 0x15ac0a840318166 0x112427e84f90516) (w 0x2042378031088e 0xf40778c751436 0x21429880b300fa 0x271a018c03b0042))) (q (q (w 0x2a7c2948a2d070e 0x2cc0008a57083a 0x13d2040c03b0a62 0x31d401d80010a52) (w 0x214018808101de 0xea010c03b0042 0x397a010c0210a66 0x118449680011b66)) (q (w 0xc6010803b007a 0x14c40188a610075 0x30e43cc40318076 0x11241a38c290f3a) (w 0x1f405680ff0182 0x1f6010803b08c2 0xda40c481a51779 0x1aec1d08ae90322))))) (q (q (q (q (w 0x2cd43e088e91432 0xf4230892d0002 0x20624580210076 0x1f454480a10891) (w 0x27d41de808101fe 0x14d42988b3b166a 0x24b400087c10a52 0x8401d803d08c2)) (q (w 0x32cc66e407d8062 0x3bc5c4844709fa 0x118400080c7166a 0xec0108529007a) (w 0x364c4ac89d68003 0x1f400084828043 0x601d85330062 0xc62f785e91121))) (q (q (w 0x222c41f8cdf10c1 0xf671f88608077 0x10cc03ece3310b1 0x449d895f0076) (w 0x17a42f5888e8103 0x2861d18954810b 0x27e2057c2b11755 0x1c3c2778cdf04de)) (q (w 0x235445c89d1155a 0x140c2f582b10962 0x1f2059c3310002 0x37bc6c740c7852a) (w 0x36a2068c0010562 0x2c0a06fc00104d2 0x1c82096c83f0142 0x236c01d41318002)))) (q (q (q (w 0x54626b8b048077 0x3420aec2951c39 0x2cc3c440d1852a 0x9a473040b38f16) (w 0x25fc5b641618002 0x626000869e830b 0x24ec07180b302b9 0xac42268acb01a2)) (q (w 0x37c00080850167 0x34456780c681a3 0x37c04282b1089a 0x9a472b40c78002) (w 0x31e00080c701a3 0x2ca0aec00101a1 0x2ce298800101be 0x2e7451682950d0d))) (q (q (w 0x2b2c49d8bbf089a 0x31c05980010562 0x384c66f40b381be 0x2efc51641918a06) (w 0x27e44848cde832f 0x2ce2f680b28343 0x65a0e7c0010bf5 0xac42268b9d0292)) (q (w 0xa5406f885b0bd6 0x406380b302c2 0x14c401e803a8167 0x22442f982b1089a) (w 0xee00080df0166 0x1e4458183a31535 0x2184158844d173a 0xec06f88910be6)))))) (q (q (q (q (q (w 0xee23a80010166 0x395a01ec0011b51 0xcc451d40b38002 0x25542da8788818f) (w 0x30420a4c0010562 0x7665e584050186 0xac4565895f0291 0x374439c41498002)) (q (w 0x76e000877d1072 0x1cf4104c4bf1a11 0x1b6c42f885710b6 0x415888b90292) (w 0x58424481d90746 0x113406f826903b6 0x5862f8883c8293 0x37e0a480df1b69))) (q (q (w 0x15d20a4c0011cc1 0x7662028c11012e 0x34600080d101bd 0x28aa06fc0c516fd) (w 0x30ec24485710462 0x2efc316891309a2 0x3440edc58f0b7a 0x1222068c15d0076)) (q (w 0xb442b7815d830a 0x5740ec418585a6 0x76620d891282bb 0x20cc4bf80a110d1) (w 0x93e48c81d88143 0xee068803b04d2 0x296a068c915057d 0x17c444b42798002)))) (q (q (q (w 0x23744aa42ab8bda 0x2af40fa8af8856b 0xbee5ce8aa0859f 0x1b1c593847d018d) (w 0x62438783a305fb 0x1de440882a3070a 0xaac401880f102e 0x448a8b5085ff)) (q (w 0x2e7429c801e860f 0x33440c487f88637 0xc1c5ed8cc70566 0x1ac43a6433d8556) (w 0x18ac33282bf0396 0xcf45e18de90566 0x4155844d122a 0xb3a19ec53d0372))) (q (q (w 0xe8c19e42cf8372 0x11ac18d8489164e 0x113401d82fb05fe 0xcf66ed883e85ff) (w 0x105c20184b51605 0x2e7417f83d70d26 0x18ac1268af085ff 0xd0e1eb8ae4867f)) (q (w 0x7a1a3c39113d9 0x2e7417f834b8a6a 0x1fbc667833e85ff 0x14ac2448343059e) (w 0x201c43082ab173a 0xbfc3c0885f0076 0x333c56542cf8002 0xaac5ce801f0372))))) (q (q (q (q (w 0xb3c03e893b0002 0xa8c01d8807089a 0xd2c17f88610f02 0x4b4445407d973a) (w 0x6e61c88088825b 0x1de4155c8110e6a 0xb3e401880f102e 0xbfe06189451299)) (q (w 0xcfe00085ed1595 0xcfc44885f30259 0x6446f485cc825b 0x178c5ed8cc719a2) (w 0xc143878ae7025a 0x10cc203890712be 0xb3c25280d901fe 0x10740cb85770002))) (q (q (w 0x164c00f89c70746 0x271c20e81970ad6 0x216c0dc873c803f 0x20bc430878110b2) (w 0xec226831b003e 0xd2c17d807d173a 0x46d2401f973a 0x7bc0bd87bc80fb)) (q (w 0x2682096c289050e 0xe8c57d419191be 0x7be0008405080e 0xb3e0a280c514a9) (w 0xad640182b5101d 0xbee000852f14b5 0xc6e000853914b5 0xcfe2ba8af711bd)))) (q (q (q (w 0x7d46ca813f0471 0xd2e000804e8687 0xa2a1aec5ed18ed 0x93438b4367990a) (w 0xdee29a8a5a86d3 0x76c40a85f112a9 0x203c403844d11b2 0x11a4233815d0746)) (q (w 0x200c059880b03b2 0x3962059c03b003e 0x57600087eb0566 0xacc1bec539009d) (w 0xcbc33443818002 0x10cc21880e101ba 0x15dc1e8856f0746 0x12fc1b485af0266))) (q (q (w 0xe0424488351c5a 0x243c56588ad12be 0xacc185815d1072 0x58470387eb1226) (w 0x20bc41e877d106e 0x20c440c87a31066 0x576000801f089a 0x215443a85f10141)) (q (w 0x193c0568b828143 0xe8c3158a0d0aea 0x586000844d12aa 0xcfc36c80eb1a15) (w 0xcbe506856f15ee 0x12fc35383910e89 0xcfe43d88850e8a 0x1cf425f81cb068d))))))))) (q (q (q (q (q (q (q (q (w 0xcfc4aa885710b6 0x217c0b08888867f 0x14f419783a3067e 0x12246da84691362) (w 0x7c22680a103b2 0x5860008afe8143 0x57417d80a10165 0x26242c140a18636)) (q (w 0x1fd43fc84bf0bce 0xbec6da80a10ffa 0x1b92050c0010636 0x12fc19785830746) (w 0xacc3fe87f30ff2 0x22d4600833108ea 0x12240508cc7199e 0x11a40ae82fb0636))) (q (q (w 0x4059801f089a 0x2ce000837c8143 0x13a0aec0011cb1 0x4050804f8a6a) (w 0x2860508535116a 0xeaa027c001009d 0x10740ed42fb8002 0x28600f80a103b7)) (q (w 0x28218dcd571c3d 0xad2050c00106f6 0xad640a85f10a5e 0x14e440684bf0a45) (w 0x262415a88111b4a 0x6141d184310d4a 0x200c40788150662 0x36436f41858002)))) (q (q (q (w 0x241c45c8cdf11ba 0x15dc0a48e150dfa 0x17c43ac8259030a 0x1e74401880f102a) (w 0x401e80df178e 0x202c226824f1226 0xec40380a1003e 0x35c406f8a488077)) (q (w 0x1b6448981d91616 0xf62d18abd093e 0x4198871f0861 0xb3c5e382fe8293) (w 0xf424c848903b2 0xee01d80a1003e 0x16e585805b1ae1 0xee0008e570075))) (q (q (w 0x7645e380df05fd 0x7c01e84991226 0x199a01dc0a10076 0x76c01d403d854e) (w 0x6160008e57003e 0xa9415383431aad 0x31b4167811700b6 0x7662c78465077e)) (q (w 0x36543168abb0475 0x11940ec8489007a 0x7662c78c6d03ea 0x6120edc5350911) (w 0x7c050803b03b2 0xee4c8883c803f 0x10d2050c00107e1 0x421941858002))))) (q (q (q (q (w 0x93e000843083b3 0xfe215ac00107ed 0x41f942cf8002 0xcfe0008438865f) (w 0xdda1a1c00106e9 0x41b943478002 0xdce000837886d3 0x2a621bac0011265)) (q (w 0x457943778002 0xdee00088b886f3 0x1cba1bec0011179 0x431543818002) (w 0xe16000890e8707 0x23521c3c0011595 0x42f343938002 0xe660008a7e872f))) (q (q (w 0x2d6a175c00105d5 0x4488439b8002 0xe7e0008ab0873b 0x277a1d2c00118f1) (w 0x42da43ab8002 0xece00088d28763 0x2de2156c0010559 0x465e43b98002)) (q (w 0xf2e0008ad0877b 0x12c21e8c0011401 0x42dd43d78002 0xfae00084e687b7) (w 0x22a2110c0010441 0x458943ed8002 0xfce0008dd487e3 0x322a1fbc0011201)))) (q (q (q (w 0x46ff43f98002 0x1006000899a87fb 0x391a201c0011c59 0x472644138002) (w 0x107e0008e86882b 0xcfa000c0011381 0x14bc3f0442b81b2 0x10c656e82b4885f)) (q (w 0x572219c3a3059d 0xb9c16744358bc6 0x2fc18487b0886f 0x353442444398186) (w 0x378423d443b8662 0x152c0cf84ca8883 0xac4d644438a9a 0x111610c82608057))) (q (q (w 0x1702235c5350fc1 0x12ea237c25d19f6 0xc0e26989210606 0x11c62ee8b110741) (w 0xed2239c1eb1b0d 0x30240df40bd817a 0x137a1dac18301e6 0x72c3a444819876)) (q (w 0x123e0ac84ca8907 0xe1a24dc0eb15f9 0x14ec3f044a39276 0x12c65698368895f) (w 0x1192259cd731991 0x7cc6c044b58746 0x131623084a48977 0x3c60788099131d)))))) (q (q (q (q (q (w 0x131e2b38a73067d 0x442264c4570bed 0x8fc11d814103e6 0x13864628ada89bb) (w 0x2c42271cc05037d 0x39e41574425884a 0x257c12744e79616 0x3d410044f98d2a)) (q (w 0xd0a07ac2af08c2 0x2c6427344fd8d02 0x814214450d8912 0x10a615885670ac2) (w 0x50c09f8d2516e5 0x143e52a8a651616 0xa2c0f98bc10229 0x14460778d6f034a))) (q (q (w 0x118454789dd1369 0x148e12f823a8a3b 0x1dca2a7c535131d 0x15e451445518662) (w 0xe24299834c8ad3 0x12ce259823e869b 0x39c02a853b116a 0x81431d456d8182)) (q (w 0x39c25945718332 0x25ac65f44b38182 0x52a2bdc39115b6 0x52e6018c050242) (w 0x15fe7148ac10c59 0xcfa2c2c3a905f5 0x11fc59b458b8752 0xd7621a835c8b23)))) (q (q (q (w 0xf1a2c9c53b0695 0xd8c1a445979896 0x14ec29681d08693 0x2a440d2865486c7) (w 0x22322d3c5c1042a 0xea442d45ab8be6 0x164a2d8c5f31096 0x17cc70445b58bc6)) (q (w 0x172615382888b77 0x36d22f0c1df1021 0x17cc0e945e58846 0x17de2f988108bcf) (w 0x216a2fdc5f30f15 0x17cc3b446038be6 0x18262f9884a8c0f 0xcfa305caad19bd))) (q (q (w 0x17c0f643ad875a 0x11845d1418d831a 0x10746b28de28c1f 0xd7421a8db50842) (w 0x21f2272c42709ca 0x23c63e46158be6 0x13c41388199003a 0x1c44256804708da)) (q (w 0x21f41d2847f05ce 0x274446288ff104e 0x257c19f89ab0d32 0xcc41d4832f0d2a) (w 0x16d429c85f3003b 0x182427285ab0816 0x11e21a8db5083a 0x14243dc806b1b85))))) (q (q (q (q (w 0x23c29c8614811f 0x13942d58047015a 0x36d420e86090816 0x178c1a58331086a) (w 0xf1c6558596808f 0x26d40778365163e 0x239c05044e596aa 0x92c0ef89c28a13)) (q (w 0x34ec0df87f9025e 0x287c06c80e90202 0xb9c23f85090746 0x6940d485390c2a) (w 0xaa42bb85b9051a 0x274c2eb85dd0b56 0x18242058365163e 0x13942fb83e50c0e))) (q (q (w 0x180c2f185f30696 0x17942f38469008e 0xd746da841d0842 0x318c65a4509886a) (w 0x14245c4858f0416 0x10742f1834b09ca 0x36d421085e708d2 0x10d402386030bca)) (q (w 0x17cc41c404786ba 0x13c442420b8b6a 0x11c2f185f309cb 0x13a023c4350416) (w 0x178c05945098bc6 0xcc429888848bcb 0xb9c2f286148bcf 0x179e2f3833e8c33)))) (q (q (q (w 0x355a30fccbf09c9 0x10fc34b816d035e 0x25a46f18b1f126e 0xe8c1d485ab0c5a) (w 0x180c0238db506ba 0x1154334462b87c6 0x239419f824f01c2 0x2c405a840f081a)) (q (w 0x24bc31582cf0142 0x187c341868512be 0x178c30c8b350bf6 0x21ac41387bb0b6a) (w 0x11c23d838b0be6 0x27ba303c6070c06 0x179a30cc5390a62 0x257c30c85f701c6))) (q (q (w 0x178c30f85fb0d06 0x180c023847b0716 0x3418283a30be6 0xe845888b1f0792) (w 0xd7420388e9080a 0x17cc303884b1b6a 0x11c23d85b5166a 0x2e640598304880b)) (q (w 0x304061843f1686 0xd742f18b35080a 0x11c23d8db50b6a 0xc162f986071096) (w 0x2ecc2ed82a70b75 0x16ea202cdb506ba 0x10fc174825f035e 0x2d0c3168b1f126e))))))) (q (q (q (q (q (q (w 0x212c59a830505be 0x36d42da835d0c0e 0xba6023847b0be6 0xc162cd8215151d) (w 0xa9c0ff87251d01 0xe842248b110bba 0x30c20388e91432 0x11ec43685b51292)) (q (w 0x1c742c785f3008e 0xd7417483050b76 0xba418282611b6a 0x2e8a0ffc35d1b6a) (w 0x179e5c48361009e 0x16ec38e858f03fe 0x36d42da85e3060a 0x11c23d835d05d2))) (q (q (w 0xf944c6867e83ff 0x137c1b08a071712 0x18b42e18d790742 0xba46da85b503fe) (w 0x17cc023847b06ba 0xaa4474847083ff 0x16d42248b5501fe 0xc161ae804708f6)) (q (w 0x121402f8cc10d35 0x385c33f816502be 0x30418c83211af2 0x74c06180bb0206) (w 0x16d418283611432 0x2a442c781210246 0x11ec4368db506ba 0x7fc2f982e9008e)))) (q (q (q (w 0x7fc548858f0bce 0x11ec6da85b50bc6 0x74e1ae82e9008e 0x170454884051d19) (w 0x74c2cc8a8f0e3a 0xba46da804706ba 0x1344027848883a7 0x36d42f189691bc6)) (q (w 0x21b423384611226 0xd740e985f3008e 0xba623f84e483ff 0x178c25e859109c9) (w 0x1184301844d0be6 0x18542d5835d03a6 0xcc423f8398860b 0x16f42bb8509110a))) (q (q (w 0x36d40238615060a 0x17cc3048603089a 0x11840ff85ab0b62 0x7fe2f2835d03a6) (w 0x1a8c13282e90ac1 0xa1c0c3832685d3 0xcc414488850a6a 0xec412780d90bee)) (q (w 0x11342f182e903b2 0x18542d585fb0c06 0x17542bb82f71736 0x7c5a1831d0b7a) (w 0x244c23384610b6a 0x21b40e98db503fe 0xba61ae80470be6 0x17dc14980e30041))))) (q (q (q (q (w 0x2ec07f87f90572 0xe8c50680ad0186 0x170c2ea824305d2 0x16ac5a1831d0b7a) (w 0x180c2fd81ff003e 0x244c230846708d2 0x36d42f9886d03a6 0x10d402385b506ba)) (q (w 0x11e67f85bc8043 0xf0a07fc5990b79 0x29cc0ec41d399c6 0x7fe0eb80d90aca) (w 0x82a0c5c18d0315 0x2e1a010c021086a 0x3ac6fa418d86f6 0xae61d482ce8417))) (q (q (w 0xba600680bf169d 0x582182c989072d 0x115c1f843278396 0xe6656e82ce86bb) (w 0x316a1d8c4a30b95 0x10ec1a143f1854e 0x10d66198386880b 0x51c2e1443b8752)) (q (w 0x2d141c14147847e 0x16f422285c288e3 0x13964e88396888b 0xec628185eb0761) (w 0x79a0fec09f03f9 0x89c11582030116 0x714332864f0576 0x14260c683830392)))) (q (q (q (w 0x11ec2ed85991235 0x49c2cd8b628b23 0x72c6e382be8b37 0x84686865b0fda) (w 0x3434010837b0e76 0x87e10f863c8b57 0x36fa2d8c6890725 0x8b426745ab8b56)) (q (w 0x16ac3e9422d93ca 0x267c28a8246899f 0xa1228acdcb192a 0xcfa123c287048e) (w 0x1fac3fb83a90662 0x128c2e745ab8fde 0x17bc4de87f48947 0x16c438645b58ffa))) (q (q (w 0xe3c1c686728b77 0x244c23a8328871b 0x95407e438f88ee 0x179622b82a30582) (w 0xa4c2f3c02107d9 0x10c621883928bef 0x72c09845fb85ce 0x128e14a84a28c07)) (q (w 0x1c021e5c5790795 0x3822303c14106fe 0x181c304c2a5054e 0x85411d46078272) (w 0x4e44368d591c12 0x18660a0837e8c2b 0x8ec0eb8db11b81 0x99433282bb0486)))))) (q (q (q (q (q (w 0x187e14683850706 0xb9c22b83a90aa1 0x1ac288883910b6 0x16b408289571096) (w 0x223429a88850c3e 0x843c5861914ca 0x21f40a08615034a 0x144630388910286)) (q (w 0xdfc28881410e01 0x154611f85118282 0x6fc303c6791a65 0x144470481a9034a) (w 0x32b230ac21512a6 0x181e4a985110c0e 0x902047c331011d 0x144430a860704f6))) (q (q (w 0x131a30ac95309ba 0x364442833108fe 0x41429a883910fa 0x19fc03b853b0a72) (w 0xea44a981d703e6 0x212c30a8ac910b6 0x144452a888d0b5a 0x19fa263c5110482)) (q (w 0x254c0f982811946 0x131e28884c70482 0x360c1c282651b81 0x2f9413d86068c2b) (w 0x15440f4886d1ab2 0x841c282651b82 0x295429a8539098e 0x3272303c1d70a22)))) (q (q (q (w 0x181c0bd82a70c2a 0x14d41c282651b82 0x131c2888a550a72 0x7cc33f81e903ae) (w 0x3272303c02112a6 0x84263818d0382 0x97c704817b0486 0x19fc0f485510c0e)) (q (w 0x904288895303e6 0xdfc1fa45118a22 0x144405c80bf0cfe 0x181e28882310aa3) (w 0x18560f6834101e9 0x6fc00e81a910b6 0x1da442580730822 0x20e444280c318b2))) (q (q (w 0x2b429d85390a6a 0x7a425d888f0c0e 0x7d44468511046a 0x321c69d401d8aa2) (w 0x181c28884bb003a 0x740c18d00803b 0x2bac288401d8a22 0x86c69645518c0e)) (q (w 0x4e41418df5165e 0x181c288886d046a 0x2c1bf8a65003a 0xa0e2a881830a72) (w 0x310c236820110b5 0x170c2df840b13ba 0xa240d48e0902d2 0x7a4442853b08fe))))) (q (q (q (q (w 0x8e429a81bf03ae 0x14e4446887d0506 0xdfc039884b14ca 0x181c28880ad0186) (w 0x60c008800b003a 0xea427c401d8aa2 0x115c3c4428397d6 0x1394278437f9116)) (q (w 0x13964b2834a88db 0xb1416484eb1049 0x14461e9858889f3 0x1c3c14a84a30b96) (w 0x13f42a5455186f6 0x1626217888c89fb 0xa245dc805d18b1 0x181e0c38c8680bb))) (q (q (w 0x137c16983251bf9 0x8c40f481f51b22 0x20b2192c5390a5e 0x20ec41b88351b9a) (w 0xf542e04619905e 0xae230fcd5d078e 0x743ef42b985ce 0x244c1f886dc8c57)) (q (w 0x329c26984d1001e 0xfc623483f08c73 0x2162324c0bf1ca9 0x1f52328c85d1352) (w 0x1f4c3ee87db1c5e 0xb7467e865f8fc2 0x2b40eb84210816 0x13540f9861f01d6)))) (q (q (q (w 0x192429480c30a5e 0x7a411689851b22 0x35fa116c1f50462 0x8411685c11396) (w 0x197a116c2310a5e 0xffc6538529136a 0x2b41448a830a5a 0x197a1ffc40b0186)) (q (w 0x9ec0c3852b1ade 0x16fc20589dd07fe 0x82c09084d702a2 0x14bc06180eb045a) (w 0x7cc0fa81d7130a 0x2c11a8231015a 0x17c02e41518c92 0x2b40eb865e80bb))) (q (q (w 0x8b60fa80c30a76 0x1d41c4844100b9 0x272c2e1891b18c2 0x102c1a587d90bc6) (w 0x8c40f481f5045a 0x192429d80c30016 0x342202ec537046a 0x1d0c5f4807593f6)) (q (w 0x8b643f8857106a 0x3424253847f0e89 0xb9c34c8989118a 0x38bc41b427b8826) (w 0x107a13dc27b105e 0x20ec42e874900ea 0x342203ac22d04f6 0x20b439d847f1332)))))))) (q (q (q (q (q (w 0x1d44268849108e 0x944283863a87ff 0x2744160854b1a92 0x1bcc37786651312) (w 0x1cec23f83910ac6 0x2124423882d1082 0x1106010875f109a 0x135e2b283a90ca1)) (q (w 0x2b7420f8413105d 0x1c32283c4d70de2 0x21746af841f126a 0x107e28388871076) (w 0x215c4b78d7d17d1 0x124c220841f10fe 0x74380828d07fe 0x5340b7853d0382))) (q (q (w 0x15dc1058ca70082 0x36440a3840b0846 0x2c13485c30b7e 0x1064c280eb008a) (w 0x1b6c2e086ed17bd 0x25bc1168d090816 0x21f443f88350e86 0x5a41058324828f)) (q (w 0x192411a8183037e 0x1f420b4c231130a 0x26240b487311a12 0x15dc26b81030dde) (w 0x30c02e8041097a 0x8c411a864902a2 0x7d40eb81e9015a 0x17042058074845b)))) (q (q (q (w 0x10425e8147045a 0x19240f482350186 0x2b4118815100ba 0x54431581d703ea) (w 0x3424340870c80eb 0x217444687491abe 0x51c03a88871076 0x30c02e8041097a)) (q (w 0x8c411a864902a2 0x75c0fa81e9015a 0x1dd41c884c880eb 0x1cc43ee87d50fca) (w 0xa343ef87d11136 0x82c3de817f0512 0x2c03a83030a72 0x1744c280eb090a))) (q (q (w 0x8d432481510186 0x1d60fa81e90462 0xd0c03581690fa5 0x34241c886db12ba) (w 0x20b4420873b0662 0x12f403a88491096 0x7d40eb805d0082 0x8d411880ad03d2)) (q (w 0x10632480c302a2 0x26ac2a6833b0ac9 0xb3c34c86951312 0xe4429887db05ce) (w 0xea4010889b0e62 0x1f4c3ea85330fa2 0x10429a87df0fc2 0x8c405681f503ae))))) (q (q (q (q (w 0x26d2020c0c302a2 0x364430f84d1144e 0x261473883030416 0x8d411881e903e6) (w 0x3a2424281510016 0x30c1a281ed01d6 0x176324804103ea 0x1741da81a901e9)) (q (w 0x2f040f683450682 0x3ac0208e891ade 0x7a40f981f50186 0x1060a886490016) (w 0x6c202ec3d90791 0x10846fb407582fe 0x51e1c8834681eb 0x19520a8c313091d))) (q (q (w 0xad20b4c15f133e 0x1c6c54e41ed816e 0x1f3415282a704fa 0xbcc1a6422d8562) (w 0x69c1f885dd035a 0xac43e68285048e 0x1f642f189cb1236 0x16e4507823e85e7)) (q (w 0xcac2ed847b09ee 0x2ab40ec833f089a 0x75c0f485670de2 0x14cc3ee847f05e6) (w 0x15b43e983a9045a 0x1f545a9865712fa 0x36407780eb01ce 0x178c4e5891b0fc2)))) (w 0x1f3429b87db0fb2 0x22d8562 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76472675234545006165868600),(4,1338782651207984607975840436797446),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(14,1080966727188471920),(15,1094496220117393614),(16,129),(21,1089990971020664967),(24,138554572284025),(28,3122240455364105195389349438561857214248787978),(29,9298276038911934242894),(30,9335147005211651268781),(31,601708682971479263127449272524),(32,1121499123834839191),(35,75264635318065312367788238),(39,1925182),(40,1139547609419407541),(42,14429921343),(45,1094478076094898315),(46,1103514964244193426),(48,16616688715103144019930474951534026758),(50,85837127803408787347546131),(58,71333560175304735051579531),(62,1523886),(64,69291121041790809157195973726378098714),(66,136355549028477),(68,37783101309053563100700689),(71,371416772350995155627658633295),(80,1540279456911474758),(85,37783396492986990253547545),(87,1441222257891827768),(89,1892414),(94,972895731307700371),(99,109412398870107956041179215),(104,11807033199945849487408),(107,1139544860908798132),(109,14362820694),(111,972895730502393991),(114,145657470096019569166547312004427082432546),(120,70730241049204429214081162),(122,139104932765880),(126,3166841946425577600608726120151796729356886022),(127,1139547610493419733),(131,80273610948643),(136,91819019944070),(137,94018043199622),(138,98416089710726),(139,124804368777350),(140,14905419600110310195234),(141,92918531571846),(142,95117554827398),(143,99515601338502),(150,73450656103665879947215002),(152,8389091376),(154,1324087979945549830),(155,1324114368224616471),(163,12322933991431280402446),(164,32342160285473544417697806),(165,623978908260229533159916683398),(168,297137347494756763937762803746),(174,1974334),(176,8120623152),(180,68915671633577930871070874),(187,1342104577746755594),(188,11843327642267988451354),(194,1558296054712582170),(196,2596457948433337581060219975884860),(197,73148646149317538956542123),(198,70372905386032),(199,1053944578930204810),(200,73450877460084016599351430),(203,9187577558973267247304),(208,309519165923766794971609792538),(214,112163609231488),(218,100617193644179),(220,37783101309053563033591825),(231,27717009467),(232,16107577518),(233,599232500292505204447992463560),(234,131953543487656),(236,1558296054712647706),(237,15436898479),(241,11289668611578937106450),(242,282280555164959807612756787240),(243,2312442300355490579888528234397714),(246,12617969311017995788313),(247,534855082268526168386226962446),(253,950361788171845811),(254,1089987120515678387),(255,54105149440898290397438034),(256,8634067138824709456011),(260,13577348635934461648913),(261,9335079424828693086347),(262,126034796609696959604080660),(267,8486470663288824971407),(271,59822521210098784730594229708680224808),(272,4612194984014522073136),(273,16711983286),(278,76473487247102710580994111),(286,103367400792108542938767439),(291,8633923006042299809964),(295,1558296054712647754),(299,11806492734451031023633),(301,3039567),(305,16644513974),(306,3449203),(310,316947410474810426097557692478),(312,7505387856700126030729720984199195),(313,1414163272303001642),(314,1414163272303001626),(315,1414163272302936090),(316,1491118),(317,2609500284231291517223740150703034027898978326),(321,34760011924706101771714630),(331,11585118260682304167978),(334,15089999657227509891106),(336,842257802512646278),(341,594267438519762566378556964893),(342,38689869460746876463071270),(346,1540279456911376406),(348,103367400792108542871592982),(359,1540278906820018198),(369,1035943925054292115),(370,9187568545176204550346),(372,1089973376687325319),(373,12322888955985366491143),(375,12027664488512367419398),(381,4722780864068645797914),(382,562188345865896851137014916450586490265679),(383,8966085996559346057350),(386,24764219454),(387,1116992771736453180),(390,5111783787408652625982233968566452),(397,76473745663674068514472104),(399,972895731106586825),(403,66528037232657),(407,1540279456911474710),(412,12175256455500821782538),(414,138552290164797),(415,1558295504352788506),(417,1504246261309063182),(418,8929210537655454359691),(419,1504246261309030414),(420,995415378242396298),(421,1425470),(430,8458366497383761163933457907425306),(431,126941195970631135958482956),(433,1695921),(435,6899884020518647644294),(436,1504246261309063238),(441,1504245711217672206),(442,68723637878813),(443,4612231017210124419128),(444,4722645736836559159318),(445,27717009470),(446,4722911482202137542712),(447,1135035756072116315),(448,37783396497502685851615294),(449,28992077886),(450,28186771518),(451,27918336062),(454,123314603015258981840576578),(455,9335097461769741320328),(457,28723642430),(459,28455206974),(460,1932092074401251350),(461,1504253408134668358),(462,100953275899619970961244239),(463,32342381650910976496189482),(466,827016490278240978391219650574),(469,68723436568618),(470,12765664862996902658067),(471,12470404365078758055954),(472,4612208498113751007292),(473,4612194984016132833342),(476,4722888963654916128830),(478,70372703993885),(485,38690238458685345057439806),(486,921139219441970303187357696050),(488,576493741612089370),(491,233104854622267),(493,4612194984015730008106),(494,14020088508102268911645),(495,8486470663288824971398),(496,1094502817254269082),(498,120960977576075),(500,8929291605748087439565),(501,63145347830456800377835441619514777626),(502,70372905418800),(504,139101979762861),(505,38689869460746876731506730),(506,842270998598467723),(507,576493741612023834),(508,188022327369750),(510,4722884429816101527578),(512,41875712504042078660114793303865016376),(513,38690090848697359949873208),(514,827014676889547573699134742542),(521,846820508149126327687409426454),(522,188030850195478),(524,1121521666105204940),(530,9150652531333597339848),(532,503637012723911955489638223225871143288850),(533,1558330689328922698),(535,16242319474),(536,4722762847470307754006),(537,1540347076876484630),(538,4722888963653842223154),(539,12618036865013211848726),(540,4706088545754927845858890942316695),(541,38689906390257224972222514),(543,9335174031209676865718),(545,4103511361042210280158765329497078970909524002),(546,1121523865061081256),(562,1099011913835569335),(565,16242270322),(566,4722848421910810181674),(567,1121515066753458342),(568,70372905418808),(569,968375087236817043),(576,8855486620552029077654),(577,133048558297137),(580,15705358563),(581,16242229475),(582,1859759),(589,129205167079563),(593,4722929492202868949051),(594,1135009922515615898),(597,1562806252214992934),(599,16242040946),(600,12323415951908559994950),(601,7932942225992777425031),(602,1099011912292032595),(604,968389380350853254),(605,842273747041968275),(610,8154447271714434203802),(611,72542449083416266998153279),(613,297137347494716228791800496162),(614,13282196226605859799080),(615,14362787926),(619,7505090787060335931266263843266610),(621,9150666052579047956630),(622,6899911046515867697290),(623,1080992019110232232),(624,15680277460337350688838),(625,76169300311222052193616014),(626,1058448728715903038),(627,4929195050789858443869563278016651),(633,13577857542692556046415),(634,76171514204273410609627340),(635,1117027414004367540),(636,199027308986435),(637,124806113878154),(638,316946806196318514975489785870),(644,21269960407058144568533055516090613794),(646,4929204959146872147566307262546059),(647,8966158054153384050838),(648,13724918087124272259124),(649,13429788193594314154028),(650,76473450263543670596026540),(651,9335151511563212128460),(654,76473487301162949479456914),(656,9187505489833484738763),(657,1121496924475957398),(658,1135039063399415980),(659,1080994218401956012),(679,8080619773467974385802),(680,7545373322991838050063338965524532),(681,309520072839564486373655674928),(685,4612208486565859000376),(692,930969599781064652067789275161),(696,289710916110973534532136140810),(701,2454451368833296762613055762251793),(703,626472924476817994562208727191),(705,13577884615422711234614),(706,38689869393186286123597850),(708,16241279088),(709,12765664862997775466522),(710,10884029392041627942946),(712,76473745596115678473609404),(713,1695806),(714,9335147007963584700620),(715,8929210537655790100622),(717,9335174029561348718773),(718,9335169527061367193780),(719,9298262528113656627335),(720,15436898511),(721,1094498968694874259),(723,9187577552375257735339),(725,7018293144695921571928420030791706),(726,968376736504209471),(728,22482518078),(730,931005871429744064899861381174),(733,316944992623171196288982704190),(740,1139513521673158810),(752,8855274888140710928435),(754,239478371341775608151905998696008444038192888056782854),(755,4161241136),(762,14351864145614343323654),(763,34088820277277),(764,14499438098204019736582),(765,38689426653311919024750614),(766,14315123789751604543522),(767,963869287847886934),(768,14942159955973048975366),(769,68727060520977),(770,15089887040847405711394),(771,129205234262155),(772,9335133469124001595504),(773,15827788350986566361114),(774,3547451),(775,626470808524551736640463814860),(776,3318031),(778,2698716878978810755363339216437230220380094603),(779,3547409),(780,7505090787060779112545627602010162),(781,3547417),(784,3547421),(785,14499591230488700059682),(786,262473513392650549699564290058),(787,14794739135668052885538),(788,14499591248083033849922),(789,131953946189936),(790,1139547611231617208),(791,3186983),(793,3285287),(795,3350823),(796,2821383229065592312338221703088757327256666247),(798,891425031574052344718489354278),(800,139104060145757),(801,3219763),(803,3187015),(805,35063091988392191935791142),(806,3449143),(807,3547447),(808,916148777717326163483845935154),(809,3416379),(810,1026919682631098536),(811,13892731023),(812,80273610948675),(815,4908922549543368172687186186354710),(818,3547457),(822,14942313105852063088706),(823,1035908187906162790),(824,1117027414004408500),(825,15052993570294320398402),(826,1089951383434608754),(828,842273746773524627),(832,3023183),(836,3514703),(841,133605831188693),(853,80273610948636),(855,1116972981198831736),(858,3023207),(860,136355885244595),(861,76473708765686172980248776),(864,1053922586415644778),(867,3383659),(868,3416427),(870,2974043),(878,626472924366164552817562976456),(879,968374536943911051),(880,69521315270132644193656966),(881,1441220604195176496),(884,972895730300936330),(885,284758551601733291994249576486),(893,940909693458729988909940834361),(896,6936818045462168944774),(897,264950301641537240492568870991),(901,1094498968963309715),(902,100949254004974105169363023),(904,284758853980834210783664201807),(910,139104597278893),(915,977399330868134008),(937,80273610948632),(953,227808473316528056540720521230),(970,13872496542763753201752),(972,819735405792378934),(974,837749804301860922),(976,9335174029561080512725),(978,927821796849270862),(980,14315123807345938333762),(982,981864992377716826),(986,9003105606939157643476),(988,284757342233196325944452268058),(990,1026919683100868776),(994,11806492702015236800541),(996,1135006073687965820),(1026,1117010367815032890),(1101,11677868081),(1102,196819561537603),(1103,196819561537571),(1105,136347495833649),(1106,130306826453197),(1107,3383655),(1109,990912328303599755),(1110,3449209),(1112,3088753),(1114,12215238719),(1115,16711983319),(1117,1117021357562339383),(1119,316949223900487379383126261798),(1120,7302553858654636807934968194465862),(1122,3481959),(1123,34760011924705551143452694),(1124,69520134534379144305860742),(1125,2974031),(1126,921139219441970303187357958226),(1127,100615380738099),(1131,131948912025659),(1132,12483739711),(1134,12483674175),(1135,1094477525801844870),(1136,118209782169742),(1137,1139544311555645621),(1138,2028466290842674116885172300431366),(1141,316946806196426614562297086022),(1145,139104596893867),(1147,963850593868234838),(1148,100065357193279),(1150,1441222253529751600),(1151,3481935),(1161,139103523545288),(1162,16644489273),(1163,8929206034605582499975),(1165,125358554357967),(1174,16980418780),(1175,3449175),(1176,3383639),(1179,1139547611231649980),(1181,3416445),(1184,16980418748),(1185,133606032556210),(1187,120409073827982),(1189,9597706318),(1191,102814740168794),(1192,96217603424395),(1193,102816082477195),(1194,38689574245281106435366974),(1195,113811198787734),(1197,1139547611231699122),(1198,3383631),(1199,3416411),(1200,2842967),(1201,34760011924706101771681818),(1202,1058448728716075162),(1205,2941263),(1206,990912328639307915),(1207,8929260079443331440723),(1208,16911933499),(1210,126456320278589),(1211,16912859197),(1212,138554169442365),(1213,13208413754460270542886),(1214,95667310641286),(1216,1035923583082487942),(1218,16711983288),(1219,102816686727315),(1220,3481969),(1223,8634062630277010899082),(1230,1094477526137757862),(1231,102816753819802),(1232,8633918497494601515146),(1237,3416435),(1241,927808049665204302),(1242,120960977617083),(1244,10334953487),(1252,986406529451647123),(1253,14295613568),(1255,136903694032953),(1256,3481963),(1258,76473708765686722736128212),(1259,11585073225236054728730),(1261,139104060145781),(1264,102266326351930),(1268,8929215044004330725581),(1270,38689795660247137822113840),(1274,16107552817),(1276,14020088508102268911676),(1281,13577366650333239574576),(1282,3449191),(1285,118211594215559),(1286,8412710711340798935190),(1288,1116993322700849286),(1290,125358889951436),(1293,136904500256972),(1294,16644513965),(1295,120410617782426),(1300,113643749955257344492765209),(1303,1080963969751326737),(1305,8486326530506415587462),(1309,13356005721448725102666),(1312,1508776247940284464),(1317,132506453704913),(1318,9298280542513307254996),(1321,1135007165749575709),(1322,1094477526070509718),(1330,1094477526070542490),(1332,990912329109119178),(1336,76171477315281164491440278),(1337,3039579),(1345,134705007009964),(1347,13577380161132188794897),(1350,1094498968963555482),(1352,136905573990569),(1353,118211594494102),(1354,1094498968359362743),(1355,101167352160403),(1358,98967724851368),(1359,1135044011537080521),(1361,136903627784342),(1363,1441220604396503069),(1365,120409141239986),(1366,3514715),(1367,124806851911818),(1369,134702725243050),(1370,1139544862318362829),(1373,119861331779735),(1374,1099011914909311159),(1377,9334903784443359903912),(1378,599233709255209296722970951818),(1379,8966176068551893532811),(1380,120409141239978),(1382,133603012305043),(1387,113809789468811),(1389,13208413754460270772294),(1390,3514711),(1391,131955691249870),(1392,2744641),(1395,968374537145409671),(1398,1053937981860438159),(1403,118761685926023),(1408,1139547611231781052),(1409,8486475169637500305608),(1410,1121523865061089449),(1412,136903963369680),(1413,1094478076094898330),(1414,116010826260627),(1415,69521352181640139468365958),(1416,15906570445),(1419,1121529913046130869),(1422,8486321992267675230262),(1423,1139547611231781084),(1424,133602676686911),(1425,1914087023150121030),(1426,14020966716625669046325),(1427,9298276039463033012434),(1430,9187577558973266985127),(1432,1058466323049701515),(1434,131955691233486),(1436,118209178165311),(1440,1441222253462593561),(1441,8929206035155875692742),(1444,120410617757883),(1445,15503573098),(1447,8929061901822569136274),(1449,100616992120970),(1450,120960977551547),(1451,1053937976423866443),(1452,1139544311555596466),(1454,1666466560019808338),(1455,102816485294234),(1457,9335151511563211866284),(1459,1630361895557636173),(1460,76473708765686721662124212),(1463,819754099772031030),(1464,69822218392812213786263690),(1466,626468388938715869480406302854),(1467,76473524199153047258488986),(1469,1089975025887764626),(1470,8929066404872709161106),(1474,118209782366271),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,9335169527061702738093),(1482,73450729886136926427529384),(1483,14020088512500852293692),(1485,8929264583050610270409),(1487,15089945614031377539106),(1488,1666466566462398514),(1489,599233709292125307270466224332),(1490,76171514204269013838307544),(1495,626472924366146514227314466984),(1496,1139539913106481325),(1497,1139547609687875765),(1499,8929066404873044705419),(1500,8929070911221921120426),(1502,1090000867967975594),(1503,16711983320),(1506,932340788095672419),(1508,1121529913046376658),(1511,1080930438539321431),(1515,13355924648406880313355),(1516,1089990971155439762),(1517,12214452287),(1518,3039575),(1521,9298276039463033053394),(1522,626472622208523650349258932396),(1523,981904030141407378),(1524,12618090910408166268950),(1525,12618090910408166268998),(1526,2454451367623817491130021256298518),(1528,842273196279382070),(1529,27808651550416138681237526),(1530,36574175471422335722242073),(1531,1121529913046163637),(1532,103366643761299),(1533,13423288457),(1534,35063091988392191936053318),(1535,1103514961828012178),(1536,126456051843135),(1537,138551150141612),(1538,138551150141617),(1540,6899906535768877908119),(1542,4908912641489139218137072927146134),(1543,98416425255046),(1547,1094498968963571890),(1549,73450582456316567458594962),(1551,8966144560948835467414),(1552,1441222253462552605),(1556,118207634554904),(1558,138551150149809),(1562,11437499272096421175334),(1566,32342566145363964701524006),(1568,1121530462130905270),(1571,69823878784448976383066262),(1572,1878064273109434418),(1573,120410684416142),(1574,1139547611231699154),(1575,100615448510550),(1578,117659959222411),(1580,101167352037514),(1584,1049465171377447046),(1585,139102986346675),(1586,1035947225669755014),(1590,9335174031210079281335),(1591,12322888959833724805134),(1592,111225898279992691517685777),(1597,8338874180054480207926),(1598,19949416044135956002979846),(1599,118209245298823),(1600,120409074057386),(1601,837768498281513018),(1602,842269349062525062),(1606,842264949606695046),(1607,824250001341440142),(1608,986399381686542483),(1609,15503638591),(1611,19109822912278910582534009236425588762),(1612,76473487157030168680571050),(1613,995415378779332754),(1615,819754099772031039),(1616,102266326302778),(1618,788210208400785510),(1619,1089998668676251814),(1620,842270998598467727),(1622,833262149740863630),(1623,977399329055998120),(1625,950362337122140307),(1626,134156727500975),(1631,12322906976431257542726),(1633,96217066496016),(1634,12214329372),(1635,128655075131455),(1636,73147945028910507017592978),(1637,12214329360),(1638,968374534997622918),(1639,119858981978175),(1640,138550679928895),(1641,100067303096374),(1642,13577348635934797389872),(1643,26599578134329822517215302),(1644,9187564045973885362352),(1645,1139540463399272636),(1647,12765628834750780792858),(1651,9187528014429429596364),(1653,1117010367546597430),(1654,891813343278465159),(1655,828762946549137542),(1656,73148092724462484783751307),(1657,134704335896755),(1658,309520072839559982774028304432),(1663,8597218685024632193230),(1664,100616790794378),(1665,968376736503939206),(1667,102815545647238),(1668,1657386792259280913),(1669,6936818041062713122950),(1673,73146875099735434166681735),(1676,13208386729564038815782),(1678,16174759999),(1679,40213893525859272070707472436092682254),(1680,74055635513298410416554126),(1681,9298194954321929101383),(1682,103916131229846),(1683,599232500292500697545736077446),(1684,101167351849095),(1687,133602945056915),(1688,75264635363083714307678358),(1690,9298276032309361516649),(1691,247604330274300416515931127814),(1692,1099011915244781735),(1693,828762948495360138),(1694,1121523862846480534),(1695,9150675058121249792105),(1696,9150639029324163661929),(1697,9150404814659709632569),(1698,136351186878542),(1700,13355924648408021327914),(1701,103366643605651),(1704,13651113095330339184727),(1706,465521978879489530049099808910),(1707,124806650757288),(1708,8412557571359201657000),(1709,1026919682631073959),(1711,1089984367172657233),(1714,15705333935),(1716,113643749955257346237980728),(1717,1099011914909573335),(1718,1094495120471548039),(1720,1094478076094898346),(1721,1094477526137757831),(1722,68915671629080378624761991),(1723,5132063722038993922395282962063532),(1724,136903225057464),(1729,626472622208523650349258932401),(1730,284758551638698843234070356047),(1731,968375087236792467),(1732,1040432681274720431),(1733,15237528568874922598422),(1734,69823878640316744065187990),(1736,9298280542513306992820),(1737,11437499272096421175318),(1738,1121521114201645228),(1739,1139513522210095258),(1742,100615448510488),(1743,98967590600728),(1744,927840490828922958),(1747,1139547611231748280),(1750,98967590600720),(1751,1035926881885814886),(1755,842274297670393994),(1756,2434178864865948503441732438204450),(1757,6863017558368784269427),(1758,992862067351006255389415669826),(1764,8966135553199758000274),(1766,111829881547431942942285874),(1767,1139544311555612853),(1769,7627107077052457967525339045756980),(1772,103916131229862),(1774,8929061902373466005673),(1777,76473745663672971553325268),(1778,136351656124432),(1779,846824135369770964982606528599),(1780,138554572144701),(1782,136904768684089),(1785,73450287285873046319087750),(1786,76472970648196653763477643),(1789,2434178864865653283477311055216692),(1792,13208332681419566997542),(1793,8855491110951476633678),(1794,1117005962520502327),(1798,594245071879327059109264850984),(1799,1139540461855793340),(1800,12359881541468409315402),(1804,8855473044873370263623),(1808,69521167673662056447795350),(1813,76473745663680668939780263),(1818,1040432681274458250),(1819,1094495120403906699),(1822,73148720008353628869181578),(1824,981886981737521210),(1825,1035945570160394329),(1826,8486484108109022879815),(1828,111225787635561995961163824),(1829,100949475365900790123339790),(1831,1053959968669909081),(1832,1035947767908229147),(1833,36574286196933771584536624),(1834,842273747645841542),(1837,19084608424911073897227272737965378333444705984738815713230877),(1839,601709891971126388097375912136),(1844,139102919475402),(1845,968376736571383955),(1847,73450729886136376067539078),(1849,69521167570066619963170950),(1851,8929174493463661822102),(1853,6936818045460759527558),(1855,842258351731556380),(1856,986406528176316550),(1858,1116995522328051832),(1860,73148683042805687247913099),(1863,133605830647955),(1864,109412029908202684592807978),(1865,599229174639565999459250823302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc179c4110cbd 0x1043e9851d0fc6 0x195c08288e1015a 0x1d5414381d703e6) (w 0x8b415887cd0a6e 0x1f8c1a282f28607 0x1045a987d30a66 0x195c08288e1015a)) (q (w 0xac43e681d703e6 0x13843f142f38a6e 0x1f7c1678b050d32 0x3184632847f0752) (w 0x1f743ea852d05be 0x17c29983450712 0x41405680bf16a6 0x1f6c3f082b10f9a))) (q (q (w 0x2bb2192c7d30a6e 0x2e1414583250a66 0xa941538a9d05e6 0x1d5448d822d0606) (w 0x1f643e885e31396 0x139a116c2b10f9a 0x6940828b530a6e 0x7d45c28d9714ca)) (q (w 0xbce15887cd1616 0x195c5a9850f1191 0x1f4417980791296 0xbce11682b10f9a) (w 0x2954181c1450b41 0x39c6e48b5312fa 0x2e1417980ef01d6 0xac43e6822d03ea)))) (q (q (q (w 0xc0c6e4422d8fa2 0xbce0fa8a55170a 0x11fc25481570851 0x19416085330fba) (w 0x97454e89770326 0x4bc3aa85690fc6 0x8ec120824302be 0x1f5c3e587930bc6)) (q (w 0xea43ba87e508ae 0x75c5e2856680cb 0x2314456826500ca 0x1a9435186650c42) (w 0x1f4c1d481d90d52 0x1f843f28457122e 0x25f43ba82f30fb6 0x39c3ea80eb16a6))) (q (q (w 0x1f343e580d901de 0x8e2032c5370562 0x14b429b8243165a 0x15dc3f180390082) (w 0x17345cb85cf06ae 0x186c4af893b049e 0x1e4c5f4869d0d2a 0x1f5c3e782b10f9a)) (q (w 0x115c2f183a9015a 0x129410d85a685e7 0x1f8c02082870516 0x25dc179840b0822) (w 0xd143ea87310eea 0x1f6415887cd0ab2 0x30c3e987550fca 0x1163e58b53008a))))) (q (q (q (q (w 0x2b1c0d285370a19 0x1143f08a651616 0xac43e680c316a6 0x349425240458f96) (w 0x1e432b8e7b03e6 0x1f340228ad7020a 0x8b403287cb0562 0x11615987cb0fa2)) (q (w 0x112032ca1b0b85 0x19e43d240798a76 0xcf2116c077037a 0x6ac16081d90c82) (w 0x7046d08665155a 0x355465686f30de2 0x7a413e83a90c32 0x90441d81d70502))) (q (q (w 0x20bc3d2814114aa 0x41406c80ef01ce 0x14e426e8243045a 0x16b441685e30a6a) (w 0x2f6c02282b11006 0x200c022895300f2 0x9ea179c2b100f2 0x20f420884bf0c2a)) (q (w 0x37640d481d70082 0x14bc380828b1072 0x16b44168535037e 0x299441d875d015a) (w 0x60c29c883501d6 0x1e944a582b11006 0x2f6c17980bf0172 0x60c6048079008a)))) (q (q (q (w 0x2fc05c87a501d6 0x2f6c03c880305e6 0xd2c022c2b1008a 0x9ee020823e80f3) (w 0xbce25d81a51a95 0x5a4181cd571285 0x57c0fa8a65034a 0x352c0894325842a)) (q (w 0x13ec54a433b9ae2 0x4425d809905e6 0x9041928b0a85e7 0x39ba192c1f50476) (w 0xc94747848d096e 0x7d400682f30482 0x504075811085e7 0x7d4120832500f2))) (q (q (w 0x30c6f9434185e6 0x129407580ef017e 0xbcc0fa8127054e 0x32d469c8980868b) (w 0xd36091821b1bb2 0x44a1abc0450165 0x37ca1c4ca6509ce 0xd5c1c480eb01de)) (q (w 0x7d405f80c3069a 0xd161a0834505e6 0xd1402d80bf0675 0x164430743418682) (w 0x32621a2c4611436 0x1ae4145434d824e 0x1124455805f0a2e 0xd5e0798461088e)))))) (q (q (q (q (q (w 0x41213dc27b0471 0x3bc1c4c077017e 0xffe12f827a876b 0x352c082413d827a) (w 0xcee02d833a883f 0x1c9a181c3030ca9 0x3ac73f4417882e 0x10a616b85948847)) (q (w 0x1f2220cac300f9 0x34739448598f6 0xf9622f83e4891f 0x2ba249c00d0dc1) (w 0x1dcc02240af8bda 0xdae1b583e88953 0x8021f4c00d1191 0x3bc744420192da))) (q (q (w 0x3fe21080fe8977 0x3c2210c5e90ad1 0x165c1e140f18022 0x139e15887c48993) (w 0x2e9212bc5f104ad 0x250466d4507977e 0x143e5f680448a1b 0x18920c4c5eb0311)) (q (w 0xac42fb451d8216 0x128e15884a28a5b 0x11228ac1270a29 0x17cc4f64533992e) (w 0x15b60758e928ad3 0x1002116c53b0459 0x17c400040318062 0x100601082bc8003)))) (q (q (q (w 0xf2a201c5ef0805 0x17b425143cb8bd2 0x165612e8bae8947 0x33222cbc0f319e1) (w 0x1cc11645a181ce 0xc62d28030845b 0x6fa269c4d30911 0x355a2d3c0770276)) (q (w 0xfd22edc2a7054a 0x2cc3fa45e981e6 0xcfc2af8d488bd7 0x1154228866c8abf) (w 0x21c400f85d68bdb 0x21022f8c49f093a 0x101620283471c8a 0x1cf442d8e4b10ad))) (q (q (w 0x16c472545f79082 0x187e0948a1a8c2b 0x10d44d584d712dd 0x18961258470886b) (w 0x205231dcc630f79 0x15d2320c75904b2 0x1ef21dfc3bf03f2 0x256c49b8b1f035e)) (q (w 0x1fe4126888e8c93 0x24dc0d78b1e8caf 0x19860e583ec8cbf 0x199e6a488cb06e5) (w 0x25c43bc82a3102d 0x19ae17380a08cd3 0x19de1a3896b12f5 0x47233dce191071))))) (q (q (q (q (w 0x2dc3b240df81be 0x19fe335832f0fea 0x17f2270c4e10d31 0x5542e78b25033a) (w 0x147215ec2bd0576 0x9d4139804d032a 0x9d66b98e6e832b 0x16d228ec0ad06f1)) (q (w 0x155426f468799d6 0x840c643218642 0x6a40d585dc89bf 0x119c0948ce68aab) (w 0xee2346c55508d2 0x8402283a913b6 0x20d2347c1a90356 0x114347847f0b26))) (q (q (w 0x70463887428d1f 0x1a944c4887d0042 0x1a3c1988d85049e 0x1a3448984d5097a) (w 0xea40948555089a 0x3ac69d87dc8d1f 0x17645fc82890b6e 0x1a5e1588cc7101e)) (q (w 0x3640718289101d 0x1a7e01085848d37 0x1a3c3c486970d36 0x11340d481ab0346) (w 0x31c4417468f8aaa 0x7441bd853b0db6 0x12f40e0873d0042 0x4a448984d510b6)))) (q (q (q (w 0x7462aa84610d1e 0x75c35b89ab0ca1 0x176414284a70aee 0xac4022880705ce) (w 0x216442b847f03a2 0x12f423081a30d1e 0x6ac58085550d1a 0x4bc25541d18352)) (q (w 0x16dc06c827b19be 0xb9c2ec82891772 0x12f415880451026 0x841cb44ab9602) (w 0x23fc6af870c8ca3 0x2174446836f0ca2 0x20ea347c55508c2 0x21fc443868f0b26))) (q (q (w 0x12ac0d481ab1602 0x74442e888710fe 0x244c26a81a3024e 0x6a40d58b010d1a) (w 0x4a42aa844d08c2 0x12ae5a1884c83a3 0x9ec0eb812f0c95 0x11fc2bb85b7050a)) (q (w 0x211c42484cf0bb2 0x12ac5a184bd01b6 0x1a34489831d03a2 0x2c0423381a30252) (w 0x155423081a90356 0x38f4303807c83a3 0x11a40d181d10a6a 0x11840d481ab1602))))))) (q (q (q (q (q (q (w 0x2ef4443407d8aaa 0x14b20e8c32b0662 0x6ac580878d0382 0x357c26344d58352) (w 0x23fc24283690a5e 0x8c40c2818d0d4a 0x1fec144828501b2 0xdbc01085c30486)) (q (w 0x84159818c890b 0xb9c0e884848c97 0x84325818d008a 0x135440985c30486) (w 0x68c0e0848b10fe 0x2c04230885d089a 0x155403e81a90356 0xbe4105811c890b))) (q (q (w 0x2fe4142822f194e 0x4840e0864b0ff6 0x6ac58081a30252 0xe1a26ac2430352) (w 0x1a364af864b8042 0x204c15880e3030a 0x170c41d81d109aa 0x1e3448984850a6e)) (q (w 0x11340d1812910ba 0x2c0403e855508c2 0x6320c2c1a90356 0x8415881d18382) (w 0x121603e85c30486 0x12b414d81531a6d 0x262446282c11a12 0x11fc37986ef0cca)))) (q (q (q (w 0x131c42b84d705ce 0x1f5442c8539039a 0x6344178349177a 0x253c00c83630e7a) (w 0xa140eb82310416 0x1eac42988070512 0x64c09481210382 0x17642bb84610346)) (q (w 0x6a40d58b010aaa 0x170c1218021043a 0x11fc40741cd80fa 0x237429c853512ea) (w 0x15942b081d7050a 0xcc45de869a8537 0xd260ec824f0656 0x1994132829b0581))) (q (q (w 0x1141a486a90d46 0x164c401429b8042 0x257c06c83490512 0x2c0414d838705f6) (w 0x7341d4829b8042 0x15dc22681a30382 0x6a40d585550bb2 0x73603e85c30486)) (q (w 0xa2414283a903fd 0x68c0e687790f02 0x17642bb8461089a 0x7360d481ab0aaa) (w 0x6ac58081a30699 0x840e841ff8352 0x7340ff88d91bda 0xf0c0c2848500fa))))) (q (q (q (q (w 0x6a40d58b0108ce 0x158a0c2c55508c2 0x212423f8cdf14e6 0x1f4c29c8535108e) (w 0x90c0eb84df008a 0xa242e1828501b2 0x61406d8841109a 0x2c0422681a30382)) (q (w 0x1f42ec857708c2 0x6162aa81ab0352 0x283469381b505c5 0xbc417b84450872) (w 0x2d0c489831905ea 0x484580807d030a 0x119c0d481ab0252 0x1f62aa846108d2))) (q (q (w 0x6a42aa846716d2 0x7a0c2c1270356 0x1554230818506c6 0x68e1988342830b) (w 0x6d6173847f15b5 0x2a420e6c7851225 0xa4c3be41d18b1e 0xb8e125876083ff)) (q (w 0x1d22178c1b50cdd 0x145a17ac88d1a12 0xbee16882d309ee 0x20b4417843b1075) (w 0xd8e1c88a868693 0x1141a48a1b0b21 0x47411780368787 0xe846bc83190646)))) (q (q (q (w 0xdbc50d847b0202 0x174551820b0786 0xfc401081290242 0x2fe428f871d0aee) (w 0xa14020828903ae 0x17615385dd034e 0xd1436e8a1b01bd 0x4a42cc805d01e6)) (q (w 0x147c5d8871d07e2 0x17740d3828917f2 0x373443e405d854e 0x212c446885b110a) (w 0x6b429d8b3481bf 0x2ec417d83f10042 0x13dc15385dd0a3e 0x1c7402e867108f6))) (q (q (w 0x1142c9405d824e 0x38f2080c36f01e7 0xfc428d81810c0e 0xbee02e8461054e) (w 0x14c50d807d00e9 0x14e15383f10252 0x1f40d985b904f5 0xa2402980690362)) (q (w 0x16742ec853d02f6 0xbec15383f1024e 0xcc427e40538202 0x72c1c886c10f5a) (w 0x1ac1168cc300ee 0x14f400e8d311aaa 0x2fe414280210082 0x14f450e8d3a80eb)))))) (q (q (q (q (q (w 0x215a03acbf900ea 0x217c42c8841036a 0x69c10580748367 0x14c28085d10356) (w 0x118415381290242 0x14e08082fb00ba 0xd2203aca151735 0xa1c47981d70aee)) (q (w 0x20b42c280d90512 0x20bc41d891300ea 0xa9c1f88129008a 0xca20d5c461089a) (w 0xb7c4be8241004e 0xda423b80e70502 0x1a9403588ff020a 0xcc41c8824f0292))) (q (q (w 0x1f7444d87310536 0x82c3ba8b530fbe 0xa9c13481210752 0xbec0d58539089a) (w 0x17442bb80210202 0xfc450d85c30486 0x4a4489805309a2 0x174233812709ee)) (q (w 0x9e02985390fa6 0x8bc17c86391439 0x2fe41058e35022a 0x49c01388f3050a) (w 0xbec02982a70242 0x1f8402e81291226 0x11843ea80530a72 0x9e02e80530a72)))) (q (q (q (w 0x14c01380751225 0x17423083f10252 0x244c5258cd8804f 0x147c30f807d08ce) (w 0x4a402e8027171a 0x35ca013c2a707e2 0x69c0898b01143a 0x9c6b8805b05e6)) (q (w 0xa4c1fb4027854e 0x9643a7405381c6 0xd4c1ad84ea80bb 0x2efc10a831a80eb) (w 0x52649b862d03a2 0x197c49b8c6d0551 0x11fc40641a79b9e 0x2c743fb41ab901e))) (q (q (w 0x85636284cc83a3 0x522116c68906e5 0x72c16041498cbe 0x15dc5b18743051a) (w 0x198c01082591452 0x32a214dc53f0e0e 0x1f6c073810503e6 0x19bc158880d1802)) (q (w 0xac440687db12a6 0xa6c297887c8553 0x36419f8aad0eca 0x50452a896f020a) (w 0x215c19885ad108e 0x14d443d8045076a 0x9c3ed82a900ee 0xa6e60082b1101a))))) (q (q (q (q (w 0x9ec12f8d590481 0x2194013829b1102 0xaa40a082b1101a 0x3f214dcc010fb6) (w 0x115c15185e5038e 0x3f414d888281fb 0xcfc35486650c42 0x25bc43d80d90662)) (q (w 0x295429a810510ae 0x640a08077076a 0x218c3a187870552 0x11401087b31046) (w 0x1f6c3b285ad108e 0x3f660082b1101a 0xa6e2758541094d 0xaa644182a30f0d))) (q (q (w 0x214c4378d511085 0x22179c4970922 0xbe6102808b8116 0x221a17dc435070d) (w 0x21fc44988951c92 0x1d0c6e687448637 0xca66c5865a8647 0x14b21a2c00d1a25)) (q (w 0x26419243498396 0x7d454a8dc9013a 0x75609181d486a7 0x1aaa1adcbe315ed) (w 0x1dd21e1c0b9017e 0x1746b487870a72 0x15e42f7837b0dfa 0xe2c584405d8f1e)))) (q (q (q (w 0x10d60e5874487ef 0x1f8a18fc31f1605 0x2ae3ba87550156 0xcec0758dd90949) (w 0x7d452a80bf16a6 0x12d41cf443991ba 0x299425281710436 0xcc40fa805b01d6)) (q (w 0x39c0c8439f808a 0x10e40a2839f12fa 0x1f8422b84870fba 0x11f429c877511ba) (w 0xd4a0c8cc930b8a 0x23743f081f5170a 0x324c0c88539073f 0x6243ef4191884e))) (q (q (w 0xea4298852b0fba 0x115c4bb80450fa6 0x17140c885390eea 0x102c20e80aa8873) (w 0x115c022833103de 0x340c0358b4b0eea 0x154061823f028a 0x64429c88dd0872)) (q (w 0x26e45f940ab9926 0x14bc00e41918952 0x11415184570312 0x281406388c083df) (w 0x1a0c34286c30d92 0x103c20883730cda 0x11fc082808f00d6 0xea40c8844f08a6)))))))) (q (q (q (q (q (q (q (w 0x31e022833105ce 0x10e612081411a0d 0x7ba21dc2e7118d 0xd4c36086750752) (w 0x109c5578c4f0a6a 0x7be05f80b90b5a 0x1c04145823509c5 0x2fc039818301d6)) (q (w 0x11140f783c2888b 0x2ab412741ef8b8a 0x37341d483310de2 0x19bc47b86750d82) (w 0x412127c1d703e6 0x12944cf8237036e 0xc9429a824f0516 0x10e211bc5ad008a))) (q (q (w 0x341c52a8535049e 0x16b40558045046e 0x8de22b81ef0b8a 0x221c32e83a90101) (w 0x90c0d082c11092 0x704297823f003a 0x36421c8281037e 0x1141b785e3084e)) (q (w 0x295415184570b5a 0x8dc03b85350282 0x1dc08285c503de 0x1d3a040c1ef046e) (w 0x1e243bd8783018e 0x1dfc192878d0a6a 0x22a0d0c7870b5a 0x15842b380490b02)))) (q (q (q (w 0x9941b98d49059e 0x1a8c47f89d1125e 0xcc423f833f0d4a 0x14d43c687890752) (w 0x108c00c814114aa 0x1dfc17381a101b2 0x2043c387710ef6 0xac42d681ef12a6)) (q (w 0x20605582b3008a 0x334c02281b91995 0x331422b85350fee 0xaaa040c2b30102) (w 0x39043bc80450a5e 0x328404084270562 0xb3a040c0810562 0x188449780fb0196))) (q (q (w 0x258c0ec86a90d46 0x38843e9408b8752 0x1141b783a30752 0x1bac30387dc8197) (w 0x349c09087d3055e 0x7a4097898112fa 0x8fc1f48d2903ae 0x109c08280cb0476)) (q (w 0x1f6c13c804506de 0x13fa065c55911ba 0x24ec0c385cf0a02 0xcac19886950fba) (w 0xb9c1d48191059e 0x2b459c8b530fa6 0x1f6c13c80450bc6 0x115c2e2897711ba))))) (q (q (q (q (w 0x156424580810eea 0x29040a340fb8156 0x1cc429487df13ea 0x1f4c17380c70fba) (w 0x32c035824300aa 0x1142f180fb020a 0x1f3c3eb80ab0fb6 0x2043aa85c512ee)) (q (w 0x12240c38d00818f 0x1f841cf8a65064a 0x31c065c8dd04f2 0x31e04080ab084e) (w 0x4bc3e986b71c01 0x295423e8b8506ba 0x109c3f0839f1642 0x2ac3ed80450bc6))) (q (q (w 0x2d4c06c89770eea 0x171446e80c701d6 0x22a07dc08104f2 0x12ca0d0c04505ce) (w 0x3ec0d087d300aa 0x36407380eb12fa 0x25dc22b8755018e 0x1f6c13c85c50eea)) (q (w 0x20604088dd0156 0x123c693802b11c1 0x1141b787d30186 0x32c2ac88dd04f2) (w 0x2ae3408c708057 0x42c0878d490f6d 0x3ee37c8550818f 0x13b41d58b9f0aba)))) (q (q (q (w 0xf5c4e88503052e 0xa541d883830c1a 0x2e7c07d41a18562 0x37ec2a440fb8562) (w 0x13b41d581a10aba 0xf5c4e88989052e 0xec41e983830c1a 0x128c1ac82b1052a)) (q (w 0xc4c07241ef8a06 0x1524124835903de 0xf5c4c486e30442 0xec41e983830cca) (w 0x140c25182b1052a 0xda429b883c81cb 0xad20f7c68909d2 0xebc30083470036))) (q (q (w 0x28ec21680910672 0x130444081ef0ace 0x1f0c3398311062a 0x2b7434488731052) (w 0x26ac1eb89d10726 0xf4c29f8085070e 0x128c15882950762 0x19f440a81750a06)) (q (w 0x11fc26540918d22 0x151404882cd16ce 0x2e7c25183d713a2 0x14fc042850301f6) (w 0x1f0c0e28119102a 0x3512048c8730392 0x275c04883b3071a 0x2e7c07d834b03be)))))) (q (q (q (q (q (w 0x20a43e180e50342 0x2141c1860d10e6 0xa541d883d30a7e 0x222428184a30562) (w 0x9140574091902a 0x2141c186650122 0x21640a82b10a7e 0x223a048c2b107d9)) (q (w 0x1d2c04881cb0a5e 0x205413787e30042 0x324414685e68123 0x68c1a1885d0656) (w 0x221c01083930d12 0x1ec6af883b00d6 0x39603980770cea 0x1994160828d0e01))) (q (q (w 0x21341218c6f0d16 0x14e42d6898710fe 0x39c07282b30ff6 0x1cc41d86751abe) (w 0x84035807b00ee 0x964208850e80f7 0x414241807a81cb 0x25942f487fb1a02)) (q (w 0x204c14587e10566 0x2254040885d0562 0x3ee680824080f7 0x1f843fd81830272) (w 0x1ec6cb86550566 0x21c4143828b034a 0x19d203dc2b11026 0x1daa0bac07700e6)))) (q (q (q (w 0x10443f889301ca 0x5d40828539015a 0x1fec2d681f3109a 0xac440982b30fc2) (w 0x9c007407b80f6 0x14d40df8d83027a 0x7a40408141112a 0x1fec42e867502ea)) (q (w 0xacc07780eb0fc2 0x21c404d828104fa 0x1ec29f82b11026 0x19d405f84388137) (w 0x3ac07387e10ff6 0x1ec15888130566 0x223203dc5890136 0x14e43f0409b8a5e))) (q (q (w 0xdec36d82f482eb 0x20ec02080211a7e 0x14ec5db828b111a 0x60c03d852f0a72) (w 0x1fea0d0c0eb0fc2 0x1ec05c876b0c4a 0x843f08d0b051a 0x2560d08675012a)) (q (w 0x24c43f84371075 0x66c0f385390a76 0x8a4238814f0406 0x1efc125818d0456) (w 0x2b7405687e110de 0x1ec1c1864f0726 0x1dac3fd884d0042 0x9a43f08ced0182))))) (q (q (q (q (w 0x9604a80250066 0xd32019c41103d9 0xffa049c17b004e 0x2acc6ac8be50272) (w 0x63204acb63050a 0x66e2f9807b0906 0xa741d8820708e1 0x92c3b541a1973e)) (q (w 0x72c03d8021031a 0x1f84297888d0e92 0x217438684aa8347 0x14320f3c17510fe) (w 0x90c14685011af2 0xe2c0c683ed0a96 0x1ec010837b0db6 0x34fc17a418d8906))) (q (q (w 0xdec36d853f031a 0x12bc41d807b0042 0x6363f0809b02ea 0x7b612c84110001) (w 0x5d443f84bf05e9 0x7be29f84af1076 0xda442e832b05c9 0x107442682e70e1a)) (q (w 0x21fc257883b10e2 0x1f8429a888702ea 0x118418e81e68407 0x80c23d85c31226) (w 0x224c07a8535110e 0x21c40cd824303de 0xdec36d818d0fc2 0x20ec01083930d12)))) (q (q (q (w 0x1f8404d807b095e 0x6342578d5e831b 0xc6a04dc7e10136 0xdec36d809b0906) (w 0x1ec0108175111a 0x27e428883b082eb 0x1efc0d082b70df2 0x1c3c04d889510de)) (q (w 0x63603d802106f6 0x12f40128d3d1b21 0x63409885491026 0x1b6c121825104aa) (w 0x68c3fd802106f6 0x26c44a850300f6 0x2a9c3c640258b4a 0x221c0ba876b004a))) (q (q (w 0x22341bd846b0cb6 0x26c44a802100f6 0xf9469d4025885e 0x26e055814680f7) (w 0x1d52055c0f30eb9 0x14e43aa40f38a6a 0xe8c17e8024828f 0xf740c483cb0e1e)) (q (w 0x5d628184570546 0x1b6c0c4cd090e51 0x12fc2f780ab06f6 0x1d9420e876d0ed2) (w 0x16b43ab418d828e 0xac43ac853d0566 0x3cc055836f031a 0x14bc3aa40ab828e))))))) (q (q (q (q (q (q (w 0x32fa055c0ab01e7 0x16b43aa41478b62 0xac415987590eae 0x342c14683ec831b) (w 0x84005895301d6 0xe4c344839c8337 0x255c3ae83910042 0x72c0cd8c290156)) (q (w 0x63407987690e52 0x1d9c1c881468343 0x101c29a875d05be 0x68407787610a76) (w 0x1ca40e5819b1852 0x63407987690156 0xef2055c7550042 0x1da4394874f0396))) (q (q (w 0x2ac3ac802101e6 0x3ce0e587288157 0x2ba0c6c021060d 0x7a0cdc2950df6) (w 0x68629d848d1ad6 0x2d8a0d1cc170049 0xb4421241e79aee 0x2dc3fc41ef8a4e)) (q (w 0x84c5b142038ed2 0x217a103c24717ca 0xb3c1d487610822 0x134c6264213856a) (w 0x118422342219b4e 0x8de2ba80248457 0x14bc123c8a3111d 0x843fe82b307da)))) (q (q (q (w 0x93e5328289051a 0x34127838916f5 0x12e4427426f8512 0x1abc04f8c0f1b9a) (w 0x93c012888104de 0x840eb838504ca 0xa5c4c7885e852f 0x9bc357809f1112)) (q (w 0x1ff415985350a76 0x9be13786af03e6 0x217c1098bdd1b99 0x6fc0d482af06ae) (w 0x213c056823505ce 0x1b7c03989530a5e 0x20f45af8289176e 0x75c01288810a76))) (q (q (w 0x93c13785351112 0x25542e383b88353 0x2041cb89d109d6 0xa2a109c0210662) (w 0x27c64041a98352 0x165c562426f931e 0xa760408816852f 0x1532155c0210725)) (q (w 0x2212166c021060a 0x9140ca42e59a82 0x14720cac15503be 0xeec01242f58042) (w 0x7c60f8802485fb 0x92182c56f0049 0x121c01243078ae6 0xc4e46f80248623))))) (q (q (q (q (w 0xb0215fc021057d 0x15641e442c18042 0xc6e2c78024862b 0x16ba18ec0210b65) (w 0xedc01243398042 0xd1e2ac83c68687 0x921a6c3c10049 0x842a543598ad6)) (q (w 0xe1e010854686bb 0x172a1c6c0210a91 0x842e643938042 0x7d60fa8024872f) (w 0x920fcc1f90049 0x8415d41f783ee 0xe76010854c8577 0x29321cfc02111f9))) (q (q (w 0x2a3401243ab8ab2 0xece5938024875f 0x921dbcb210049 0x841bc43bb958e) (w 0xef658f802486f3 0x27521e0ca550049 0x8447543c38ab2 0xf262148024878f)) (q (w 0xdea0d6c0210359 0x841be437b8042 0xe0e010838286fb 0x25521c2c0210709) (w 0x2b3401243cb8042 0xfb6349802487af 0x2e8a1ffc0211395 0x15645c444238ab2)))) (q (q (q (w 0x10a62ac8a9e884b 0x92216c7b50049 0x2ddc012442f972a 0x11162ac8b8a886f) (w 0x1aea136c02104d9 0x840e7444f8ab2 0x114e0108b40839f 0x2d3a233cc1b0049)) (q (w 0x2fdc012446b8ab2 0x120e2ac8bb688ef 0x141a242c0211841 0x8415644878ab2) (w 0xee601083b8855b 0x92245c95b0049 0x35b4012448f996a 0x12a66b580248947))) (q (q (w 0x92255cd730049 0x35c401244af957a 0x12d64ce80248967 0x92263c5591a41) (w 0x15642cf44cb96b2 0x11962328024899b 0xf42268c5591a3d 0xf8401243d18042)) (q (w 0x134e60f802487c3 0x2ef226ac8e30049 0x841f544d78ab2 0x138e49b802487d7) (w 0x92274cdcf0049 0x372401244eb962e 0x13f60108dd289ef 0xfca27fca710049)))))) (q (q (q (q (q (w 0x15646f343f38042 0x143601088be8a0f 0xc21fec02107f9 0x8472d40318ab2) (w 0xc362ac830c8a23 0x9228ec5591819 0x156471e451f9a72 0x14de72f80248a4f)) (q (w 0x9229fce2b0049 0x15646ee45459c6e 0x15262ac85968a8f 0x922a5c5590b41) (w 0x1c2c012454d8b46 0x13d62ac84f48aa3 0x39da1b5c55906d5 0x156469345558ab2))) (q (q (w 0x15962ac856c8abb 0x922b5ce8f0049 0x84068401f803e 0x16e02d802481a3) (w 0x92096c12d0049 0xbfc012403d807a 0xfe01f802485ff 0xea21fc43f0049)) (q (w 0x156425d403b8ab2 0xba62ac82e88977 0x329a221c0210885 0x2994012456d8ab2) (w 0x62e2ac818a8adf 0x183a2b9c5591589 0x15645dc45758ab2 0x74e2ac81d28b03)))) (q (q (q (w 0x922c2cde30049 0x15fc0124589989a 0x13262ac84c88aff 0x14222c7c55917fd) (w 0x8427345098042 0x164601085fa89cf 0x92236c02108d9 0x15644f445939616)) (q (w 0x166601085ba8b2f 0x92218c0210861 0x156430c43418682 0xc0e18180248b3b) (w 0x92192c3250049 0x15645be433b8676 0x16862ac8bd88b3f 0x922d1c0210c29))) (q (q (w 0x156406f45af9792 0x16c6324802481bf 0x1982029c02100a5 0x8423845b38042) (w 0xd8e010836288e3 0x921dfc3bf0049 0x8415e427584ea 0x156401082fa857b)) (q (w 0xbce2ac82f285f7 0x921a2c5590689 0x15640fe41498292 0xd6e1ad802483fb) (w 0x920d3c1a70049 0x34bc012435386a6 0x24e2ac80928b77 0x26a04ac5590129))))) (q (q (q (q (w 0x840a3409b8042 0x86010819a828f 0x79a0cdc1a10049 0x156410341a18ab2) (w 0x81e110802483cf 0xa5a012c24f0049 0x235c40842218ab2 0xa5e05c8c8e849f)) (q (w 0x1566667808119a1 0x1eac429850910b5 0xcc419e45098fde 0x76419f847106fe) (w 0x15641558aad0a12 0x356c1f88a1483b3 0x24540ec84d50be2 0x282c1d185a1083a))) (q (q (w 0x50401a813b0dd2 0x340058269025e 0x14ec297848d01b2 0xd663f80ef0a6a) (w 0xcc419f86cd09dd 0x4ee0228cc7199e 0x4ec1be824709bd 0x5c4140848f0aee)) (q (w 0x59c1b681bf0a02 0xdc1f8804300ce 0x106c1fd8a15122a 0x364205841d08f2) (w 0x14d4005834f0a5e 0x14ec2f8801f0746 0x32fc57082c0806f 0x137c0228cc7199e)))) (q (q (q (w 0x17740b7828d0382 0xe841f88b11001e 0x98c26d89150716 0x11ec16f82f70052) (w 0x17c401b8407087e 0x2b7c18a801f09aa 0x14e4297848d001a 0x31fc07785350a76)) (q (w 0xa603b80c1006a 0xacc3fe8e530ff1 0x169c0e084df1802 0xc14140863b0aee) (w 0x1fe201bc92d046e 0x11fc15987fd0af6 0x331c6008ccb199e 0x4123413b808a))) (q (q (w 0x140401b813b09be 0x28541f8806706da 0x11d423c8915125a 0x2bdc55182df0816) (w 0x14bc24680290812 0x2c29d834f0a72 0x30429a8c7f01de 0xa044a080948003)) (q (w 0x2b9c014c02704fa 0x30463f80010782 0x601a85350a5e 0x120465785bd04cd) (w 0x83c14084cd195a 0x31fc11f83c115ce 0x30401a85390a5e 0x160201bc00100ee))))))))) (q (q (q (q (q (q (q (q (w 0x2560df81d5185a 0x105a09dcadf0629 0x11e448a803106da 0x2bdc551840b08ea) (w 0x5ec03385250276 0x14e4297800d012a 0x14d4005853b069e 0x30401b8559006a)) (q (w 0x31fc077800100ee 0x1cf40ba872a8063 0x37a40e5874b0e9a 0x137c2388979067a) (w 0x156448a835b15be 0x32fc0e5873c806b 0x11c44bc833d1bd2 0x19e155868909be))) (q (q (w 0x170c12584bd0b05 0xdec03386db0486 0x10741fb840705be 0x1564018801f006a) (w 0x3040558001006e 0x14d429d852f091a 0x157a000cc7f01de 0x2043ff40318662)) (q (w 0x20444540358fde 0xdec387403790b2 0x2562bb839700cf 0x20422b860b0555) (w 0xe8c346833e8183 0x36417f8237193e 0x1b044a787a50662 0x45408b853b0a6a)))) (q (q (q (w 0x408e811b023e 0x11c209dc0e701d6 0x2fc464f81678496 0x14ec2ae80c31852) (w 0xa3409d811b01de 0x39c075811f023a 0x45414285390002 0x3ac00080e7190a)) (q (w 0x46e00082a1022b 0x12e208ec5790671 0x2ec08281bb1966 0x2ee08a80010236) (w 0x66a08dcccd0f31 0xbf44da814b0baa 0x1b7c24180730002 0x2ec0c182890516))) (q (q (w 0x1cc0a5411f822a 0x1b7c0c182890516 0x600081150176 0x4ee37386650581) (w 0x12fc66585830396 0x11c41598c010ff2 0x32b42bf8025122a 0x14e42f8848d0026)) (q (w 0x47c5af84830a76 0x254c039852f051a 0xa2400082a70dbe 0x608a80bb0306) (w 0x115c14c83eb04ed 0x2544088402581c6 0xcc43ea40bb98fe 0x1b3c15584ef008a))))) (q (q (q (q (w 0xd2c04087d4822b 0xa74403411f8fca 0xab4406414b8562 0x12fc68c416f901e) (w 0xd740a8838c82eb 0x48e091859482a3 0x335c34c85411645 0x1c44198866b05ce)) (q (w 0x75600087ca8337 0x1fdc3fa81d10335 0x14bc29a87f90a72 0x1fbc1d480450816) (w 0x7660dd826e8337 0x263c2b983d50992 0x66c07785350906 0x1141b782b10fce))) (q (q (w 0x1f9c0ea88b5099e 0x41a5419b8562 0x632123c19b03ab 0x1ddc149819b083a) (w 0x1092123c2470fce 0x5743fc426394d2 0xdec32d80d10396 0x7442bb83b881a3)) (q (w 0x11a42958529156a 0x5441f987f684df 0x140428c81710096 0x20c2ee85810c02) (w 0xa3414f80610232 0x137c2f38251019a 0x53413787f90396 0x11a41f88bb316de)))) (q (q (q (w 0x1fc406885a51436 0xea43f987e90f2e 0x8c1bd86db0c26 0x1d5c058877717d6) (w 0x66c1558add17d2 0x91c267840b0fde 0x32403080f88097 0x38c273845304aa)) (q (w 0x1fc402587e70526 0x187432d87e90f2e 0x1ddc5f5802306f6 0x2b745f487570162) (w 0x102c3f7819b0556 0x8e3998247099e 0x66c3fe81ed0ead 0x8c2308247099e))) (q (q (w 0x14ac51784008097 0x177433f828d0e66 0x286c290836b0fd6 0x98c20587f30096) (w 0xdec32d802308c2 0x91c26782ab15ba 0x91c26783ef0336 0x1ccc03f840080c3)) (q (w 0x17741b48373051a 0x286c290836b0fd6 0x196c34480610096 0x66c3f9837b0556) (w 0x8c23082630656 0x16442f54061848e 0x18402585210fd6 0x1fcc011846104c6)))))) (q (q (q (q (q (w 0x91c267819b0816 0x14b42298b9e8047 0x26d429587e70ff2 0x164417087f50ce6) (w 0x1e5c3f885970fd6 0x10c41bd865b0fd2 0xd4419783a70746 0x1fcc50d845f0eae)) (q (w 0xaac56e8be90fde 0x91c267840b0336 0x4d431e404b8eee 0x18bc35f87f503a2) (w 0x1fe42fe86230a56 0x72c0e381c304a2 0x11143998375154e 0x196c3bb87970fe2))) (q (q (w 0x16941c28a0506f6 0x17d415182bc80c3 0x1fbc22b869f01c2 0x1d5c05880b500c2) (w 0x1e5c3f8804b1436 0x196c3bb87f30fd2 0x8c3ff837b0e1e 0x12e0cd8247099e)) (q (w 0x1ffc3fe891506ed 0x12c205819b0046 0x12e1d183048047 0x9ca004c2050011) (w 0x7342ef40618122 0x139c149817880ff 0x21643c4880f01c6 0x1b1410f83cc8107)))) (q (q (q (w 0x92431386050dea 0x3741d64091848a 0x8a409b82268193 0x15ac04b84d2819b) (w 0x156a04bc4670346 0x19412182a300aa 0x11843bb87ff0766 0xebc2238a1f089a)) (q (w 0x12a42bb82fd07c2 0x26d2068c7f30912 0x3763f9809705fa 0xfc3cc8b3101a1) (w 0xbf450f84190946 0x1fcc04b81a303f2 0x1fcc0778096807f 0xfc23083b2812f))) (q (q (w 0x37404b82fd07da 0xfc24687ca807f 0x25e0758482807f 0x11843ea83310505) (w 0x1f740f783c3089a 0x104416f83ff0a62 0x4fc0b687e30ada 0x1f4c03c87d904be)) (q (w 0x1e63aa82790a56 0x267c5a980e716e1 0x1e454e8d590416 0xb0203cc2790fb2) (w 0xd5c14687d50652 0x96429889f503ce 0x4fc13d87e30822 0x2b45a987550416))))) (q (q (q (q (w 0x1f4c29580791b1a 0x1e9203cc2790fb2 0x253c2c586c10662 0xaea068c0d901ce) (w 0x14e403c40dd849a 0x2b246018c8080f3 0x1e429c811f0316 0x3b43ce40798a62)) (q (w 0x19c4fc40e181d2 0x3e6230892c80cf 0x3bc1da82af0e01 0x2a74158880b01f2) (w 0x4a40958125193e 0x64406c808a8233 0x7342ec844d051a 0xea41988879125a))) (q (q (w 0x1d8c08c88550102 0x36bc2ff886905ce 0x12bc29c85ad0a6a 0x11464f8a9d1016) (w 0x127c16a84990562 0x4a40958125093a 0x11341e588328117 0x14d4434892d0a76)) (q (w 0x84c29d88328233 0x11fc1d481190f92 0x14e443485ff1b5e 0x49409585350002) (w 0x127c25788550252 0x466045834b0932 0x21e209bc08b08e1 0xa3414a829300fe)))) (q (q (q (w 0x1fe24e849f05aa 0xb6c24f84990859 0x22c2d98740829b 0x574436415180fe) (w 0x546405808b02a2 0x22c0ae41198232 0x19420bcc86d02bb 0x26146a1419b91fe)) (q (w 0x4a4092812b0486 0x71e03f84708347 0x73604581190346 0x11c20f3c4210ec5) (w 0x79c43c8941051a 0x21d41c288ad0346 0x53404581190446 0x49409581290bfe))) (q (q (w 0x7540e6880a8233 0x202a08cc1190116 0x21d4126808b038e 0x53604581d5116e) (w 0x2b24694805719dd 0x1294157826703e6 0x4ac07780f911c2 0x22dc08c8129024a)) (q (w 0x5360a687f302a2 0x1f2409b82a30f09 0x46410e81a301f2 0x4de092812b0252) (w 0xb64080804f0845 0x126424f84af05b6 0x21a4033817882a3 0x544226834b0a6a))))))) (q (q (q (q (q (q (w 0x3e43e487850546 0x4a40a681190116 0x4dc3f981250256 0x1fc04585e681f3) (w 0x36b203fc0f91016 0x1fc0ae886d0396 0x1fe094812b024a 0xaaa045c0c50689)) (q (w 0x27d420040c58732 0xb4c1ec819681f3 0x26604c8abb078a 0xb7208cc315003d) (w 0x1fc525412580fe 0x4ae03f8a1a8253 0x4a00ac07f0029 0x1fc007401380fe))) (q (q (w 0x4de03f86dc801f 0x311a0a6c07f089d 0x1fc6ac415180fe 0x5e603f8d7482bb) (w 0x19520d1c07f1b19 0x1fc29b41c780fe 0x75603f8df4839b 0x82a096c07f0259)) (q (w 0x1fc1c741e780fe 0x82e03f8d5a83df 0x16c20b4c07f02d1 0x1fc032421380fe) (w 0x179c1e98db880cb 0x19e1d8806708e2 0x49c12e817904f5 0x49e14a80dc80ff)))) (q (q (q (w 0x1f3a10fc1011031 0x14e43e742238a5e 0x91629d87ce844f 0xda42a0853509f1) (w 0x281447f89d1094e 0xb1416183850ca2 0x1f3a123c7cf0592 0x91c41142558a6a)) (q (w 0x91440c8223104e 0x91e3e785390566 0x20641b483910e6d 0x2b6c35e86890a76) (w 0x209c16482c50586 0x140427c42638a5e 0x28ec4158461077a 0x9be41282c9058a))) (q (q (w 0x4d431a861100e1 0xb0c25384ad0986 0x91c00280030592 0x1a241b483730722) (w 0x9bc36586cf140a 0x98c414853b1032 0x14bc41382c50586 0x1f3c29a82271046)) (q (w 0x4de231813680e3 0xe2c4158e1106d1 0xb0c20e8b090292 0x88c41382c9058a) (w 0xd04038836f003e 0x52612387e9104a 0x5241a9848d0f9d 0x95412387e900e2))))) (q (q (q (q (w 0x257c21583248293 0xb0c062864b015a 0x91c3f482c7058a 0x956038881d0102) (w 0x28ec41183111049 0x1a9446289d115b6 0xc9427f80d9067e 0xb1c16482c50586)) (q (w 0x1fa40fa8223104e 0x20ac0a48829048e 0x206c0618071103a 0x91c3f4882b04aa) (w 0x91c06187e884ab 0x208c27083f884c7 0x206c41482c90586 0x209c0568263044e))) (q (q (w 0xf02131c1490446 0xa9c02d426f896e 0xefc27486590416 0x57c12a814504de) (w 0x98c1e081f50476 0x12c2137c2470fd2 0x1af428686890816 0x9bc4118adb097e)) (q (w 0xb2416282c3003e 0x4bc0a4882900e2 0x98c11d82430782 0xdbc12387e903ea) (w 0x13ea00fc223104e 0x176c259805b004e 0x954038801f06a6 0xf040fa823b02be)))) (q (q (q (w 0xd0412387e904c6 0x208a00fc2470fd2 0x1994242405b8a72 0x1dec39b86a90396) (w 0xb1447080d9067e 0x20041118827058e 0x1fa4038881d003e 0x10ac0824149848e)) (q (w 0x31432580ad12be 0xb1416181491036 0x7c40082b1058e 0x66a038c071103a) (w 0xdcc00f88010562 0xb0c10f807100d6 0x3124325401f858a 0x5264a984dc80e3))) (q (q (w 0x7c16382c900e1 0x78c148847080e3 0x16a431886430c46 0x12b444e8153026a) (w 0xee41c28205140a 0x207c16482c300e2 0xb1c00380030f3e 0x78a0cdc01f048e)) (q (w 0x4d42be86310c86 0x22742b0856702a6 0x1a5446289ab095a 0x1d6c20880a10d32) (w 0xac440085ad1036 0xb2416188230336 0x1fa416380070006 0x7c41487cf048e)))))) (q (q (q (q (q (w 0x10520cdc7cf0a72 0x9042de80ad083a 0x12b444e812f097a 0x2b740eb8577140a) (w 0xaac03883b9070a 0x200415882271046 0x7c16382c90586 0x87e12387e90336)) (q (w 0x12b444e81530269 0x91c00182c90586 0x1914319805b0007 0xe141028a0503c6) (w 0x1c16480710772 0x1f3c00f8247058e 0x852003c21f04d2 0x13e40a986370a82))) (q (q (w 0x27441b484ad0006 0x158437788ff118a 0xb2416282c317fa 0xe00f82cb058e) (w 0x13c42b381530ae1 0x26ac256889d09f2 0x1a6434a88c513a2 0x207c16482c50586)) (q (w 0x209400f82c7000a 0x1ac21c8104800b 0x1a242b3837303ae 0x129c46286bd0dde) (w 0x2b420585bd097a 0x15dc00284150142 0x208c40d85350006 0xb0c00382270b5a)))) (q (q (q (w 0x7c16382c9058a 0x91c3f485a50f9e 0x20640cd821f04d2 0x4f40e34003848a) (w 0x174423d400580fe 0x7e09e800e800f 0x204202dc01d1021 0x22443fc888f024e)) (q (w 0xac402d87de80e3 0x66e29c88dc824f 0x203c39a8391197d 0xacc3f381270a6a) (w 0xac440682e711ba 0x66463e41e3808a 0xcc43888d490192 0x6ac268806f00da))) (q (q (w 0x14a43bc8735101e 0x1a644e8842707c6 0x11411e869512be 0x78c00182b1101a) (w 0x11411e869911fe 0x3422036c2b1101a 0x190425f831d1162 0x1be02282b1102a)) (q (w 0x229c25385350355 0x23740228d090db6 0x39a2064c2b1101a 0x284334832b0746) (w 0x257449882c106d2 0x11437386db0cca 0xda2050c2b1100e 0xa3419582c115c2))))) (q (q (q (q (w 0x118407f85dd084a 0x280c2808817008a 0x32405084bd06ba 0x72c40682e707c6) (w 0x203c09380450722 0x201c15987e70a6a 0x131a050c2b111ba 0x6f403d80ff8172)) (q (w 0x3d406b8dbb0846 0x1141b784610b2a 0xac43f388dd0a6a 0x12f403240f58566) (w 0x140c54b83c700f6 0x203407a8817061a 0x49c02287350722 0x1f9c29a81ab101e))) (q (q (w 0x90c15888dd0566 0xf8c39a806f0142 0x201c022880d05ce 0x1f9c0368d1d024e) (w 0x2ea036c2b30562 0x8fc08d855d01da 0x1541a2851d03d6 0x1141b780c3170a)) (q (w 0x237415982b10fce 0x3b615888048143 0x263a07ac1bd11b9 0xdbc29a80f50aaa) (w 0x3840828951008a 0xacc3f388dd068a 0x34244f040f58562 0x170c45384bd0db6)))) (q (q (q (w 0x23740978233095a 0x1f9c02280db05ce 0x46e15887350566 0xf9424384f508f5) (w 0x6fc064807d097a 0x320c297817d024e 0x6ac39a811b08de 0x2fc081879d0a6a)) (q (w 0x23741b780f50172 0x102c022880d05ce 0x28406d806d01da 0x32615982b10fce) (w 0x40c3ce817d037d 0xacc15887e70172 0x96c1b940f591ba 0xa5c0eb806b1b9a))) (q (q (w 0xba407a846b0482 0xacc15887e705ce 0x18fa081c0450662 0x1340bb81910bda) (w 0x4bc2998c3d01b2 0x1de43ac840f0206 0xb9c158880900fa 0xcc40c983a90816)) (q (w 0x203c0d58003008a 0x52c0288c830a6a 0x102c07680c9100e 0x1f9c05080db00da) (w 0xac440688dd0566 0x52c0708104809b 0x1cc0a0852f0a7e 0x1f9c02683d71a76)))))))) (q (q (q (q (q (q (w 0x1b646e82b30562 0x99c1078219091d 0x278203ec04d11ba 0x2b406180db01ca) (w 0x203446e807d047e 0x20543ac82b30fce 0xb7c4bd407d8562 0x1b6c06188a7080e)) (q (w 0x1bc684840b01da 0x205403e812f097e 0x49c39a880d008a 0xacc15887e71a3a) (w 0x3844a8879c80fb 0x8bc245814b0aa2 0x1f429a848900da 0x1f9c46e8141009a))) (q (q (w 0x33d2036c2b30562 0x2cb440b86690aee 0x72c03682330a7e 0x11468e81270722) (w 0x1f429a880f0e6a 0x237415987e7009a 0xc842de406d8562 0x320c23d857701ea)) (q (w 0x13ac095844d0aa6 0x19a41f280890a06 0x72c3bc814b102e 0x11468e81270722) (w 0x14d4244880f0e6a 0x2fc3ce88dd00fa 0x1f9c026806d0b76 0x1612044c2b30562)))) (q (q (q (w 0x13a4050c21308c2 0x347406180890792 0x13403e85350912 0x237415982b10fce) (w 0x2861e480a08113 0x19a4064c13b1405 0x15412e80a1102e 0x1b4044823f0486)) (q (w 0x1f429a880f0912 0x347409381cb0722 0x1f9c022804d0e6a 0x14e446e82b30562) (w 0x1364032404d91ba 0x38450f85af024a 0x14d424482070296 0x97c2a3823f017e))) (q (q (w 0xacc3f3804d0272 0x49a032c2b111ba 0x190406d88050a1e 0x8fc05680c30a5e) (w 0xacc3f3804d0272 0x1b6158881511ba 0x1cd203ec2b1101a 0x49c037c2b100de)) (q (w 0x1f402a88051a3a 0x1f9c0cd880d00ca 0x2032032c2b30562 0x201446e853900de) (w 0x13415987e704be 0x1f9c09380550562 0x1b4037c2b30562 0x1ec095406d9a3a))))) (q (q (q (q (w 0x33cc0618a910132 0x1b411f8239161a 0x23740268139101a 0x1bc15982b10fce) (w 0x237429c80651a3a 0xc0c10d851e809b 0x12d42b7813f02fe 0x38d4075859303ea)) (q (w 0x6b2032c04d161a 0xd1c16982d70a72 0x1082032cb0d00ca 0x1d543f188ad04b2) (w 0x251c1ee80410e2a 0x15243ee844d0eea 0x47c3f284bb0402 0x1940f98e3503ce))) (q (q (w 0x1f4c02680790242 0x79c640811e80db 0x1b411d8b5302fe 0x14e402680790242) (w 0x30240bf820a80db 0x25f419d80eb0436 0x12ac11d8d89027e 0x11940fa84b507ae)) (q (w 0x196026806500da 0x194036c52b024d 0x1f740dc806c80cb 0x6bc3ba844d09ae) (w 0x1642b28b550e62 0x79c470811f0fca 0x4840bf854b028a 0x68c11f83b71c6a)))) (q (q (q (w 0x30c5c280011cd6 0x196026804500ca 0x159409084611805 0xb44be8981161e) (w 0x9d42a588e10056 0x2e140008e6b047e 0x1141b783e30186 0x251a015c065009a)) (q (w 0x1f8a016c04d0a92 0xe442e985bf0cee 0x1ac02c873109ae 0x1343038187008a) (w 0x1f742948127020a 0xb43ea83a90dd6 0x1f6c01587d305ce 0x75c02680eb008a))) (q (q (w 0x16600580651466 0xac02c802d023d 0x1f540c58c80805b 0x12b435e8add0572) (w 0x8d424d87dd08fe 0x4840b1802d015a 0xb9c026800b1302 0x1943ed802b0fa6)) (q (w 0x132005c12f008a 0x383c26b402d928e 0x1f740c0851b0a4e 0x1f5415383a90dd6) (w 0x5e40eb802d023e 0x2d4c4be823b1a52 0x134022812f0016 0x1943ed802b0fa6)))))) (w 0x17 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429937839),(1,67),(2,9187320822454533054599),(3,1139545411805708496),(4,2373205349243847972272472651284486),(5,55617339994322073914597439),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,80273610948624),(14,1080966727188471920),(15,9187320822455069933703),(16,114859759901112008570535995),(17,119309226369078),(18,940939013525403961419945697309),(19,139100771770541),(20,5132043911671789953787130092413043),(21,118209849516095),(22,120406590734399),(24,7343088965789655503642497999257626),(25,12618117929805699014681),(26,1135026965079121974),(27,1135035763588415551),(28,3122240455364105195389349438561857214248787978),(29,9298276019114752237646),(30,9335110950026084720754),(31,986406528108871734),(32,1121499123834839191),(34,639039),(35,75264635318065312367788238),(37,134155586125907),(38,1523775),(39,1925182),(40,1139547609419407541),(41,50031738830877),(42,14429921343),(45,1080964527627829306),(46,9150148073742861320220),(48,777501304934764180010028122139),(50,127005942538303),(51,2535598340524442599377111909629986),(56,792357796619945124310748627006),(58,1630361895557537869),(60,1040449174217523315),(63,1121499123834855559),(64,8389353535),(65,70730204065604703808323639),(66,74962034730071763123576887),(69,7932937721842857205875),(71,371416772350995155627658633295),(72,33801217365467661710479232388333880489371964375074),(73,1139513521807401075),(74,1103450634357030972),(75,842273197621600371),(76,75264487744113822135902359),(77,34155991682703462462791694),(85,1761304),(87,175930249535544),(89,1892414),(93,7932888173449453944978),(94,972895731307700371),(96,4612167953620597448730),(98,391858252256100374),(99,1630431714076123171),(100,37783101309046964688977968),(101,8486484154293007827007),(102,767611684168092490685460398120),(104,7018293141068443015225189143044183),(107,1139544860908798132),(109,14362820694),(110,1441218405373280311),(111,7505085835300621971024521898885170),(114,36574175471421785496559638),(120,8634062628076712550547),(121,7583703064),(124,1441283833831342140),(125,824256599820648586),(126,126453904359487),(127,74053569468954403520233587),(128,207),(131,80273610948643),(136,91819019944070),(137,94018043199622),(138,15791394807478903201834),(139,124804368777350),(140,66801195282514881545879698),(142,13872514559911175979064),(143,16913219758),(145,9335174029561080242357),(146,14228750536),(147,131953677172799),(148,16174973137),(149,16711885004),(150,6936818041063652671602),(152,8389091376),(154,1324087979945549830),(155,626472924366164547869290889416),(157,202863922315312),(158,1121499123834757255),(163,3948013103325702045758),(164,842274297670394006),(166,9335169523211465982067),(168,8523382168583801094294),(174,842273747646120104),(176,8120623152),(179,34088887443481),(180,6899915544067912818842),(183,579425458482892557694504747046),(186,108203325485551235583762470),(194,1139529467410391213),(196,1657386792259280920),(198,136351656165436),(199,1053944578930204810),(202,6368961373795883989433495803322417),(203,9187577558973267247304),(208,626472622134709627167687671923),(211,9335174021863827759218),(212,74961887160650264221007992),(213,8634112156672665083962),(217,59487983428382150590640564383324520527),(218,886401642377635721902182555727),(227,98967590625448),(230,71032878391039900127920242),(231,3383355),(232,8634112154473641828406),(233,569518312498392242719450267763),(234,9334894775043940892811),(236,4746626127258277456415639538360458),(237,15436898479),(242,282280555164959807612756787240),(246,9335043359741347086361),(247,1139538263906238600),(248,99517816004722),(250,102816619585650),(251,100617327632498),(252,102816350888050),(253,950361788171845811),(254,950359589014364275),(255,113254932652091),(257,1080963973643952151),(260,13577348635934461648913),(262,126034796609696959604080660),(267,8486470663288824971407),(272,4746626129676830125962894312071283),(277,139102919475354),(278,1932087675817869326),(283,124258908258418),(286,103367400792108542938767439),(295,131953878499389),(299,1441218405373124625),(306,3449203),(310,34760417753075723381891134),(312,7505387856700126030729720984199195),(314,69520134538887693346193522),(317,1121499123901980838),(333,7343118675746135497015423893323846),(340,138553900974141),(341,3506238),(342,4243233078742872473638),(346,1540279456911376406),(348,103367400792108542871592982),(349,175926021685304),(351,175926021652528),(352,175925887434800),(358,508963937866727472),(359,1540278906820018198),(369,119852807692343),(370,9150666053128802877545),(373,12322888955985366491143),(375,12027664488512367419398),(376,487322567697236210098364656279447784841295),(377,1666451723256750181),(378,680077632351952946),(380,2373205349243847972272472986828806),(381,579425459663488706752232800306),(382,120410953375858),(387,134154512908402),(393,842271545871089778),(397,139104933027954),(398,1693419987324829752),(399,8486475169637500330190),(401,916146359717649097129231532048),(402,842273745968218226),(403,66528037232657),(407,1540279456911474710),(413,6936818045460558168178),(414,138552290164797),(415,1558295504352788506),(417,120410819158130),(420,62126366629905),(421,1425470),(422,120410684416114),(425,8338910223695779127410),(427,76473708756678423365509259),(428,134704335839346),(431,126941195970631135958482956),(433,1657386792527716369),(435,6899884020518647644294),(436,1504246261309063238),(441,1504245711217672206),(444,279253966913945622),(445,3383358),(447,1135035756072116315),(448,37783396497502685851615294),(449,3539006),(450,3440702),(451,1657386792527921232),(452,100617059254407),(457,1711436585663037500),(459,1711436585662906428),(461,1504253408134668358),(462,1657386792259289136),(463,175925887459376),(466,827016490278240978391219650574),(469,9298280537014675341427),(473,9298276030116244635762),(474,986391135013691527),(476,522480785270915134),(477,8670811988389457387634),(478,1139547610761887858),(480,842273746773524594),(484,1139542662825287794),(486,921139219441970303187357696050),(488,32989308665882),(491,101167351881842),(493,4612194984015730008106),(495,8486470663288824971398),(498,14698520715),(500,8486344547653704138899),(506,842270998598467723),(510,517946946456313882),(511,1745070),(512,175926021685296),(513,4464621029226359275576),(514,827014676889565655717609332750),(521,846820508149126327687409426454),(527,846779544618819726),(528,113643639274792352479641625),(530,8117553798412569755763),(532,1135044009322422387),(535,69520134538887693346340978),(536,396364600662540310),(537,1540347076876484630),(538,128650444619825),(539,76472675608380615521681522),(540,6899906540167461298326),(541,284757342270103324890753482774),(544,1139514621990125736),(545,500915584819723041118006952914951292125218),(553,175925820301337),(565,6863013045421294633075),(566,481939041164967978),(568,4161241144),(569,968375087236817043),(571,1121520564580032626),(576,8855486620552029077654),(577,6899902034917157068915),(580,15705358563),(581,1139547610090455154),(582,1859759),(583,134152365400178),(585,8486488680436113793171),(589,129205167079563),(594,1135009922515615898),(597,842274297670066290),(599,1099002566443196530),(602,842274297670320242),(610,8154447271714434203802),(611,74053569468954403721560179),(613,1139534962686836850),(615,14362787926),(619,1062978718233084019),(623,4161208368),(625,1139547609687883890),(626,1058448728715903038),(627,175925820325917),(633,13577857542692556046415),(635,8338910223695174844530),(638,931043344219167655751412285492),(643,846820508149536202534379257943),(648,2329664114094884505091516547099688827202001722914122252317),(649,13429788193594314154028),(650,9335137971623983227054),(651,9335151511563212128460),(657,1121496924475957398),(662,3959816221),(665,2332742054721546701964535277076506),(674,986406525961592946),(675,6863017558368448749683),(678,1017931725567844466),(679,8080619773467974385802),(680,1017933924591100018),(682,7785363769252576936051),(686,569518312461471699435135221875),(692,4169432579004231516208),(694,1044962120431878259),(695,842273747041992818),(697,579422134970316159343226077299),(698,626468390119487666072776704115),(705,13577884615422711234614),(706,76473745587107379573063794),(708,1139547610090717298),(709,12765664862997775466522),(710,10884029392041627942946),(711,1103481976277581939),(712,3800425643785434152982),(716,32342566113845914806902846),(717,9335174029561348718773),(718,7505070978810781986970028349177906),(719,6899902032168378056819),(721,34155954825249060804501518),(723,792729753094529159),(725,7018293144695921571928420030791706),(727,1121520566325100658),(730,931005871429744064899861381174),(733,100616455217266),(740,1139513521673158810),(752,8855274888140710928435),(755,4161241136),(762,14351864145614343323654),(763,827016490278295077662042480654),(764,14499438098204019736582),(766,14315123789751604543522),(769,68727060520977),(770,15089887040847405711394),(772,9335133469124001595504),(774,3547451),(779,3547409),(781,3547417),(785,14499591230488700059682),(787,14794739135668052885538),(788,14499591248083033849922),(789,131953946189936),(800,136351924568121),(803,3187015),(805,3407934),(806,3449143),(807,3547447),(808,3473470),(809,3416379),(811,1117024661197946937),(818,3547457),(819,264948790447315183715521740814),(820,16912957501),(821,12618036865563303231567),(823,1035908187906162790),(828,842273746773524627),(829,8855473096552094556231),(831,103371643899028217363316815),(835,931005871429888218022766116918),(836,3514703),(847,4243165518152533000218),(855,1116972981198831736),(858,3023207),(864,1053922586415644778),(867,3383659),(868,3416427),(897,264950301641537240492568870991),(902,100949254004974105169363023),(937,80273610948632),(970,13872496542763753201752),(976,9335174029561080512725),(978,927821796849270862),(980,14315123807345938333762),(982,981864992377716826),(988,284757342233196325944452268058),(1103,196819561537571),(1106,130306826453197),(1107,3383655),(1112,3088753),(1114,12215238719),(1117,1117021357562339383),(1122,3481959),(1126,921139219441970303187357958226),(1127,100615380738099),(1136,118209782169742),(1138,2028466290842674116885172300431366),(1145,139104596893867),(1147,963850593868234838),(1148,100065357193279),(1151,3481935),(1162,16644489273),(1175,3449175),(1176,3383639),(1187,120409073827982),(1191,102814740168794),(1193,102816082477195),(1198,3383631),(1199,3416411),(1200,2842967),(1201,34760011924706101771681818),(1210,126456320278589),(1212,138554169442365),(1214,95667310641286),(1219,102816686727315),(1220,3481969),(1223,8634062630277010899082),(1231,102816753819802),(1232,8633918497494601515146),(1237,3416435),(1241,927808049665204302),(1252,986406529451647123),(1255,136903694032953),(1256,3481963),(1274,16107552817),(1282,3449191),(1288,1116993322700849286),(1294,16644513965),(1295,120410617782426),(1321,1135007165749575709),(1345,134705007009964),(1352,136905573990569),(1353,118211594494102),(1358,98967724851368),(1361,136903627784342),(1363,1441220604396503069),(1365,120409141239986),(1366,3514715),(1367,124806851911818),(1389,13208413754460270772294),(1390,3514711),(1409,8486475169637500305608),(1412,136903963369680),(1414,116010826260627),(1444,120410617757883),(1449,100616992120970),(1450,120960977551547),(1451,1053937976423866443),(1454,1666466560019808338),(1455,102816485294234),(1457,9335151511563211866284),(1466,626468388938715869480406302854),(1488,1666466566462398514),(1511,1080930438539321431),(1515,13355924648406880313355),(1523,981904030141407378),(1530,36574175471422335722242073),(1532,103366643761299),(1533,13423288457),(1536,126456051843135),(1538,138551150141617),(1543,98416425255046),(1562,11437499272096421175334),(1568,1121530462130905270),(1573,120410684416142),(1575,100615448510550),(1578,117659959222411),(1580,101167352037514),(1585,139102986346675),(1591,12322888959833724805134),(1600,120409074057386),(1602,842269349062525062),(1606,842264949606695046),(1609,15503638591),(1613,995415378779332754),(1618,788210208400785510),(1622,833262149740863630),(1634,12214329372),(1635,128655075131455),(1637,12214329360),(1642,13577348635934797389872),(1653,1117010367546597430),(1654,891813343278465159),(1663,8597218685024632193230),(1664,100616790794378),(1668,1657386792259280913),(1669,6936818041062713122950),(1676,13208386729564038815782),(1681,9298194954321929101383),(1690,9298276032309361516649),(1693,828762948495360138),(1700,13355924648408021327914),(1707,124806650757288),(1714,15705333935),(1731,968375087236792467),(1737,11437499272096421175318),(1738,1121521114201645228),(1742,100615448510488),(1743,98967590600728),(1755,842274297670393994),(1758,992862067351006255389415669826),(1766,111829881547431942942285874),(1778,136351656124432),(1780,138554572144701),(1792,13208332681419566997542),(1793,8855491110951476633678),(1794,1117005962520502327),(1798,594245071879327059109264850984),(1808,69521167673662056447795350),(1825,1035945570160394329),(1831,1053959968669909081),(1832,1035947767908229147),(1834,842273747645841542),(1856,986406528176316550),(1858,1116995522328051832),(1864,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x159c3ea83a30455 0x14a43ee847f1b9a 0x26ac37e84210fca 0x49c15a86951262) (w 0x1d5407282590822 0x1f8c05680eb03ae 0x9ec11f8c590472 0x1f4c173804d0016)) (q (w 0x11403287db0056 0x12bc54184488017 0x32c2b7848900be 0xcec09080eb0776) (w 0x12ac13a842f12fa 0x1f5202cc065009a 0x2c02c406d811e 0x2c05c83e88017))) (q (q (w 0x524005c065009a 0x36dc0054059809a 0x1341fa806f809a 0x1ee02c82350016) (w 0x261c03d80eb1a75 0x49a03dc04d0016 0x3674337852f01ca 0x1940758e85189e)) (q (w 0x2fc056800b130e 0x1ec026827b00b2 0x342435a81b480fb 0x12fc07287290ece) (w 0x24c42094089808a 0xb04602865b06ae 0x2243b28e4304b2 0xa340e0804d008a)))) (q (q (q (w 0x96409d8d088113 0x211c3af873b097e 0x49c685828d0112 0x6fc29781a90382) (w 0x1bc0c180730a6a 0x9ec25a823900fa 0x194026804500f6 0x2fc056800b0056)) (q (w 0x2584068400b80b2 0x253c29a83530572 0xdbc05680bf155e 0x3ac0058055008a) (w 0x22015c04d01de 0x158400d80490162 0xdcc6a482cf1b9a 0x23fc4e8892f04ca))) (q (q (w 0xcc423f86a50d46 0x1d4c36080d10752 0xdbc158894f020e 0x13407380eb0566) (w 0x26001804505ce 0xdcc2b0804905f1 0xcc423f8d491b9a 0x11417382b30562)) (q (w 0x7a00dc0030752 0x393c013888900a2 0x2c02a804d006e 0x99400d40378816) (w 0x1a9435188ff13a2 0xcc4299858b0212 0x6e1d4804505ce 0xc2c1808bfb19d9))))) (q (q (q (q (w 0x258c3dc845111ca 0x1d9c3c480370162 0x15400d88670f6e 0x2400c82e701b2) (w 0x13407784a10a6a 0x146005804506de 0x1e2401b80390e89 0xcb419883330ece)) (q (w 0x26ac063833f05e6 0x1a5430d89d112be 0x14415c869d0d32 0x36402a82430752) (w 0x13407785350012 0xde001800b008a 0xe6c03a850b06bd 0x18a43118063066a))) (q (q (w 0xc5c09a86310bf2 0x56c05380a90146 0x35406984ad094e 0x186c47f88c513a2) (w 0x104c34e8699125e 0x11417384a10566 0x322028c00308fe 0x21840e083910546)) (q (w 0x14bc04981bf024e 0x10e4007873d0502 0x104442f813d00fe 0x50403b8243008a) (w 0x3bc00587610f02 0x14bc093400f809a 0x57412040598396 0x14bc0d04063809a)))) (q (q (q (w 0x21840138063027a 0x164160828d0546 0x50400582430e7a 0x1242784059809a) (w 0x18c42fc833506e6 0x12b42538153026a 0x196c4ae88a70d8e 0x3c02880b100b2)) (q (w 0x1e043b0885908fe 0x6401b87ab10a6 0x90c15985350012 0xb9c02680ef0016) (w 0x26001802b008a 0xac00481f50871 0x10445fa4009809a 0x365428a87e3024e))) (q (q (w 0x57c244803d1aae 0x1541e08353025e 0x1d5402282e70942 0x3e026811f0016) (w 0x53400fc07f003d 0xe405888e50616 0xffc013861b0e62 0x115422883330d3a)) (q (w 0x1344b187b9047a 0x1f5c02282e70486 0x2c3aa80190f26 0x7c3f1402b8006) (w 0x1d540268411004e 0x1ee40158b56803f 0x1f543ba800f003e 0x245a9897d023e)))))) (q (q (q (q (q (w 0x3bc07580d9008a 0x1e2004c04d01ce 0x1543ed811f004e 0x2402680ef0016) (w 0x2fc29c80fc801f 0x39c0758ca4804f 0x240078027009a 0x10e40a287da801f)) (q (w 0xd4c08b8aaf0782 0x154004800f03ea 0x39c07780eb0016 0xa421c4009809a) (w 0x14d41e088510a5e 0x313c42081410102 0x39c00487d311ee 0x15402680eb01de))) (q (q (w 0x3e1c480098016 0xd9a013c0090209 0x13401380b90462 0x1543e9800f0012) (w 0x19e447b40278016 0x3c0138073189e 0x2c02a804d0fa6 0x3954004828a8053)) (q (w 0x3c026802700e6 0xae00580550fa6 0x9c01581b70051 0x9e00580550fa6) (w 0x60c00785bb0225 0xcc43334029809a 0x12fc04d402b808a 0x13201bc0450396)))) (q (q (q (w 0xe6004800b133e 0x19bc12f80e50d5d 0x49c05680b91b3a 0xe40e3852f020a) (w 0x60c01481bb00f2 0x154026800f02f6 0xa601380090016 0x7bc2808b550229)) (q (w 0x4a456e84a50aae 0x14f417382b507fe 0x1141b787db0612 0x2fc056899f00aa) (w 0x8c45a9849b0fba 0x10440268009020a 0xe6013800b0eaa 0xf633289f50581))) (q (q (w 0x1f5423e8d490da2 0x154121804506a6 0xa3424d87dd0016 0x126004804d050e) (w 0x14ac02484c50891 0x5ac3f1803900f2 0x4c12f816502da 0x2d4c118817f00be)) (q (w 0x1540268105133e 0xa400581710012 0xe625f831c8027 0x14a449881270dfa) (w 0x90c022836f0a0e 0x1263ed80270016 0x49a01bc0370e61 0x1f8c01bc0370a52))))) (q (q (q (q (w 0x2c0c08a9d04be 0x9c3ed82e7009a 0x8843ea4051808a 0x1f7423f802b0cf2) (w 0x5c4005805506de 0x15c5a9832500d6 0x2402680290026 0x144022802705ce)) (q (w 0xa4009806b0fb6 0x23cc2db856c8057 0x884089811f005e 0x1e433c8a1d0302) (w 0x2c02a804506de 0x4c02b8b53064a 0x4e004804d0052 0x134009899f0055))) (q (q (w 0xda009c0090016 0x1044024894700d6 0x15bc54e825f0fc6 0x9c3ed82e70eaa) (w 0xa2c118899f008a 0x2c02680090026 0xdcc01e868a8053 0x135c082832b00d6)) (q (w 0xa3401481af0a52 0x90c14582890462 0x134009856f0016 0x9c3ed82e70012) (w 0x7c0474029808a 0x47c3ea81d516ea 0x134022836f0442 0x9c004800b00aa)))) (q (q (q (w 0x15bc09081050fba 0x1b200fc009009a 0x134022836f0442 0x9c004800b00aa) (w 0x1f8c20881050fba 0x7a400f8a9d04be 0x15bc01386790482 0x1d5402680090026)) (q (w 0x7e01487db0016 0x882013c28b0099 0x4142e4811f0a62 0x7cc118801f00f2) (w 0x154022836f004e 0x2c00480130ade 0x254c72a401f809a 0x4c005828b0462))) (q (q (w 0x7c0078009009a 0x3c0de8c8c8027 0x13400580130466 0x1342208286801f) (w 0x4c117815f0012 0x5a200fc00f0016 0x7c08f8aab034a 0x4c117800f004e)) (q (w 0x26026800b0012 0xb45a480ad0865 0x31bc1b4806b0656 0xd8c36d895d1262) (w 0xb9c29787f90722 0x133c15985391802 0x2402688b50002 0x76447c400b808a))))))) (q (q (q (q (q (q (w 0x1141b78953128e 0x22d4026853501de 0x11841de400f8012 0x315407285730ffa) (w 0x1d5c00780ad01e2 0x2c28085030ffe 0x1fe429c8c011996 0x3bc29a852f198e)) (q (w 0x133c159804506de 0x2402688b50002 0x274414d83688017 0xae434c88ff118a) (w 0xcc429787f903a2 0xb9c3f78535198e 0xacc00585391802 0x13445a8001099e))) (q (q (w 0x1622007c0450012 0x123429780010132 0x13400580350a72 0x4e00488b50566) (w 0x1ff400fc0e50ead 0x14e4600800f0026 0x4267852f0ff2 0x1341598009116a)) (q (w 0x1ff400f87f8801f 0x22d400084cf0566 0x14bc009c009009a 0x14e400488b51802) (w 0x324a00fc009116a 0x2f9c3d040278012 0x123c2c4858503f2 0x9c29a852f0912)))) (q (q (q (w 0x22d4000801f0636 0xacc004800b006a 0x36f437a401f809a 0x26ac46683690736) (w 0x1a6434a83cf11fe 0x10ec17382b9011e 0x14e41988c0103a2 0x14d42978cc70ff2)) (q (w 0xd42e287f1008a 0x133c00f83a9001e 0x1fbc02688b50002 0xc00482b30016) (w 0x14e4600400f8b4a 0x22d4007852f0026 0xacc675400f8012 0x13400488b50002))) (q (q (w 0x16d445885828027 0x14e460084bf122a 0x1141b7852f0ff2 0xacc00487fd116a) (w 0xf242c240138026 0x14e4600808f003f 0x14d42978cc7091a 0x22d400084cf008a)) (q (w 0x2400580350fde 0x3c056804d0566 0x185c04340278026 0x1c3438180f70d16) (w 0x33c1c881cb0036 0x1d5c6628ccb016a 0x133c1f387ef008a 0x1fe429a8cc7001e))))) (q (q (q (q (w 0x14e43d085851802 0x1234013840b0a5e 0x4c00582b3006a 0x13400488b50002) (w 0x43c70087b28013 0x241a5400b8212 0x4e00482aa801f 0x13a00dc0090705)) (q (w 0x2405940278012 0x2412784708053 0x7600e89a08057 0x170454881f104c1) (w 0x224414c8095060e 0x287c115812b0f16 0xd340748447089a 0xdea016c0091022))) (q (q (w 0x3a4115402f8012 0xa542384035869a 0x204432b80351122 0x25201ac009043a) (w 0xd340fb8307052a 0xd201bc0091122 0x2042016c7f9005a 0x111c2268461006e)) (q (w 0xb61a6802d01d2 0xb4006831309c9 0xd6004801101d2 0x8dc24485391341) (w 0xb40068313006a 0xb600880e9069a 0x27c00880e90a9d 0x124a01ac0090696)))) (q (q (q (w 0x340088c0f02a2 0xd201bc0e9013e 0x3a427280358202 0x894167403d8012) (w 0x19ea022c009055a 0xe8c2b380450a76 0xcac4e4844b1096 0x192c2368add1356)) (q (w 0x14e443e847f0556 0x221400e89a10ff2 0x5c40168011007a 0x2407480350516) (w 0xb60048166803b 0xaa01ac47f1109 0xdc6c3803d8486 0x112a01bc01d0202))) (q (q (w 0x14e41d2832b161a 0x1a24080802b0486 0x414035801d0556 0x3a400780371096) (w 0x1da201bc0090172 0xac01b87f90496 0x2434f401d803a 0x139c46783d0806f)) (q (w 0x1e2c127804581c6 0x241bd865b04d2 0x13612584e68093 0x13e24584cb04cd) (w 0x7442d80b90091 0xdec32d804c803b 0x743fc878b0ed2 0x148c447401d8012)))))) (q (q (q (q (q (w 0x11c43fc82590172 0xa1c1468609005a 0x7440880e70ed2 0x16c07c40498012) (w 0xdec016865b0ff2 0x743b480491bd2 0x442540498012 0x92c1bc834b0406)) (q (w 0x1240eb8e550ff2 0x20443b48011001a 0xafa006c009003a 0x24200401d8012) (w 0x14600482288093 0x2a9a02ac0090575 0x241c040578012 0x16e004838480b3))) (q (q (w 0x194202fc0090c95 0xc3d440638012 0x1b6001862880cb 0x17e2037c0030be9) (w 0x2413640798006 0x1f600482ac80f7 0x179a03fc0090771 0x2420140818012)) (q (w 0xe0018510810f 0x137a044c0090ad1 0x2412b408f8012 0x2660048590812b) (w 0x166204dc00908d9 0x24218409f8012 0x28e00485a28143 0xbea053c00908e1)))) (q (q (q (w 0x2402e40a98012 0x2c600481ec80bb 0x632059c0090599 0x2417a40b58012) (w 0x31e00481468173 0x312064c00901b9 0x240b740c58012 0x33600480cc8197)) (q (w 0x1c2033c00900cd 0x400740098012 0x1c6642800e8003 0x3792067c1191935) (w 0x199404080550396 0x1bc03240d18036 0x3464462806280cb 0x3560a0800e81a7))) (q (q (w 0x3a06ecd65001d 0x1dc00740e18306 0x564147844280ef 0x2cc04780810db6) (w 0x14bc00740b3805e 0x19ac2bb804a81cb 0xcd45eb404b8f2a 0x2940ee820c81d3)) (q (w 0x188c14782530b0e 0x4d4318807900da 0x2314132809080db 0x16c047847f0522) (w 0x584098808100c6 0x1e63dd886b110a 0x4a037c06f0bf9 0x1fe2052c2e7045a))))) (q (q (q (q (w 0x83c18340ed8bc2 0x1743c540f18432 0x6fc007405d8f22 0x3de246800e81eb) (w 0x3d2042c085112d 0x120c00740f98382 0x17541cb888a81fb 0x40e146844d0aee)) (q (w 0x3a083c17b001d 0xa540164113825a 0x45e0a1800e822b 0x16ba08cc139001d) (w 0x34ec007411b8686 0x48615b8194823f 0x49e2bb81d70151 0x17c4d580ed01bd))) (q (q (w 0x4c409080ae81bf 0x17c329802f0cb6 0x19e14a806681db 0x1e5c3f387f70ff2) (w 0x163406641218fe2 0xa4414781c9019b 0x4b6121808e8253 0x1ddc3fc829301a1)) (q (w 0x4a609480c881a3 0x4e632b824d0109 0x77c0b0824d0251 0x21f443187b30fea) (w 0x16c326802f0cb6 0x13b4289809a8253 0x1b5c37c83cd04d6 0x99414782910c0a)))) (q (q (q (w 0x674276409b80b6 0x53c069413b82e6 0x29c047809b02ae 0x14141c3409b88fe) (w 0xd9428b407580ea 0x181437c84fc81a7 0x125c24a8392827b 0xbf454981cc827f)) (q (w 0x9240e4801c8283 0x50e12e8472803b 0x16220a2c25f0a8d 0x4ec048414783b6) (w 0x129a048c47f0136 0x3b4445409b939e 0xe8c5ae40ed90ce 0x52658181970277))) (q (q (w 0x175a03cc09100f1 0x15dc1d18517114a 0x1f1a048c5630ace 0x42c08787b707b6) (w 0x52e06087fe821f 0xe40a6c9b31079 0x20e441a883d1c0a 0x2244012878a8073)) (q (w 0x122c0fd858882a3 0x1cac012873c82a7 0xe4404f40258e9a 0x22240198766813f) (w 0x21841c880c68067 0x22443a6883f1a46 0x1ce039800e82af 0x3a0acc1bb001d)))))))) (q (q (q (q (q (q (q (w 0x33b4007415b836e 0x58e656800e82bb 0x3a0b2c953001d 0xed400741678b4e) (w 0x24e049800e82d3 0x3a05dc0bb001d 0x5140074097812e 0x51e0a3800e828b)) (q (w 0x4f2007c08b001d 0x1bf40e481c5051e 0x9340178161014e 0x72c1c880888117) (w 0x20444018735097e 0x139c3c74089901a 0x33fa09ec02f0cb6 0x5862e185c11742))) (q (q (w 0x5ae24b84910ac5 0x5b6334802d0155 0x5be3b786690059 0x3320bbc1cb011d) (w 0xa44147814f0212 0x193c053808f186a 0x16c132816b0036 0xb4c09b40cd83be)) (q (w 0x4a60948880826f 0x2340e2828f00dd 0x23c05381090266 0x6c3278c351b26) (w 0x16c13281df02d6 0x1be017865b003a 0x28143dd807910f9 0x77c0b5805f0d92)))) (q (q (q (w 0x5da03cc05b04ca 0x20443ac87350496 0xd601a887c811b 0x1363b3804d0f11) (w 0x336066824b0ec9 0x1184048804d08fe 0x16c132802f0cb6 0x13604681df004e)) (q (w 0x24644186030e85 0x1dbc074824b00dd 0x159c02f86c9107e 0x77c02d826508fe) (w 0x45407981308213 0x40407680910212 0x234013804d01db 0x224408a87688213))) (q (q (w 0x136046804d0212 0x20a023c41d008d 0x20a084c0271176 0x9c20e81610486) (w 0xae405b87668107 0x21640848083099e 0x2b7410e883710f6 0x16c13281df0026)) (q (w 0x3a41774083804e 0x21c0378133061e 0xf34126817515b6 0x17f431386470dea) (w 0x5ac02f86c9140a 0x159c017865b003a 0x77c02d826508fe 0x1e8a00ec291051e))))) (q (q (q (q (w 0x21e08587ab1d22 0x196c064806107f9 0x77c00d860d005e 0x37340d9859c80c3) (w 0x21c030801d07c6 0x994502821d0252 0x9c02f86c900b6 0xb8c037401d83be)) (q (w 0x133c2ce8dcd01d2 0x158c1d18577008e 0x99410e847f0ace 0x77c02f86c900b6) (w 0x1714041801d019a 0x9c026808d0202 0x1e412780c8803b 0x196c2e2801d110a))) (q (q (w 0x760468027005e 0x11e046802701da 0x74023816d01bd 0x76013821d009a) (w 0x10142fb83910645 0x76014801c808f 0x122c0a982110b35 0x37400e8027043a)) (q (w 0x18625f808a809b 0x2bc43b8d350115 0x43c00e8139010a 0x874017865b0012) (w 0x182004c08d004e 0xac4ba87830ee2 0x245405384e7027a 0x234014802f0cb6)))) (q (q (q (w 0x13410e801d0b8a 0xa4004404d804e 0x1d440334009809a 0x45409f87670ed2) (w 0x5bc017870f052a 0x1694013804d011a 0x26072801d0012 0x162a00ecc6302a5)) (q (w 0x9940098aad04e2 0xea402f86c900b6 0x222c21a8130809b 0x1be16b813680c3) (w 0x204439a864102ed 0x124c74080ba80f3 0x11ac08b855d0186 0x20e080800f0186))) (q (q (w 0x2874133818f02c5 0x2406887e6810b 0x4042498082810f 0x205432080888117) (w 0x2c43ae40898202 0x2c40c4408d907a 0x2be0588765097e 0x2c63a583490f1d)) (q (w 0x1b6c230808d015e 0x380c02c408d839e 0x12fc0da803b107e 0x225a01dc063118a) (w 0x18401d874b0c06 0x224013808d0122 0x21c04580db0202 0x139c0e5872a8077)))))) (q (q (q (q (q (w 0x2c341218079011e 0x3c06183df0aba 0xec00d8665010e 0x82439a400f8202) (w 0x40440a8803101a 0xcdc176806c80b3 0x2b6c03a819f072a 0x3354040839d009a)) (q (w 0x72c04a847f02ea 0x2439c8837105e 0x27444c4805f0202 0x12fc44f801b0cca) (w 0x13ca026c063118a 0x12fc013804d036a 0x2c403188c51312 0x72c4ba8080809b))) (q (q (w 0x134036c74300bf 0xbcc031898900b2 0x16c132800f01b6 0x34235400f8076) (w 0x2b45e780988077 0x221403e812f0076 0x22c06d867b004e 0x21f40808839010e)) (q (w 0x1ea026c00f111e 0x216c04180db179e 0x20e443e888f009a 0x404043800f001a) (w 0xc7c09d8516801f 0x524168847b0852 0x13602d8265083a 0x113423080210ffd)))) (q (q (q (w 0x73c026865b0e1e 0x22c01387e703a2 0x3c0808009083a 0x67c128858c809b) (w 0xd8c0478081026a 0x1cd40e5839105d6 0x6ac25384c30eb2 0x200c17380270196)) (q (w 0x404004879b1012 0x18c46288ff1312 0x139c0e8809a80eb 0x1fac3bb82e7004e) (w 0x231408080090046 0x1e600d866500c6 0x1ce40e581ff0101 0x3fc00b408b8202))) (q (q (w 0x1ac1c885b902ba 0xda423d83010086 0xd8416883e5014a 0x1bc21285750656) (w 0x23fc091846101ae 0xb9c013814500c6 0xa00bc10101b6 0x1cac3a684c10a86)) (q (w 0x7140e584a70e7e 0x184040847f0392 0x2c17380170cd2 0x1d403c80270116) (w 0x18c4e888c501b6 0x3c026802f0e1e 0x72c399400380da 0x1ddc149800b8102))))) (q (q (q (q (w 0x1e9200bc0090fce 0x6c2021c7ad0572 0x1f40ad80690206 0x23841688b09000e) (w 0xc640138185025e 0x2740e985bd05be 0x120420383ab0aaa 0x50c00a80bd1546)) (q (w 0x107404180c30022 0x514080802f0e1e 0x102c4e7808e800f 0x1cd403d81cb1a12) (w 0x1b6c0808803100e 0xa4c0224011805e 0x16fa00ac73d0e56 0x1ac25e8243098e))) (q (q (w 0x72c0518d09011e 0xbc36d865b002a 0x1cf2022c0110116 0x2b415c87810692) (w 0x36c008808b008a 0x4c56e8017000e 0x52003c003001e 0x243fa80c300be)) (q (w 0x4600d8665101a 0x2cc43d82e1018d 0x1d0c0e58391004e 0x20342d2801101b6) (w 0x215c08088350f66 0xe0078003000e 0x284205803d0b85 0x4bc25e803b015a)))) (q (q (q (w 0x221401a807d094e 0x36c46280270cf6 0x3443e808300c6 0x2400780030ff2) (w 0x11840d340038202 0x15140788084800f 0x30c71082170282 0x404004803f05fa)) (q (w 0x34242088728801f 0x2b7405884bf0096 0x4c04589890dfa 0x462448063005e) (w 0x3c01380db0112 0x1da2007c06d0006 0x3c447802b04b2 0x122c230801c801f))) (q (q (w 0x169400481210ffe 0x1cfc033874c802f 0x72c21a87350e5a 0x169400386690102) (w 0x383200ec0f7004e 0xc2c0e1845b08b2 0x4ac09287470042 0x1da408f845307ca)) (q (w 0x2244332870f02aa 0x6c017852d0486 0x20443c5802b000e 0x46c00b8551003a) (w 0xc007802701ee 0x3e0eb84f6800f 0x23c29682590f1d 0x30c00a80ab0396))))))) (q (q (q (q (q (q (w 0x262402c801b0cca 0x56043800700c6 0x75c4ba8e5107a1 0x5406d84f70022) (w 0x18c4c480590912 0x460038003004e 0x1841cf81cb0049 0x6c30686650cd2)) (q (w 0x4c556802f0e1e 0x7dc0af804e802b 0x5400883d70b76 0x18c4c480590912) (w 0x21c0038003004e 0xf440b981e48023 0x38c0298253067e 0x22141cf81550662))) (q (q (w 0x204441c885b111e 0x93c3c5802b10d6 0x6c33280090022 0x4040138013155a) (w 0x122a008c003000e 0x4841e887ff03ae 0x1f9c3bb82930b4a 0x1ddc24480e30012)) (q (w 0x243f380270fde 0x2600880070006 0x69c00f854d019d 0x9c24481470792) (w 0x72c00a8734802f 0x216c0a88884802b 0x19a404080151022 0x1c0018027002e)))) (q (q (q (w 0x1c3c00d860d0012 0x4040098aad005e 0xe07280290022 0x1d743b082b90ec9) (w 0x262c78b62800f 0x222c17288bb0239 0xbc37e87f71112 0x3f40fe898e8023)) (q (w 0x560018b5f0516 0xa00bc2a50005 0x3bc001401d8626 0x9607580028043) (w 0xa015c2810005 0x39c001403584fa 0xf614280028077 0xa01fc2890005))) (q (q (w 0xa2c0014045850e 0x1360fa80028097 0xa027c1070005 0x7e4001405381c2) (w 0x17e13f800280b3 0xa030c4370005 0x11dc001406797f2 0x1b633c800280d3)) (q (w 0xa037c1650005 0x3a140014075930e 0x1ee089800280f3 0xa03ec4a50005) (w 0x5a400140838c56 0x21e13d8002810b 0xa020c0410005 0x167c0014089883e))))) (q (q (q (q (w 0x2361a980028117 0xa048c0930005 0x1c400140939902 0x6000800280e3) (w 0xa04ac0970005 0x1400140979caa 0xe4a38002800b 0x1122005c00b0ff1)) (q (w 0x10f4271409981a6 0x4640434035806a 0xa3401f409b84be 0x1fbc74887ea807f) (w 0x2401e409d8fea 0x6cc42d400980ce 0x75c022403d905e 0x71c12e808680cf))) (q (q (w 0x21e04d804f02b6 0x16027800500e1 0x542b981591895 0x8400ac101131e) (w 0x13e0008027012a 0x26e05f80770209 0xa021c0430cdd 0x21e02980871a02)) (q (w 0x24c020806f012d 0x47a020c085010e 0xd0c223407580ea 0x2642eb408588ba) (w 0x1fda043c46101ca 0xd42c44093813a 0xa3403340358916 0x1140938b6280cf)))) (q (q (q (w 0xc6c01a80868133 0x5201ac0f7004e 0x5604a80210002 0x264043c28d0169) (w 0x401384cf0122 0x15c02e4095809e 0x245404a801102ae 0x6c3328101099e)) (q (w 0x460278001004e 0x10141b883310065 0x113423d80390716 0x3642d580370b16) (w 0x2b7434484cf0022 0xbc37e8013155a 0x18c4628101007a 0x46000804f004e))) (q (q (w 0x1e92019c67f0071 0x8a01cc6c105e2 0xea4008840b0066 0x2b7437e88c5007a) (w 0x133c009802f00c6 0x402780270202 0x21c030401181ca 0x1ca2011c4610456)) (q (w 0x80c05b876d064e 0x133c10186870067 0xaa201ec02f0dfa 0xcbc0a680a705ce) (w 0xecc1d1803d018a 0x2140098add0046 0x40401389150912 0x426780110042)))))) (q (q (q (q (q (w 0x1a1c3fc402381ca 0x1141468054809f 0xf4027805103ae 0x199432786fd122a) (w 0x394000801b005e 0xcc0078050807b 0x13c00d864f099e 0x401786fd122a)) (q (w 0x9c24480230022 0x3e072803d0076 0x46024802d01e5 0x102c5488c4100f5) (w 0x1dc00180ad065e 0x263c00e83a306b2 0x1ba001c001099e 0x1f2011c00118aa))) (q (q (w 0x5403480350006 0x2b740118489001e 0xe01381010026 0x92c01680670171) (w 0x1dc08280ad000e 0x22c0b880710126 0x27440098add099e 0x404000800300c6)) (q (w 0xb40054015804e 0x224056828d000e 0x1e0098add020a 0x5c414680110125) (w 0x6c332804b008a 0x1672008c06313a2 0x1ac00881d7008e 0x1a2400a800d000e)))) (q (q (q (w 0xc02d82650026 0x42678101004e 0x1ca404f8766800f 0x92c3ae87690eca) (w 0x2a006c0b905c6 0x414006877714a6 0x13dc0eb801d00ee 0x1224003801f0046)) (q (w 0x9c0808003001e 0x1f2005c001099e 0x1a400f800b00b2 0x12240018001000e) (w 0x1d72001c00f004e 0xa003c33d005a 0xea403f400381ca 0x20d4417883708fe))) (q (q (w 0x1cf417181768017 0x1034032400d90b6 0xd541998767081e 0xdc2c580310cfe) (w 0x784005800d0752 0x642bb80a9021a 0x5c402f807116c6 0x18c4e88add0076)) (q (w 0x3640098aad0b56 0x8402d826505e6 0x133c00180270202 0x59a005c0910002) (w 0x1246cf87530382 0x241468017005a 0x244005801b0cca 0x2ab42d5803b004a))))) (q (q (q (q (w 0x40401080d90026 0x42678003004e 0x162c198837e8013 0xb8c02b400b806e) (w 0x2c006c8610f02 0x19940098aad000e 0x394004400b8036 0x36426785ab0016)) (q (w 0x840808013155a 0x2600080270006 0x2e3b389790059 0x1e2c3c3809f0e55) (w 0x3400581570182 0x6c33284cf000e 0x40400480e5003e 0x364010800f0912))) (q (q (w 0x1e00080270006 0x1fdc3bb814b0fd5 0x39400f80070fde 0x36401081010012) (w 0x122400780010006 0x3540884003804e 0x4140ad806c800f 0x26c0298d0100e2)) (q (w 0x2e02580098006 0x3d40e0803f0101 0x25c0378073046a 0xc04d80090016) (w 0x1c01580fa8013 0xc00480250076 0x3605f82408017 0x9403c803911ed)))) (q (q (q (w 0x4b411f400f8076 0x2fc03b80f50382 0x18c4628101001e 0x3e0418001004e) (w 0x3c026800d1421 0x9401d80070016 0x2e07280030012 0x2b405f8043189d)) (q (w 0x23c03b80f8801b 0x2b740068241012e 0x1400382430026 0x9401d810100ea) (w 0x9c244808d0012 0xc000800b0082 0x52 0x0))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h59 h61 h79 h80 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4051,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1290 18),Z2211,Z3325⟩,⟨⟨Z366,Z4156,Z366,Z366⟩,Z1490,Z2511,Z3680⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1793 u97 97),Z2753,Z3860⟩,⟨Z1058,(R u119 Z1996 119),Z2972,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1344,(R u112 Z2261 112),Z3458⟩,⟨Z455,(R u32 Z1515 32),Z2594,Z3735⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2799,Z3883⟩,⟨(R u18 Z1095 18),(R Z2060 u72 72),Z3016,Z3991⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4114,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3553⟩,⟨(R u79 Z556 79),(R u32 (R Z1632 u16 16) 32),Z2653,Z3795⟩,⟨Z960,Z1887,Z2871,(R Z3911 u72 72)⟩,⟨Z1182,Z2109,(R (R Z3120 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨Z249,Z4132,Z249,Z249⟩,(R (R Z1441 u76 76) u96 96),(R u112 Z2358 112),Z3617⟩,⟨Z627,Z1751,Z2697,Z3829⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),(R Z3930 u76 76)⟩,⟨Z1251,(R u98 Z2160 98),(R u63 Z3235 63),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3333⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1497 u95 95) u125 125),(R Z2537 u97 97),Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1798 u97 97),Z2762,Z3864⟩,⟨Z1070,(R Z2006 u111 111),Z2989,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1364 u59 59),Z2277,Z3493⟩,⟨Z472,(R (R Z1547 u78 78) u96 96),(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R u82 Z912 82),Z1850,(R u127 (R u119 Z2834 119) 127),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1113 82),Z2076,Z3086,Z3996⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z568,(R u34 (R u1 Z1669 1) 34),Z2670,Z3803⟩,⟨Z966,(R Z1900 u97 97),(R Z2881 u55 55),(R Z3915 u72 72)⟩,⟨(R u32 Z1200 32),(R Z2115 u97 97),(R Z3198 u61 61),Z4016⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4144,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1447,(R u112 Z2369 112),Z3632⟩,⟨(R u79 Z657 79),Z1764,Z2719,Z3833⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2946,(R Z3936 u76 76)⟩,⟨Z1262,Z2175,(R u63 Z3265 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1319 82),Z2233,Z3388⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2776,Z3874⟩,⟨Z1075,Z2021,Z2994,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1370,(R Z2297 u61 61),Z3500⟩,⟨Z516,(R u63 (R u32 Z1557 32) 63),Z2623,Z3773⟩,⟨Z926,Z1866,(R u127 (R u119 Z2843 119) 127),(R (R Z3900 u23 23) u72 72)⟩,⟨Z1126,Z2091,(R Z3094 u59 59),Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4123,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1406 32),Z2336,Z3589⟩,⟨Z585,(R u98 Z1735 98),Z2681,Z3809⟩,⟨(R u18 Z972 18),Z1905,(R u119 Z2891 119),(R Z3920 u76 76)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u34 Z2131 34),Z3220,(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z4148,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,Z1464,(R u63 Z2399 63),Z3639⟩,⟨Z663,Z1777,(R (R Z2726 u55 55) u61 61),Z3840⟩,⟨Z1023,Z1971,(R (R Z2960 u123 123) u125 125),(R Z3941 u78 78)⟩,⟨Z1271,(R Z2191 u59 59),(R u63 (R u32 Z3271 32) 63),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4079,Z88,Z88⟩,(R u82 Z1329 82),Z2252,Z3434⟩,⟨(R u65 Z447 65),Z1510,(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2787,Z3879⟩,⟨(R u18 Z1083 18),(R u112 Z2042 112),Z3003,Z3984⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3510⟩,⟨(R u79 Z550 79),(R u32 Z1628 32),(R u119 Z2639 119),Z3787⟩,⟨Z948,Z1874,(R u127 (R u119 Z2850 119) 127),(R Z3906 u72 72)⟩,⟨(R u119 Z1168 119),Z2097,Z3113,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1413 32),Z2348,Z3613⟩,⟨Z618,(R u98 Z1740 98),Z2693,Z3823⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2912,(R Z3924 u76 76)⟩,⟨Z1236,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1473 u61 61),(R u112 (R u80 Z2479 80) 112),Z3661⟩,⟨(R Z692 u16 16),Z1782,(R u119 Z2738 119),Z3849⟩,⟨(R Z1046 u23 23),(R Z1984 u55 55),Z2966,(R Z3945 u78 78)⟩,⟨Z1280,(R Z2196 u59 59),Z3319,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4053,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨⟨(R Z374 u16 16),Z4157,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1494 u95 95),Z2512,Z3682⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1794 u97 97),Z2755,Z3861⟩,⟨Z1063,Z1997,Z2977,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1347,(R u112 Z2266 112),Z3488⟩,⟨Z460,(R u32 Z1516 32),Z2598,Z3737⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2800,Z3884⟩,⟨(R u82 Z1103 82),Z2064,Z3017,Z3993⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4116,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3555⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1663 1) 34),Z2654,Z3799⟩,⟨Z961,Z1892,Z2872,(R Z3912 u72 72)⟩,⟨(R u32 Z1196 32),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨Z255,Z4141,Z255,Z255⟩,(R (R Z1443 u76 76) u96 96),Z2361,Z3618⟩,⟨Z628,Z1752,Z2699,Z3830⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),(R Z3933 u76 76)⟩,⟨Z1256,Z2170,(R u63 Z3236 63),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1308 18),Z2223,Z3335⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1499 u95 95) u125 125),(R Z2538 u97 97),Z3688⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2763,Z3866⟩,⟨Z1071,Z2011,Z2990,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1366 u59 59),Z2278,Z3495⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R u82 Z914 82),Z1852,(R u127 (R u119 Z2837 119) 127),(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1115 82),Z2077,Z3091,Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z569,(R u34 Z1714 34),Z2671,Z3805⟩,⟨Z967,(R Z1901 u97 97),(R Z2883 u55 55),(R Z3916 u72 72)⟩,⟨(R u32 Z1202 32),(R u34 Z2122 34),(R Z3199 u61 61),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,Z1452,(R Z2380 u78 78),Z3633⟩,⟨(R u79 Z658 79),Z1765,(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z2948,(R Z3937 u76 76)⟩,⟨Z1264,Z2177,(R u63 Z3266 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1323 82),Z2239,Z3392⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2779,Z3875⟩,⟨Z1076,Z2027,Z2995,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1375,(R Z2299 u61 61),Z3503⟩,⟨Z520,(R u63 (R u32 Z1560 32) 63),(R u119 Z2626 119),Z3774⟩,⟨Z937,Z1867,(R u127 (R u119 Z2846 119) 127),(R Z3901 u72 72)⟩,⟨(R u119 Z1162 119),Z2093,(R Z3096 u59 59),Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4125,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1407 32),Z2337,Z3591⟩,⟨(R Z588 u16 16),(R u98 Z1736 98),Z2682,Z3813⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2897,(R Z3921 u76 76)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u34 Z2134 34),Z3221,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4149,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1469 u61 61),(R u112 Z2472 112),Z3641⟩,⟨Z664,Z1779,(R u119 Z2727 119),Z3841⟩,⟨Z1032,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3942 u78 78)⟩,⟨Z1273,(R Z2193 u59 59),(R u63 (R u32 Z3273 32) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1332 82),(R u112 Z2254 112),Z3439⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2788,Z3880⟩,⟨(R u18 Z1087 18),(R u112 Z2045 112),Z3004,Z3985⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,(R (R Z1390 u95 95) u123 123),Z2307,Z3517⟩,⟨(R u79 Z551 79),(R u32 (R Z1629 u16 16) 32),(R Z2644 u123 123),Z3789⟩,⟨Z949,Z1877,(R u127 (R u119 Z2852 119) 127),(R Z3907 u72 72)⟩,⟨(R u119 Z1171 119),Z2102,Z3117,Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1414,Z2349,Z3614⟩,⟨Z624,(R u98 Z1742 98),Z2694,Z3826⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),Z2920,(R Z3926 u76 76)⟩,⟨Z1239,(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1478,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3665⟩,⟨(R Z694 u16 16),Z1789,(R u119 Z2739 119),Z3854⟩,⟨Z1051,Z1985,Z2968,(R Z3947 u78 78)⟩,⟨Z1282,Z2198,Z3321,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4054,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨⟨(R Z378 u16 16),Z4158,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1495 u95 95) u125 125),Z2513,Z3683⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1795 u97 97),Z2756,Z3862⟩,⟨Z1064,(R u119 Z2000 119),Z2978,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1355,(R Z2273 u76 76),Z3489⟩,⟨Z469,Z1533,Z2610,Z3738⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2801,Z3885⟩,⟨(R u82 Z1107 82),Z2065,Z3071,Z3994⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,(R u32 Z1395 32),(R Z2324 u111 111),Z3559⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),Z2664,Z3800⟩,⟨Z963,Z1893,Z2878,(R Z3913 u72 72)⟩,⟨(R u32 Z1197 32),(R Z2112 u97 97),Z3177,Z4014⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,(R (R Z1445 u76 76) u96 96),Z2363,Z3619⟩,⟨Z637,Z1754,Z2700,Z3831⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),(R Z3934 u76 76)⟩,⟨Z1259,Z2171,(R u63 Z3246 63),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1311,Z2227,Z3339⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1500,(R Z2539 u97 97),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2767,Z3868⟩,⟨Z1072,Z2014,Z2991,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1367 u59 59),Z2281,Z3496⟩,⟨Z512,(R (R Z1550 u78 78) u96 96),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,(R u127 (R u119 Z2840 119) 127),(R Z3898 u72 72)⟩,⟨(R u82 Z1119 82),Z2083,(R Z3092 u59 59),Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1401 32),Z2329,Z3575⟩,⟨Z573,(R u34 Z1719 34),Z2673,Z3806⟩,⟨Z970,(R Z1903 u97 97),(R Z2884 u55 55),(R Z3917 u72 72)⟩,⟨Z1212,(R u34 Z2125 34),(R Z3200 u61 61),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z304,Z4146,Z304,Z304⟩,Z1453,(R u63 Z2394 63),Z3635⟩,⟨(R u79 Z659 79),Z1766,(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u82 Z1011 82),Z1955,Z2958,(R Z3938 u76 76)⟩,⟨Z1265,Z2183,(R u63 (R u32 Z3268 32) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1325 82),Z2243,Z3395⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2781,Z3876⟩,⟨(R u18 Z1077 18),Z2030,Z2997,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1381,(R Z2300 u61 61),Z3505⟩,⟨Z521,(R u63 Z1566 63),(R u119 Z2632 119),Z3784⟩,⟨(R Z938 u23 23),Z1868,(R u127 (R u119 Z2847 119) 127),(R Z3902 u72 72)⟩,⟨(R u119 Z1165 119),Z2094,Z3111,Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4126,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1411 32),Z2338,Z3593⟩,⟨(R Z590 u16 16),(R u98 Z1737 98),Z2690,Z3816⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2904,(R (R Z3922 u23 23) u76 76)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u98 Z2145 98),Z3222,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4150,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1470 u61 61),(R u112 (R u80 Z2474 80) 112),Z3642⟩,⟨(R Z669 u78 78),Z1780,(R u119 Z2729 119),Z3847⟩,⟨Z1043,(R Z1982 u55 55),(R (R Z2964 u123 123) u125 125),(R (R Z3943 u23 23) u78 78)⟩,⟨Z1274,(R Z2194 u59 59),Z3317,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1341,(R u112 Z2255 112),Z3451⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2793,Z3881⟩,⟨(R u18 Z1089 18),(R u112 Z2051 112),Z3013,Z3986⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R Z1391 u123 123),Z2309,Z3521⟩,⟨Z554,(R u32 (R Z1630 u16 16) 32),Z2647,Z3791⟩,⟨Z951,Z1880,(R u119 Z2855 119),(R Z3908 u72 72)⟩,⟨(R u119 Z1174 119),Z2103,(R (R Z3118 u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1424,(R u112 Z2356 112),Z3615⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2695,Z3827⟩,⟨Z995,(R u34 Z1922 34),Z2921,(R Z3928 u76 76)⟩,⟨Z1241,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4154,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1479,Z2488,Z3670⟩,⟨(R Z695 u16 16),Z1790,(R u119 Z2742 119),Z3858⟩,⟨Z1052,(R u119 Z1987 119),Z2969,(R Z3949 u78 78)⟩,⟨Z1285,Z2200,Z3323,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4055,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3331⟩,⟨⟨(R Z379 u16 16),Z4159,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1496 u95 95) u125 125),Z2525,Z3684⟩,⟨Z830,(R Z1796 u97 97),Z2757,Z3863⟩,⟨Z1069,(R u119 Z2003 119),Z2981,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1363 u59 59),Z2276,Z3491⟩,⟨Z471,Z1535,(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2802,Z3886⟩,⟨(R u82 Z1109 82),Z2067,Z3085,Z3995⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1397,(R (R Z2325 u111 111) u125 125),Z3564⟩,⟨(R Z562 u76 76),(R u34 (R u1 Z1668 1) 34),Z2665,Z3801⟩,⟨Z964,Z1898,(R Z2880 u55 55),(R Z3914 u72 72)⟩,⟨(R u32 Z1199 32),(R Z2114 u97 97),Z3194,Z4015⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4143,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2367 112),Z3620⟩,⟨(R u79 Z656 79),Z1763,Z2710,Z3832⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),(R Z3935 u76 76)⟩,⟨Z1260,Z2174,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1316 82),Z2232,Z3341⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1501 32),Z2541,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2768,Z3873⟩,⟨Z1074,Z2017,Z2992,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1369,Z2291,Z3498⟩,⟨Z515,(R (R Z1552 u78 78) u96 96),(R u119 Z2621 119),Z3765⟩,⟨Z917,Z1860,(R u127 (R u119 Z2841 119) 127),(R Z3899 u72 72)⟩,⟨(R u82 Z1120 82),Z2086,(R Z3093 u59 59),Z4002⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1404,Z2335,Z3579⟩,⟨Z574,(R u34 (R Z1729 u2 2) 34),Z2678,Z3808⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),(R u119 Z2888 119),(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R Z1229 u72 72) u96 96),(R u34 Z2128 34),(R Z3201 u61 61),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z307,Z4147,Z307,Z307⟩,Z1455,(R u63 Z2396 63),Z3637⟩,⟨(R u79 Z660 79),Z1768,(R (R Z2724 u55 55) u61 61),Z3839⟩,⟨Z1021,Z1958,(R (R Z2959 u123 123) u125 125),(R Z3939 u76 76)⟩,⟨Z1268,Z2185,(R u63 Z3269 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4064,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1328 82),(R u112 Z2250 112),Z3399⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1507,(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2782,Z3877⟩,⟨(R u18 Z1081 18),(R u112 Z2039 112),Z2998,Z3983⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R Z1388 u95 95),(R Z2301 u61 61),Z3506⟩,⟨Z522,(R u32 Z1617 32),(R u119 Z2633 119),Z3786⟩,⟨(R Z940 u23 23),Z1872,(R u127 (R u119 Z2849 119) 127),(R Z3904 u72 72)⟩,⟨Z1167,Z2096,Z3112,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4127,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1412 32),Z2339,Z3596⟩,⟨(R Z591 u16 16),(R u98 Z1739 98),Z2691,Z3817⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R Z2911 u128 128),(R Z3923 u76 76)⟩,⟨Z1235,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4151,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1471 u61 61),(R u112 (R u80 Z2476 80) 112),Z3644⟩,⟨Z680,Z1781,(R u119 Z2730 119),Z3848⟩,⟨(R Z1044 u23 23),(R Z1983 u55 55),Z2965,(R Z3944 u78 78)⟩,⟨Z1277,(R Z2195 u59 59),Z3318,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4087,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1343,Z2257,Z3452⟩,⟨(R u65 Z452 65),(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3733⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2794,Z3882⟩,⟨(R u18 Z1094 18),(R u112 Z2054 112),Z3015,Z3989⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4113,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3524⟩,⟨(R u79 Z555 79),(R u32 (R Z1631 u16 16) 32),Z2652,Z3794⟩,⟨Z952,Z1886,Z2859,(R Z3910 u72 72)⟩,⟨(R Z1176 u95 95),Z2106,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1429,(R u112 Z2357 112),Z3616⟩,⟨Z626,Z1746,Z2696,Z3828⟩,⟨(R u82 Z998 82),Z1929,Z2932,(R Z3929 u76 76)⟩,⟨Z1248,(R u98 Z2158 98),(R Z3229 u128 128),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z363,Z4155,Z363,Z363⟩,Z1481,Z2499,Z3674⟩,⟨(R u80 (R u79 Z751 79) 80),Z1792,(R Z2751 u125 125),Z3859⟩,⟨Z1057,(R u119 Z1990 119),Z2971,(R Z3950 u78 78)⟩,⟨Z1286,Z2205,Z3324,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
