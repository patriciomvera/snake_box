import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133053792796736) (lf 90119) (lf 90119)) (lf 62125695688721) (lf 7583965201) (lf 68727329366109)) (node (lf 44533509398543) (lf 30239992635415) (lf 51133398278219) (lf 3244331)) (node (lf 837755303000948874) (lf 68723839311917) (lf 128108608643271) (lf 3318163)) (node (lf 7046897705) (lf 1646665) (lf 62129722695761) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 12470512453668838203410) (lf 1056863)) (node (lf 5570224147) (lf 31339772715033) (lf 1810525) (lf 3522871)) (node (lf 1318945) (lf 7084401006900703232156) (lf 13282196222757367775272) (lf 3211625)) (node (lf 58827026554891) (lf 58829979623499) (lf 1990771) (lf 136349643374616))) (node (node (lf 5033385995) (lf 63225610002451) (lf 7852499029) (lf 3260675)) (node (lf 30238247673875) (lf 136902151184565) (lf 138553297944788) (lf 3506497)) (node (lf 434217) (lf 11806492703664302850080) (lf 1630362445917470762) (lf 3482023)) (node (lf 7315234859) (lf 6241755211) (lf 68727597867123) (lf 1687630))) (node (node (lf 25839664226311) (lf 7852171315) (lf 12617996332616565440534) (lf 3244315)) (node (lf 6789122479188201341064) (lf 12685107379) (lf 63229100089443) (lf 3359055)) (node (lf 127005338443943) (lf 56630687899719) (lf 68726792478797) (lf 3187075)) (node (lf 1360113478899417126) (lf 114363102478534) (lf 139104933028021) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 128656685744206) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 132505178546321) (lf 14020102025498824900700)) (node (lf 114908697043081) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3440943)) (node (lf 1286173) (lf 139101174472891) (lf 1044962122311188646) (lf 3473761)) (node (lf 15637749927) (lf 14027399367) (lf 13577380161132188991568) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084346957107568115856) (lf 133605361361107) (lf 1056893)) (node (lf 14161191059) (lf 66524816023605) (lf 6241869853) (lf 3359035)) (node (lf 2214830097) (lf 1532087) (lf 132506789404841) (lf 3441003)) (node (lf 129204361732267) (lf 58829979607051) (lf 1666395641519816786) (lf 102265050841116))) (node (node (lf 10403045515) (lf 133602945179827) (lf 16443416787) (lf 3350935)) (node (lf 10256632912558071889926) (lf 136902151184537) (lf 778327) (lf 3195205)) (node (lf 1482925) (lf 12953526433) (lf 130307900334251) (lf 3391859)) (node (lf 11879686315) (lf 7315628109) (lf 68727597867093) (lf 1917034))) (node (node (lf 9961593089371192508422) (lf 7852236853) (lf 118211594469526) (lf 3244321)) (node (lf 50031738724379) (lf 846779546229620890) (lf 133606435250403) (lf 3293523)) (node (lf 127005875364007) (lf 56630687883271) (lf 68726792233005) (lf 3416479)) (node (lf 11879702695) (lf 113813011087502) (lf 1135041812513849524) (lf 126456320278586)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 132503030849709) (lf 50033618231379) (lf 139104664527069)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 121510733439131) (lf 3309873)) (node (lf 51131384602653) (lf 139100906021021) (lf 66528037642343) (lf 3162467)) (node (lf 15637881001) (lf 1712329) (lf 132507057856689) (lf 1245208))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 8855301943827497287824) (lf 120410953375891) (lf 8658034753)) (node (lf 14161240211) (lf 94298575369917379513745432) (lf 8389369933) (lf 3522875)) (node (lf 4362346521) (lf 1581121) (lf 136905372803241) (lf 3244397)) (node (lf 129205167022219) (lf 129207314800843) (lf 134706483716275) (lf 128653330300956))) (node (node (lf 13624369291) (lf 133602945163411) (lf 1745045) (lf 3547567)) (node (lf 118209782161559) (lf 33539064487979) (lf 6376054863) (lf 3342661)) (node (lf 56628003282983) (lf 696393) (lf 129758144512170) (lf 3309941)) (node (lf 12685025453) (lf 43435743043599) (lf 13724936103172250435636) (lf 2064508))) (node (node (lf 113811198713999) (lf 16443154611) (lf 14430052505) (lf 3227941)) (node (lf 10404368996933625331722) (lf 35738222026781) (lf 1892455) (lf 3424599)) (node (lf 1035923583082487942) (lf 113812943986823) (lf 139104396091627) (lf 3441023)) (node (lf 792729753094504590) (lf 5436465225) (lf 1693423836756607080) (lf 136351925076026)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 63228026216531) (lf 139104597278908)) (node (lf 7674638256168252833928) (lf 66524279136309) (lf 990912328639266970) (lf 3359031)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 66527500754985) (lf 3408231)) (node (lf 58827026571307) (lf 15638012041) (lf 1085497268139327664) (lf 126454038577176))) (node (node (lf 1812062219) (lf 63225878454323) (lf 1089988771796639890) (lf 3162371)) (node (lf 117108257235091) (lf 101717107875993) (lf 139103053766869) (lf 3375425)) (node (lf 106113677893785) (lf 35737953509409) (lf 1117024664621220008) (lf 3375473)) (node (lf 1053944578930204810) (lf 119860593516682) (lf 134156727894194) (lf 1425454))) (node (node (lf 95118293082253) (lf 1089973376486105234) (lf 47834326425623) (lf 3211543)) (node (lf 963870385950048390) (lf 1414163272303001642) (lf 12987084340327048937504) (lf 3162443)) (node (lf 56628003266567) (lf 1736904) (lf 1941613) (lf 3408249)) (node (lf 1433647) (lf 12322848423038629232654) (lf 139104664576213) (lf 105565330604086))) (node (node (lf 927837190347636870) (lf 1499191) (lf 136353804878024) (lf 3162407)) (node (lf 120407060603019) (lf 33539064438813) (lf 1612345848116297798) (lf 3391835)) (node (lf 3825541159) (lf 127007486173319) (lf 131957302050988) (lf 85771570872336)) (node (lf 35737416622121) (lf 7583965261) (lf 16712114409) (lf 119859653066816))))) (node (node (node (node (node (lf 155659) (lf 136352327729216) (lf 155659) (lf 155659)) (lf 62126769446957) (lf 132505178595529) (lf 68727329366077)) (node (lf 44533509529617) (lf 1396146674501828646) (lf 51133398278171) (lf 3309867)) (node (lf 981886983818403986) (lf 68723839311901) (lf 128108608413863) (lf 3375457)) (node (lf 11879653543) (lf 5436416071) (lf 62129722695729) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 120410953392339) (lf 25636634718)) (node (lf 3422773267) (lf 66524279136297) (lf 6241869909) (lf 3211577)) (node (lf 35736342732825) (lf 1581243) (lf 13282196226605859799080) (lf 3342697)) (node (lf 58827831861259) (lf 58829979639883) (lf 64329148555347) (lf 138548666662936))) (node (node (lf 5033517067) (lf 63225878437907) (lf 6241820693) (lf 3285391)) (node (lf 47832447000599) (lf 136901614280857) (lf 121510666338460) (lf 3522881)) (node (lf 160532187676712) (lf 12953559217) (lf 1630362445917274154) (lf 3506545)) (node (lf 4094042157) (lf 7315497035) (lf 66528306159701) (lf 1753174))) (node (node (lf 43433863553039) (lf 4094107701) (lf 14430134471) (lf 3277083)) (node (lf 1269787) (lf 12685107371) (lf 194620672491619) (lf 3457359)) (node (lf 100616656707719) (lf 56630687948871) (lf 68726792478765) (lf 3219847)) (node (lf 1360113478899417102) (lf 936862535504150670) (lf 139104664330421) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 91882494582086001678942224) (lf 114912791167120) (lf 14020102025498824900668)) (node (lf 114910844559501) (lf 12416639155) (lf 12765570287955624935450) (lf 3457327)) (node (lf 33537319477275) (lf 103916399665309) (lf 127558852591782) (lf 3490145)) (node (lf 12416589993) (lf 1646791) (lf 13577380161132188991536) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 8855301943827497320616) (lf 120410819158163) (lf 8658067521)) (node (lf 10403111059) (lf 35737953443865) (lf 68725718605853) (lf 3391803)) (node (lf 4362346525) (lf 1532079) (lf 136904835915977) (lf 3457387)) (node (lf 129205167038635) (lf 12175256455500821782538) (lf 1666395641519816754) (lf 105563585773596))) (node (node (lf 11476787339) (lf 133603213615283) (lf 14295916693) (lf 3449251)) (node (lf 100615582834835) (lf 136901614182553) (lf 778319) (lf 3227973)) (node (lf 12081004712) (lf 12953460897) (lf 130307900137643) (lf 3424627)) (node (lf 12684992683) (lf 1695823) (lf 68727597867061) (lf 1966192))) (node (node (lf 113809185431691) (lf 12416622771) (lf 16711868629) (lf 3293473)) (node (lf 50031738707987) (lf 1548349) (lf 15705358563) (lf 3342675)) (node (lf 127005338427527) (lf 12027736546106405347334) (lf 13429734148749316948012) (lf 3359103)) (node (lf 97318524477583) (lf 1712209) (lf 1135043461982617780) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 97318524493969) (lf 63227757764691) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 1515577) (lf 121510733373595) (lf 3162419)) (node (lf 103914386186381) (lf 106115557138589) (lf 62129454243913) (lf 3309923)) (node (lf 8560118009301034123400) (lf 15638077641) (lf 132507057660081) (lf 100065759117336))) (node (node (lf 110512261177481) (lf 1466419) (lf 133605092909203) (lf 1056881)) (node (lf 14161436819) (lf 94300641436780481642561560) (lf 6241755165) (lf 3244349)) (node (lf 4362346513) (lf 35738222010417) (lf 132506789159081) (lf 3309933)) (node (lf 837765199746654346) (lf 120410416439435) (lf 134706483585203) (lf 133051376877596))) (node (node (lf 13624500363) (lf 133603213598867) (lf 16443482325) (lf 3383707)) (node (lf 118209782145171) (lf 33539064487963) (lf 6241787937) (lf 3162439)) (node (lf 56628540153895) (lf 696397) (lf 129758144315562) (lf 3342709)) (node (lf 15906250925) (lf 12322848423588720623686) (lf 139104933028083) (lf 105564793733166))) (node (node (lf 113811198697611) (lf 12685090997) (lf 16711868569) (lf 3260709)) (node (lf 102814874558611) (lf 68723839311931) (lf 57731273482311) (lf 3490135)) (node (lf 1035927981128999046) (lf 127008023060679) (lf 132507057873069) (lf 3473791)) (node (lf 1450033) (lf 62127843434569) (lf 13872528070710125199416) (lf 138550948364346)))) (node (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 50033618214931) (lf 139104060407996)) (node (lf 1204243) (lf 35737953558569) (lf 120960977617050) (lf 3408183)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 66528037642313) (lf 3424615)) (node (lf 58827831877675) (lf 1663051) (lf 132506990543024) (lf 128653061865496))) (node (node (lf 2885804043) (lf 63225475784723) (lf 1089990970819895442) (lf 3187075)) (node (lf 99516339658901) (lf 136901614297257) (lf 121510733455517) (lf 3408193)) (node (lf 106113677893777) (lf 11806492703664571351088) (lf 1925227) (lf 3408241)) (node (lf 1417261) (lf 128656686538890) (lf 134156727763122) (lf 1490998))) (node (node (lf 94567664820362) (lf 1482805) (lf 1540282755446358086) (lf 3277079)) (node (lf 1253401) (lf 1414163272303001626) (lf 1585337443887480864) (lf 3244363)) (node (lf 56628540137479) (lf 1630279) (lf 68727060930667) (lf 3424633)) (node (lf 26941189349415) (lf 114912858300615) (lf 139104664576181) (lf 126456051843126))) (node (node (lf 1187857) (lf 31339772796967) (lf 117661972889752) (lf 3211559)) (node (lf 120409073885339) (lf 68723570860077) (lf 1612345848116297766) (lf 3440987)) (node (lf 7046766631) (lf 963883583378350214) (lf 138554371817644) (lf 1179664)) (node (lf 62125695688745) (lf 5436448785) (lf 16712114361) (lf 126456722931776))))) (node (node (node (node (node (lf 141838208024582) (lf 138551351017536) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446953) (lf 114912858284177) (lf 68727329235005)) (node (lf 97317584773263) (lf 1396146674501828630) (lf 51133398212635) (lf 3359023)) (node (lf 981886983818403978) (lf 95509714816837451367415836) (lf 127558852821190) (lf 3408225)) (node (lf 12416524455) (lf 7047028807) (lf 62129722499121) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 138554169589866) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 133605092925651) (lf 8658067577)) (node (lf 5570256915) (lf 66524279136281) (lf 6241869901) (lf 3277113)) (node (lf 2214830105) (lf 1581239) (lf 136905372803303) (lf 3359083)) (node (lf 10994736874783114616842) (lf 50033081278475) (lf 64329148555315) (lf 1277980))) (node (node (lf 9597722763) (lf 11289920813158069854226) (lf 1745107) (lf 3293443)) (node (lf 47832446984211) (lf 106115288604825) (lf 138553297895580) (lf 3547567)) (node (lf 1417385) (lf 12953559201) (lf 1630361895557480490) (lf 3539313)) (node (lf 7315267629) (lf 6241787981) (lf 66528306159669) (lf 1785946))) (node (node (lf 43433863536651) (lf 7852204085) (lf 14430134423) (lf 3293467)) (node (lf 32437539397651) (lf 103916399648923) (lf 194621209362531) (lf 3490127)) (node (lf 127005875314855) (lf 47834057990151) (lf 68727060930637) (lf 3375485)) (node (lf 1360113478899384334) (lf 114363102478478) (lf 1135043461982863540) (lf 113262180548666)))) (node (node (node (node (lf 9799024774) (lf 138552290541646) (lf 9799024774) (lf 9799024774)) (lf 91882494649641645356941328) (lf 131955422724240) (lf 14020102025498824769596)) (node (lf 114910844690577) (lf 12416639143) (lf 12765570287405265141786) (lf 3522863)) (node (lf 51129505521691) (lf 139100906021045) (lf 127008761233574) (lf 3514795)) (node (lf 11879653513) (lf 15638012103) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 92919001325703) (lf 136355683172466) (lf 92919001325703) (lf 92919001325703)) (lf 8855234388183685070992) (lf 133604958691475) (lf 8658034801)) (node (lf 12013723795) (lf 66524816023593) (lf 8389369941) (lf 3473723)) (node (lf 35736342700049) (lf 1499311) (lf 136904835915945) (lf 3539307)) (node (lf 129204227498123) (lf 12175328513094859710474) (lf 1666395641519685682) (lf 113260167282716))) (node (node (lf 13624270987) (lf 133602810945683) (lf 1810645) (lf 3482023)) (node (lf 118207768879251) (lf 7084382990303170461848) (lf 6376087639) (lf 3260741)) (node (lf 1368103) (lf 869298094524989600) (lf 129207851638955) (lf 3539315)) (node (lf 11611234445) (lf 44535523139655) (lf 13724918087124272185396) (lf 1982578))) (node (node (lf 96216999387271) (lf 12685058227) (lf 14430150809) (lf 3178789)) (node (lf 50031738707979) (lf 35738222026805) (lf 16242229475) (lf 3359063)) (node (lf 127005875298439) (lf 118211393167559) (lf 13429788191944845393964) (lf 3383707)) (node (lf 11879702671) (lf 5436465229) (lf 2039929) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 132503030849705) (lf 63228026200147) (lf 139104597410012)) (node (lf 7674638256168252850316) (lf 35737953558581) (lf 120410684874907) (lf 3277107)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 62129454243881) (lf 3342691)) (node (lf 1400875) (lf 1908937) (lf 132506990739664) (lf 105563317338136))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 133605361344659) (lf 8657969217)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 8389369885) (lf 3277117)) (node (lf 10625612834976674545680) (lf 35738222010401) (lf 136904835670185) (lf 3342701)) (node (lf 1053944579064430763) (lf 129206509461643) (lf 133605898215603) (lf 136349911810076))) (node (node (lf 7453250302387237781643) (lf 837769598330101906) (lf 14832803989) (lf 3211535)) (node (lf 118209782145159) (lf 33539064422427) (lf 1585337443887579216) (lf 3211591)) (node (lf 30239724199943) (lf 178126521466952) (lf 1062978719843958954) (lf 3252619)) (node (lf 15906349229) (lf 12322848423588720623630) (lf 136905641320661) (lf 131953073193006))) (node (node (lf 113811198697607) (lf 16443187381) (lf 16711852185) (lf 3309861)) (node (lf 120407060603027) (lf 33539064504349) (lf 57731273482279) (lf 3539287)) (node (lf 1384489) (lf 127008023109831) (lf 139104127639725) (lf 3506559)) (node (lf 35737416622125) (lf 7583965263) (lf 1693423836756607032) (lf 113262583201856)))) (node (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 132504104607917) (lf 63227757748243) (lf 1139544861982818492)) (node (lf 1812127763) (lf 35737953558553) (lf 120960977551514) (lf 3424567)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 66528037642281) (lf 3457383)) (node (lf 32438747488267) (lf 50033081294923) (lf 132506722107568) (lf 131951596797976))) (node (node (lf 5033287691) (lf 32439284424723) (lf 1744981) (lf 3195139)) (node (lf 117108525703317) (lf 136901614297241) (lf 139103053766813) (lf 3440961)) (node (lf 106113677861009) (lf 11806492703664571351072) (lf 58830516477995) (lf 3441009)) (node (lf 3288703019) (lf 128657491845258) (lf 133605831098546) (lf 1523770))) (node (node (lf 94568470126730) (lf 3825639475) (lf 1540282755446358038) (lf 3293463)) (node (lf 31338296188951) (lf 1414163272302936090) (lf 1585337443753263136) (lf 3293515)) (node (lf 10847144907794660253702) (lf 47834058006599) (lf 62129722712141) (lf 3449251)) (node (lf 26941189349391) (lf 114912858267791) (lf 134706483601589) (lf 128655075131446))) (node (node (lf 26940249612303) (lf 31339772796951) (lf 136353670561944) (lf 3309863)) (node (lf 120409073868947) (lf 68723570860061) (lf 1612345848116068390) (lf 3490139)) (node (lf 3825606697) (lf 1035941177416278150) (lf 138554573168812) (lf 95667175669776)) (node (lf 35737416622097) (lf 7583965257) (lf 136905574121656) (lf 128655746220096))))) (node (node (node (node (node (lf 1138823) (lf 126457662455886) (lf 1138823) (lf 1138823)) (lf 62125695639569) (lf 132505178595473) (lf 68726792364093)) (node (lf 97316510998665) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3408175)) (node (lf 981886983751221386) (lf 95509714830349899516968988) (lf 127558852821158) (lf 3440993)) (node (lf 11342766217) (lf 7047094345) (lf 62129454063665) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 133057014022256) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 118211795902611) (lf 8658067569)) (node (lf 10403094675) (lf 35737953542169) (lf 8389369947) (lf 3309881)) (node (lf 35736342732817) (lf 1581231) (lf 132506789404873) (lf 3391851)) (node (lf 10994736881380184383498) (lf 58829174300683) (lf 63228563054643) (lf 100066027552796))) (node (node (lf 10403029131) (lf 11289920815357093109778) (lf 14832804051) (lf 3326211)) (node (lf 47832446984199) (lf 136902151184553) (lf 778331) (lf 3178821)) (node (lf 1482921) (lf 12953526449) (lf 130307900334283) (lf 3359091)) (node (lf 7315365933) (lf 7315529805) (lf 68727329415221) (lf 1884262))) (node (node (lf 43433863536647) (lf 4094074901) (lf 14430036119) (lf 3178785)) (node (lf 32437539397643) (lf 12550824107) (lf 194621209395299) (lf 3162451)) (node (lf 127004935774343) (lf 56630151012359) (lf 68727060930605) (lf 3391869)) (node (lf 1360112928808026126) (lf 114363102445710) (lf 1117027414004367540) (lf 119859250413626)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 1728595) (lf 14020102025498287898684)) (node (lf 6493974569610265067656) (lf 12282388631) (lf 121510733439179) (lf 3211569)) (node (lf 51131384569883) (lf 139100906021037) (lf 1908841) (lf 3539297)) (node (lf 15637815465) (lf 13490512009) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 92919001391241) (lf 138554706460786) (lf 92919001391241) (lf 92919001391241)) (lf 8855301943827497320592) (lf 133605361377491) (lf 1056889)) (node (lf 12013756563) (lf 66524816023577) (lf 6241820701) (lf 3506491)) (node (lf 2214797329) (lf 105565600006318) (lf 136905372803273) (lf 3178861)) (node (lf 129204361715851) (lf 12175328519691929477130) (lf 1666395090623021106) (lf 126454307012636))) (node (node (lf 11476885643) (lf 133603213631667) (lf 2007253) (lf 3514795)) (node (lf 100615582834823) (lf 1531963) (lf 6376087631) (lf 3293509)) (node (lf 30239724216359) (lf 630857) (lf 129758144512202) (lf 3277173)) (node (lf 15906218155) (lf 44535523139599) (lf 13724936101522781667380) (lf 2031736))) (node (node (lf 113809185431687) (lf 12148170901) (lf 16711868617) (lf 3195173)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 16242262243) (lf 3408215)) (node (lf 819750800968704134) (lf 127007486189767) (lf 13429788193594314162220) (lf 3408255)) (node (lf 11745419407) (lf 62127843434573) (lf 66528306077753) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 63227623530515) (lf 139104597409980)) (node (lf 7674638256168252850312) (lf 31339772813337) (lf 120960977617098) (lf 3309875)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 66527500755017) (lf 3359079)) (node (lf 32438747504683) (lf 1646729) (lf 132506990739632) (lf 119856968712216))) (node (node (lf 1138699) (lf 63225610018867) (lf 981902380739747986) (lf 1056833)) (node (lf 86321931657363) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 88521223381137) (lf 35738221944865) (lf 1117020816129196200) (lf 3285391)) (node (lf 1053937981860438154) (lf 129207314768011) (lf 134156727894226) (lf 138548935098396))) (node (node (lf 86321394720907) (lf 1089971177462849682) (lf 1761367) (lf 3244303)) (node (lf 819738705199775878) (lf 32439015923739) (lf 1585337443887579168) (lf 3342663)) (node (lf 56628540203047) (lf 1745097) (lf 129207784521898) (lf 3375481)) (node (lf 15906218125) (lf 12322848423588720590862) (lf 136905641320629) (lf 102266795671606))) (node (node (lf 783705509597364358) (lf 16443220149) (lf 16711753881) (lf 3326245)) (node (lf 102814874558603) (lf 68723570860085) (lf 57731273252903) (lf 3359067)) (node (lf 3288670247) (lf 118211393151111) (lf 139104396091565) (lf 3539327)) (node (lf 62125695688749) (lf 5436465169) (lf 1693423836756508728) (lf 117660629778496)))) (node (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 63228026183699) (lf 1139544861982818492)) (node (lf 3422740499) (lf 66524816023607) (lf 120410617757850) (lf 3473719)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 13282160193960348811304) (lf 3506535)) (node (lf 58827831894059) (lf 58829174317131) (lf 1085497268139327664) (lf 133051108442136))) (node (node (lf 2885902347) (lf 63225878470707) (lf 7852433491) (lf 3227907)) (node (lf 1237015) (lf 106115288703129) (lf 139103053717661) (lf 3473729)) (node (lf 105563922071704) (lf 11806492703664571285536) (lf 1630362445917470794) (lf 3457393)) (node (lf 4094009387) (lf 5436448843) (lf 2007157) (lf 1572928))) (node (node (lf 1171471) (lf 4094074931) (lf 1540282755446259734) (lf 3375385)) (node (lf 10330428900450345598996) (lf 1414162721943142426) (lf 1859683) (lf 3342667)) (node (lf 10847144912192706764806) (lf 56630151028807) (lf 62129722712109) (lf 3539321)) (node (lf 25841409253391) (lf 113813078204559) (lf 139104933028053) (lf 131953610063926))) (node (node (lf 44532435656719) (lf 31339772698647) (lf 1794139) (lf 3162411)) (node (lf 120409073868939) (lf 68723839311925) (lf 1612345298024710182) (lf 3244381)) (node (lf 7046832169) (lf 1035945575462789254) (lf 1974385) (lf 100065222246416)) (node (lf 62126769446959) (lf 5436416017) (lf 2072701) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e10082090fa5 0x1f4c3be81ff0f05 0x1f4e26583d28efb 0xe441ac483387ea) (w 0xfa41c483e4906b 0x1c5e3b68716906f 0x1ae2344c75d0d11 0x194436148398eda)) (q (w 0x1d6a41dc3410d87 0x20fe35e883d8eba 0x21063ad875d0e79 0x1412421c39108f9) (w 0x10cc006484589d2 0x21262388358908f 0x1c1a342c76d0d09 0x136c3adc75b0eba))) (q (q (w 0x213628885f09097 0x213e329876b0c45 0x1c0a428c76d0ead 0x1db43b548538eda) (w 0x215e311870310ab 0x1c5c3ab485989b6 0x144442684f910b7 0x1aa63b686a890bb)) (q (w 0x217e3e584010ef5 0x50c36787010ce9 0x193438e486186aa 0x1d5a432c4ff10c7) (w 0x2134311885590aa 0x2146428869890cf 0x14e2434c3b1092d 0x20d41f3486b8312)))) (q (q (q (w 0x1dac3b6873890db 0x21c6202835890df 0x19c4439c7550e61 0x1b2a43ac1430ada) (w 0x21ce1aa856d10e6 0x1ce243bc15703c1 0x7fc1a048798d0a 0x21f63ba862290f7)) (q (w 0x78a43fc4c70f89 0x220e3de8881833e 0x94c00648858f72 0x1a4e3b08692910f) (w 0x22260a182450cda 0xcea445c29f0505 0x9d42f5488d85e6 0x172c17b860a911f))) (q (q (w 0x14742c548918c4a 0x9ac12a489383f6 0x72c0e7861684d7 0x225e35486b8912b) (w 0x154a44cc5710b29 0x174c2dd489b8ae2 0x227e2b8854e913b 0x1c12450c2bf0295)) (q (w 0x1ee2451c7670ed2 0xae407048a5864e 0x1efc18d87d0914f 0x22ae386870a9153) (w 0x1d0437148ad8d82 0x22be31b87be8dc7 0x1a72372c70d0dc9 0x1da435d464b8c96))))) (q (q (q (q (w 0x13343e248b18ece 0x22d607c800c9167 0x3dc00648b781ea 0x1db437b48b981e6) (w 0x1aba45dc7030def 0x1da435546af8c9e 0x1abe35786fc8d57 0xf8245ec6f70ec9)) (q (w 0x1dc431148bf86ea 0x228616288a08ee3 0x32424c46d1091 0x1a2a460c3b7086a) (w 0x2c08148c38c9a 0x1db434c4103820a 0x23164288286820b 0x1bc2463c23305b5))) (q (q (w 0x1db437646f18eba 0x36605580d88ddb 0x188c34587410ee5 0x1a32464c1e50d17) (w 0x1da43b3468d8ca2 0x1a8c3b1866e9197 0x1c2c26c46a38286 0x190c34a464f8c9e)) (q (w 0xd52321c673048e 0x192433b46958d8e 0xecc00646498286 0x23362e985b88cef) (w 0x1b82467c4e90aa1 0x1da437c46e18eda 0x1f3a377c6ef0df3 0x18bc40148d18c5e)))) (q (q (q (w 0x14a428548d38c6e 0x1a2434e48d582c2 0xf8402680768d13 0x22cc3e1469d87ce) (w 0x235e1d984969167 0x236617982f10f6d 0x188c19f88390ed5 0x236e28884fc9073)) (q (w 0x1f2246ec4c90f85 0x23863e688df89c2 0x238e0c181890b39 0x166c2cb83930a6d) (w 0x1dd6386877491cb 0x239e1c883950b39 0x23a61f383910819 0x13ba39fc64d0e7d))) (q (q (w 0x1c92475c0510aa6 0x17da392c7570eda 0xf9a420c5891082 0x67c16e48ed86f2) (w 0x7f41a048ef85fa 0x21e643c858a91e3 0x1d1a479c75d0e95 0x15ec2cb47478eda)) (q (w 0x23d629b859c8edb 0xa247bc18b0451 0x1ac00648f986ee 0x1ce247ec06f11f7) (w 0x1da434d47478e8e 0x1d6c26e48ff8e92 0x240e3ab85f69203 0x2102482c3eb07cd)))))) (q (q (q (q (q (w 0x2106310855b0a22 0xb6a483c1c90295 0xa0a484c33d112e 0x8fc0cf81e70d12) (w 0x242e3b086388d13 0x24360a180050cda 0x17d2487c1990342 0x17043e749118b86)) (q (w 0x1d263b487489227 0x23fe2d588ff0509 0x1f4248ac19f03cd 0x18e400249139226) (w 0xe241bf46398c76 0x194c34c82848c77 0xf9a329c7570466 0x17042d64025804a))) (q (q (w 0xa1c42885f68d33 0xfa431d83e490a3 0xa7414f87a08c77 0x225e44b82dc8f43) (w 0xd6248bc55b0f95 0x2ac00649198806 0x194632886b09237 0x2404358c2a50be9)) (q (w 0x24760ab84fe9203 0x155a326c64d0d3d 0xfa248fc04f00a2 0x1342ab49218762) (w 0xa7c1a049238096 0x13743ad85f6924b 0x1004100858e924f 0x17da495c6211253)))) (q (q (q (w 0x15c42a8492d8a22 0x24c626587c0925f 0x1852499c87f0762 0xbc448449358b7e) (w 0xbac30c49098c42 0x15c430a49378b7e 0x242611f89089273 0xd6249dc29f0f7d)) (q (w 0x24fe24b893d8972 0x24d24a0c1570d11 0x186249ac5a90ab2 0x251625089438b7e) (w 0x1caa4a3c0fd0935 0x1ab6356872b8e82 0x1d0630d82770c29 0x13fc141864d0e39))) (q (q (w 0x185413b85e68c9b 0x8fc16d471d8c36 0x252e0cf85429293 0x1a6c393c7690e4d) (w 0xb7435685408d37 0x253622484388d5b 0x186a4a7c40307cd 0x1d7439449518ab2)) (q (w 0x1ca62d485450e96 0x16523a5c65105b1 0x1cfc49549538a4e 0x25560ab82829257) (w 0x186a4abc1f30b39 0x1d84373495988a6 0x144449346e78d8e 0x1d8436c49278802))))) (q (q (q (q (w 0x256e1d8849e8db3 0x1e2e3ea81fd0f15 0x1e2a3eac1d903fe 0x156c307478b8efa) (w 0x257e152880292bb 0x127a4b0c36f07cd 0x156c2c64963885e 0x1c6e3ae871a92cb)) (q (w 0xfa23aec87903c9 0xdb41ac487986ea 0x25a617e87aa92cf 0x8e011802708d1) (w 0xe444b5c44d06b1 0x25be1b683e092db 0x16542cd818f0a6d 0x25ce227835892e3))) (q (q (w 0xd624bac37708d1 0x51411749778716 0x13843fe422f8462 0x24d429f42318ff6) (w 0x25e63958542926b 0x1b1a4bdc8c303c5 0x242e1aa80051216 0x25f611a823d1219)) (q (w 0xd624bfc44f0c29 0x100426d40338066 0x1d0e38687429303 0x126c4c1c4530b6d) (w 0xec41f049858852 0x26261c58468930f 0x32321c6430285 0x17d24c5c0d301aa)))) (q (q (q (w 0x170442ac62310aa 0x215e42b84d6931b 0x121c4c7c6f90edd 0x18a425389918c46) (w 0xe944854993898e 0xe24285439d873a 0x1441dd43a58726 0x52a1ddc49b092e)) (q (w 0xc0c19e499583aa 0x16cc2f343038c56 0x16fc2f845b384e2 0x88c2cb49978a1e) (w 0x266e2ad853e9333 0xd600d838f0069 0x242a4cec5250b39 0x16724cfc41b0822))) (q (q (w 0xd042fb81f30a1e 0x212c2fb49a1855e 0xdd4234484b8a22 0x2696253848a9347) (w 0x269e1f3801f0d39 0x26a6028804907c9 0x22ee24488bb09ad 0xeb432386b70dbd)) (q (w 0x1d0c38549ab800a 0x144c1fe85888e17 0x52c2ba85ea8e87 0x26be2b9814a935b) (w 0x16224d8c2c70295 0xfc426d49b387ea 0x26de0c18170936b 0x1dd631187750de5))))))) (q (q (q (q (q (q (w 0x6ca4dcc76f0c45 0x12d442b49bb839e 0x26fe2538856937b 0x188c3b387690edd) (w 0xd523b4c6090ecf 0x1d9430546d18da2 0x22c6458860e8edf 0x27062be81cf0aad)) (q (w 0x1dae3b5885309a9 0x1dda379c70d0de5 0x188c16f88538ca2 0x27161da800c9387) (w 0x1ddc350c6c50d41 0xa94362c623050a 0x4c442b49c78186 0xf9401083e09393))) (q (q (w 0xddc00e83e89397 0x272c1bf49cd92ea 0xfd42c649cf87c2 0x274e13285ce93a3) (w 0x1b1a437c86f0c45 0x1b1e1aa87110ec2 0x1c1e38386f108b9 0x275629681650a0d)) (q (w 0x275e2eb82490b71 0xdea365c6cb06a9 0x14144ecc507004e 0x27761bc850c93b7) (w 0x21ae282886b0a19 0x18524efc01f07cd 0x9242dd49e18ba6 0xaf423d49e38bae)))) (q (q (q (w 0x1b3e3678354857b 0x16dc2de82710bd5 0x279e3ad85f093cb 0x52a3b5c76b0c45) (w 0x10441ce49e98a62 0x1b9c1aa49eb8836 0x1bf638686fc8dcf 0x188a386c0ff093d)) (q (w 0x12e430a485390a6 0x153c02983b893db 0x214c16d49ef8aa2 0x27c610e814a90a7) (w 0x263e311898f0911 0x20ca4f9c36307a5 0x2b400649f586c6 0x27e6292859493ef))) (q (q (w 0x1e2a4fdc29d0681 0x18b4426478b8662 0x1ac631786b0909b 0x224a4d2c4c71349) (w 0x18b442e48938c5a 0x2606319898090bb 0x26fa480c62f1201 0x131c45d49bf898e)) (q (w 0x212e317884a9177 0x249a4fec32d0f71 0x191400249278c66 0x191e32380048c8b) (w 0x1231ec63d0009 0x1904002463f8c7e 0x19063368142800b 0x50a336c66f0285))))) (q (q (q (q (w 0x19cc0a1466f8ce2 0x50e33a81428ce3 0xd52339c6c906a9 0x1ddc31143558d9a) (w 0x188e3b986228ceb 0x1b4a364c7610e21 0x1d8433c46cd8ec2 0x19fe3b0867e8cf3)) (q (w 0x19b231ec7630c79 0x1d8c339466d8ec6 0x18fe3aa863e8ce7 0x1b2a337c7550cdd) (w 0x1cdc00246cb8eaa 0x19c639b8670800b 0x19721aac73706a9 0x1c04332465d8e02))) (q (q (w 0x19ae380866a8ccb 0x1ba2369c7010db9 0x1c0432246dd8e02 0x1b3e38086ce8c8b) (w 0x16ca323c6b70c8d 0x18ac44645b38892 0x1ba602788ea8d6f 0xf82380c629137d)) (q (w 0x5b412a471186b6 0x1d561d189f28e6f 0x15ec0e9814511e9 0xbc419e476192e2) (w 0x145c28c88608ec7 0x1dde42786b88ee7 0x52a446c86f0b19 0x191434b48eb8446)))) (q (q (q (w 0x23ae10e88ea91eb 0x260a4dfc6a10509 0x11242de4983888e 0x1341de49f38b72) (w 0x28061f383e113ff 0x16542ce81d30af5 0x18640ea85789407 0x281e1808648940b)) (q (w 0x3a430788bd0915 0x242a45ec2fd0956 0xcfa504c36506ba 0x2cc21b48b19162) (w 0x283632387149417 0x1ddc1a04a0f89ca 0xd0441f85f69423 0x16540f9850f1427))) (q (q (w 0x103c2dd4a158b36 0x28660cd8860942f 0x16742ac81f31161 0x2232458c5250b2a) (w 0x103c24d488d8ab6 0x1b0c19e4a1b81c6 0x287e3b2860c943b 0xcf24d8c2c11361)) (q (w 0xdfc1f34a218eee 0x1862511c04d000e 0xc4430c4a258892 0x28a64e0854e944f) (w 0xe72515c0c308b9 0x27ba516c36506ba 0x1b3c3994a2f8ae2 0x28c60e387338ad6)))))) (q (q (q (q (q (w 0x28ce33687210a3d 0x266a51aca0d09c5 0x1704270884d0e4a 0x28de028800c8e4b) (w 0x2182189c3130295 0x162251cc5670aca 0x156c2c44a3b90de 0x28165028614947b)) (q (w 0x177c30a4a3f8bbe 0x290e1d88a289483 0x264213bc2770c35 0xfd43b549918746) (w 0x29160c0851e8ed7 0x186c523c4bf06b1 0x292e26f85ae9493 0x25fa526c6490e69))) (q (q (w 0x87c0a5497f889a 0x25fc38e4a4f844a 0x294e098833c94a3 0x14122b5c7310ad5) (w 0x165252ac3730a4e 0x165a52bc38d0712 0x167252cc59b0726 0x441ec4a5b844e)) (q (w 0x153a1b2c36508be 0x274c2fb4a5d89d2 0x176421285b693a7 0x274e4e985f094bf) (w 0xf4a530c5db0b71 0x191a1e0c3c50782 0xf5c1e9803d0022 0x117c050842094c7)))) (q (q (q (w 0x298c3754a6588b6 0x116c22f80a10842 0x1bae0c1814a8843 0x29162f88a450be9) (w 0x32531c31d0295 0x1bfc25b4a6781ea 0x10c400644b78d96 0x29a6113834c8dff)) (q (w 0x135a535c6490e45 0x64a536c60d1146 0xe6c1ea4193805e 0x14341c6850694df) (w 0x1c1e38384d694e3 0xe44539c3951131 0x29de35c834094eb 0x10e253cc0b70169))) (q (q (w 0x280a53dc49d0162 0x38c4634a7d872a 0x20e2463c49b0b76 0xd8c22d4a7f85e6) (w 0x2a0e207845a9503 0x28e415682050675 0x183c30685cb0b92 0x15962b28588950b)) (q (w 0xcf2543c5271405 0xd62544c855126e 0x16fc2fe4a8b8976 0x232c19e860d0526) (w 0x136438787050d86 0x692382c8b107d6 0x1c120d2c66f0d02 0x193c43e46818a4a))))) (q (q (q (q (w 0x1364451860e8c9f 0x166a382c4b505fa 0x9c0b748a3844e 0x103c1cd89349163) (w 0x141249ac49b093a 0xd62458c5071162 0x11ac1ac4a8d8a5e 0x14ac2824a8f88de)) (q (w 0x2a4e25684d49523 0x2a56282838b13b5 0x2a5e23b847506b1 0xcf253dca7b092d) (w 0x3d424d4a9985e6 0x2a76179833e9537 0x156454fc31b0c35 0x178415b85fc9543))) (q (q (w 0x178418686189547 0x1dc447985a8954b 0x2aa62878504954f 0x186a555c50f09f9) (w 0x52a556c575063e 0x137c2a84aaf8bc2 0x15561cd85549563 0x2ace18e831f0295)) (q (w 0x2a0255ac3eb0b39 0x2ade3ba8a818832 0x278255cc3eb0b35 0x87c2cf4abb927a) (w 0x1a0617986808b3f 0x186255ec391150d 0x1b1c2724abf83aa 0xc4e18b83128d8f)))) (q (q (q (w 0x23a51ec3f51479 0x15dc30b4ac180b2 0x2b1621483589587 0x282e2db8a0b0b71) (w 0x116c243839b0e21 0x1412563c6ed0dee 0xe2c4e74ac986ea 0x11144344acb87c2)) (q (w 0x1b5c1a7836a959b 0x10404e86471356 0x116c24384890032 0x19b434749ab88ba) (w 0x1b641d6420b8416 0x177c1ac46d98d2a 0x2b462ba8616959f 0x2b4e229844910d1))) (q (q (w 0xd6251fca3f06b1 0x1272520c93d1482 0x8dc2d54ad59516 0x641b54ad78b8e) (w 0x26aa56cc45d08b6 0x12c1f249ab8832 0x2b761da855715b7 0x15c453a897f08f1)) (q (w 0x2b362268acc95bf 0x125a570c5c10c19 0x1d6c26b4ae387b6 0x2b961fc86728eb7) (w 0xc64573c3150295 0x2bae1ab84c295d3 0x80e10182050c91 0x2bb628c815309f5)))))))) (q (q (q (q (q (q (q (w 0x2222563c419158d 0x3fc0064aef84ba 0xf92579c0fd15e3 0xd6c27c4af58736) (w 0x2be600f816e95ef 0x2bee36787510b99 0x2bf62dd80af0935 0x109457fc5d50b6d)) (q (w 0x100c2978a029603 0x100c4b74b0386b2 0x2c1e21485b6960b 0x15c453a897f06b1) (w 0x20ee41d870e9613 0xf9a585c18b0b39 0x27fe1ba88bf13fe 0x2802586c5590b31))) (q (q (w 0x14a44cc4b0f86da 0x2c4e2df85ba9623 0x1c0c37686f71355 0x1b3c3a846f789ae) (w 0x2c5638584da9357 0x27720d1c1a30a89 0x10d454d49dd82da 0x5b41bc850a9537)) (q (w 0x2c66222843a962f 0x2c6e05880ab1345 0x2c76282839510d5 0x2a424f3c9e709b5) (w 0x60c0b74a9186de 0x14b415d85fc963f 0x17dc2c383409643 0x22ac41e86b909b6)))) (q (q (q (w 0x161e43e8771109e 0x10044c0870b0b1d 0x2c8e20c845c8e17 0xb72592c41908b5) (w 0x29d450046af8d5e 0xe541ac4b278716 0x1862595c44d1653 0x14bc2988ae9159e)) (q (w 0x2cb62ed8618959f 0xb72597c5db0c2d 0x1a841434b318ca2 0x2b3e5958ace9667) (w 0x17a62fe844f0bd1 0x2cae2e585c91471 0x21aa59ac0e90911 0x19fc0d3486b89d2))) (q (q (w 0xabc3f04b378c82 0x2cee27485569673 0x183a59ec3bd07d1 0x11144364b3f85fa) (w 0x146c28e8a389683 0x1ac20383e49687 0x2d1e0518888968b 0x2d2615482ff0679)) (q (w 0x2d2e0fa81f90c81 0x225e17988971539 0x2d3617682a70679 0x2d3e0fa81f90285) (w 0x7ae00f81eb163d 0x1134227844515f9 0x10cc4d14afd9402 0x2bf423e8479019a))))) (q (q (q (q (w 0x22ee25488ba963f 0x2d4622784450b6d 0x1cc1f44b5389d2 0x2d5e222843696ab) (w 0x125a5acc26d0c31 0x141a5adc49d0162 0x156455c4b5d83d6 0x26ae4d589d29573)) (q (w 0x24404a818d0069 0x7fc2888a12806b 0x17dc42d84fc93a7 0x284e0c4817290b7) (w 0x27025afc83d1099 0x16e24e0ca5d09d2 0x166a5b0c24b0bae 0x26a40064b6383a2))) (q (q (w 0x2d9e1b7835896cb 0xfbc1e983c30b11 0x1c5c39c871f0dca 0x19340ab88a487df) (w 0x1efc055846906b6 0x42409289090202 0x24c41d980e311ba 0x1f24270887f092a)) (q (w 0x193611f82cf1266 0x14fc436855912fd 0x23fc34f89130e56 0x25d405f801d050a) (w 0x1e9407a800d06ee 0xecc1cd823f0c9a 0x2a3c3e782a5092a 0x21fc49888490f22)))) (q (q (q (w 0x24cc3e484e111ba 0x12d448289008c9b 0x4943e787d11226 0x1c5e19587b88d3f) (w 0x1cb4350828702ae 0x1a7c52885590a7e 0xddc4ba80bf003a 0x3ec4a387a5001a)) (q (w 0x1684270864d0f7a 0x125424983b30736 0x1f3c15289330f92 0x24c44248791151e) (w 0x26fa326c8dd10fe 0x1ac44ba875f017e 0x8cc05785bf001a 0x19343e685bd0b6e))) (q (q (w 0xecc49984f109d6 0x2a3c3e782a5092a 0x21fc49888490f22 0x194c2dd464d91ba) (w 0x13bc287844f0bee 0x74286850b10da 0xdd405f800d0046 0x19343e389a31636)) (q (w 0x21243e78791054a 0x24cc1d98495151e 0x21fc49888dd0c42 0x273421188348047) (w 0xdd41f48049001a 0x24c446e8b1b117e 0x20d44c3464d90fe 0x1a7e09487a48ca7)))))) (q (q (q (q (q (w 0x25d421188351395 0x1c7e43f893111ba 0x1cb6234896d15c5 0x108c47fc44d092d) (w 0x240646e887f06b2 0x8c00680d50f75 0xecc4b6849b0156 0x108c498872d1202)) (q (w 0x101443f88dd06b2 0x246c24c40d59262 0x1384489885c8e5b 0x23fc1ac485d8f9e) (w 0x23744b788ff90fe 0xf92480c0d51262 0x242606a893100d6 0x246e1bb806f07c5))) (q (q (w 0x237443f84311201 0x2404484800c9203 0x35449888dd1236 0xddc03783e69203) (w 0x17409f80349213 0x18644b881d5064a 0x113c01187bb0ec2 0xdd424980f5151e)) (q (w 0xdb41ac846d1266 0x354484800d07ce 0x21fc48083b311ba 0x24f424d40359262) (w 0xd64226849a827f 0xf9c1b680351237 0x354484800d0862 0x237449889010766)))) (q (q (q (w 0x534286403590fe 0x251c3de87610d12 0x2bf422687cd09de 0x51c2f5468986b2) (w 0x142c277816f0b76 0x1d5c358496f8a0a 0x1f2453e86888d63 0x1c43dc805f1266)) (q (w 0x1e4454787cf054a 0x11a406987bb1092 0x34218803507be 0xecc46e80d51212) (w 0x1a26498887f1202 0xcbc0db861305d1 0xe54113821f0b2a 0x1a2409f849b11ce))) (q (q (w 0x11a405580ad01a6 0x10c401a83df00e2 0x35446e8909001a 0x21fc48083b31266) (w 0x5340f240359262 0x1ae43e386850a16 0x6de0ff834113a6 0x5342a2869b050d)) (q (w 0xf7e58e850b09be 0x2504344c5bd0f99 0x67c1ef87c709d6 0x6dc3df83230f7a) (w 0xf9c02f80710f72 0x1f241cd80d50c42 0x2fc01a87cb1266 0x237454787cf08d2))))) (q (q (q (q (w 0x24244fb89311202 0x126c25e87a5024a 0xecc06a8023054a 0x237454787cf08d2) (w 0x6de43f89311202 0x1eea1efc98b11b9 0xe543c883df036e 0x24041d9846908e2)) (q (w 0x2374498836d10fe 0x1c9c3a48934836f 0x250654787ce8d37 0xf7c3dd498b8a22) (w 0x2b8e484800c937f 0x35446e81b70862 0x2404498887f0766 0x11a401189be836f))) (q (q (w 0x24c443f83b311ba 0x15140cf89fc937f 0x144427c87190e4e 0x13c42758a5f11c2) (w 0x1f1a38cc8dd0f92 0x1f3c3dd871906ea 0x251c3de846b0046 0x26fc1ad8377001a)) (q (w 0xd6449e84230936 0x24cc1cd88dd036e 0x24c443f89010766 0x1f320dbc0350f96) (w 0x2bc2de8a8f10ba 0x11ac42e49478862 0xd644a389850f9a 0xdb43e384eb001a)))) (q (q (q (w 0x23741ad837506ee 0x6dc498887f0766 0x24cc3e480350f96 0x1c94344485d9202) (w 0x11a454780ad0f9e 0x13c42758ae30862 0xecc1cd80d511ba 0x24cc3e4893110fe)) (q (w 0x1f4401a87cb1202 0x25ba392c85d036e 0x13bc57e8b1f072a 0x2a3c1ef80ad163a) (w 0x34038843108d2 0x24c446e890907ce 0x1c943e3496f90fe 0xd40db885d12de))) (q (q (w 0x35448089330766 0x210201ac87f1262 0x29f43b040d58802 0x1c9646e8a8f036f) (w 0x24c446e89cd0e59 0x26fc24d472d90fe 0x1f2c392896d0e5a 0xf7c3dd82a501aa)) (q (w 0x1f4401a877b10fe 0x1f3c23484f10f92 0x23744248791151e 0x25b4024849881ab) (w 0x1c961d983e107d2 0x35643f893101aa 0x237406a836d11fd 0xdb44b5472d9262))))))) (q (q (q (q (q (q (w 0x24c446e80d51083 0x1f2c547876090bb 0x1f2442e849b128e 0xf6c1ad84f109d6) (w 0x1cb41d9800d06da 0x237406a837710fe 0x1d1c2c440d59262 0x1f3c48985110b52)) (q (w 0x100c1f043db8c42 0x24c458181b68e5b 0x108c27889311232 0x6de46e887f01aa) (w 0xf6a38fc01d0e3d 0xd43bd8401151e 0x1f2c3e487d10ab6 0x10bc3e688e1036e))) (q (q (w 0x35420788dd10fe 0x24c44b388dc81ab 0x15f45828358836f 0x13b42a78557039e) (w 0x24c446e842f0846 0x261a1edc93310fe 0x21043a3c86912da 0x237406a83db10d2)) (q (w 0x356278887f1262 0xf6e3a3836d127d 0xf6c21181b70ca5 0x21fc49888dd1266) (w 0xf6e4b6849c836f 0xfa438f800d0092 0x21fc218893107c2 0x19bc36d465391ba)))) (q (q (q (w 0x21062ac858c8db7 0x108c49889670ca5 0xf9a329c87f11ba 0x3403a885d8722) (w 0xd641b684310766 0x21fc49886530846 0xc243de48ff91ba 0x1ca419f819f0f7e)) (q (w 0x185430d85bf05d6 0x1004100858d0ab2 0xc8c3df43098c42 0x7cc4d088850e53) (w 0x17c23788e70f9e 0xc243e5840307ce 0x1aec34387590e76 0x4bc47f87b90d36))) (q (q (w 0xd641b688490f22 0x194c1cd8495091e 0x10bc21187cd11c2 0x24c446e8621081e) (w 0x1f2443f80350ef6 0x126a184c0d5036e 0x8e43f84970046 0x26241f3801d0d39)) (q (w 0x1ab2329c36d0806 0x67c3d2855905e2 0x1ef43df80f512fe 0xca4192800d11c2) (w 0xd643dd837714be 0xecc01180e3137e 0x194c49f893d027e 0x21fc01a893111ba))))) (q (q (q (q (w 0x3540db84eb0f92 0x194e0ec830909e2 0x3f43e787190f79 0xdb40068a3f06b2) (w 0x26fc3dd835b06ee 0x125c24d80230736 0x21fc49888dd11ae 0x1f2c18480d5036e)) (q (w 0x262c495870881fb 0x12f43d2812909ba 0x1f2c20080fd0942 0x21fc46e86210ca6) (w 0x3f606a80350ef6 0x7b449388e70f95 0x11c443687cf0f42 0x24f425c836d08de))) (q (q (w 0x1efc01181330942 0x1ee419683270f76 0x237406a830901fa 0xd43bd887f1262) (w 0x142c0f789a681ab 0x12e44b6839510da 0xf7c3dd8023127a 0xdd401a89a30e4a)) (q (w 0x237449880d50f8e 0x295458e402390fe 0x24cc2778a8f06b2 0x24c406a87c706ea) (w 0x21fc46e8423085e 0x22fc32683da81fb 0x1f1c49888dd01fa 0x8e011887f01aa)))) (q (q (q (w 0x1a142a987391081 0x2b2410081e509de 0xa9459941b78f96 0xf7c2f887bb0ebe) (w 0x1f3c4898791017e 0x3f454788491346 0x1414286850f029a 0xdd431087cd09de)) (q (w 0x8c46e80d50f8e 0x24c443f83b31266 0x4142df86b081fb 0x53405682870b76) (w 0xe5400e850b001a 0x1eec1ac886d054a 0xf7c3e78791089a 0x2a3c424849b017e))) (q (q (w 0x3f421789a3137e 0x1f1c1ba887f0766 0x3f646e893101aa 0x25b400684310931) (w 0xfa445f887f003e 0x193449888dd06ea 0x7b606a87c701fa 0x13bc3a3871f0dfd)) (q (w 0xdd41f481ed0a1a 0x1f1c32689631262 0x237443f80fd01aa 0x108c54584c483db) (w 0x14342778747093a 0x258c45f8023074a 0xdd407e887f0c9a 0x24c406a87c711ba)))))) (q (q (q (q (q (w 0x2c141c981b68047 0x17c45f83eb06b2 0x18844b1837507d2 0x21fc32680350ef6) (w 0x7b403987b90096 0x23741ba80fd07d2 0x53449880d50f8e 0x108c39240238046)) (q (w 0x1f1c1ba81ed0046 0x21fc49888dd01aa 0x51410888e48047 0x3560ed8540806b) (w 0x127c24e844706b1 0x16dc138825481fb 0x158c30541b78b7a 0x11a41c5837c83db))) (q (q (w 0xc2621785bc83df 0x10bc2db82710b79 0xdf60df890c86ef 0x10bc1bb82550b79) (w 0x14340c4816e86ef 0x11144ba43db8a0a 0x137626f854487bf 0x18862ab89bb0a9d)) (q (w 0x246a326c3950a15 0xdd428646539312 0x1a6e1ad84fe8d0f 0xfa41f2838901f9) (w 0x1ab61ba83da8d3b 0x16ba358c3b10aad 0x54448646bb881e 0x130c30c470982b2)))) (q (q (q (w 0x96413885fc8e33 0x1cee11f85ac8e3f 0x16b233fc67f0c81 0x1a340f045ad8e92) (w 0x1d6611f82828e8f 0x268a420c1ff13f5 0x142a43fc3751682 0x8428648dd86ea)) (q (w 0xe445874021803e 0x24060fe8a9c91ff 0x1c3421c84470939 0x246e22384388e1b) (w 0x4fa493c371129d 0xf9a495c3590852 0x24c62018a03071a 0xd5c25c8a25027d))) (q (q (w 0x251e29285069267 0x253e11a82f705b1 0xd62326c36f0c99 0x1384408496f91ce) (w 0x26161c6837e92ff 0x16aa4c5c38b06fd 0x14bc2ca49bb89c2 0x123c5478a0a937f)) (q (w 0xb9c17085570c32 0x27362e985b70b72 0x27ee1358b290bf9 0x16e42db80b3139a) (w 0x15f24e6cb510ba6 0xb340a2818b0b3a 0xd6441a83950bfa 0x2d841918551152e))))) (q (q (q (q (w 0x2cc4e689fb05ce 0x27ee5a885b90b6e 0x28963e080630ef5 0x1ee253ec1ff0f7d) (w 0x129c3e8495592aa 0x12d426b4ae38f8a 0x2c3e2b9855095fb 0x1efc58dc12b0f49)) (q (w 0x26ce31989b2963f 0xbcc3a5c74b0ce9 0x1a0e32286829683 0x2da624884470875) (w 0x1f325b5c6c909cd 0x1d6c2fa4b6d8b72 0xdee538837a8eb7 0x1fda5b7c4e90a19))) (q (q (w 0x10da3fbc7fb06c6 0x25642f34b71888e 0x256655f86148bcf 0x154255fc5b30922) (w 0x179c2f24b738aea 0x179e1ca85368bcb 0x212e09784011095 0x165a5bac6e107a9)) (q (w 0x1c542724b778ae2 0xe8c1e94b798c92 0x2df621981ee96f7 0x207a5bfc2c10295) (w 0x2e062e085c50ee6 0x285a5c1c5d30c2d 0x15e430b4a178b7e 0xe8c2a987c88af3)))) (q (q (q (w 0x18c0f183d5032a 0x27843e64b858f72 0x2e260e7814a970f 0x2e2e10a82110295) (w 0x114c523893d0985 0x2e3e288858a971b 0x8940a54b9183fe 0x16742bb86ea9727)) (q (w 0x60c1a646eb8b2a 0x9dc49c4b95830a 0x2e3430d42778ae2 0x14942cb4b8d8c2e) (w 0x2d8e2bb8b62972f 0x1a343708a6f1709 0x18dc26c870f0e06 0x1ee43df8a250266))) (q (q (w 0xfac0f98211043a 0x1dec20187c10046 0x186c2508a590812 0x18dc3274a6f8aee) (w 0x4a452c821d0f7e 0x29bc3e284bd0f4a 0xfac2bb861b0942 0x29be204877b0046)) (q (w 0x15dc53781d114b1 0x4ac254885694df 0x1440804b858c6e 0x165c28789e69733) (w 0x12e430a85bf0f9e 0x18dc5c287c51482 0x1efc01183590256 0xc7c0e883190f4a))))))))) (q (q (q (q (q (q (q (q (w 0x15dc1f58a6f171a 0x1784186861694df 0x291c22684c2970b 0x1674297893d1737) (w 0x18dc4e44b9d954a 0x4c441d84d69393 0xb043c887bf0c6e 0x8c2fe8a970526)) (q (w 0x164441dc4a10bc2 0x2e144b68b9d03e6 0x14c45854591954a 0x16525c2c96d154b) (w 0x25b45c285fd0c22 0x2ad426d4b858a62 0x4c419e86c11156 0xbac3df87910c6e))) (q (q (w 0xa4c16382cb0316 0x8c29885fd0c32 0x99c1e288608d83 0x136c26b81c30886) (w 0x1c0c19e834101be 0x4c442786b90cbe 0x1e441c0829d0186 0x2a3c54b83590f86)) (q (w 0xca43dd86370046 0x2e1436085df02ea 0x37e2c8814b0e52 0x2182133c5710c2d) (w 0x13e40cd82ab06c2 0x1ae44318541067a 0x188c42b83c50e4e 0x18dc42c89b9109e)))) (q (q (q (w 0x23843d287bf0246 0x2d44175831d062a 0x1f0c3c8843d0c32 0x15645478a9706b2) (w 0x8c12d850f0c2a 0x24e43e484eb0a5e 0x110e29287c70bf2 0x110a27cc5b70f99)) (q (w 0x14c4297814b12d6 0x20ea221c0df0f7a 0x16464b6859d03e6 0x110c2c88b850295) (w 0x197e58585fc8b23 0x67c4dc87270a81 0x1ee43df88e10c6e 0x2e2c11187c70046))) (q (q (w 0x167437585070ab2 0x197c2e984ef0b2a 0x197e3de88990f92 0x1b0c19e82930bf9) (w 0x18dc09884db0e1e 0x1bae16385fc8d83 0x186417586c10f7e 0xd643c880230bbe)) (q (w 0x197c1c883eb152e 0x164422180df0296 0x186413985fc81bf 0x110c2c880df0bc2) (w 0x110e1b78a0081bf 0x1f1a2c8c3a30f89 0xe8c245465f91c2 0x1ca620483588d83))))) (q (q (q (q (w 0x28ea41dc0fb0935 0x1862430c6270ab6 0xe5429c48e1863a 0x57c0a082449477) (w 0x28c322867d0d2e 0x78c16c82dd0026 0x1ae434286a903c2 0xb720a0c19f0676)) (q (w 0x1a1435481e30072 0x67c19d81410d72 0x9160cf85408283 0x1a5e1ca838b1089) (w 0xd623bac77508b5 0x14b42834b0b96a6 0x75408e87a4970b 0x15642be88bd03ae))) (q (q (w 0xedc006411d8fa2 0x2c2e1c58b0a917b 0x52c2ba8895119d 0x27342dc824913aa) (w 0xd6244ac4e90ba6 0x176c4e088cf8a4e 0x9242dc89f3173b 0x6bc0d683db0296)) (q (w 0x14340c4800700a6 0x6b6585884509d2 0x6cc059816b0019 0x175c5b085b70b72) (w 0x340b581b2835f 0x16dc2dc80b30496 0x2e7c2ee8b9c973f 0x6240e7854b0296)))) (q (q (q (w 0x2c2c42284e90a1a 0xca40d94b9d835a 0x2d2c0f04ba182d2 0xa0c04f82470d26) (w 0x1d7c34686a1050e 0xc8c3df829f0be6 0x16843dc81b3059e 0x6540a688450a1e)) (q (w 0x1f4431285bf04b6 0x176c5d087bb0f9e 0x6b40a481af173e 0x1a4e2748b0b0a1a) (w 0x17c25d0c4a7090d 0x22cc5d086fb107a 0x3446084330f8a 0x103c312869302d6))) (q (q (w 0x17742ed89e50fa2 0x6bc5cf87cf0b7e 0x143c274850d0292 0xe6c0d68b0b108a) (w 0x320b5cb9d14ba 0x177605981af8e6e 0x16e44f985f90bd5 0x17fc0d581ad0bba)) (q (w 0x14340c4816b0296 0x1776585884509d2 0x6bc004825107b5 0x128430d41af8a1a) (w 0x18b443e86fd090e 0x2e7452e839b0f96 0x22cc3e7840f0396 0x17743e885d30866)))))) (q (q (q (q (q (w 0x16f421a87c50b72 0x6ac0d681a9035e 0x14340c4816b0296 0x1a4e585884509d2) (w 0x163a37dca6f0b35 0x78434287390802 0x84049877b0402 0x18b41c98399001a)) (q (w 0x1bec3e585390d26 0x17743e885d30f9e 0x1ee40d785b90b7a 0x7240e681a90356) (w 0x6b45ce816b0296 0x6240a6850f032a 0x2c2c42284e90a1a 0x6a63a985ce82d7))) (q (q (w 0x2c2c44a85711639 0x6b6274816b0aa2 0x5240b4832b04a9 0x2894100875c82d3) (w 0x248c1da80930ef6 0x534422850f035e 0x15642ab8b0b0a1a 0x1ee4274816b0aa2)) (q (w 0xa64151867e839b 0x794141803b034e 0x1d1434686a103c2 0x24c3bd82010b16) (w 0x93c3dd83db0042 0x5a43dc81cd059e 0xe642f585b90466 0x1f3c29c83570726)))) (q (q (q (w 0x6240a6850f0a76 0x156458588450a1a 0x5243e887cb0c4e 0x15f40eb81d30376) (w 0x13a40b58551035a 0xd642ea89fa839b 0x13a458588450a56 0x6bc028811c8727)) (q (w 0x1f141c9824f0f7a 0x5a4214844b1166 0x260c4f98b010b6e 0x73429583590baa) (w 0x1f2c2be86270292 0x1544585850d108a 0x13a40b585570736 0x233a08ec1ad0fa2))) (q (q (w 0x2c2c422811d16a6 0x52c12689f2823b 0x14340c48b0f119e 0x13a40b58b0b108a) (w 0x17544354169823a 0x14ac1ac41ad86ae 0x52c2ba81ad13ca 0x624059824d0b6e)) (q (w 0x154458588450a1a 0x5a408e84e902d6 0x5242ed857c823b 0x27cc1ac852b135a) (w 0x15440b4811d0b72 0x2114286818902d6 0x41a08ec4e91616 0xec41f2416980a2))))) (q (q (q (q (w 0x62603883e482d7 0x4c431b829d1421 0x13844328622835b 0x73606887c2835f) (w 0x25ba127c11d0f99 0x20da1c9c5fd089e 0x14c43b645dd877a 0x1cde19487bc8d27)) (q (w 0x16323a2c1330ef5 0x1dac39c84a112a2 0xd623aec3f5109e 0x25cc30c45e38bc6) (w 0x2da2432c39112da 0x1d143df486b8162 0x22ce2ec89ec912b 0x2592460c62b1539))) (q (q (w 0x100c4df48cf8c4e 0x25ce3128ae092cb 0x2c8a4aec62712b9 0x133c3aa4983899a) (w 0x26b62648a928eab 0x2c9a4f6c4cf1501 0x18945a449fb8722 0x2a063168b9094bb)) (q (w 0x28f2529c63714a5 0x133c55b4a3d8c66 0x1a4e0a286929527 0x2632433c62d10cd) (w 0x13441b2498d8c4a 0x1dae319876a86cb 0x2e024f3c62f13cd 0x18c450a45c38b86)))) (q (q (q (w 0x268631889a0942b 0x1d7237bc4c70ded 0x18cc3a1475d8996 0x26b631489ac8e87) (w 0x2c92515c4c91455 0x18ac44b4a9d899a 0x24063158900912f 0x1daa420c6351081)) (q (w 0x133c4c8476b8996 0x1c1631487049323 0x2d0253fc62b14fd 0x18d44e94ab78c56) (w 0x13362668ac693a7 0x1d72340c6370d01 0xbc441c475d8c66 0xfdc03183d6958f))) (q (q (w 0xef2264c4c906c6 0x16e2570c0510926 0x402580c9f30bd6 0x126a080c0070012) (w 0x13a44ec4b0b8942 0x138427d4845908a 0x2c8e1d8869c93b3 0x140e01385031425)) (q (w 0x207a27ec36309f9 0x14e2509c80d06c6 0x20c229cc50714e2 0x6ca418c81f0a22) (w 0x2c962a8854f00a6 0x1f12290ca6b0a41 0x17f43e74b27953a 0x15425a0c50f0a22))))))) (q (q (q (q (q (q (w 0x14444164b498afa 0xc8430c481d903a 0xdee1bd850c905b 0x2da600383b50c75) (w 0x1e425c0c5770df5 0x15dc30d41cd839a 0x15dc2f28ac29723 0x1ad633886b4973b)) (q (w 0x198a5cfc5110be5 0xbc0a54663800a 0x19640644ba1812e 0x179430b46598c7a) (w 0x16cc43586189747 0x11a41c5896a90d7 0x197e32f85aa974b 0x25c25d3c2010ef5))) (q (q (w 0x103c5854ba98ab2 0x18943b389729617 0x122450b860c8ecf 0x21f442786fd0eca) (w 0x2eae1b187c0942f 0x287a210c3630841 0x4743e44a1f909e 0x14b42f4411d8f9a)) (q (w 0x2d0c2f84bad858e 0x30c4284b438c4a 0x8fc1424851854a 0x17f43758b7e975f) (w 0x2b3c432859c8dd7 0x2b3c10e80de959f 0x2dfe29288b0959f 0x2b3e567831901bd)))) (q (q (q (w 0x16a5d8c5d30bf9 0x2ece08f8119008e 0x1e925dac62f10b1 0x18bc26a4bb781d2) (w 0x15641cd85429773 0x88c10e8ae69777 0x1d1e3a3867495cf 0x194a5dec4070b39)) (q (w 0x189c3114653885e 0x78401d837c977f 0xa4c1a6437d83ca 0x92e1258a609783) (w 0xcfa5b9c1ab16e5 0x8f41444bc383fe 0x5e41328142978b 0x1cee20c873a978f))) (q (q (w 0x1df63ea877d0ffd 0x8aa3eac55b0489 0x63604a8091031a 0xf5a115c29f1421) (w 0x15c44514a1186c6 0x1abe357848a9793 0x75e0eb81d30129 0x294a5e5c4ad0d9d)) (q (w 0xbfc5034a53855e 0x15961fc8564940f 0x52a5e6c03b034d 0x1b42107c20f0426) (w 0x792109c4b1095a 0x2f2a5e6c1e1179a 0x172c5bc4bcb8962 0x6042904bcf8b82))))) (q (q (q (q (w 0x78c009815e97a3 0x5c0ae415f83c2 0xa8c14c8648802f 0x3ce079800c97a7) (w 0x57a5eac0570229 0x13ea5ebc6410cf2 0x1bc4764bd982ae 0x21ce1e4887297b7)) (q (w 0x13625eec72b0a81 0x22440a14bdf894e 0x2f8e0c188b097c3 0xf925f2c3b11395) (w 0x17f25f3c06b0766 0x5845c24be98a4a 0x15ae337856a82c3 0x1652598cb310ce9))) (q (q (w 0x10da5c2c971071a 0x50a21bc5bd13e6 0x10045ef4beb9796 0x14a45bb4bdf8c4e) (w 0x2fbe52c893c97db 0x17425f8c4a91669 0x19e432045d1887e 0x2fce2df89388cf3)) (q (w 0x1862228c451023d 0xbe43204bf58ba6 0x2fe6254864e97ef 0x2aaa5fdc4df0489) (w 0xe142914bfd86b6 0x2ef25ffc4fb09fe 0x53c1414c01844e 0x67c3a54c038546)))) (q (q (q (w 0x5427384fe8e97 0x1b242714c058e2a 0x177c48c4c078c82 0x16ac2e885ae9813) (w 0x1b243a984e30ba3 0x2732605c6410c92 0x17142d54c0d89d2 0x303e389814309c6)) (q (w 0x952608c19703c1 0x176430c4c138166 0x305e2b8859a982b 0x1a724b7c44d12dd) (w 0x30662ab8923009e 0x78260dcbcb169d 0x3076444870903f2 0x154a583c5d5160d))) (q (q (w 0x167260fc1c903a6 0xb62546c729151a 0x28c5774c21833e 0xf4a577c2dd05b2) (w 0x1b441d7835f07e2 0x16404a435f8dbe 0x9d41398616875f 0x1b7e27085ae84eb)) (q (w 0x32611ca591719 0xe545234c258196 0x2982613cbb117ea 0x10244a942498492) (w 0x2936526856e9853 0x1672615c3c30add 0xf8a616c5270812 0x1d4c2e84c2f8736)))))) (q (q (q (q (q (w 0x90e38486490486 0x30c631f865700d1 0x1512524cc291491 0x30a627089b90e4e) (w 0x30ce324872317fd 0xd6261ac1ff14fd 0xe8c4a54c378a66 0x1ecc2e087b69297)) (q (w 0x1e9e14f87a69873 0x1f32492c1fd1249 0x1ad41824c3b8b76 0x1ad6253860c860b) (w 0x2e5a61ec3631239 0x2a3261fc1d503a2 0xe5423d4a8d843e 0x287a620c5fd089a))) (q (q (w 0x8942ce4a1f894e 0x1e4a621c4070a62 0x1e523c9c7a11672 0x1e423d0c7a112be) (w 0x7fc41c495f8186 0x282e2e98a0a9673 0x163a622c1ff0f95 0x55c464486f90de)) (q (w 0x30960678c249193 0x311e0ab8363035d 0x7f43c6829f0efd 0x16723bfc33f067a) (w 0x143c55a4c498a66 0x27460ff89d0956b 0x1b42625c3410f7d 0x18e2257c4b3095e)))) (q (q (q (w 0xf3c2458487014a 0x1f321e7c06700ca 0x8cc42944b38ba6 0x2e4618f8b90989b) (w 0x2882627c38314c9 0x31463e787bb053e 0x182430683c71461 0xebe10f83ae9463)) (q (w 0x193c37c83bf0915 0x46a1dfc4a51372 0x239c23c411b80b2 0x281c1094c53817a) (w 0x225e44b882a98ab 0x45a08dc31f0235 0x316625d8c57817a 0x46262dc0bb01c1))) (q (q (w 0x2bea62ec0bb063a 0x7fc1154c5f870e 0x96c5a74c618c62 0x319602b809098c7) (w 0x214a59cc6351671 0x19840774c67847e 0x142c3e340ef8c7e 0x4ac099877898d3)) (q (w 0x31ae26f84fe8ef3 0xa0c636c1570f8d 0x31c61f884d498df 0x1b8637086ed0841) (w 0x150a27ec15709f9 0xa7c2fb495192a2 0x1e9c3da4c738c6e 0xb2c29685fc8f4f))))) (q (q (q (q (w 0x31d662c87288597 0x216263bc4bd0c35 0x10642d74c7987e2 0xc46324c7b847e) (w 0x165c0ea876c98cb 0x2094253881098fb 0x32064f987cc98ff 0x2fa25c0c1d11701)) (q (w 0x3b43224c838bae 0x2aa44d94c8581d6 0x160c1064aa986b6 0x322602f83e2990f) (w 0x17f2351c6a30565 0x104c4854c8b8bae 0x116c05086589217 0x12a43d5465988be))) (q (q (w 0x323e0ab89d8991b 0x324640489ed1031 0x16aa649c3191739 0x1f4264ac23f1226) (w 0xc542bc4c978c52 0x2e9c3e54c998292 0x326e44287c8974f 0x32763f6819f1041)) (q (w 0x8b60a381490459 0x1f4234fc69f0ef5 0xfd43e54c9f919e 0x328e27082449943) (w 0x1e92098c1310f21 0x2c42092c791024a 0xfd45da4b118ae2 0x32963e787c10f96)))) (q (q (q (w 0x2032653c35b0a15 0x1e423d6c7ad096a 0xd32406c77b025e 0x1882654c13b0436) (w 0x245c3e44cab8762 0x2d4429a847a922f 0x11044d545359762 0x324e0a48c929357)) (q (w 0x2da2656c5711649 0x32be31089239246 0x28a624f85b51451 0x223a658c3f510b1) (w 0x2b4c2f5488f95a6 0xc5e18b8ca88bd7 0x1262654c40713fd 0x2634413449981f2))) (q (q (w 0xdd458e48279056 0x1fcc0cf8824963b 0x209e41388289967 0x2dd638183f716e9) (w 0x240a0d8c1b10aad 0xc645684903909e 0x11a41c5847c95a3 0x32de2888902996b)) (q (w 0x2b4265cc37510d9 0x15d618c85750bca 0x1db265dc42f0f99 0x32f60a282230a52) (w 0x1d5c1fc83fd1355 0x213c5da885710ce 0xc4c1a649ab8a22 0x33060f9834c997f)))))))) (q (q (q (q (q (q (q (w 0x5c2494c5111251 0x159c3a14cc3804e 0xac4352867106aa 0x213448185c90b96) (w 0x1ce428885650eae 0x144443742b1909e 0x21be38487468acf 0x24d2385c2010e15)) (q (w 0x156c3b4493589c2 0x5940c785068ed3 0x331e2e08866998b 0x28423bec1d90ef9) (w 0x133c5bd4a1189a2 0x2fc62638bf096f7 0x15d2649cacf1925 0x51c5d645758292))) (q (q (w 0x21ee31a887a975b 0x26d22b2c6270ac9 0x18b45c749b58996 0x2f7e2638bde971f) (w 0x24a2638c62f18e1 0x5245ce49298c5a 0x287e3148a1e973b 0xf3a623c4d1188d)) (q (w 0x134437043cf899e 0x2a1631a8a848dc3 0x31c24dac62f1369 0x18a435a4c718996) (w 0x133e26786c08d6b 0x2492360c63513a1 0x18c411549258c62 0x2236313888c8457)))) (q (q (q (w 0xd7a263c4c7143d 0x1344210435f8996 0x132e07488ba8843 0x24f4268c5e30c31) (w 0x22ee27985f08bc7 0x158c20982390ee5 0x91455385ab0ac2 0x188c39585c109c2)) (q (w 0x1f1a2b0c77111e6 0x169c2a249d19756 0x240c4c68830943f 0x224c4488b789063) (w 0x203a3eac55b0faa 0x215a5bcc7af01d2 0x20c440e4cc995c6 0x12d461c481d9206))) (q (q (w 0x209a418c60f0c16 0x26f43d4481d903a 0x26ac40f47a98fe6 0x13d627a8746904f) (w 0x1f1a4d5c42f092d 0x30e63e587cf10ce 0x1f12665c4a91029 0xa4c6604ccd976e)) (q (w 0x16ec2278cb49983 0x34e219825101a6 0x1efa508c3f51421 0x61c0b84ccf8262) (w 0x20146638800830f 0x1e7a668c7fb0ffe 0x1e743d18799198e 0xc9440e8cd1055e))))) (q (q (q (q (w 0x1f9c61a87f8903b 0x1dca413c8270e02 0x2ed41e284ad0b96 0x272442a890303ea) (w 0x1fb43ce82af14fe 0x1ee43ff882b1036 0x12741d98ca49393 0x272441388570942)) (q (w 0xc942d083290f72 0x18ec6524cc7903a 0x331e663804900a2 0x126c668c4a110ad) (w 0x51c0b84cd3886a 0x329444785eb0522 0x16f42758cd30156 0x3412884350b76))) (q (q (w 0x1ee44e48827198e 0x207419483250b42 0x17ae1928ccf065a 0x34c24d8a37092d) (w 0x215c41384a1085e 0x20742d083251392 0x34e19487b90bd6 0xa3c2f5c4530b75)) (q (w 0x34a147cba5098a 0x34e1968325199e 0x2f2c5038b4f1071 0x2d6a40ec8570426) (w 0x65455848278762 0x156c0f084fb0ffa 0x224c0a881fb0ab2 0xac439f88c310c6)))) (q (q (q (w 0x1fec4028511177e 0x163c1fe8b2a8563 0x1ce42888867171e 0x32dc15687d1109e) (w 0x36c15881ff0f8e 0xac63dc8279064a 0x34a447c06b16d1 0x2b52069c32d0562)) (q (w 0x34c3e542b181f2 0x224e2b387c681a7 0x18724e4c3250f7d 0x12845408a378ab2) (w 0x219c42b87390b7e 0x2a0659c82eb109e 0x127420784a10e0d 0x2c542c74707893e))) (q (q (w 0x1ac1da83e495ab 0x3296523811a962b 0x331e048818d0062 0xc943df8a810f8d) (w 0xd62540c0d30f72 0x331c2028a4718ae 0x224a62bc05700d6 0x1e9462b87c107ea)) (q (w 0x7fc0958ccf112a 0x2a0409087b90f7e 0x462449c0d3064a 0xc4523811b14c6) (w 0x4dc0704a63805e 0x2dc5314c57816e 0x1e940658c57198f 0xa4c0068ccf112a)))))) (q (q (q (q (q (w 0x1f1c28881211206 0x224c4e48a810256 0x1872449c0d3064a 0x6340e88031148e) (w 0xfac2ac80950122 0x213c39c8567171e 0x26dc0c38092831b 0x30e42df818c8c3b)) (q (w 0x333c44a81030f8e 0x2a0409087b903fe 0xc9406983290f7e 0x11e4498049008e) (w 0x4ac02380f90f49 0xc9444987bf1502 0x122421f86d8808f 0x3d43e240d38916))) (q (q (w 0x67c069800d0f4a 0xff437e8b31033a 0xcd426983f507f2 0x30e465b856710fa) (w 0x38c02387c70f7a 0x2a0409587b903fe 0xc9419488930f7e 0x34e22e87c2808f)) (q (w 0x16ea023c0470f95 0x32343fc4103884a 0x11e1968046831b 0x9bc0908bd5163d) (w 0x126a137c25904da 0x32940a54425897a 0x3cc58f489388e2 0x240c177877281e7)))) (q (q (q (w 0x1ae41578a53169a 0x11c3e74a53909e 0x1dde3bb88f0808f 0x1b7a029c05315b5) (w 0x263440246df8832 0x70c19e48f19002 0x129441785c30682 0x1c0448188550d72)) (q (w 0x170e478884f10ae 0x17c415685171039 0x20f42e0898d14ba 0x23c642786b90ee2) (w 0x1f1c4f6c9ed0f81 0x2a741ad8a011503 0x2ed41f58adb8f9a 0x2d3643e86f30f86))) (q (q (w 0x29340e384851661 0xab427082450a8a 0x31fc402881f0552 0x1fcc659882f0b86) (w 0x129438089b90e4e 0x294c3de45c390ae 0x128c06887bf0f22 0x1e42529c857094a)) (q (w 0x1efc4d08bd59092 0x213c35c8771107a 0x11c1928bb507d6 0x2ab46564b4d969a) (w 0x2b74540882f0f66 0x1bcc25084a907d6 0x21f43808857176a 0x7ba3d9c7c309da))))) (q (q (q (q (w 0x294c3e34a819632 0x2b7461cca8114a7 0x13b40058bb507d6 0xca45a687b3064a) (w 0x1c043e847b3808e 0x1ece19687b295bb 0x270c175848512a1 0x1f24250819f0e96)) (q (w 0x1c9c39b87d112a3 0x8cc42b87011372 0x13ac0058c7f886e 0x8cc4a84c8d8f72) (w 0x1f044c887c892a3 0x62c4a88290994b 0x16742bb89b70296 0x9241ac83950b2a))) (q (q (w 0x294c1f587bd15ba 0x13ac0238857176a 0xc943dc89b90e4e 0x254647f83588317) (w 0x13ac0c5cb510315 0xcb419487b3191a 0x2e162b88b848f67 0xfac49c89971131)) (q (w 0x215c5da883d0942 0x11c56e89978ee2 0x1f323d9c7b3191b 0x334e500835b153a) (w 0x33563c8846d06b1 0x335256dcadb0f85 0x23fe47f87bf1342 0x26dc14882931895)))) (q (q (q (w 0xd641ca859d03e6 0x2a040f780b3084e 0x2eac522442791fe 0xd6c3398a010e42) (w 0xd642df845b0702 0x16f44f985b9081e 0x15fc3e1800d04a2 0x136c1f584eb008e)) (q (w 0x1c0c26b84a3094a 0x213c3ab887d0de6 0x26222dcc7b3169a 0x2d445298359108e) (w 0x2d3427587b30b72 0x2e722dcc3250652 0x1ece656892f0396 0x16e63e28c8d0b71))) (q (q (w 0x2d3c40e86dd189d 0x29fc2568a5d03f2 0x213c35c885910ae 0x13d240ec87d0de6) (w 0x21542f882450666 0x186430d85bf0ab2 0x1c9c427875705d6 0x2d1a27ac19f1372)) (q (w 0xb7415482ad03ea 0x13d451088390e96 0x205c4cb8811033e 0x215c32884a1103a) (w 0x27f42d087e70cea 0x203c3fc82790f86 0x213c35c8a8889eb 0x24bc0e58cac8fcf))))))) (q (q (q (q (q (q (w 0x182c2878b0c9023 0x170453648478be2 0x268649a87fc91ff 0x265c25088f30e4e) (w 0x200442b87711372 0x184c5f749b78ff6 0xedc37f87c28c27 0x138427987fd08b6)) (q (w 0x126c24e840f154e 0x170442b85f10942 0x21f4379884f0eae 0x27ce3fd8801100a) (w 0xfac21c83570ec1 0x2ca45014a2190b2 0x16e40058a210846 0x288642c83eb008e))) (q (q (w 0x23c46598c291049 0x230452e8c1a94a7 0x20ba536c7e9103e 0x29b452987ef103a) (w 0x215c3e1845b0706 0x21f437986b910b2 0xe6c51086ff109e 0x128424d849d081e)) (q (w 0x27cc3dc847f10ae 0x1bfe2dc83250652 0x29b41b188f11015 0xec422d8a130706) (w 0x128424d849d081e 0x215c42c86b90de6 0x1ee43e1884f10fa 0x127421888bc8fdf)))) (q (q (q (w 0x1bfc3f78cd10936 0xc942dc832913e6 0x24d43cd4431865a 0x34a37fc7990f3e) (w 0x5c2069c0bf01a2 0x9c45ac479991c6 0x2cc3cfc25904e3 0x1bfc06987990522)) (q (w 0x1f9c2078293055e 0x216425083eb0936 0x1bcc2dc89b710ae 0x1c9c3b888f310fa) (w 0x10c427687b31372 0x2ce1928329008e 0x34e3fd89a11001 0x2ca218c9350f91))) (q (q (w 0x29b43fb40b3865a 0x1f9237fc7c306c6 0x19dc50987f5103a 0x1bcc22d83830dfe) (w 0x21f442b88590d72 0x1ee43e1847f109e 0x1fbe3fb87f48cef 0x10bc194832d0ced)) (q (w 0x126c24e840f086a 0x16e405985a1064a 0x7cc460467799a2 0x20e429989568feb) (w 0x18642bb82eb0296 0x1e6414885b30c2a 0x24ac3f787e70526 0x2fc22d849d0766))))) (q (q (q (q (w 0x21f437987c308ba 0x126c2078325085e 0xfac00684eb0492 0x126c21a8859132e) (w 0x11c2dc80b30cee 0xf82059c32d19a2 0x23c440b46779232 0x170c3fc880f1026)) (q (w 0x15fc19283290f72 0x1eaa2e1c32d008e 0x1ec23fbc805096a 0x2cc40cf8cb3137a) (w 0x1ea442b87f711b2 0x202e07180f913fa 0x22243e885c1108d 0x9740f9817d037a))) (q (q (w 0x214c41c8b31067a 0x1d943fb83eb11b2 0x215c42c86b90eae 0x26c07a884f0f52) (w 0x38c13c880b001a 0x11c19285c315e6 0x20c43e845c38166 0x6f412e82ad0ad6)) (q (w 0x2cc441c8853067a 0x1d943fb83c511b2 0x215c42c87a90d72 0x3407a853b109e) (w 0x3324276891f01c6 0x15fc19285c30652 0x201a2e1c0b3008e 0x32444f6848d0746)))) (q (q (q (w 0x30e23d4c7cd0832 0x41c024816907ca 0xc9442c83eb0166 0x1f12083c7c50652) (w 0x1bcc1f5810715b6 0x1ea2083c87d10b2 0x21f437e86f319a6 0x38c3e2885907d6)) (q (w 0x11a3d4c7c30166 0x1d5c35c87a9084e 0x2ac42c83eb109e 0xcb419280b3020e) (w 0x41c19687b2820f 0xca402385c309da 0x1b3c6318838820f 0xe0c2bb82eb0642))) (q (q (w 0x116c30a86190fde 0x29ec207894d087a 0x14407c89a9092e 0x1bcc25087c3001a) (w 0x21641e283eb10fa 0x11c05989fd10ae 0xca419285c3020e 0x1ff40cf8c28884f)) (q (w 0x1ea63fd87e31002 0x1fde14987990521 0x2bc3dc87a90fce 0x2d6c1cd832d0156) (w 0x215c42c84a107d6 0x41c02380b3084e 0x109e19483250b86 0x1ea602880490c75)))))) (q (q (q (q (q (w 0x7343df82af0fcd 0x1f8c6518800839b 0x21ac14848078ff6 0x1f9c41c829305d6) (w 0x203c40387fc901f 0xe543cc859d03e6 0x115c19287b9039a 0xd642ac89b90e4e)) (q (w 0x2d941dd84230e3a 0x9cc19041cd865a 0x32d4148844f0c32 0x294442487990aee) (w 0x2bc05580b101ea 0x216425083eb039a 0xc9419480b310ae 0x170c0838427065a))) (q (q (w 0x3d419041cd808e 0x124c00682770c36 0x1ecc48f854f006a 0xca408381cd0ae2) (w 0x11c19284ed0b86 0x13ac63f40358166 0x16f2083c7b909ea 0x41c0e6c0af0162)) (q (w 0x11c192832d09d6 0x41e19480350166 0xd4194818b0f89 0x41e19684eb020e) (w 0x62e0838af10165 0x20b2139c80b0019 0xa4c14885b3157e 0x116c05f87ef0fce)))) (q (q (q (w 0x1ea424b840f08ba 0x1e64006805101f2 0x215c37883eb0942 0x13ac124877110b2) (w 0x41c0c587c304e6 0x11c19280b3006a 0x14466884968317 0x7340c5842f001a)) (q (w 0x2cc01a84eb020e 0xfac3fb4107865a 0x2a0a0c5c85910aa 0x1eb424b8c790dfe) (w 0x215c37886c30942 0x2da43e187710cea 0x10bc14784968493 0x3e42a985710492))) (q (q (w 0x340288049009e 0x2cc19283290f72 0x16e401a8107008e 0x16ec2df818a820f) (w 0x41c05780ab0162 0xcb401a80b3008e 0x1f2426787c0806b 0x1f3454987c08167)) (q (w 0x2802083c7c50f8e 0x41c203818b9316 0x11c19288950f86 0xbcc2634249806a) (w 0x1efc3e887bd1226 0x1ecc139c7c50f9a 0x13b402382490652 0x293c44a4249864a))))) (q (q (q (q (w 0xad41378290851f 0x25430e828f0652 0x2a0402b840700d6 0x2c7c44a8121001a) (w 0x224a04acccf01a2 0x298c62b82b50572 0xca413980b701a2 0x225458f8249012a)) (q (w 0x4840238325199e 0x3dc0794095806a 0x1ecc0c540f3963e 0x1f0c0838273080e) (w 0x3de079889509da 0x3454084071351 0x41e66780d1112a 0xae42f3828f1779))) (q (q (w 0x101c3cc8291056a 0x41c05780b103de 0x333c44a80f701a2 0xd40238325012a) (w 0x22241568902812b 0x158c59880a30ee6 0x3de179819f0e96 0x1ccc0ac81f51821)) (q (w 0x1f041b18c710cb2 0xf1c07b87c9111e 0x131c30785cb0b92 0x2b8c3e884d505e6) (w 0x1bc442787650e06 0xdc33a868d0ee2 0xbb443740f78f8a 0x1d2c075833705de)))) (q (q (q (w 0x10dc0cf82331386 0x2b7c3e284eb0f92 0x1f0c3df87bd01ee 0x22542d0857f04f2) (w 0xc943e38ccf01b6 0x2d140f740f7806e 0x2694244839b081e 0x101c58a4107894e)) (q (w 0x1d2c2b18c1c8317 0x153a124c2f3033e 0xe6c0ac836718d6 0x103c6388487073a) (w 0x1f240c581ef0f82 0x172c2e485590492 0x41c263860f01d6 0x168457187d105e6))) (q (q (w 0x1c6c42787650e06 0x1be433a868d0ee2 0x41e3e280371372 0x18541e985bf1175) (w 0x15142ac84a109a6 0x103c1d1894b1322 0x67c4a881ef0f82 0x1c9c42787570f92)) (q (w 0x1f1431186e31372 0x1ca453983588317 0x1ef4083846d0316 0x3407b80d10f7e) (w 0x2254667804704f2 0x7be19280350f8e 0x141cd80ed0919 0x1f0432d840707c2)))))))))) (q (q (w 0xd8c3e287bd0192 0x116c22e835b06d2 0x2d420784330f86 0x26c12880cb016e) (w 0x26e437886f903de 0x1f1c06d83290ee2 0x1ee46678895163e 0xd4023832504f2)) (w 0x1ef812a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(11,10847144907794660253719),(16,127008760782983),(17,95),(18,936862532081139847),(25,116559575130249),(26,614087779472288341232139878432),(35,74962256289190918019350622),(41,114363102224523),(74,41210976781974787044996568835848872030),(89,12766200854575686836250),(105,503678055741847056802576998222240935002176),(106,109411771653782901061181479),(108,963870386218524806),(111,139104932995244),(119,2139948428184489377798),(121,864793943195303969),(123,1520417432743105203865292284616436443781500134751467855905),(126,120410080870554),(128,102265051635847),(129,1099011914171326642),(130,3383607),(131,849338296520764621668796373375021299323421711622513199784059409449007),(141,76472675437228434505547921),(142,15503081578),(146,10470228001),(152,10201079841),(159,1139531116342476954),(160,174243515532930815350438074963846827999279),(161,222104838832168),(175,747804643539490373091471999016),(176,1121523315976298665),(180,981896331680506002),(181,1058466322915647630),(195,1035923583015133318),(196,936862535503962257),(197,1551060607955961976011903762237573847350432449166773182497),(198,981890282352779328),(201,70124486732194071539032209),(209,13355924648406880313355),(210,32038452888361113923944458),(212,15053101674829869383732),(214,423374102792110105),(215,38689869460746878073749542),(216,1058470170803527819),(219,8966135548799832473746),(230,133605830647955),(235,8744693534779314937998),(245,100067437764751),(246,114852675792886373519163437),(247,41210733363338403849049261546656440414),(257,1842034374364004401),(261,33851841631294956146851856),(263,98967926202513),(265,224308761436232),(277,4464535439940503601184),(278,1080963428250927248),(279,1080969475564880016),(280,8634112159971199967296),(289,33798608172834084745915700856586253414964740284426),(290,13355929156955920621615),(293,1139544311555645621),(295,15772475506),(307,1139544862318485692),(309,837771247731761298),(312,139102986346675),(314,139104060121269),(315,1139543212648267957),(344,986399382491603083),(350,9187442435589269823671),(357,1121530463137374361),(385,11806479192865420607517),(386,37478951172067865624117276),(388,1094498968963571890),(393,106115557032093),(395,869295894763380881),(426,220457719136328),(431,8276050094276458821431119690956810),(434,12619077196526933065735),(443,73450582456316567458594962),(445,8523413693231168536710),(446,6125438744705404038538038238920710),(457,1121528813937164464),(466,127007620407462),(471,72845455256526777952116878),(477,1053963273782313166),(479,4722789871267564748826),(480,12322848430735546228806),(487,963221926042033300959301853199),(493,8523413684433464967302),(495,968391031765778567),(503,888879638002563292213115723846),(528,6937411062853300212681509058510927),(530,1139531116342124698),(536,7505387898412752829943626192543847),(545,8634116677870720508105),(552,8117526762517664342156),(588,8117553796212875042955),(599,224306613780509),(601,139104933027954),(603,37480131907821365445066780),(611,68727262109756),(612,12322888959833657434129),(613,4722776355519672352797),(614,124829265653053476420935767),(615,12765628834750780792858),(616,1139531665427103925),(622,1630427866859126826),(636,134155586912370),(638,108202698242195238399959087),(641,128106460790951),(656,36271648864101102147436584),(666,626472924476808980763803721880),(668,9150666051479267508390),(682,1062978719843696715),(688,174245343505410953197289634620480342679599),(690,1657393389933232205),(691,38690090848697360352673840),(693,33853944816841031007174696),(698,9335169527061300125869),(700,9335151511563211866284),(707,38690090848692410603995168),(712,119853948723275),(719,8892393620597372199057),(726,1878064824006098994),(744,921139219441970303187357696050),(750,8634058125027780444298),(753,1139531115671290037),(754,9150688575525389566132),(756,9298280542513306992820),(757,1094496219781808306),(777,9335137990317962666160),(784,8670987639222433071242),(785,28455207006),(796,213856219643910),(797,8486466158039661658246),(798,216055242899462),(799,218254266155014),(800,213308745809960),(801,34456525915544702910005266),(802,222652312666118),(803,224851335921670),(804,224853617901608),(805,3449143),(806,127007486189734),(807,576512435524599840),(808,3547451),(809,1094495120403939478),(812,846779399838009802304409124870),(814,3318039),(815,111834567592453638510764082),(817,155582103371782),(818,3318043),(821,3318049),(822,216057524879400),(823,218256548134952),(824,220455571390504),(825,216059672625224),(826,28992077918),(827,1085484072322023622),(828,162181455118376),(831,164380478373928),(832,5050916748228279681007576045543456),(833,164378196393990),(834,3383599),(835,1040455773166624934),(836,124258908258418),(837,20335034462),(838,3547439),(841,9298280541963685331113),(842,213310893555784),(843,133606435250377),(844,13651153631026661179442),(845,1612398074918617126),(846,986402131404865678),(847,10470162465),(848,3547447),(849,36270136028414079079350296),(852,3383611),(853,3416379),(854,69823804979453883109982342),(855,232760536037143348928926007322),(856,1058470171944542378),(858,1711436585662898236),(859,11806479192865622130736),(861,1666447868322136114),(864,13577312604387052888111),(865,3547457),(866,4722789852024635015190),(867,4206317070399232901192),(868,3187043),(869,218258695880776),(870,3187015),(871,222656742391880),(872,224306009833544),(873,3318091),(876,32039633624114613744893962),(877,181972664418344),(878,3318099),(879,111829881547431942942285874),(880,1022572930636017774983180320847),(881,3481935),(882,3514703),(883,186372858675272),(884,1090000867430719627),(885,1121530463204679852),(886,3383639),(887,2842967),(888,3449175),(889,3514711),(891,2596433187516747221688384177684512),(892,3416411),(893,1139543212715016365),(894,3514715),(896,8389353504),(898,37782916783059432370339869),(899,542278793643060786316869632022),(900,31131758528153741401669642),(901,38689795660254833396678673),(902,599229175598864247485581377675),(904,114363102478407),(907,1531950),(908,9335151499467107565724),(909,3449191),(911,75264561540079722029277330),(914,986403781008212107),(915,3416427),(916,132505379938449),(917,3481963),(918,1085481323207401670),(921,33853944816845430664527916),(923,1499194),(925,111829918476942290041921591),(927,3481969),(928,139104060407989),(929,1657386792527913033),(930,9664208929),(931,4722789847626051567654),(932,3416435),(933,38689574254271261716135983),(938,100949254004974105169363023),(940,11437499272096421175334),(941,38690090862203211298045984),(942,1139514067401695280),(944,76171477306278366437572808),(945,96718788228419618752167965),(947,4612231017210527318076),(948,38690238436166247341867100),(949,7584055375),(950,9298244509318241452204),(951,15200693646216236204092),(952,28186771550),(954,576512435189071942),(955,38689094508318756245340177),(956,85771571175457),(958,1080969473349263407),(959,6490985146439458115534816635379744),(965,1080959577744744497),(969,1116992773347090489),(975,9335142493365619548306),(976,1116998270905163831),(979,9150404801458388541468),(980,8486466158036507517062),(985,626472622208528154501192302766),(1001,1504246261309063238),(1002,4237642543515028428393852329292736487647207468),(1011,626464155521392693809531781152),(1018,11806713413031996907552),(1030,10201727009),(1032,76473450479738993235148974),(1043,1058466873409659027),(1049,1504264403250921542),(1050,1736913),(1051,113813011112078),(1052,4722789856972772868128),(1053,990912328639144093),(1054,3449209),(1055,3088705),(1056,96718234826095207838384153),(1057,136353670635672),(1058,73450914556265487358607560),(1059,63145956582544446563013936173925957692),(1060,1761433),(1061,36574175471425633317494801),(1062,1693419988130340967),(1063,27717009502),(1064,38690090808156164995727385),(1065,4722789854223926706202),(1066,576527280542302264),(1067,70375053164576),(1068,70375053066272),(1069,38690090808164962095530022),(1070,113812943978638),(1071,16107307089),(1072,4612194984016132948048),(1073,3481959),(1074,16980254908),(1075,544999334170386526),(1076,1058466873409683663),(1078,116562125701262),(1080,116562259992721),(1081,37480722275694266527842348),(1082,37480722275684918531293224),(1083,11142297321521979711530),(1084,1040449725315760270),(1085,11806425149669892284448),(1086,28723642462),(1087,1040449725315334286),(1088,11142315338119512449038),(1089,11142671148878353784846),(1090,11142671185715952746510),(1091,1094477525801844870),(1092,34456378341592113233592338),(1093,11437526296992653131814),(1094,4612194984015461744688),(1095,8671005660219421368459),(1096,14020088512500382261301),(1098,12886081569),(1099,5111761465191399221044627149946906),(1100,1139543212648366288),(1101,1139543212648120490),(1102,1139547611231568050),(1103,1139543212648317130),(1104,106115288629401),(1105,1085497266528592017),(1106,1581102),(1107,55314591967526261657600136),(1108,103914385932352),(1109,3514721),(1110,2892097),(1111,1572993),(1112,8560329705972183711912),(1113,1139544312226996437),(1114,986374640459989126),(1115,120407060603014),(1116,102814874558598),(1119,1040449725382910154),(1120,11806479192865622065184),(1121,3481903),(1122,1697887849535553558),(1123,777500098112323837167787278395),(1124,38689426680315922522431502),(1125,3416445),(1126,1139547611231699122),(1127,13577366650333239574576),(1128,2031745),(1129,16644571265),(1130,1085494517078286505),(1131,990912328639307915),(1132,1134992872366907451),(1133,13208413754460270542886),(1134,1044962121573064870),(1135,128650578813027),(1136,1139544860908757149),(1138,9150670557827942449320),(1139,16174882992),(1140,1080977723311128718),(1141,132504104632497),(1142,1040445877024571527),(1143,94905289007684416478355482),(1145,3449203),(1146,168776242905094),(1147,7084382987553988771984),(1148,64987400504012844940984455),(1149,932325396946477190),(1150,113809252556943),(1151,316950433453550339013965479968),(1152,96718677547955175890878481),(1153,576527279736995896),(1154,113812742193233),(1155,98967926169768),(1156,968388282986668167),(1157,284752506234715910802440798214),(1158,1918659564040838266886),(1159,32340684347767820887670790),(1160,13872528070710057934904),(1161,138555109056627),(1162,11142315338119445266446),(1163,131957099831405),(1164,132505379938511),(1165,1089992620221554834),(1166,13208332681418425950255),(1167,129207784136843),(1168,1058466322848465038),(1169,8671005666816961405067),(1170,96718529974000387191210001),(1171,1085481323139809415),(1172,13577348635934461386769),(1173,1139544311085990042),(1174,13872528070709923864632),(1175,1139543212648317098),(1176,9298244509316563935374),(1177,1139531116543705242),(1179,139102985822269),(1180,1139544862318485724),(1181,105561236906039),(1182,139103053766856),(1183,1139531116342493384),(1184,1761400),(1185,139102986403957),(1186,139100838338653),(1187,1121528813870399654),(1188,11585073225236054728730),(1189,109411771653779054783848495),(1191,11585118260682304167978),(1193,1085497268072218825),(1194,11437765008663691845682),(1196,139104597278893),(1197,1058466323049865370),(1198,14020088508102268911676),(1199,83568722632727),(1200,1040445877025054862),(1201,1094495120404332698),(1202,1121528814205788361),(1203,118211728761031),(1204,7084252354570109820987),(1205,1810632),(1206,1810641),(1207,16175046832),(1208,9150670557827942711496),(1209,14020088512500852293692),(1210,968389382498336903),(1211,1736903),(1212,1914089222441615402),(1213,1914056233065988110),(1214,17833685210871661313736710),(1215,8634058074443668545626),(1216,1585329197549879313),(1217,1540294300586926102),(1218,1049465171377447046),(1219,1058466322915647686),(1220,118211594494102),(1221,126458200121478),(1222,563016481593081912),(1223,4722789871818260496410),(1224,4722848418613416312911),(1225,68725584314442),(1226,130304812941480),(1228,1085497268139204777),(1229,13356005721448725102666),(1230,1121528813870252208),(1231,27506272503542194532073478),(1233,1040449725517127830),(1234,1558314196654440474),(1235,7674777888649368625296),(1236,114363102093451),(1237,1094495670428688586),(1238,1585335794150318160),(1239,1085497818096238760),(1240,136902151184556),(1241,1657386792527921231),(1242,1585333594590093344),(1244,27918336094),(1245,13651113095330943262770),(1246,576529478088654877),(1247,1121528814205796553),(1248,9298253519816232853706),(1249,4722789853673566847002),(1250,1058459725509836934),(1251,38690090763120168722120729),(1252,1499200),(1253,114363102478471),(1254,9335174031210683580598),(1255,8486466158589753508040),(1256,126457662332999),(1257,36574175471409690399072288),(1258,1121523315976364201),(1259,1121529913046130869),(1260,13208386729564038815782),(1261,8560329705974331457736),(1262,1040455772629557383),(1263,936862535235461255),(1264,1139547611231781084),(1265,1121529911972389045),(1266,9298276039463033012434),(1267,4464634540575400001568),(1268,1121528814004240556),(1269,27506272503543844001349638),(1271,1062978719844090062),(1272,1085473625149415592),(1274,12322934004626561294410),(1275,98416425255046),(1276,1121528814205984976),(1277,1139543211507310793),(1278,1499182),(1279,8634116677871190278351),(1280,1053962173532463302),(1281,1135039612953886928),(1282,1139544862251368668),(1283,1842040971433844776),(1284,26297235985448724523532298),(1285,76473745663672971553325268),(1286,195164521971718),(1287,4206317070394803175430),(1288,12322934004626561294350),(1290,72846488431799445993488416),(1291,4929066279031579845472555744329754),(1292,264944558653512676857186967592),(1293,120960976576539),(1294,15975456864322930016288),(1295,109412029908191688335450154),(1297,69521130771167260804972683),(1298,113259361722383),(1299,1139544860908806301),(1300,623995230898868868974619549850),(1301,1540278906819895321),(1302,27506272508047443628711954),(1303,9335137998015014060238),(1304,63140926257732844179407098236942032968),(1305,33853797224871843798024232),(1306,3911169165215450349574),(1307,1139544860908814445),(1308,37783101318056363772248104),(1309,136355549880488),(1310,13577366650333239771215),(1311,9335174029561348980936),(1312,1139547610761879752),(1313,9298240006267967594703),(1314,931039717589282765553613455432),(1315,139103053611165),(1316,76473450484245341574242449),(1317,1666456664415027250),(1318,37480832969660159670714408),(1319,132503232192657),(1322,1085494518957662409),(1323,132506990485703),(1324,132506990485680),(1325,1085495067505336465),(1326,11806479223652350337056),(1327,1139544311555875029),(1328,1139544311555596466),(1330,846853145309238580850876645446),(1331,986374640459923590),(1332,8892199941622528737425),(1333,198465338834984),(1335,139104395862189),(1336,127008761258150),(1338,139104396075209),(1339,15200693613226860347424),(1340,63475173277808086433841299),(1341,8929215044004330766538),(1342,105560699969583),(1343,4612109392530448449568),(1346,7708107968796173888456230609363004),(1347,9298244509318174605513),(1349,121510733349021),(1350,1121528812594897041),(1351,2040023),(1352,1121523315976560841),(1354,1044962122311319758),(1355,2039961),(1356,96718788498638895130804256),(1357,1094495670428213395),(1358,1540294300586926150),(1359,1139540462862344349),(1360,1139531664957087853),(1361,1139547610493149365),(1362,1121528812326559913),(1363,4722888963654916227154),(1364,111229698818183583326920775),(1365,1612416766616059942),(1366,1139539913106366621),(1367,1139547611365474472),(1368,129758144053347),(1369,139100905865373),(1370,132502963167313),(1371,4612109392530448465962),(1372,132502963200081),(1373,9335174031210750632136),(1374,1135039612953878729),(1376,53199119357155448965939336),(1377,1139544862318100653),(1378,133605361344712),(1379,38689094508320405579890717),(1380,1044962122311327951),(1381,1035945575999725770),(1382,129207314849999),(1383,139104932995265),(1384,1139544861915488429),(1385,1103511116020621519),(1386,38689795660254835611402272),(1387,13651153627726985224245),(1388,846849518089057877544720253000),(1390,16912179232),(1392,128657693171867),(1393,16913219677),(1394,1769976781601382472),(1395,1139543209829441713),(1396,139101174472872),(1397,121510666248348),(1398,13208413748962376736809),(1399,6368958884011645846577117779017768),(1402,114363101986891),(1403,1612398074985767010),(1404,819750800968704143),(1405,36272091640008665385730100),(1406,12987084357369612992541),(1407,1121529913046376658),(1408,9298276039463032750258),(1409,9298280541963685626063),(1410,1085485721589465289),(1411,1121529913046425813),(1412,16980517099),(1413,120406858768467),(1414,1085495067505197165),(1415,1085496717980573866),(1416,9335137998015349399721),(1417,133604757094517),(1418,1058460275534078091),(1419,1044962121035997319),(1420,133055538421906),(1421,10469515297),(1422,9150666051479267893455),(1423,12886179873),(1424,1121530463137489065),(1425,1058466322848104590),(1426,8707921672960638042284),(1427,1540350927046369350),(1429,37783396502006285545832488),(1430,1139544311153000629),(1431,1139544312226742453),(1432,4722789854223926640666),(1433,1950089428668301334),(1434,104575551798932480008347677),(1435,32038674276311596202786826),(1436,4169387534761486311456),(1437,1094503917571096746),(1438,8634058125027579117706),(1439,114852675792881974466011165),(1440,1098979471732318311),(1441,930968692939103469410059976756),(1444,9298240006267967209642),(1445,1747432393037717551),(1447,1819489987075645487),(1448,16309305557),(1449,133606435250389),(1450,932356186829086859),(1451,119861130453138),(1453,120960977551507),(1454,8560329705972183736463),(1455,1896081971362013287),(1456,1121529913046163637),(1457,1139543210836074669),(1459,127007821783239),(1461,213862662881379),(1462,134155586650226),(1463,1094503917571063974),(1464,995415378779332754),(1465,1139539913509134509),(1466,13023824697839591759886),(1467,1139543212648366256),(1468,8486484144393913065499),(1469,12322906976431257542726),(1470,73450730012249808406995078),(1471,75264524642109965081100456),(1472,139104395698349),(1473,1139547611231781052),(1474,76473708761182573487063239),(1475,1139547610761887858),(1476,130304208887976),(1477,132503232192687),(1478,139104060244156),(1479,13577348635934797389872),(1480,1139543211641249949),(1481,1085466478122467473),(1482,869298093518282912),(1483,1121528814205984944),(1484,914332989407846546),(1485,139103053758664),(1486,9335169527061702738093),(1487,113643749955257346237980728),(1488,515037464498629473723766415502),(1489,9335169527061367193780),(1490,121510464995478),(1491,131951059410991),(1492,9150670554527931367533),(1494,9298280542513239957673),(1495,11437499272096421175318),(1496,1139547611231748280),(1497,66497856829283426775498896),(1498,66526762369056),(1499,85768014356507),(1500,1585333595596882000),(1501,1630433370859986986),(1502,1085495067438088337),(1503,233104854622302),(1504,869298093987987513),(1505,96718788444595699669393440),(1506,11437247068317056942099),(1507,1819518574713471015),(1508,9335137998013805895825),(1509,222659493994568),(1510,747805852612901954708832616486),(1511,37783396502000237560561704),(1512,36271648864101102483046444),(1513,1842038771873669164),(1514,1761304),(1515,6125540256393235927987932551790632),(1516,13208337187768711438383),(1517,1040445877024596103),(1518,1914089222441812010),(1519,12987070839973459787793),(1520,1000370404307681665249976877096),(1521,70126220951324129169359015),(1522,1058466322915647623),(1523,986402681496150155),(1524,1121530463808970936),(1525,4612104892778641981480),(1526,9335137998015349260457),(1528,1558295504352665629),(1529,1139543212648267893),(1530,1139547611231649980),(1531,14314948153214964662301),(1532,4722789871267766075421),(1533,13356465085861937504303),(1534,1612416773058781222),(1535,891425031574052344718489354278),(1536,1085495067438227601),(1537,11437526291494759424041),(1538,1010267275124060900622499700743),(1539,3911169165217732329512),(1540,9335174032310597722319),(1541,61479310120983581885907971940762877992),(1542,9335174031210683621558),(1543,8195009592078595304595239553302568),(1544,11142099159290017587238),(1545,950361788171845811),(1546,1139544311153205436),(1547,1139543212648169648),(1548,8670987648569691422859),(1549,37782363281649782474809391),(1551,129206173704365),(1552,11585037196439035723823),(1553,1139543212715114672),(1554,100615582834826),(1555,9335174031207529119901),(1556,38689869460746878073782314),(1557,13429788193594314154028),(1558,1085494517279621265),(1559,936862535235256395),(1560,2877773149089082458118),(1561,7261399777570449922909246547361830),(1562,37783101250491923128770592),(1563,132506789249193),(1565,134154512908402),(1566,108202661326189092844003375),(1567,1121528813870096557),(1568,9187577548526832779416),(1569,1121528812259319953),(1570,131945757810735),(1571,316947410622438421332469669935),(1572,1085481872895901865),(1574,6604510890821396422682),(1576,74960116007462272821067808),(1577,74962293110617624653537429),(1578,4612104892779514535976),(1579,55616380669045303061651592),(1580,66196547657538609962229900),(1581,55617266144289887205113992),(1582,76472675473257231524511897),(1583,297140974715045566830726447156),(1584,36574175430877293685628960),(1586,515043810768819082324989821067),(1587,38689869402176441069002778),(1588,127556637737062),(1590,126447528566823),(1591,11438017184404234190895),(1593,1693419987324641335),(1594,4888602995389537308849468972605580),(1595,1139540462795194525),(1597,111829881506892948957519927),(1598,9298244509318241558704),(1600,124259109585010),(1601,9187573055923462537397),(1602,1824007880823758854),(1603,752700490988200218579823820816),(1604,936862535504150543),(1605,1121529913448792245),(1607,108203104088588605979025455),(1609,1139543762806513837),(1610,111834936590322284357967927),(1611,2064513),(1612,9335151511563211907253),(1613,11142887365099632590862),(1614,8855491099955487432747),(1615,13577938607485915627568),(1616,16106790991),(1618,8634004038394227417170),(1619,127558852329543),(1620,72846414748459278966317201),(1621,71032730817082911062605962),(1622,76473450479738993033724076),(1623,581901340037648775830119596206),(1624,576522881019273248),(1625,9298212957725321977899),(1626,9150553451042148909206),(1627,4722911480553876996152),(1628,1040449725651345550),(1629,120410953375858),(1630,9298244509318174482601),(1631,7121271971551621939357),(1632,869298092913401905),(1633,1035937327380496551),(1634,1040455771018895529),(1635,626446022704158281875865084041),(1637,1117012562409136157),(1638,119857236893723),(1639,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c236889b0315 0x3dc06889c90f7a 0x9e40068169009e 0x1f1c44a8ccf008e) (w 0x346192803501e6 0x3de1498b130be9 0x3dc148818701c1 0x2bc05580a70162)) (q (w 0x1ee4427875701a2 0xc9404a81ef199e 0xf8204ac0350242 0xd8c3e084070766) (w 0x168c2fa40a786b6 0x5640f284ff0672 0x117c22d86590022 0x1f0a058c037014e))) (q (q (w 0x1a3405880d19092 0x19d43ab86f10e36 0x27243e6884f0ee2 0x22540238279001a) (w 0x1ee43e38ccf01b6 0x2c61928035012a 0x13b425e87b301a5 0x224043884681a7)) (q (w 0x2a2c08c811705d6 0x26341498c570062 0x1c9c06988050b82 0x26e43ab876511e6) (w 0x484400884f0ee2 0x333c05b80cb112a 0x2540588329163e 0x21e1928047006a)))) (q (q (q (w 0x156439981bb1649 0x182c3e484ad0962 0xbcc28b85610ece 0x15fc48987d10be2) (w 0x1ee442787650eae 0x1ecc21840898f7a 0x342058c7cd097a 0x23cc39380b10112)) (q (w 0x21c3e687711372 0x333c02384ed0652 0xd404a87c7163e 0x13ac4f24087864a) (w 0x126c24f84bd076e 0x1f0c05387748113 0x3164044840f085e 0x2254667812100ae))) (q (q (w 0x29e2044c7c7163e 0x3421a82510196 0x333c02380870112 0xc9401a8095163e) (w 0xc9404a8b1f116e 0x4a43c14035806a 0xd2043c7790f56 0x10744854035865a)) (q (w 0x2562038be68113 0x166c2a98c1f0365 0xf7c21d8974814f 0x176408140b18012) (w 0x34e02683e681a3 0x3de00580ff0e19 0x3da081c8d90f79 0x1d643de40f78766))))) (q (q (q (q (w 0x45e104877a820f 0x1f0a0b4c32b0f79 0x2e9c452418792be 0x7be21483ba8317) (w 0x2a52124c0070779 0x156c2a1426f8a4a 0x141c0c1869284e7 0x24820c1cb7f0a4a)) (q (w 0x1e843ec428f86f2 0xe760118c508643 0x285a1dbcca50f89 0x1e921e9c023189a) (w 0x8c53f43df91de 0x18c5ba84d8884f 0x166a218c02307ee 0x7cc21344378fea))) (q (q (w 0x1a2c0f3444f8b36 0x26ba244c02302ae 0x124e2ce859b0a62 0xf4e17e80e907a5) (w 0x1ad21b3c3670c8d 0x113426044f58eca 0x1f043b587ca8983 0x168e10c8c2c8ac3)) (q (w 0x1f022d9c57114b1 0x7fc19d45b99942 0x170e5db82da8b7b 0x215a0f4c1e90f71) (w 0x234c2508849199e 0x1e4c1a045e78046 0x19665db80b28c3b 0x128442b8a5b1019)))) (q (q (q (w 0x113423e83951086 0x21242f388d10046 0x130223ec4a10ac2 0x11be23e846f1736) (w 0x1efc3c881230f49 0x130622385ea88fb 0x333a2b0c02310ad 0x192c63745e79092)) (q (w 0x206c0ab87de8bd7 0x1a4e011898e8d17 0x2e322c8c5910f91 0x8c3ad46b58ae2) (w 0x116e011845a8dff 0x135a26dc02309b5 0x8c24544d78046 0x121e01184868917))) (q (q (w 0x135226cc02309b1 0x8c22f44d58046 0x1186011846088bf 0x123222ec02308b9) (w 0x8c1ea448d8046 0xf5e01183d687ab 0x26021ecc02307b1 0x8c4c6470d8046)) (q (w 0x1b1601186c48e3b 0x213a3adc023138d 0x8c42a47738046 0x19d601186748eeb) (w 0x26e23b8c0230ee1 0x8c43e47798046 0x188e01186228f07 0x29923ccc0231385)))))) (q (q (q (q (q (w 0x8c1e047a18046 0x1a0601186808783 0x2b62382c0230e09 0x8c42c47ad8046) (w 0x1fd60118ab68fdf 0x2cd21f7c02307dd 0x8c43047f78046 0x6be01181ae9003)) (q (w 0x279a403c023154d 0x8c425480b8046 0x6b601181ac901f 0x193a409c023158d) (w 0x8c433464f8046 0x1d9e0118766902f 0x1aba40dc02310a5 0x8c5dc46af8046))) (q (q (w 0x8ae011822a903b 0x2efa416c0231769 0x8c3a548318046 0x210e011888c8e97) (w 0x20e2423c0231869 0x8c5fc48398046 0x213e0118c289097 0x23223a3c0230e8d)) (q (w 0x8c1df48538046 0x21560118b30877f 0x2ce242bc02318c1 0x8c63348598046) (w 0x1c2e011870a90c3 0x1da2433c023196d 0x8c57e47698046 0x21be011890290d7)))) (q (q (q (w 0x2b5243ec0231379 0x8c47f488d8046 0xd601180349127 0x11a3bbc0230eed) (w 0x8c65840478046 0x161e01185869137 0x1c1a2b3c0230acd 0x8c3f347078046)) (q (w 0x14c416385e88047 0x117a3f3cacf028e 0x61c3dd48b78de6 0x22ee145826a830f) (w 0x121a357c0e90d5d 0xf242c648bd8736 0xfe4381873909b2 0x234e0bc81e09193))) (q (q (w 0x59429482b90325 0x27e40e9899c82cb 0x15ce2b98b968327 0x23660cf88c10ad9) (w 0x19ba471c8d317ad 0xbb419d48f18556 0x6743228143052a 0x78c0a78155032e)) (q (w 0x23fe361868d03ca 0x18bc3c188ab09a9 0x22e045811e9207 0x1dcc36187651509) (w 0x242e31582f30cea 0x1e6249ac8cb0ef1 0xe2c4c3494d833e 0x1064349438b8722))))) (q (q (q (q (w 0x255e2048a4092a3 0x1f3a4bac4190919 0x8543dc498181be 0x26363a0814a842b) (w 0x1524c7c05f185d 0xecc4d4805300e6 0x2686148832e932f 0x2a3c4c582491595)) (q (w 0x70416e42499402 0x1e4c19049af838e 0x1e4e2b883ba8643 0x16724dbc0390c71) (w 0x1dcc53b49b98a5e 0x270e44087c8937b 0x52406f49c78f7a 0x279e49e861893cb))) (q (q (w 0x1852096c12d0eed 0xe2428247938f26 0x1cfc311438993b6 0xf4e25583d293b7) (w 0x1de2255c6f308c1 0x101c2cd45ad8b5a 0x27ce50e867493db 0x229a4bcc9790c45)) (q (w 0x135a016c02d019e 0x14a42ce48a7894e 0xb061608c8a8a53 0x1dba4fcc72b0c45) (w 0x1dbe2ad86270ee6 0x284e4388b6707cd 0x12e41ab8acd147d 0x287620084d8942f)))) (q (q (q (w 0x190a510c09f0c85 0xfd426d4a5184be 0x298e254848a94a7 0x29960a485e10af1) (w 0x11ea519c17f1465 0x9ec5ff4a6d889a 0x29de372878294e7 0x7ae28481eb07cd)) (q (w 0x183a284c3a312f1 0x25b41f04935926a 0x18b449687da92f3 0x29dc3aa47db8fc2) (w 0x18a425a864e8eab 0x24b60748a628fc3 0x49c17888af1071 0x22dc3c141278662))) (q (q (w 0xbcc49a48b786c6 0x298e4cf845a926b 0xfee1fd83ff0d29 0x566273815909fd) (w 0x13fe24b8b990935 0x1f3253fc8af0ef1 0x27e42a2424d849a 0x1fc414f87e293f3)) (q (w 0x1efc11587ce8fe3 0x17042d54a818f76 0x5142bb88e49507 0x2a1611f879891cb) (w 0x1232544c1ff03c1 0x152c0dc448d881e 0x14e0f88053039e 0x24d430584410b99))))))) (q (q (q (q (q (q (w 0x6e63b9876505e6 0xf941f3850300a5 0x8640388bbd13da 0x24e2029c407065a) (w 0x100c48c893d15a6 0x116022805c839f 0x3062281c0970132 0x63c44c45cd8762)) (q (w 0xec441b4a93982e 0x3841cb896a954f 0x22e046808a872f 0x2362fe85df12ed) (w 0x27ba4b0c87112c1 0x2624f7c57113da 0x18cc3e54ab7827a 0x74c4df822e957f))) (q (q (w 0x29fc3a4865e83a7 0x28f43e8422f8f9a 0x197e3e487c10f96 0x1bc42b08b0b08b9) (w 0x7fc46749bf8ee2 0x1f4448b858a919f 0x29f43e54a3d8f96 0x26ee4dd87b094fb)) (q (w 0x13ba563c8af0f05 0x2b4e3438879076a 0x2b563e684df1601 0x1f2a56ccacf192d) (w 0x11d41664adb90f6 0x52454685d517d2 0xe1c5e84adf828a 0x2bce15b8c8295e3)))) (q (q (q (w 0x1ea257ec0c308bd 0x40424e47a9800e 0x5c466189de9617 0x2c4e010807693bf) (w 0x116a594c07107cd 0x177c4f34b31881e 0x108c09f49e786ae 0x1bc4934b3586ae)) (q (w 0x176421485ba9673 0x2d160ff8c9c8b77 0xb1611082c50699 0x2c3a2dbc5d30b6d) (w 0x4f416241ab8356 0x21ae314886a858b 0x2f0a54cc62b1531 0x8940b246358c6a))) (q (q (w 0x28763198a1c82cb 0x294a453c629114d 0x18bc01a4a538c66 0xeee46b83ba806b) (w 0x273a464c6331191 0x18cc38548d79446 0x2236319888c8e17 0x258237fc62f0dfd)) (q (w 0x189c3b4496186ae 0x18a6314887c8ed3 0x159a312c6251125 0x18dc2c345678c5a) (w 0x18de0e088d88b0f 0xcfa011c6310045 0xd219fc331115e 0x18b443340358bda))))) (q (q (q (q (w 0x18ae31589348c5b 0x15ea318c6331135 0x13aa319cb9715be 0x24ec3dd452d8a5a) (w 0x21f60fa8a3290cf 0x291a1b5c4f706d5 0x2422449c46f106e 0x8465c489b90e2)) (q (w 0x20dc1ac40218d5a 0x7b617d81ec91b3 0x236a484c3151659 0x1f3c3e587c713a2) (w 0x159c3e349358f86 0x2b7e4e8845a9447 0x136024804d01f9 0x1f1207ecae30c9d))) (q (q (w 0xa943ba4b0f95ba 0x2fd44ca89e0965b 0x2d1e43387ce932b 0x1f3a3f8c7f10fad) (w 0x21525a6c7c7173e 0xa944074b59976e 0x1f3c3c887cb0ef6 0x2782407c7c70f76)) (q (w 0x2a620eacbf503aa 0x45c3e549e1853e 0x315a5b2c7bf022f 0x63c2ca4b69819a) (w 0x176c470418f8b36 0x2e361b1845a96eb 0x246e24e891b093d 0x153e2a78b890aad)))) (q (q (q (w 0x84a158c3b30561 0x2e2626b84db07e2 0xb6401f81bd0349 0xabc3e741a585b6) (w 0x34c5824b998f22 0x322069c36d1232 0x1502000c0030002 0xac5604003979e)) (q (w 0x45c41c406d80da 0x1f342758a0a822f 0x2e0e5c187cc9417 0x140a022c045012d) (w 0x2152019c2210066 0x88c2944503833e 0x252449b873a8447 0x1e1a294c7490d56))) (q (q (w 0x1efa3c6c78d0a22 0x163208bc8af022e 0x1bbc3fb4b9b83fe 0x2df2377c4191306) (w 0x304432047f78012 0x2df614a829b1696 0x2e7e0ce80650911 0x13ea5d5c0c51789)) (q (w 0x26e25dac18102f2 0x30524dcc3591232 0x32f44f84bb9897e 0x1ae413d86b693e3) (w 0x67c3b9874b0e8e 0x13843f44bbf85e6 0x67c43b4bc38fd6 0x2b341c58358978b)))))) (q (q (q (q (q (w 0x2f9e37283d897a3 0x2fbe60b8a930451 0x1dc429e871b1879 0xd8c53b83d90912) (w 0x1c545e9886e8a7b 0x188c43184fb09ce 0x174c54b8c4097f3 0x2ffe25389028ba7)) (q (w 0x4be1fb812f0fdd 0x21a2608c325199d 0x2c8c21481011516 0x143c57b410186ae) (w 0x276e4ed858e95ef 0xf0c0e386db0755 0x1b6e0f989bc8757 0x1f2260ac3251129))) (q (q (w 0x30663e387c50dbe 0x288a60ec78b1379 0x288e3e587cf03fe 0x1fba60fcc451379) (w 0x30a644a83eb115e 0x1ee419288af183d 0x1e7e3cf8290983f 0x12841f38bf5004e)) (q (w 0x22bc3f7856107d6 0xfac0128009064a 0x9e19288af0fde 0x2fd400e801f0f3d) (w 0xbac2b084a1004e 0xca40048325115e 0x1e7e42c87ca804f 0x1e7c17980270fa1)))) (q (q (q (w 0xcb43dc89c90e6e 0x9c1498c1e804f 0x2c5a013c32d1392 0x2a643e84c1f8a4a) (w 0x17ec4b7861e985f 0x52c3de8c2f0aee 0x21ec17581f30f96 0xadc15d89f3137a)) (q (w 0xcb43dc89c90526 0xc9445786750d86 0xfac47642b78652 0x7fc58b850f111a) (w 0x1f2c19687b91392 0xc941ac8475199e 0xaee60f8b170a56 0x1c2c3c088470f1d))) (q (q (w 0x1fb464e88968bf7 0x333c24d80e30bf6 0x10a450b8475089a 0xc943be832906b2) (w 0x1ee415d806f1392 0x143c60f852b065a 0x2c5c1bc816d16de 0x22bc4ed87ca8577)) (q (w 0x1df44c383eb0a1e 0x1bc60f80750f72 0x2c5c1bc8921064a 0x1d64ee82bb09de) (w 0x2804206806f07d1 0x14ac1bc8007077a 0x2dbc60f8075162e 0x276a03ac37902da))))) (q (q (q (q (w 0x1e4215dc7cb03fe 0xf1c2b6873111e2 0x1cdc460858b05de 0x26f413186c30e72) (w 0x7fc42c86750ee6 0xaec4ee84ef0a76 0x2a5c667832d0f72 0x2c5c28789c900ea)) (q (w 0x1f2c19288af183e 0x14d438f4075983e 0x7411488f70522 0x249c59c81d3134e) (w 0xd644dc83710a5e 0xca419280091606 0xec42758a97065a 0x27a20e9c0751396))) (q (q (w 0xadc27f85fd063a 0x24f42ef8b63088a 0x3044194800913ce 0xaee0e98357152e) (w 0x20bc659884f1049 0x74012440d903e 0x15ec21b8736804b 0x96433a81490d86)) (q (w 0x272419288af081a 0x2a5c60883290012 0x1d44e583b10736 0x2c1c15d832d0f72) (w 0x74c01284eb0522 0xaec501853113be 0xcb403a89cb0762 0x74e54b8c11056e)))) (q (q (q (w 0x92215bcae30c55 0x156415b42bb9612 0xbcc41c81f30b36 0x74c15d87bd0fa2) (w 0xca44e48a971822 0x2a3c03a8325115e 0x2a5c60887ee80eb 0xc94457807507d6)) (q (w 0x2a5c6084027804e 0xad462d4027804e 0x2f4226808a80eb 0x1640e8809110e2) (w 0xdc423c408b9582 0xb401480bd0123 0x1d4045814b02c6 0x1bc0158849163e))) (q (q (w 0x9c1928121182a 0x2464500408b819e 0x22cc48c818e817b 0x22e0458c1082c7) (w 0x109c32785850c55 0x2d6c585800c831f 0xad60ff89bc83a7 0x64628381910a71)) (q (w 0x281c36885c90ee9 0x146c3b986b90676 0xade3b987390b16 0xaee43d88ad14a5) (w 0xdc63e888010f95 0x25aa206cbe30a0d 0x10de23789ff0d2e 0x16940dcc7530371)))))))) (q (q (q (q (q (q (q (w 0x253c2a087f50406 0x1944418872b0ab6 0x11e6179876f0cea 0x162a0dcc2030371) (w 0x1fd423c85a518be 0x1cac39f894f0a82 0x110433a86511062 0x18ac1e282f30ede)) (q (w 0xe1c50c42038ab6 0x162c14d83c50406 0x20c439f86b71086 0x1dbc22086750d86) (w 0x80e2ad862b05e6 0xf160aa806103cd 0x305a23cc5cd1955 0x26f22d2c57112ae))) (q (q (w 0x117a155c1f90556 0x2d8c5ce45fb86c6 0xf1c43a469797de 0x1c7e15282868e17) (w 0x1ad239bc6131271 0x12043e9478f8b66 0xe261c4859c9003 0x267429283dd0a09)) (q (w 0x20be1b7872c87bb 0x16ba43ac6030b55 0x18e4365823b082e 0x15bc526872f0e62) (w 0x540e2817f0b06 0x79c3a38385007a 0x218c33a868d13b2 0xf0c3bc87490c46)))) (q (q (q (w 0x231a11dc4e113f2 0x1dba20bc7cd085e 0xd5c069442f8b82 0x15be53b8b7a81a7) (w 0x189e31382fd1035 0x1f32397c2191779 0x129434a473196de 0x200426a488d8946)) (q (w 0xe8c0ac89ea9003 0x1a5436483cf07b2 0x20041f883ed09a6 0x188c37e88ab10c6) (w 0xd8c2088419158e 0x12941f684d482b3 0xf664e687cc879f 0x8fc3ac81db05b1))) (q (q (w 0x20062ac862a894b 0x16b2184c3090f99 0x225e11f8a851436 0x1f7a460c82d0f9d) (w 0x136a3cec79d0186 0x8dc487462f8c5e 0xb0427748ed8482 0x23c619285250306)) (q (w 0x14dc1ab838d0179 0xd5e32c87c4817b 0x1a221c6c97d05b1 0x14de20784df0b4e) (w 0x2c922d3c5db1931 0x128429446598646 0x22bc56c8abe8a53 0x227644e87cc915f))))) (q (q (q (q (w 0x23de0908a691019 0x1f32457c8af11a1 0xce443747f78fee 0x1ce428d83f30b1e) (w 0x1e521f9c8af0ee6 0x1adc3de41318262 0x16f2468c7bf0fa2 0x22bc4ed45bd915e)) (q (w 0x25be51683d492af 0x5f411f82950349 0xecc5458498934f 0x10442ae86c68933) (w 0x27e424385430832 0x188c39587830dfa 0x16fc13346c7915e 0x2cb44a28560939b))) (q (q (w 0x168412c4945915e 0x175e2eb87cc84b3 0x1f322edc5db0f99 0x221c3e644e989d2) (w 0x13be2d084ee910f 0x1f322d8c5b10f99 0x22bc1a045b58b6a 0xcee457833a8683)) (q (w 0x10ea12bc5a104ad 0x22bc26d443b8b42 0x135e45784d689b7 0x17d22ecc5d90f99) (w 0x22bc2fb45f5915e 0x17c645785f08bef 0x1f322f9c8af0be5 0x10b43e644298852)))) (q (q (q (w 0x10e62d08438885b 0x1f3221ac4350f99 0x22bc2c644338866 0x162645785888b1b) (w 0x183a304c8af0c11 0x22bc2c5460f915e 0x182e457860a8b17 0x135226cc8af09b1)) (q (w 0x22bc30644d5915e 0x17562ea87cc8c1b 0x1f32129c2530f99 0x22bc19e425184a2) (w 0x163e457858e867b 0x1f32374c5a10dd1 0x1684276496392c6 0x2446457891089db))) (q (q (w 0x1b122b0c8af0ac1 0x22bc3ad46c5915e 0x276e4f187cc8eb7 0x1dca4eeca5f0f99) (w 0x22bc3ba4773915e 0x277e4578a448eeb 0x1dc233ac8af0ce9 0x22bc3bc4771915e)) (q (w 0x1e0e45787828ef3 0x2642311c8af0c45 0x22bc3cc4991915e 0x22ce45987cc8f33) (w 0x29ea463c8c70f99 0x2b143e649e38b42 0x27a65a887cc93cf 0x1f324f5cb530f99)))))) (q (q (q (q (q (w 0x22bc37b49ff9536 0xdde1bb87cc8def 0x1f323f7c8af0fdd 0x2d843e649c19382) (w 0x24ae49587cc942f 0x17921f7c8af07dd 0x22bc0d745e58b42 0x201e4578806835f)) (q (w 0x502466c8cd0f99 0x2c043e64141915e 0x204e45788129433 0x193a422c8450f99) (w 0x16845ce464f915e 0x28b653087cc9437 0x2e8a428c8af10a1 0x16845d64a458b42))) (q (q (w 0x297e5d887cc94a7 0x1f320dbc1b70f99 0x22bc40d4a619576 0x194e32987cc9037) (w 0x1d2a125c24b0f99 0x22bc41c474b915e 0x29a65fa87cc9073 0x1f3253bcc270f99)) (q (w 0x30343e649d793ae 0x212e457884a94f7 0x213a54dcb3b0f99 0x22bc3a3484f915e) (w 0xe76457839c8e8f 0x28c2429c8af10a5 0x22bc1df4a31915e 0x21564578854877f)))) (q (q (q (w 0x216a55dc8af188d 0x22bc430485b915e 0x15d62d0857490c3 0x132a514ca290f99) (w 0x168464944cb915e 0x14d629a87cc957f 0x2cfa437c8af10dd 0x22bc3bb4ac5915e)) (q (w 0x11e45780468eef 0x1eca068c0d10f99 0x22bc38347b38b42 0x2c62d080b08e0f) (w 0x1f3207bc5a101ed 0x22bc21841cd839a 0x122645784888863 0x1f3230ec8af0c39))) (q (q (w 0x26ac3e641ef83de 0x1a4e45786929357 0xf4a1dbc8af076d 0x1f9a1e9c7cd115e) (w 0x22bc4a847e78b42 0x26f645789bc92a3 0x1f3247fc8af11fd 0x22bc09645b78b6e)) (q (w 0x2a164578a84825b 0x1dfa3b1c8af0ec5 0x22bc45b477f915e 0xb0616087cc916f) (w 0x14224fcc8af13f1 0x22bc3aa4509915e 0x26fe45789be8eab 0x1f3256ccaf30f99))))) (q (q (q (q (w 0x16842f446338c66 0x28f64578a3c8bd3 0x8ba579c5a11631 0x22bc2d6422f8b42) (w 0x16ee2dd87cc8b5b 0x7b2569c5a115a5 0x2bfc3e641ed915e 0x246e2d0891a95ff)) (q (w 0x1f320eac1d50f99 0x2dd43e649099212 0x26564ca87cc9603 0x25324f9c8af13e5) (w 0x22bc5a6494d915e 0x2c2e4578b2c960f 0x3f258cc8af1711 0x22bc5ac40fd915e))) (q (q (w 0x2ce64578b9e965b 0x1f3236dc8af0db5 0x22bc1554b3b9772 0x58e0b187cc8557) (w 0x1f322e9c5d30f99 0x22bc2814437886e 0xad645782b48a07 0x63a59fc8af1839)) (q (w 0x22bc29e418f915e 0x80e45782028a7b 0x2e6a2d0c5a10d2d 0x22bc15b4697915e) (w 0x2d364578bbe856f 0x6e2097c8af025d 0x4043e641b9915e 0x2d464578bf88203)))) (q (q (q (w 0x1f3211dc8af0475 0x22bc2b744c18982 0x56645781588adf 0x225a1e7c8af079d) (w 0x2cbc3e64897915e 0x169e2d387cc915f 0x2f723e6c29d13e5 0x1fa2597c62309c2)) (q (w 0x16325a9c7eb035e 0x9125acc7cb10be 0x2d6e3e387c911be 0x162a5b0c51113b1) (w 0x2412578c58d15e2 0x323c3eb490580be 0x1f625b7c7eb0fd2 0x1d3c2e84b75991e))) (q (q (w 0x1fec5ba87fc96f7 0x2e2611f86c496eb 0x1dd25cdc23f1299 0x278a5cecc3b0b7e) (w 0x1dc24f1c497088a 0xe5a5cfc9830de2 0x22841cb445588aa 0x2286450834c9747)) (q (w 0x193a5d6c2331875 0x18043274bb1894e 0xe1c0c08c549773 0x26f42c585610b1a) (w 0x2efe3b987391072 0x184a5eec29f0f9d 0x184e0ea8b8303a2 0x24ec37f4be38aee))))))) (q (q (q (q (q (q (w 0x21c30b85bf0f9e 0x15dc10f821d03a2 0x15dc52c84bd0942 0x2e0430d493b927a) (w 0x1efa49dc5771276 0x184c49d4a59873a 0x18c42946138aee 0x18e0f982110f72)) (q (w 0x1dcc38184a109ad 0x1026204859e9277 0x14bc20480871275 0x2afc25e8577127a) (w 0x17e44ac459f8c26 0x186c0e885970b3e 0x286a2cfc5770b3e 0x184c2cf85f99702))) (q (q (w 0x200c09587b48b3f 0x5241878a448c27 0x25662bb8c228f6b 0x8762bb821d1845) (w 0x87c4ac4b81912a 0xc6458f49599702 0x240a4acc959063e 0x14bc2044b8187ee)) (q (w 0x10245238b908813 0x8445bf452f8aee 0x193a108c145172e 0x8ac3df4bef8942) (w 0x2fe649d861a97eb 0x30364ac831f0aee 0x13ec608c8630c45 0x87618c821c982b)))) (q (q (q (w 0x1d3c3918a730ba1 0xa5414d86710c92 0x27cc1758c2294e7 0x17fc2bf8a730db6) (w 0x1c6c4ac85770376 0x30ca36dc77111e6 0x25944b54c1d83f2 0x1e22404c5771012)) (q (w 0x15dc6118a8d00c6 0x186c30b85df1012 0x1b6c2708bc3061e 0x1efc58485ed0aee) (w 0x27cc3f14063843a 0x286c3da87f105d6 0x18c3e3430f8aee 0x8744ac8279061e))) (q (q (w 0x1fec178886080c7 0x29ca187cb790f5e 0x3a40ca892f12fe 0x1d8c4a482d9053e) (w 0x6ec2ff857f05e2 0x1b0c11f84ed12b2 0x23cc38d86750ca2 0x874031830f0ee2)) (q (w 0x8743df859f181a 0x177e27087b081d3 0x185c2df8b091375 0x177c53946db8aee) (w 0x72c4f9892f053e 0x3a43d586db05d6 0x1dc438d88f3061e 0x15fc2768063047e))))) (q (q (q (q (w 0x30344ac81bb0bfe 0x2e5a031c59f043a 0x27cc41c87a703e6 0x1ad4575861a81d3) (w 0x15dc1088c3f09de 0x17cc41f833c8397 0x30340e585f88423 0x18e13c80630b3e)) (q (w 0x3a20e5c29f0421 0x193c0c681cb1996 0x30344ac859f04f2 0xfac2cb850f043a) (w 0x3a62bb88e50b36 0x25b42bb8b631705 0x18e03180e903aa 0x167c30b84530985))) (q (q (w 0x744074c61b181a 0x1bea031c57700c6 0x16fc2bb8ac303a2 0xbac074406380c6) (w 0x1e3a031c57700c6 0x15a430740e9842e 0x7461fc84d4831b 0x5e14280170505)) (q (w 0x8465bb8ae704cd 0x315c3e180bf173d 0xc413a88af16d2 0x93461d4217863a) (w 0x18441db840f0832 0x1f1425082170ae2 0x291c42487c3097a 0x27ea10bcccf112a)))) (q (q (q (w 0x85e10b8a47097a 0x26610f80590131 0x2640a582251891 0x291c3948031042e) (w 0x12fc0908895199e 0x2f403c8096842f 0x30b452d85330732 0xc9c3c783590e52)) (q (w 0x2b3c0058009044e 0x2ac5d140798636 0x203402d80b7022a 0x85c18d895900f2) (w 0x2c09084bf097a 0xd640188ab680b7 0x30ea03cc2270e52 0x1f0c19187bd0dde))) (q (q (w 0x1f1405f89f7019a 0x111c22984b91746 0x1e9409280790172 0x2c7c34f895900ba) (w 0x484004800b00b6 0xc4022405b8942 0x1134394835900f2 0x48434f8227024a)) (q (w 0x41a022cb1f12b2 0x2db433a81570d42 0x30b430884eb0f8e 0xa4c25f83591846) (w 0x16c45d83270f72 0xc8c113878f11ee 0x1eec022831b101a 0x173c4ef405b864a)))))) (q (q (q (q (q (w 0x19cc36787210ea2 0xfb420c841102b2 0x1b943e083b70eae 0x2b1c4fd87731206) (w 0x86452787b904b6 0xe043e2857f0bfe 0x11c43e18a75112a 0x12f425088e7199e)) (q (w 0x333c01880991302 0x225425f872906b2 0x1f0202ec121008a 0x89c3bd89fb1702) (w 0x16c4ac87cf1142 0xd6402e8acf0636 0x12f425f84a10242 0x29c43e34045808a))) (q (q (w 0x1d1a02dc14d02ae 0x67c02d82831982 0x8fc33a86a1114a 0xc943dd812109de) (w 0x1f2425f83590636 0x164422187c080b7 0xe9421b87c30d8e 0x12840a681570f8e)) (q (w 0x1763e483810f8a 0xdc07685dd0165 0xa1c02f801112fa 0x7ec0fb89150506) (w 0x1d1c34686a10dfa 0x67c3e286750f06 0x7cc1a682930f92 0x1743e4819f0e8e)))) (q (q (q (w 0x1f240cf84a10242 0x1ef402d83270f72 0x1f2c18d83250f76 0x11425e84bf06b2) (w 0xb243e7405b8646 0xa4c143862d030e 0x65c5a8405d864a 0x7cc3e787470a22)) (q (w 0x48402e834d14ee 0x19d435081570636 0x159a02ec3250f76 0x7cc3e78853120a) (w 0x1e618d834d14ee 0x2e941f0840f1179 0xa4c14380bf0722 0x174237836d00f2))) (q (q (w 0x19d43c186a10dfa 0xc8c45287bd02ae 0x1284090824f0f8e 0x1f2c25e87c50f76) (w 0xc9429d84bf06b2 0x10ec054839680bb 0x2fc06e89890f22 0x55c3ac82890526)) (q (w 0xd6409086750d42 0x2e540b74079847e 0x203428587c117b6 0xe4423883950ed6) (w 0x1f1c1b983250242 0x7641ac84a100f2 0xf1409a40798f96 0x155c3358c85032a))))) (q (q (q (q (w 0x137c29d84e30e26 0x2e3465787c08153 0x137c1cd80a909e2 0x106463d8a2b090e) (w 0x1ef403c87c312a2 0x1f1408483310942 0x1bcc33a868d03b2 0x1dc447987830dfa)) (q (w 0x16c02e88a50646 0x12fc19287bb008a 0x220202dc31b097a 0x16c667405d80fe) (w 0x20d40194079824a 0x170c0a587c50972 0x1ef41758319062a 0x1d743e040338646))) (q (q (w 0x1d2c3e287c917a2 0x19d432887bd0b86 0x1f045e884c28153 0xa22055c44d0eba) (w 0x2ac3e440b982aa 0x7cc054810b129a 0xcc3d282bf069a 0x1ee43e586750ca2)) (q (w 0xc8c3de823f064e 0x2c7c19287bb008a 0x2a609080790d3e 0x55c27781910f8d) (w 0xb243ac8575029a 0x52c10d834d0526 0x194401982c50152 0xc9c3dc86750d42)))) (q (q (q (w 0x1eec19187bd047e 0x4840228b1f064a 0x2e32019c69f00f2 0x1bb41fa86e1087e) (w 0x73405686528153 0x2eb2055c3770612 0x29d453040bd8b7e 0x110440340cd8ae2)) (q (w 0x10643d641158826 0x22340b7c6cd02b3 0x736152871c8323 0x16b210bc29f0679) (w 0x1b0c19d421b8832 0x25a4402421d8cea 0x18142d642258206 0x8fc20c886112a2))) (q (q (w 0x25744658778849b 0xa162ad8b2e84eb 0x163215fc1c1034d 0x1962104c4010412) (w 0x23ec44a430f864e 0x1dc4378845c8633 0xdde3e1840f06e7 0x1f0a1cbc465017e)) (q (w 0x34c1ac437386e6 0x1ac43883e281a7 0xe9625587828733 0x1f2c3e88917177d) (w 0x40c3f143c58f7e 0x2e9c5ac4103844a 0x2b8c3b487d0844b 0x1efc5a382b487db))))))))) (q (q (q (q (q (q (q (q (w 0xecc34e43f58f96 0x10ee2478b70886f 0x110e233846d10d9 0x2fda232c8610f79) (w 0x3943a5863905ea 0x5545cd823f01ce 0x30c38f4467829e 0x1174207889c88db)) (q (w 0x1e0c36286f30466 0x31c22f44718186 0x12ae4b783d6890f 0xd6c27b850f18d1) (w 0x11b457e886f029a 0x19d43508791054a 0xcfa25cc7830de6 0x1f0a25fc7bf16ca))) (q (q (w 0x118c4c544b98972 0x9fe13f89bc88c7 0x13565cb88f113e1 0x85c0f982eb0f1d) (w 0x72a10bc29f0682 0x143c1758a4717e6 0x15c42cb878f0b66 0xdd456686768397)) (q (w 0x6fc59b44f78762 0x15a60b387308a67 0x8627489e90041 0x32ec1d8838b127d) (w 0x167e4b688be8b2f 0x1cd22e1c7290b35 0x1fda2eec56d17a6 0x10ce219846906da)))) (q (q (q (w 0x297a234c44d1969 0x2932296c5350a5a 0x14d60e281ff03f2 0x18e2091c1230ec5) (w 0x86a2efc06700ca 0x2db210dc25f04d2 0x21c458a425f8b7e 0xcf40be8aee8bf3)) (q (w 0x18463618651067e 0xb62329c7230a3d 0x103c525465985d6 0x48a356c6ad0d8f) (w 0x55c2364123853a 0x1b36599867488db 0x1a2e3ef87b90d16 0x2f63ba80bd0d89))) (q (q (w 0x268a029c32b00a5 0xd6c22d46db95e6 0x1f0c20783b307d2 0x32ec3b886f10092) (w 0x1e940fe88128dc3 0x2c7c3df877b0f7a 0x7f421346ed8f72 0x1ee43bd87bd0fa2)) (q (w 0xcfc16a81e28ddf 0x1efc19486ee8df7 0x1cc37684bd0632 0x2c00380950d3a) (w 0xecc24e8329064a 0xc644388c648ddf 0x2c7c1588745199e 0xc6600580070242))))) (q (q (q (q (w 0x265c04981c90369 0xe6402b838f00aa 0xecc03588710bf2 0x1e2c19283c480ab) (w 0xa441498b3e80af 0x28a42be814502e2 0x1cc02b85531382 0x12f402a84370096)) (q (w 0x1bbc1cb8329000e 0x127c21489c90632 0x12e19283b3093a 0xca419280730dd9) (w 0xd64025843700d6 0x12e1d9849f0852 0x1b8427f896d07c9 0xca402580f90092))) (q (q (w 0xf92025c3b30016 0x25419283b31852 0x143c2e085f080ab 0x5341ee85071006) (w 0x78c48a81f303fa 0x12c192805500be 0x19d434687b9033e 0x15619687730eae)) (q (w 0x1f0c1ad8b310931 0x17c569850d14e2 0x1d1c44087b7029a 0x15440281fd024e) (w 0x1e0c33a86f30d1a 0x1ee40258325033e 0x12c27787c9065a 0x2543bd40558f7a)))) (q (q (q (w 0x1114392405580aa 0x15202bc37501a6 0x156025805701ee 0x2c22b87a91235) (w 0x326a049c04b0766 0x1ee43df877b03fa 0x1cc33a868d01a7 0x49e04a832500be)) (q (w 0x108c32784a1092d 0x24642118499010e 0x25419283e507d6 0x15404987c3160a) (w 0x15619481270766 0x1f443de87050f49 0x1ba404383eb0ab2 0x3dc48d80f91352))) (q (q (w 0x1542e684ed00ae 0xc941d9800b012a 0x1ee43cf80558096 0x1efc1928103065a) (w 0x15e1928b1f064a 0x21e1d980070c75 0xdb4049c39107c1 0x326a07bc3b30562)) (q (w 0x17c035868d0efa 0x11e407b80870cea 0x1ee4025832509da 0xecc005891a80d7) (w 0x21e02b80f90096 0x1ac043859f0939 0xecc02b80f9065a 0x24a02ac32900aa)))))) (q (q (q (q (q (w 0x127459a893d12ce 0x12c1d9800b1236 0xdb442e405780aa 0x108c46c406b927a) (w 0x1ae1d9806b092e 0x278c02b804900aa 0x24f2025c3b30096 0x15c024804b106e)) (q (w 0x1aa025c0550766 0x21843dd405580e6 0x15e1ad814d16a6 0x20e43f188610fb1) (w 0x173402b81f103e6 0x40c0718b5509da 0xc9c58f832b00aa 0xecc43c804b009e))) (q (q (w 0x7c202bc0f900e6 0x5240b9857d0b26 0x154c2608255028e 0x26ac05584eb098a) (w 0x13c07c805500ae 0xcac1f2800b000e 0x12c03983b310f2 0x15603983b30d3a)) (q (w 0x15e214896d0775 0x38c02b84650f75 0x1ae07f80f90206 0xf940358871022d) (w 0x2c7c1d980730096 0xc9c07f80f90206 0x15c4b589e280d7 0xf9441b806b1232)))) (q (q (q (w 0x15e1d9807300aa 0x24fc49e89e313cd 0xecc039883700ae 0x1cc34e8bd100aa) (w 0x278441140558766 0x20943ee87fd0fd6 0x1ae42f864e80af 0x1dec3e389290f9d)) (q (w 0x217c64f40738f96 0x21e3e587c9174e 0xecc1f083910099 0x12742cf8463086e) (w 0xecc24f83b3000e 0x1c5b3898a809b 0x127424f8447009a 0xecc24e89790766))) (q (q (w 0xecc56688d8809b 0x1f42049c04d0092 0x24fc07bc7a50fc2 0x18ec1f589190846) (w 0x25434f883707ca 0x12407c83b3000e 0x4422f4127809a 0x7ec3e1897d06d2)) (q (w 0x1d1c05581c30de6 0x1e6428187830912 0x1f2c0cf81571736 0x1eec3e487c70f7a) (w 0xdc049812709d6 0x38c02a87b90096 0x1a7a049c04d01fe 0x25602680f9012a))))) (q (q (q (q (w 0x114c22a826b1875 0x49450984290776 0x3fc07c800b0d3e 0x12c024887901b2) (w 0xecc54d8121000e 0x2e049804d009e 0x1f4426f86bb127d 0x1f2431388f30b9a)) (q (w 0x1ef45cd823f0ee2 0x2543e5800b0f4a 0x38c02a87b90f76 0xecc41b80ff01f2) (w 0x2e025804d0092 0x1f4204ac7490ef1 0x16bc207893f0e0a 0x154c26f8559012a))) (q (q (w 0x2e6c11f87c90b9a 0x13c07180550f72 0x2c1f283eb106e 0x1241d9804b0f76) (w 0x3fc3de80f90f4a 0x16ec46c400b809a 0x253417e82330fa2 0x1ef4005811d0a06)) (q (w 0x38c02a87b90f4a 0x12404980ff01f2 0x32005c3b3009a 0x126a024c00b104e) (w 0x8cc05a404b9976 0x13e60889d8809b 0x273a02ac48d0d11 0xe9c0d140938e5a)))) (q (q (q (w 0xb6401f82da812b 0xfac586860e816b 0x3e65f2804881b3 0x47a07fcbdb0019) (w 0x108208fc059063e 0x1b943798b470e3a 0xb62093cbff0f06 0x192c3288baf066a)) (q (w 0x51611f87710cea 0x1e0a0b8c23b165d 0x1f420b9c36317ce 0x186c57141a38e3a) (w 0x11cc3c841b58942 0x9564a2879083e3 0x1342135c5250725 0x8a158c31d148e))) (q (q (w 0x250c58540238942 0x1f44454807905b7 0xa9409283310e3a 0xb6a18cc3250f76) (w 0x1eec3e7812500b6 0x27ac0f742db864a 0x255465a84690f8e 0x30ec05e8233017e)) (q (w 0x19d435087bb1976 0xfac52d85b8817b 0x143c05e8ae3103a 0x2c2c43787030b7e) (w 0x203419382db0ee6 0x1eec3e78319054a 0x5a405e42db864a 0x12843028ae3082e))))))) (q (q (q (q (q (q (w 0x2c2c3b586510b7e 0x1f3c15287c10cea 0x5a63e887cb0f76 0x2f619283270179) (w 0x2f457180d91039 0x1c0c3b285bf0a1e 0x1dcc585886f02d2 0xc6c45483130442)) (q (w 0xa9418c82db05d6 0xcc440681250f9e 0x1f2a05ec3250f76 0x21bc316850f1802) (w 0x15042c1874681b3 0x5343ac811d033e 0x2b2446e87cb09be 0x1cac28787c71802))) (q (q (w 0x188c43780d90d42 0x203419287bb0cea 0xa9419188a50f7a 0xc943dd80bd0f9e) (w 0x1d6406e8288817b 0x2a3c05e40dd847e 0x884163834c817b 0x2f605e879082d3)) (q (w 0xb1e0cb819d1219 0x2f216dca390b19 0x47c0a540bd9092 0x2c44276411f816e) (w 0x2e3c3e34319995a 0x22bc2d38559049e 0x21dc3e3431f862a 0x300c60385aa8657)))) (q (q (q (w 0xe5e221887e871f 0xf9205ec0bd0bcd 0x10bc3e4439990e2 0x1f221d3c7cf0f96) (w 0x21821d9c7bd0a06 0x1c43dc43bb999a 0x14e02987b8878b 0xf763dc832d0f75)) (q (w 0x1ee2107c20f0f71 0x95c17444178432 0x10862ef864084af 0x1ee43de8b9b0f91) (w 0x1bec01c87088847 0x1a343b986b90e8e 0x12541de442f8cea 0x70c307443780a2))) (q (q (w 0x16242c5814309a6 0x17242b28b2b0d9e 0x240c30085888887 0xa642f8844307fa) (w 0x232c39c87570546 0x110e3bc877310de 0x1e00383791679 0xd52223c9090295)) (q (w 0x1a8c35282fb031a 0x994306418d8566 0x136a0c6c18d04c6 0xd56109845f0706) (w 0x115e3f78ab510dd 0x65c4394463854a 0x212c1e6892c88cb 0x173c13086c4891b))))) (q (q (q (q (w 0x6ba24ac6cf0ea2 0x27e224bc013002a 0x234a01fc03f0082 0xbcc3e6449982fa) (w 0x13061198536893f 0x13160ab8c3d0512 0x2852011c0230ac1 0xbbc47144d187d6)) (q (w 0x1dd430289f289ff 0x2bfa29bc2af0ac2 0xe0c0c845658852 0x15843f786f3153a) (w 0x7cc4ce41918f06 0x1b9c3d0438387d6 0x1b8c1e084ad07e2 0x188c2b087ef0de2))) (q (q (w 0x1134228457d8ee2 0x114602c8a8d187e 0x269a2c4c4b315a1 0x149439745938666) (w 0x115e0f984568b3f 0x1f3c5a385870f95 0xff43f745878f7e 0x179e5b087ce8b9b)) (q (w 0x1ae421385931531 0x17e63bc86ab0ee6 0x110a306c5d91231 0xbcc13a46278a22) (w 0x1a8e3df87d115c6 0x99a352cae3031d 0x170a18ec5db063a 0xbcc1ce45db8432)))) (q (q (q (w 0x1aee1f58a86873b 0x13662508a8b09b2 0x184200bc679002d 0x2834273461183ea) (w 0x19e6119828289cf 0x79e0f38b4503c9 0x29242f281470451 0x15c450d878f04ce)) (q (w 0x8a65c8898c828f 0x1d342f2c6c3067d 0xbac5f685a903e6 0x52a2d4c2290b7e) (w 0x1152367cb911602 0x1e5c1ac80850196 0xa4c15783e704ee 0x14045278bdb001a))) (q (q (w 0x168458a8953142a 0x20543fc8899182e 0x7f42f240858ae2 0x18bc3c282eb0e1e) (w 0xfac20184070d6a 0x1ee440a87f9010a 0x53402f8914810b 0x109a13bc50d07ce)) (q (w 0x8a2157c6750c22 0x192458c42298ae2 0xeba153c2a70807 0x16609b805918ea) (w 0xd6439b8449027d 0x29a1d7c78f0b66 0xec42b8832d039e 0x143c40540a78016)))))) (q (q (q (q (q (w 0x3e402483eb162e 0x2a2c08186248893 0x40e2e084490942 0x11260e7893d01f1) (w 0x1143e882f312e5 0x242c3e844558942 0x128454584bd0702 0x2a2c07c450d963e)) (q (w 0x16861d88407105e 0x17961b7840507c1 0x2d0a308ca8b0091 0x17042d581150472) (w 0x1dc447987730eae 0x240c3b28a308d6b 0xd4c25885c10ee6 0x2aa41e0434f869e))) (q (q (w 0x66c16c43538792 0x149c0f5859c8783 0x1d2c215804c83d7 0x4641b782eb06b2) (w 0x1d94346845504ee 0x32c3dc87730cea 0x1ef409084ef065a 0x3d466780b70f92)) (q (w 0x22542038bdb001a 0x2532026cb1f0016 0x24fc071839b143e 0x4fe207819f027e) (w 0x1504196c4df16d9 0x66c0f685630b7e 0x115616b82888857 0x1aba258c0711425)))) (q (q (q (w 0x1502357c4a905e2 0x27e2370c19b0ac6 0x174416885411856 0xbbc32487350ea6) (w 0x1b9e3b888f305da 0x66e0cd81c50a81 0x1b9c0bf8177009d 0x150627089f3137a)) (q (w 0x2e3c2c781c70e15 0x144415482ad0666 0x128e25186ca8dd3 0xb4c24d84a10ecd) (w 0x170440385ab081e 0x1b2e071877111e6 0x102a376c91907cd 0x22cc2d98c170b86))) (q (q (w 0x176c3dc440b8ae2 0x12841f580f88bb7 0x24e207cc4d70c5e 0x8644f646ef8bb2) (w 0x73c52b80928df7 0xec42cb85710892 0x38415c811e8127 0x2dc66380cb18ba)) (q (w 0x484045800d01ea 0x2c44a8b1f199e 0x2a4c45987288197 0x2a45af40e18ae2) (w 0x17f2054c7390e7a 0x268215cc5d70586 0x8141a042c38b62 0x2c840a542058536))))) (q (q (q (q (w 0xd0656c84b317c6 0x2a640f9829304d5 0x32b40e4878e8baf 0x109a0e4c811125e) (w 0x17e441245d78bae 0x1c163fa881e8bfb 0x1c262d585bf1409 0x8642d188450c65)) (q (w 0x59c0a542198a4a 0x67c50789f882cf 0x13bc19381828b47 0xca385cacf064a) (w 0xe2c5454033897a 0x1a3416381e28717 0x19641a642c78cea 0x2282387c1f303b6))) (q (q (w 0xac0478ac10226 0x44e1cd85a2811f 0x28020cdc4e50335 0x12f454f471f880e) (w 0x1c845dd849c8e43 0x7dc4be4725897a 0x2f04143472d83f6 0x1cbe5e2815703e6)) (q (w 0x11560ab84550911 0x24841ac810106fd 0xbdc3a54101954e 0x151c4b842398472) (w 0x1fbc25083eb1356 0x2ac65d89890ac2 0xa16142817085ef 0x1d0c1d0899f0d25)))) (q (q (q (w 0x1ce42ad89a5094e 0xdfe3c186fd0ee6 0x8dc1428369121d 0xa245a985150482) (w 0x1f5c3f4815716de 0x1dc438d864b0fd6 0xd7e323835e850b 0x1c421a84ed0c41)) (q (w 0xec44ad8b2311fa 0x161430743a18016 0xc6c4548ae301fa 0xb541418293069a) (w 0x214c24481f305ae 0x1d9433a86a10662 0x1f1c0ab8ccd0ee6 0x1cde0088c308e63))) (q (q (w 0x15643e88ae30c1d 0x1f2c20389ed1792 0x122439881f305aa 0xc9c3dc873710a6) (w 0x1ef43e387c501da 0x1dcc3b283cb013a 0x1924602473180f6 0x21dc24c81f70e5a)) (q (w 0xa2412e823f05ae 0x1ee422a8157050e 0x1f143e5832701da 0x1a8434687bd0f8e) (w 0xb5e3b8871b0cea 0x55c30782d30511 0x1ee42ac87d115c6 0x89c20389ed1792)))))))) (q (q (q (q (q (q (q (w 0x1a8416b87c7064e 0x1ef43b987650cea 0x38c1d087310a76 0x16bc26f847885af) (w 0x256c591840f00e2 0x31c51a8c7a80e3 0x268c05886ac88ab 0x13c405f84550f86)) (q (w 0x99416340b1847e 0x195c27180690b56 0x1c3c323863f0e2a 0xa24149817902aa) (w 0xc9c3dc80b1175e 0x1c43e280eb01da 0xb5c278811d047e 0x194435083250a76))) (q (q (w 0x1ef43b888f30cea 0x1c607183cb00f6 0x99601c809d0e6d 0x25c1ac80310f21) (w 0x1f0c438840f1456 0x8fc1848c810d12 0x17c13282890466 0x55c5e2848903e6)) (q (w 0x1ef419387b9033e 0x1f1c3e483cb00f6 0x97c263403189d6 0x8cc169823f1152) (w 0x122413282890e5e 0xc9c3dc819f02ae 0x13ac01887c5199a 0x1e0c37983310f8e)))) (q (q (q (w 0x1ef433a86a10d1a 0x1c43e483cb00f6 0x834020827284bf 0x19b40a1868f0c8a) (w 0x119c0894273929e 0xd643d285e501ce 0x9cc3e887251266 0xa0461082eb0386)) (q (w 0x221448a817702aa 0xf2c198809d04ca 0x1c9c33a86510d1a 0x13c4071807b0ef2) (w 0x1c3a04ec7b9033e 0x19d432886c50526 0x8fc21582728227 0x55408982330146))) (q (q (w 0xcc4442891502ee 0x1d9433a86510d1a 0x67c3bc87270ee6 0x195403442738f72) (w 0xbec0a781550cda 0x253c3508c210512 0x126a163c651033e 0x12ec163823f0852)) (q (w 0x9cc02f80391426 0x1c9c33a87250fa2 0x1ef43dc819f0ef2 0x9ce1e5807b01c6) (w 0x191c4be87150335 0x5dc0aa811308ce 0x19d43468885122a 0xb4e3dc87790e4e))))) (q (q (q (q (w 0xb1c17589330fa1 0x30ea163c6511842 0x8fc214849b08a6 0x17c50982c70466) (w 0x1e9407380e505a6 0xc9c3dc809d04e6 0xf2c03d87bd0cea 0x9ce27880e30f92)) (q (w 0x13bc10d86870f85 0x9142c2864e8437 0x86c2d184e5090a 0x1a440e1820d0286) (w 0xa046428c210e26 0x24540bb814d02aa 0xf2c1988265110a 0x1c9c33a86510d1a))) (q (q (w 0x3ac27887c90ef2 0x66a106c7b901da 0x32144be823f0e26 0x24540bb81550226) (w 0x1c9c33a868d110a 0x66e3dc80ed0ef2 0xa4c1a688a71151 0x5540f0828703e6)) (q (w 0x67c106819b1862 0x3ac07683270f72 0x13c413987c5199a 0xcc403887c904be) (w 0x1a8434687831156 0xf2c03d87bd0cea 0x1e944ff80fe80e3 0x1fbc43584a107d6)))) (q (q (q (w 0x209a07fc00b09ae 0x261c47e83eb17de 0x2a5c3c8419b9242 0x3e457e87cf041b) (w 0x24743e383750f86 0x1bcc3dc847909be 0x1dc438d87831156 0x66c193821b86b6)) (q (w 0x122c3a184a284bf 0xc1c1cd85590d66 0x98c3e585570aa2 0x1d640e48195032e) (w 0xcc42768861150a 0x1f1c3dc81570f7a 0x25dc1f342658bfe 0x31c3e142c790e2))) (q (q (w 0xd6414184330e5a 0x7cc0ce834d0526 0x17c47e88530912 0x21c45e487cb058e) (w 0x42418d82651676 0x19d435087830dfa 0x55c3de87730e72 0x2fc3e383270f72)) (q (w 0x1e94254856084cb 0x1f42132c3bf04ca 0x22ac13282c7914e 0x1c412f87c50f06) (w 0x1f2c18f814a84cb 0x7cc11382210f9e 0xc6c18b834d14ee 0x1f3c46d87ca8443)))))) (q (q (q (q (q (w 0xf8444e8bc906b6 0x212c1cd840f07d6 0x8843d2892d17e2 0x1dcc39c87830dfa) (w 0xa4c16387710e36 0xa241438233047e 0x22ac3e3815704ca 0x1ef433a86a10f06)) (q (w 0xc9c3dc825f0f8a 0x31436d87c28443 0x2c605f80b10136 0x19bc35984cb060d) (w 0xeb420f899304c6 0x98c0a186d30c8a 0xa245d7815502f2 0x2a140cb819d0162))) (q (q (w 0x88408e8861047e 0xc9419883270f72 0x23cc33a86a10796 0xefc3de853b0ee2) (w 0x2c6038825f0f8a 0xd3416480d90f9d 0x2ac0f9827d030e 0x1f1c2758bc50e5e)) (q (w 0x19d4350868d064a 0x321c2f941798f7a 0x16fc3e7868f048a 0x30ec44e866d09be) (w 0x70c0bb827b0d12 0x23f44428915086a 0xcc42dd8a1300be 0x1dcc3ab86750d1a)))) (q (q (q (w 0x1ee403d87790e4e 0x70e3de82350466 0x3fe3c188ab01fd 0x1f442ac84d5122d) (w 0x70c07f87d08443 0x253428182eb02f2 0x1f2403887bd1736 0x3fe05883270f72)) (q (w 0x122439b83a900a9 0x2e6c3e384eb0e5e 0x253411e8233033e 0x150c2ac81b480ab) (w 0x1cdc1d4848b04bf 0x67c3e28281122a 0x120412f4265847a 0x97e3e2837309ae))) (q (q (w 0xe5c51d8af911b9 0x1e44162825f1952 0x1f2419287cf128a 0x103c250869284bf) (w 0x22ac12f889d14d2 0x1f143bc87270f06 0xbac02a8265058e 0x67c4a685030466)) (q (w 0xf2c3de87c51736 0x1a343c188ab0dfa 0x1de439386750d42 0x22940ec87c900f6) (w 0x156058807101fe 0x93c049885f0fdd 0x24e1f587ee80e3 0x2c6193821b130e))))) (q (q (q (q (w 0x24540f080810c9d 0x1c943d28467021e 0x1a34452819f1842 0x1de439386750ca2) (w 0x1ef411f80e30ef6 0x2d6c270887481ff 0x181c26b410f8f8e 0x199407880410a86)) (q (w 0x300c34c8143014a 0x1a843c188ab0f9e 0x1de4393877111e6 0xbec17e8239033e) (w 0x19d4328823f1842 0x8920f0c7d10f7a 0x43c0f0870b0442 0x1f4445281d91842))) (q (q (w 0x19d4328823f01fe 0x1dc447987730e72 0x1ef423f87790e4e 0x2043f740ff8f92) (w 0x2063e38bc50912 0x7863de819f0ef6 0x103c3e180c706e5 0x12bc24d804b0c8e)) (q (w 0x39c07285610942 0x22940cf87250f4a 0x1de4393892b0702 0x202025c0e30f7a) (w 0x19d43de819f0d1a 0xfac543885e81cf 0x126c21487ef06b2 0x39c10dc5610942)))) (q (q (q (w 0x38c07f804b114a 0x15405887c90ef6 0x3fe5cd88a48097 0x137c1cd8b1311b1) (w 0x7642ac82450a86 0xbac2dd8bf9033e 0x253428181e10466 0x1c9c33a868d114a)) (q (w 0x97e3de800b0ef2 0xe6c1bc8c810ced 0x9142a1800d09be 0x1f5430380f50f96) (w 0x1d9439c85610436 0x2c3bc87270ee6 0x1f443de82fb033e 0x60c112421b89e2))) (q (q (w 0x1f3c110824509be 0x39c11987a50436 0x7644a6850311de 0x3fc12f87d1114a) (w 0x1dec05887c90096 0x19d432883250f7a 0x1de439387730e72 0x1284550404b80aa)) (q (w 0x212c327858d0f4a 0x1ce442f87cb174e 0x6d42b040b18ee6 0x15c455f831915d2) (w 0x39e0ec87c50162 0x1e0c45588a5058e 0x86e02a804b0f8a 0x143c2ca860d0421))))))) (q (q (q (q (q (w 0x15c40e484df09f6 0x7643b8871b0162 0xb1c12787c702ae 0x1e0c455821b114a) (w 0x84602a804b0f8a 0x13840ab823b1239 0x1dc438d87c716b6 0x86e0cf87790e4e)) (q (w 0x16b42a185bf146d 0x1c9c2508483090a 0x67c2b0823b8ef2 0x194411f8c2105d6) (w 0x229458787bd0cea 0x1f243e287bd01fe 0x1ef40cf808081ff 0x88c59d89188103))) (q (q (w 0x24243d2814b0636 0x2042b084a10952 0x19d434680b100c6 0x2294163877b0f8a) (w 0x1f1410887c901fe 0x12c02a87831156 0x15642f88c08097 0x1dec3e58bdf0fa1)) (q (w 0x295c4c340818f8a 0x2c60e784490ae2 0x136a07fc571061d 0x12c3dd41cf87d6) (w 0x18c07f404b864a 0x84631887c081ff 0x97e4a082a517a9 0x31c140c6471631)))) (q (q (q (w 0x1f4412f87c31756 0x13b410887cb01fe 0x1e0c45587c11672 0x1a843ac823f0512) (w 0x1f1c0ab87bd0cea 0x1f0431887ca84bf 0x12c12f88a4858b 0xb4e02582c484bf)) (q (w 0x137c57489cd0b55 0x158207fcb1101fe 0x16ac27187131796 0x23cc3e789b51226) (w 0x1e0c45587d10ee2 0x1bac1a3857285af 0x137c2d585bf17d2 0xb5c529852516fe))) (q (q (w 0x1dc447982d301fe 0xc9c3de87c1047e 0xc9429d825f09e2 0x43c10d40ff8096) (w 0x1dc4479823f0e96 0x2452087c7790e4e 0xbd417c80e50842 0x8fc3a58b9b08ce)) (q (w 0x1dea072c6750d1a 0x8ec21885591492 0x1c943e285911296 0x1de439380e3033e) (w 0x100a11dc74b05d6 0x8ec3e8823905f6 0x2e6c60180e50f4a 0x1e0c455823f0e96))))) (q (q (q (q (w 0x39608786750d42 0x3943e787e716fd 0x22943de87c1021e 0x1f2427782d3064e) (w 0x396025832501fe 0x139c06384c50749 0xd8c61e8b391756 0x19d4350853b02ae)) (q (w 0x22ba07fc7710e36 0x15c420588eb0686 0x247411e83668477 0x2ac05f84df0512) (w 0x1a8459c815705ee 0x2fe3b8871b0cea 0x1f0c12fc9d10af9 0x1ef44528b19017e))) (q (q (w 0x11fc12787c70f82 0x2fe19287831156 0x3fc169ca8f0f85 0x1ef411d87d1017e) (w 0x229412787c70f82 0x11bc4cc86ce817f 0x12343e1850f0f4a 0x137c48e8c3d09f6)) (q (w 0x1f043de85710392 0x1f1412787c702ae 0x1dc438d87830dfa 0x1f143c188ab058e) (w 0x229419382c5017e 0x296c61b814a817f 0x12843bd81ef1212 0x1fbc26b83eb07ee)))) (q (q (q (w 0x1e0c45587c100c6 0x136407183de8477 0x27e41cd89ab12c6 0xc9405584df09d6) (w 0x1e0c45587bd033e 0x2ae3e886750ca2 0xd8c38984e513f1 0x135c2be8bcb079a)) (q (w 0x1e0c45589b50fde 0x97e12f87c0858f 0x97c0c1822117f5 0x2ac3e182c70f9e) (w 0xc9423f823b0fa2 0x22940cf87c1064e 0x2ae3de87790e4e 0xc6c45788eb1845))) (w 0x477 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,60150102410084754279964678472482504744),(2,220453289410566),(3,8634116677870652866695),(5,14698537099),(11,6287799533827022899667315317899304),(16,71032915266509249380204658),(17,1139477230540750880),(18,114363102060679),(19,136903090692231),(22,6752269527285920596103),(24,31243054524553805948057563134805412270554827120667),(25,1139532216457388065),(26,126456119214201),(31,58830448975883),(34,139104395960353),(35,1117024664419754118),(36,1058466873409659014),(37,932351238221332512),(38,2687558339104278825514712882908913698700009505),(39,517972787999858726),(41,132505043869742),(42,136355549151264),(43,6490995069910369124448569723273248),(44,596753294007457792766359249038),(45,1139532214712901665),(46,747748125482682656079890096145),(49,139104395567159),(53,131951059763232),(54,435807790716356108556700885127),(56,76473229046742066301648928),(57,13577920662914649423919),(58,55315034689386229911437448),(60,139103053217825),(64,12987642866953647947808),(66,189339732056234169641573471390254046854569477383340064),(67,13577938677313427341359),(68,34759827421229969580310534),(69,113811735502881),(70,1139547610493280440),(71,3914940856761426606044960391282823),(72,9150548947442320597127),(73,1712160),(74,13355924648407215857675),(76,72845455256526777952116872),(78,2576034192181399071495860597777223093902860311),(83,76473450479735146152411319),(84,913636323205020597602648514639),(85,40047739999147849170094049817981804576),(88,1139543212648259791),(89,12766200854575686836250),(90,1414163272303001611),(92,11437229051170372370439),(94,1761313),(95,71031992830214822664003616),(101,76472675644419858236891169),(102,9335174030111171895410),(104,1139528917520367730),(105,91282533321924393475112974),(106,109411771653782901061181479),(108,7637821320966550904888),(110,93695994037013331371630617),(111,139104932995244),(112,76473450479735143601938546),(114,7121280969951226028064),(115,5132031527435915195946302318174240),(116,9335137998012799221935),(119,2139948428184489377798),(121,864793943195303969),(123,138548934737952),(124,12987566294214372171808),(126,138553095487520),(127,581866276650408881920485548079),(128,581901339779394358797111771250),(129,23021271439979847160212940881269657119407303712800),(130,3383607),(131,11437819058456290058278),(135,70730646467702498093621295),(137,3914901212151028919880598153388054),(138,517967839459205205),(139,1080969473349353504),(141,76472675437228434505547921),(142,15503081578),(143,5131994377749018893908951772061841),(145,11806208973589176360985),(146,10470228001),(147,41209962542624250877056778399652642895),(150,292764765258981393),(151,5301805073),(152,105563317084184),(159,7342858740377850935391221648416815),(160,18943669410322057190275958781503733807),(161,222104838832168),(162,34759015656392788417978390),(163,42041866001037801945564245713115914355),(172,846849518568709254457546358856),(175,747804643539490373091471999016),(176,1121523315976298665),(177,76473450484238745779642482),(178,8892371075658583056529),(179,1040430481513177223),(180,9187347846800874930321),(181,1058466322915647630),(183,963220717964813458814762860616),(184,307043890308155370335036063782),(185,463918595677175822),(188,175120599693590833663948973332090502476640011944353839),(193,623997044324487282064853745838),(195,117659959230487),(196,936862535503962257),(197,131954348523569),(198,517249969341377562570371317442498569502744),(199,4612194975767178207264),(200,4243210554148806836256),(201,1121528813870252205),(205,8670956116774625615904),(209,138546586214456),(210,6368939076971017257972522568499240),(212,15053101674829869383732),(213,1085496717980688557),(214,35737819283481),(215,517972787932479526),(216,1058470170803527819),(218,129757003350109),(219,8338874179505261527154),(220,2535598340524442603861469882122289),(225,23112570674487083793167262277924034022989409738803),(228,9335137998015013798062),(229,5132046387853694033956232042569760),(230,563016481592762393),(231,23624032288),(232,193521630543949),(233,8117553791813754781834),(234,1139547609687761010),(235,8744693534779314937998),(240,747785303825834899810474647584),(243,747788327911460495553596801038),(244,11879637038),(245,596756922740501221188371529910),(246,14020088509751536082989),(247,8634067138824910782578),(248,16711868440),(257,2535598340221989594370845293576240),(258,11806425149669825126432),(260,1657386792527601681),(261,33851841631294956146851856),(262,2039832),(263,98967925956654),(264,13825351712),(265,224308761436232),(266,132503030800430),(267,792358098593123057195991621664),(268,343046002966307484140960425876489478742130),(269,579425456195496312895284109359),(270,35738154893360),(272,76171514168239664714334317),(273,1085494517749522601),(274,1657456613932236847),(276,9335137998014610997405),(277,544971292731113504),(278,1080963428250927248),(279,8634112159971267207218),(280,8634112159971199967296),(284,4612203991212367454255),(285,9335137998562554781810),(289,33798608172834084745915700856586253414964740284426),(290,13355929156955920621615),(292,9187532517478630031567),(293,1139534963089514610),(294,37783175023969513712836634),(295,15772475506),(296,100617327632498),(297,102816350888050),(298,9334899261597983105056),(299,465521978768795551508016021619),(300,837768498751094899),(306,270912167810075433688257380941101327148016776450859024),(307,1139544862318485692),(309,1121528813870055600),(311,9187564043226314358990),(312,139102986346675),(313,38884604655607539057746875747093897243),(314,563012083009683516),(315,6125859696912937899834266526113839),(319,2398324453952643661847),(320,106390084167907758718402566),(322,38884584291486334148847883814657450006),(327,8671010166567827783815),(339,7139717689373892605146036376436761),(341,292759817054060569),(343,2535583470432674313464720629514272),(344,139101644169373),(346,508942495779250208),(347,2535600816102105108162437013962792),(348,1121523862712033394),(349,4169319980766807318560),(350,9187442435589269823671),(351,10994750418568285085706),(352,1121523863517569138),(353,4969752435707797175567501195657330),(354,16107814944),(357,1121530463137374361),(361,2039894),(365,7464236253308889878526526742724648),(385,11806479192865420607517),(386,37478951172067865624117276),(393,106115557032093),(396,5132046387854321353888271600787571),(398,9335137998011993661554),(400,1116998272919207993),(405,11142869278674655764522),(406,134152364900451),(413,1441187618913452080),(414,1441187618913452064),(415,1441187618913386528),(416,76473745654668521144508530),(423,4612231017211735392333),(425,911224822743391341560090714189),(426,1010265470147132339188943552534),(427,104580717454789898616406075),(431,55497419014481076793937379497408020486),(434,12619077196526933065735),(437,98531328466168114862940166),(440,1135039054674198608),(441,14361968662),(443,14363025430),(445,8523413693231168536710),(446,6125438744705404038538038238920710),(447,2535581007247903412781444795285510),(449,1121528813869211697),(452,72846340961487382107504816),(453,1058467423165472925),(454,6368825186185023938097789209231366),(455,4126059831970073725397927969633190445918314540),(457,1121528813937164464),(460,954876934013198478),(462,9150404784415958327328),(464,71032878391035500738855057),(467,9150666053121756520508),(469,269898132273184108093777444874),(471,9335137998014543954074),(473,1053944571412996122),(475,1053962173397303378),(477,8043483040905179914295),(479,50032946708506),(480,11585037196439035723821),(482,113809185431598),(487,193520154042445),(489,563012631691485213),(490,1504246261309063182),(491,1504246261309030414),(492,9335174026812032729202),(493,8523413684433464967302),(494,442414),(502,1135026960650346603),(503,13245271208861257801798),(505,4464621016031213133857),(506,9150666030035836985376),(509,213310893596689),(516,9187564045973415370897),(518,8560329705972183736494),(523,132503030603822),(529,8633913991691990655002),(530,1139531116342124698),(531,562985691509030944),(532,120410819158130),(533,940943844211168035737010921517),(534,117112149532786),(535,140207136345683326276755943755684906229778),(536,3394556734618204373009),(538,120410684416114),(539,128657022083227),(540,963886882650996851),(541,995413179554685074),(545,4612231016111686475809),(547,9335043399329470808178),(551,72846488431801645016768544),(552,75264524642080826546430097),(554,503637012845616319352831089184251855388682),(555,1085434034408267808),(557,188022327492678),(558,188022327492630),(559,188022327394326),(560,1540278906820018198),(561,8892123343586565816345),(562,2515288693821337037996725352390699),(563,34760565182894980355907613),(564,9150580474289180573846),(566,93696215596118192817561625),(568,76473745082632192691462169),(572,8670987648569691291822),(574,105563586494497),(579,1540278906014588935),(580,463901001343385614),(581,1558296054712582170),(585,9187564045424129376432),(586,2515308503279485165888258095636502),(587,517972787932028935),(591,4611978784842451255321),(594,6369444173129812637842476311650351),(597,826971452515142071626267508750),(599,224306613780509),(600,1040448076048097425),(601,139104933027954),(603,37480131907821365445066780),(604,117657945710647),(607,11806997176647462387744),(608,6644457523),(610,7261870192064704909931283600498710),(611,68727262109756),(612,12322888959833657434129),(613,409872650027139101),(614,124829265653053476420935767),(615,12765628834750780792858),(616,72846488039964288179699744),(619,23623073824),(621,23622975520),(622,1630427866859126826),(627,4206335084793312657414),(628,129208120270962),(630,15436898419),(631,15705333875),(634,1855551773738754108),(635,8892389116448727556303),(636,134155586912370),(638,108202698242195238399959087),(639,411078048215947592297046454630857218318378),(641,481918149437284378),(644,486447589735653418),(646,547235693136856704438877249569),(656,36271648864101102147436584),(660,8458391237142673787398800298926106),(662,626472924144713527747822157938),(663,9335174030107010637969),(665,32038784983802034270830602),(666,37480722140570882396266543),(667,563016478237130777),(668,9150666051479267508390),(670,32342566095827116572925966),(672,492749472769627473792103545255422111186976),(679,1058470170803470504),(682,1062978719843696715),(688,753696),(690,1121520566727778418),(691,544997684231667760),(692,8671010155020405497970),(693,33853944816841031007174696),(695,481935193277063238),(698,9335169523210190692467),(700,9335151511563211866284),(702,37783138125977768008663072),(707,1117024661869608992),(708,9335174026809818062962),(709,1657386792527921200),(710,1657386792527724592),(711,1657386792259289136),(712,128657490829387),(713,6368961373794592712843636861444142),(715,9335110967620418527346),(719,9187564043225038971025),(720,72846451641947975603953809),(722,76473745654670720167706769),(723,9335133493863415980146),(724,189339458024678531891439124430393008558415888438009888),(726,63779392602162),(728,134705409581170),(729,1139543212648112304),(730,124808731189362),(731,1139547610090717298),(732,16107814993),(734,11806425149670160793647),(737,1085497266796888209),(742,7583899680),(744,921139219441970303187357696050),(745,9335174019114646044786),(746,136905641074802),(747,792356889667285430367330721824),(748,139104664330354),(749,1085497266796634158),(750,307045703770685282121968705580),(751,1751943688910684175),(753,1139531115671290037),(754,1040445326933696657),(755,108208010958545957809872934),(756,9298280537012527595635),(757,15533194368767754649647),(760,206716307144808),(761,1693419988130267192),(762,206716307144760),(763,206716307046456),(764,309519770349661499355042267168),(765,1540287703248658454),(766,5111746610819134821233990375424032),(772,1711436585663037532),(773,1711436585663037500),(775,1711436585126035516),(776,8670956116774759932038),(777,1116998271174115361),(782,96723215973969593341706272),(784,8670987639222433071242),(785,424),(786,4612231017210392838176),(787,4612231016111619366945),(788,8388870173),(789,563009333223759931),(790,66528037625912),(791,193522167316512),(793,41875732783973988881666786822137716850),(794,11806425149670160719904),(795,60486364449180741304786930597185806368),(796,213856219643910),(797,8486466158039661658246),(798,216055242899462),(799,218254266155014),(800,213308745809960),(801,34456525915544702910005266),(802,222652312666118),(803,224851335921670),(804,224853617901608),(805,3449143),(806,127007486189734),(808,3547451),(809,15053047625036465766440),(812,1414234190802993194),(814,3318039),(815,13577938677313427849320),(817,155582103371782),(818,3318043),(821,3318049),(822,216057524879400),(823,218256548134952),(824,220455571390504),(825,216059672625224),(826,432),(828,1396214294534086694),(831,164380478373928),(832,616566985867709920896671506464),(833,164378196393990),(834,3383599),(836,124258908258418),(837,72544035498902454085812246),(838,3547439),(842,213310893555784),(843,13577312604387119996975),(844,13651153631026661179442),(845,1612398074918617126),(846,986402131404865678),(847,10470162465),(848,3547447),(849,9298140903429081227323),(850,76170369979149855561834528),(852,3383611),(853,3416379),(855,3357640723525651480605),(856,1058470171944542378),(858,2535600816706752634047420825264187),(859,11806479192865622130736),(861,9298244509318174548049),(864,13577312604387052888111),(865,3547457),(866,30790016974870),(867,1666456670857748530),(868,3187043),(869,66193300854918158110646299),(870,30790016876566),(872,224306009833544),(876,32039633624114613744893962),(878,3318099),(879,111829881547431942942285874),(880,13356005718149585920045),(881,3481935),(882,3514703),(883,492749472769627473792103522737424108576808),(884,7464233779847732975262144062267449),(886,1085484072321990798),(887,9335137998014611366002),(888,3449175),(889,3514711),(891,284758249333407423136013074464),(892,3416411),(893,1085497266461335697),(894,3514715),(895,544999332760715296),(896,8389353504),(898,76170812597398444479758378),(899,8080583716077746520086),(900,916152102484763147368038940722),(901,9187564044875917172851),(902,193521630052369),(904,114363102478407),(907,1531950),(908,9335151499467107565724),(909,3449191),(910,68727597850680),(911,8892384605701469159569),(912,1139540462795235485),(914,896345061081249129657130639402),(915,3416427),(916,132505379938449),(917,3481963),(919,422000317253775142589311178457241469968406),(921,33853944816845430664527916),(923,2877795668186798088202),(925,111829918476942290041921591),(927,3481969),(928,139104060407989),(929,1657386792527913033),(930,9664208929),(931,26391433527334),(932,3416435),(933,481918149437308975),(938,3948067152569081397327),(940,11437499272096421175334),(941,544983387359035417),(942,1139514067401695280),(944,76171477306278366437572808),(947,563016481593065532),(948,563013732679901276),(949,7584055375),(950,9298244509318241452204),(951,563013732679901244),(952,420),(953,413),(954,8121122872),(955,292764765259038737),(956,416),(959,792356585258722879859044245536),(961,428),(966,9150620967646654177296),(967,1139543212648005808),(969,76473561187221736735260878),(974,8855256894083166822423),(976,103375628089504463476916294),(985,626472622171607639805522198643),(998,292766964819165209),(1001,1504246261309063238),(1002,4237642543515028428393852329292736487647207468),(1005,113648177664763679797084214),(1015,655392),(1018,562985691509047338),(1024,1067421837338091579),(1027,63779392733266),(1030,10201727009),(1031,9150666050926558773392),(1035,66528239034471),(1037,32989308665882),(1043,1058466873409659027),(1046,8120827936),(1048,28455182449),(1049,1504264403250921542),(1052,35738154827808),(1053,990912328639144093),(1054,3449209),(1056,96718234826095207838384153),(1057,563012083009585200),(1059,4612194960923368480800),(1060,1761433),(1061,50033148035101),(1062,1693419988130340967),(1063,517972787932512298),(1064,4464580488031405129753),(1065,463901001410535438),(1066,32989308600346),(1067,4464621008333423632416),(1068,508942496047685664),(1069,4464580496828504932390),(1071,16107307089),(1072,517946946456313882),(1073,3481959),(1074,16980254908),(1075,105565331071033),(1076,1058466873409683663),(1079,8121024568),(1080,116562259992721),(1083,11142297321521979711530),(1085,11806425149669892284448),(1086,277330306866150151540777033775),(1088,11142315338119512449038),(1089,11142671148878353784846),(1091,842271545871089778),(1092,34456378341592113233592338),(1093,11437526296992653131814),(1094,213311497658440),(1095,8671005660219421368459),(1096,14020088512500382261301),(1097,76472712533408804746010766),(1098,12886081569),(1099,66499000275189672045895722),(1100,1139543212648366288),(1101,968390482009923719),(1102,1139547609016713330),(1103,1139543212648317130),(1105,1085497266528592017),(1106,1581102),(1107,193522435842080),(1108,103914385932352),(1109,3514721),(1110,2892097),(1112,8560329705972183711912),(1114,986374640459989126),(1115,56630687948822),(1116,102814874558598),(1119,1040449725382910154),(1120,16643653664),(1121,3481903),(1122,1697887849535553558),(1123,777500097263769101223275757627),(1124,1855545174051389472),(1125,3416445),(1126,1139547610090455154),(1127,111225787599529898595065903),(1128,11807051219845809373232),(1130,1085494517078286505),(1131,8486466158589753491595),(1132,116562125734030),(1133,13208413754460270542886),(1135,128650578813027),(1136,1139544860908757149),(1140,1080977723311128718),(1141,132504104632497),(1142,284758549830683712087677796358),(1145,3449203),(1146,168776242905094),(1147,8892199941622528671777),(1148,64987400504012844940984455),(1150,113809252556943),(1151,1072075721242671580855396352014),(1152,96718677547955175890878481),(1153,8120926288),(1155,98967926169768),(1156,1139531664957284466),(1158,1918659564040838266886),(1159,32340684347767820887670790),(1160,1693419988063002680),(1161,138555109056627),(1162,11142315338119445266446),(1163,131957099831405),(1164,132505379938511),(1166,13208332681418425950255),(1167,129207784136843),(1168,1058466322848465038),(1169,8671005666816961405067),(1170,96718529974000387191210001),(1171,1085481323139809415),(1174,1558295503815794717),(1175,1139543212648317098),(1176,9298244509316563935374),(1178,108208011521560239842902054),(1179,139102985822269),(1180,1139544862318485724),(1181,1810464),(1182,139103053766856),(1186,9334899244551123501081),(1187,1121528813870399654),(1189,109411771653779054783848495),(1190,481917599077490714),(1191,11585118260682304167978),(1192,517964540790104090),(1195,62129386946608),(1198,14020088508102268911676),(1199,83568722632727),(1200,1040445326866129038),(1202,1121528814205788361),(1205,1810632),(1206,1810641),(1209,14020088512500852293692),(1210,12765664862997775466522),(1213,1914056233065988110),(1216,139104395559032),(1217,1540294300586926102),(1218,1049465171377447046),(1219,1058466322915647686),(1222,1139540462862172328),(1223,936862535234707471),(1224,481935743771099215),(1225,68725584314442),(1226,9335174018562608398450),(1229,13356005721448725102666),(1230,1121528813870252208),(1238,1585335794150318160),(1239,1414190210337841178),(1240,136902151184556),(1241,1657386792527921231),(1242,1585333594590093344),(1243,1751915099662180358),(1244,1121528812595175600),(1246,35737886392352),(1247,986372986628210710),(1249,11142887295272188502030),(1250,1058459725509836934),(1251,11142887365091176865806),(1253,114363102478471),(1256,126457662332999),(1257,36574175471409690399072288),(1258,1121523315976364201),(1259,1121520564311597170),(1261,1121511768218574962),(1262,1139534964968824946),(1264,96718677800160054364004384),(1266,139104932995253),(1268,15168348274),(1270,1085497266461343889),(1271,76473450479738995181224081),(1273,35738154893344),(1274,12322934004626561294410),(1276,58830449360938),(1277,1139543211507310793),(1278,1499182),(1280,1053962173532463302),(1281,1135039612953886928),(1282,1139544862251368668),(1283,1842040971433844776),(1284,26297235985448724523532298),(1285,626472924144785604036578148466),(1288,12322934004626561294350),(1289,1040448076047851662),(1291,1121520564580032626),(1292,9298276030114096889970),(1293,9335169526508390031475),(1294,1585329197415661585),(1296,34456525915544702910005271),(1297,9150666050919712956463),(1298,113259361722383),(1299,1139544860908806301),(1301,1540278906819895321),(1302,1139534962686836850),(1303,9335137998015014060238),(1305,33853797224871843798065196),(1308,37783101318056363772248104),(1310,13577938677313427013680),(1311,9335174029561348980936),(1312,1139547610761879752),(1313,9298240006267967594703),(1314,9335169523759611019379),(1315,139103053611165),(1318,37480832969660159670714408),(1319,132503232192657),(1320,34456636623030742931537938),(1321,9298280536463375671411),(1322,1085494518957662409),(1324,1116998272918454304),(1325,1085495067505336465),(1326,11806479223652350337056),(1327,1139547610493157490),(1328,9335174027361318928498),(1329,846778493143672122828983975942),(1330,9335174029561348718773),(1331,986374640459923590),(1332,1139547609687883890),(1333,198465338834984),(1334,121510397804696),(1335,139104395862189),(1336,127008761258150),(1337,4126125166683064173642484422395012804478689324),(1339,9335174000970690699378),(1340,63475173277808086433841299),(1341,9335174026812368273522),(1342,131954280636463),(1343,3408064),(1344,1116998272918356000),(1345,13651153631026661310514),(1346,517946396431958042),(1348,11142342363015744405542),(1349,121510733349021),(1350,1121528812594897041),(1351,2040023),(1352,1121523315976560841),(1354,1044962122311319758),(1355,2039961),(1356,11806479192865622130720),(1358,1540294300586926150),(1361,1139547610493149365),(1362,1121528812326559913),(1363,1058466322848489614),(1365,1612416766616059942),(1366,1139539913106366621),(1367,1139547611365474472),(1368,129758144053347),(1369,139100905865373),(1372,132502963200081),(1373,34760565381070958293868591),(1374,1135039612953878729),(1378,14020088505352482938909),(1379,3506368),(1381,1035945575999725770),(1383,139104932995265),(1384,1139544861915488429),(1386,9298276004825194709091),(1387,13651153627726985224245),(1389,11806997106822568337440),(1390,16912179232),(1391,1540357530223042642),(1392,128657693171867),(1393,16913219677),(1394,1769976781601382472),(1398,13208413748962376736809),(1400,7464223873909382567510261274902572),(1402,114363101986891),(1403,1612416773058781282),(1405,36272091640008665385730100),(1406,1540278906014588953),(1407,1121520566325100658),(1408,1139531664151781490),(1409,9298280541963685626063),(1411,13873068562588793446456),(1412,16980517099),(1413,66528238559257),(1415,16913219616),(1417,8523413671236775043210),(1418,1058460275534078091),(1419,1044962121035997319),(1420,1837662170402906144),(1421,10469515297),(1422,9150666051479267893455),(1423,12886179873),(1424,1121530463137489065),(1426,8707921672960638042284),(1427,1540350927046369350),(1428,936862535235526801),(1430,702611573675876394),(1431,517973337956999210),(1436,3800385095994014294027),(1437,1139527816330846322),(1440,1098979471732318311),(1443,136352328237113),(1444,9298240006267967209642),(1445,1747432393037717551),(1446,37782879758955350617096239),(1447,1819489987075645487),(1451,119861130453138),(1452,1657456613932236848),(1453,109416420787241579843117103),(1454,8560329705972183736463),(1461,213862662881379),(1462,134155586650226),(1463,7261682063565781206096727329161263),(1465,1139539913509134509),(1466,7261682063566002567025611843829807),(1469,990463861641951598581708652594),(1470,960732746783178471124440047654),(1471,75264524642109965081100456),(1472,66526628143121),(1473,1139547610761625714),(1474,76473708761182573487063239),(1475,1139547610761887858),(1476,517946396499173398),(1477,132503232192687),(1478,1540287703248683087),(1481,1085466478122467473),(1483,1121528814205984944),(1484,136349642924089),(1485,4243233054552609906714),(1486,945853786403782712),(1487,63228026216470),(1488,515037464498629473723766415502),(1491,131951059410991),(1492,9150670554527931367533),(1493,11437373171306787553299),(1495,11437499272096421175318),(1496,68725584298016),(1497,66497856829283426775498896),(1498,1612345298024603689),(1499,85768014356507),(1500,563014282167058464),(1502,1085495067438088337),(1505,8634112156672665083962),(1506,91277847448039477437923375),(1507,1819518574713471015),(1509,222659493994568),(1510,747805852612901954708832616486),(1511,37783396502000237560561704),(1512,15772377295),(1515,6125540256393235927987932551790632),(1516,13208337187768711438383),(1517,1040445877024596103),(1518,136343804387383),(1520,1000370404307681665249976877096),(1522,1058466322915647623),(1524,1121530463808970936),(1525,4612104892778641981480),(1528,1558295504352665629),(1530,864757652599996448),(1534,1612416773058781222),(1535,68727597654096),(1536,1085495067438227601),(1537,11437526291494759424041),(1540,9335174032310597722319),(1541,61479310120983581885907971940762877992),(1543,8195009592078595304595239553302568),(1545,950361788171845811),(1546,57181517660198),(1548,111834272426527463511351346),(1549,37782363281649782474809391),(1550,487304290122605574295806762269036482232358),(1554,100615582834826),(1558,1085494517279621265),(1560,2877773149089082458118),(1561,7261399777570449922909246547361830),(1565,134154512908402),(1566,108202661326189092844003375),(1567,1121528813870096557),(1568,9187577548526832779416),(1569,1121528812259319953),(1577,74962293110617624653537429),(1578,4612104892779514535976),(1579,55616380669045303061651592),(1590,126447528566823),(1593,1693419987324641335),(1595,1139540462795194525),(1597,111829881506892948957519927),(1598,9298244509318241558704),(1600,124259109585010),(1602,1824007880823758854),(1604,936862535504150543),(1607,108203104088588605979025455),(1610,111834936590322284357967927),(1619,127558852329543),(1630,9298244509318174482601),(1631,7121271971551621939357),(1634,1040455771018895529),(1638,119857236893723),(1639,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c41f588a30ef5 0x8ec3e88ae31762 0x142449685590f4a 0x1bf405587c50b22) (w 0x1f240cf82c50f06 0x22943de87c1017e 0x15f2025c04b01ca 0x12c3dd40ab8e02)) (q (w 0x105436c404b864a 0x2a141df83fd0086 0x2edc425892d17e2 0x10e3c186fd0f4a) (w 0x4ec04080e71149 0x12c3c188ab0086 0x1f2c3de853b0796 0x1dea021cbd10f8a))) (q (q (w 0x22ac09e80818e1a 0x1f1a072c7cb0f06 0x1d6c31687c3163a 0x1f3c0728791054a) (w 0x1ef411f87cb09de 0x16ac46f87c681cb 0x281451f85bf1522 0x4f43bd8a1d0942)) (q (w 0x1e0c45587cb09de 0xa22073c77111e6 0x4ec3d28467013a 0x76433a86a1047e) (w 0x23a204ec7bd1736 0x86c1ba809d1626 0x13bc3e488a503b2 0x27600585ff0f7a)))) (q (q (q (w 0x217c0718b290845 0x136c4df835b07d6 0x2743e1818715fa 0x8fc19280e70f22) (w 0x1e0c45586f30f7a 0x276025804301ca 0x108c1f5839b0311 0x1e94666884b125a)) (q (w 0x1e0c37e87bd0276 0x1f2c04e80810f8a 0x12c02187831156 0x27625a8ac48103) (w 0x1e9409d818b16b1 0x2043e88917013a 0x1ef43b987390eca 0x272021c0430096))) (q (q (w 0x10c16240818ab6 0x1d2c49b88968087 0x8fc19387b9033e 0x1e9442587c481cb) (w 0x4f409c885f00e2 0x36615280d880e3 0x1f3c3c887c7101e 0x12c0388325049e)) (q (w 0x2d045ec40718086 0xd2438d87cb0f8e 0x12cc3b888a509be 0xc940388a7b07b2) (w 0x10c05f80430096 0x4ec42f84da80e3 0x1f4431480bf8f4a 0x1e0c45580710096))))) (q (q (q (q (w 0x1e4409e822480e3 0xd1430d89450ab2 0x1dcc2b087390942 0xc9c3dc804b0f9e) (w 0x1e9409d805481cf 0x1ef43e587d10102 0x39c3b987650f92 0x16da02ac0710096)) (q (w 0x174a073c8cd1826 0xd141a48a69151e 0x10e02180550096 0x1f2c3e88081017d) (w 0x1dcc45587650f7a 0x1f2402580430f06 0x1964074404380e2 0x13b42a881c9032a))) (q (q (w 0x1e3a02ac571047e 0x10c025834b068a 0x3dc55c809c80e3 0x1f44113813b0f4a) (w 0x1f3a040c7730eca 0x1f0205fc791039a 0x4bc3e280e997a2 0x1dec3e887910e02)) (q (w 0x10c3de80710102 0x18a43d240818096 0x1f4404081390313 0x1f12038c04b00e2) (w 0x952040cadd17a2 0x22920c5c1390636 0x1f2433a868d03c2 0x3643c841cd80e2)))) (q (q (q (w 0x18c4c081cd027a 0x3663e380430096 0x2720f0c10f1149 0x4ec4f687a50ab2) (w 0x3643e881cd044e 0x12c3de87730eca 0xfdc3f740d98086 0x1f04025813d0ef6)) (q (w 0x143c52d41cd81b2 0x4bc43783eb0ef6 0x7343c882a51182 0x10c0318acf1302) (w 0x622097c0d90f82 0x136c1fb877b0276 0x1e0c455812f0fa2 0x36606c804b0f82))) (q (q (w 0x12c031818b1301 0xdbc0f5412f8086 0xc5448485e309de 0x23041f582230296) (w 0x158425084a90f8a 0x230209dcacf064a 0x62e3bd818987ee 0x89c09e84630f21)) (q (w 0x4ec3e0818b027b 0x2b3c06c80710096 0x1e9402180631302 0x1804122412f825e) (w 0x2fc2728b0b114a 0xfec09c86c90f22 0x12d425688c10f4a 0x1f3c09e85610ef6)))))) (q (q (q (q (q (w 0x1f4427887c90096 0x3643bc8727025e 0x12e02187bd00e2 0xb0447581cf1339) (w 0x22ac025870b0a4a 0x10c03880d90f06 0x1f240f087bc8087 0x1c628888508097)) (q (w 0x325205fc52912a1 0x23cc3de87c711be 0xeec1e940d98ee2 0x4be3d282fd0f8a) (w 0x1da09cc5590aa9 0x7640d9407783b2 0x4f60ec832e8277 0x1ee20c5c1d91161))) (q (q (w 0x76431041b391aa 0x73e0ec83da839b 0x2dfa0f0cb8b0f71 0x76459241eb83b2) (w 0x8960ec822c8437 0x11e2116c1d90f65 0x7640e4425583b2 0x60e0ec81828393)) (q (w 0x1ee20b0c1610f71 0x764206406d80da 0x860ec802084bf 0x34a152c1d90d15) (w 0x167c3dc40d383b2 0xb1e0ec83188583 0x212161c1d90585 0x764110408583b2)))) (q (q (q (w 0x51e0ec81468443 0x1ee20e1c1d90385 0x12c43dc41d98432 0xb5e37d87b88433) (w 0x24d217ac0bd0f85 0x1c6c452815704aa 0x1f1c05e84ed0ee2 0x216c1f785dc85ef)) (q (w 0x714452815709fa 0x16e405489b30b1e 0x17fc5e887c113a2 0x1f2c28882f50a76) (w 0xbdc23f87c70f9e 0x189c3e840a98086 0x1e94454834c85ef 0xe6c2c5892d03e6))) (q (q (w 0x4ec2a881cd0ab2 0x24d460a888f09be 0x2294568815700e6 0x1c6c37c82930b7e) (w 0x1de431688170e72 0x2a43e287730ee2 0x1f2c28882f70bfe 0x1ef405e81210662)) (q (w 0x1ce02187cf0f8e 0x52c45282c701c1 0x11439087410d3e 0x2a602180630ae2) (w 0x28420980c706bd 0x16b445b8b390dca 0x9543e08783069e 0x13b411f8913114a))))) (q (q (q (q (w 0x1f3c29d87c70f7a 0x3863e8847f0afe 0xda42ac864517c1 0x67448e8aed0aa6) (w 0x2eac26f8195037a 0x55c12a848910a6 0x19d435087730eca 0x22941d887710e36)) (q (w 0x1f1c3de810100be 0x2a407087d10f9e 0x10c05e82f500e6 0x30f459c84e68203) (w 0x22dc05080c7114a 0x1c6c08087c115be 0x1f1c3de87710de2 0x1cc05480e10a76))) (q (q (w 0x1a7a054c04305ea 0x8ec2ec88eb0b86 0x11402a86150e82 0x19d432887bd0ae2) (w 0x1cea02ac04300e6 0x2dac60a40e19226 0x300409a850f0cce 0x792080c33100f6)) (q (w 0x1f0203fc08300fe 0x296c080850f09fa 0xf4c0ab807f0ef6 0x2ffc1f580e1114a) (w 0x1c6c47980550fa2 0x19d43b880db0d1a 0x1cc05487c50972 0x10c17a80bd0f9e)))) (q (q (q (w 0x15629d87c70f7a 0x1ce3de80dd0419 0x305203fc7c702ae 0x162426f89b11682) (w 0x1fc054c4b307b2 0x1f1c19288a502ae 0x15402186750d42 0x84c0c6407f8f96)) (q (w 0x2eac28a85130c8e 0x55c27e80670eb2 0x2bf44d6803d114a 0x27442dc8a1113ea) (w 0xcc42768a430f82 0x1d9438185ed0f8e 0x1bc433a86a10ee6 0x1e0c37287710e36))) (q (q (w 0x4063e887cb05ea 0x23f4438844d104d 0x261c02f8853174e 0x137c48e835b1242) (w 0x229407f87c104aa 0x1f1c3de807f0202 0x10c17a87710e36 0x16c30c407f80aa)) (q (w 0x2fc2df8ccd1152 0x1f1417a83310e76 0x55c05480bf8bfe 0x23cc3bc8325114a) (w 0x10042c740a98ee2 0xacc09a8515040e 0x321431f86a70cd2 0x55c3ac8289018e))))))) (q (q (q (q (q (q (w 0x3b407585c7114a 0x1064126873b1456 0x42417a8331047e 0x2bec51c860881d7) (w 0x10442608235176a 0xa2414381d106c2 0x1e444af8afd1456 0x3ac4528157152e)) (q (w 0x2a43e88ae3025e 0x1ef43e5807f0f8a 0x1ce438185ed0f8e 0x19d435087730eca) (w 0x1dc4479871b0de2 0x1fe02a804305ea 0x55c33a86a100e5 0x1f1c0218055114a))) (q (q (w 0x1cc07f80e880e7 0x22943e387bd05ea 0xa4c65f40a98086 0x203414382271886) (w 0x3fc3e08a9712be 0x55c054812f00e6 0x1fc56787d1114a 0x48402a86750d42)) (q (w 0x1f1c3de804305ea 0x281424783bc80ab 0x24341f484f9006e 0x7dc02f835b06d2) (w 0x245449a88db1756 0x22940ab8c8f178a 0x213415182990b7e 0x1f2c28882f70c5a)))) (q (q (q (w 0x13ac3e487c7017a 0x1a8434687730eae 0xbd43b8871b0cea 0x1f3c3de80550086) (w 0x74c047863a806f 0x1f41cd869d0ef6 0x24542a1879100be 0x55c0cf8bc508da)) (q (w 0x2c0b18559114a 0x1f1c3de80bd0242 0x19d4350868d0f92 0x23ac17a87790e4e) (w 0x1ce03189090296 0x6dc24d80af0d11 0x1140398adf081e 0x1dc437884eb064a))) (q (q (w 0x15401b804b0f9e 0x1d82025c04305ea 0x1f4498877b080e 0x55c5e2891500be) (w 0x1a343e487c7114a 0x10c3de80550cea 0x183a039c04b006e 0x191c0e282fb0426)) (q (w 0x253c28b8519121a 0x67c5e284fd1672 0x17ec05080c7114a 0x1f4403987c115be) (w 0x1d943e487c70096 0x19d4328868d0ee6 0x1543b8871b0de2 0x10c17a87cf0f7a))))) (q (q (q (q (w 0x25c00d89848097 0x1dec203871f1802 0x24540f9805f00fa 0x4844528157178a) (w 0x1a343e487c7017a 0x10c3de80550cea 0x298a00dc04b006e 0xd9445283f100ca)) (q (w 0xe8c1e7875502e6 0x1f1400d87c113a2 0x1c0c3e487c70096 0x1b943b886f10ee6) (w 0x15402182f50f06 0xb7417581788037 0x1a843468031129a 0x1dc437886750ca2))) (q (q (w 0x1f243de810f033e 0xc942d380e68063 0xf439b872e806f 0x156c4ae854305d6) (w 0xc401b87d115c6 0x24545d58ba70402 0x55c0cf8bc5021e 0x1f1c09083cb114a)) (q (w 0x1dcc3b284eb0f92 0x1c9c33a86a10d1a 0xbd43de80550ef2 0x12e3e5801b0086) (w 0x7ec1a682eb0719 0x2f1403381f303ee 0x1e4416488a5033e 0x28444fa8afd007a)))) (q (q (q (w 0x1f2c02587c113a2 0x1a343e487c70242 0x1dc437886750ca2 0x10c17a87830dca) (w 0x12e00d87bd00aa 0xc446b83bd07c9 0x17c3bd8931080e 0x55c5e2891500fa)) (q (w 0x1f1c05e8121114a 0x15433a868d0f92 0x12c56780430f7a 0x31f41a640318036) (w 0x2f1427e81f30a1e 0x2bf43c882c9114a 0x2b3c01887c113a2 0x1bc438d801b0096))) (q (q (w 0x1f2433a87710d1a 0x4843de87c700aa 0x21a200dc04305ea 0x303a018c2550d8e) (w 0x4d43ae866b03ee 0x23cc2ff81091152 0x43440d404b8ee2 0x8043ae40558222)) (q (w 0x1543d288a90096 0xcc01887c10ed6 0x1a844798c03017e 0x19d43b887790eb6) (w 0x14ec45284f10662 0x6c12787bd047e 0x12e2ff804305ea 0x15c416380451319)))))) (q (q (q (q (q (w 0x10c2ba804b0f96 0x1f3c00d824f114a 0x65c17d82d88097 0x19444798299071e) (w 0x19d43b8871d0d42 0x12c3e88913047e 0x14ec45284f10f9e 0x12e00d824f0f7a)) (q (w 0x2ab40b48aaf0c31 0x4942ff83311152 0x2fc0198a97101a 0x4843b8877911e6) (w 0x17945454055849e 0xb6a018c0310762 0xd740a78113052e 0x257c57e80dd1712))) (q (q (w 0x1ce411f81210f22 0x1dc437886750d42 0xbd43b98703135a 0xc43e085b9152e) (w 0x1dc447987bd047e 0x492018c7cb049e 0x8942f44073952e 0xb242c7834d0a1e)) (q (w 0xc4406885f174e 0xc4c39c81210f96 0x294c3e8877300e6 0x10c45287bd00aa) (w 0xc600d804b049e 0x257c47b82931711 0x1cc1898031152e 0x12c3de805514a6)))) (q (q (q (w 0x10c17a801b049e 0x31407684548063 0xc43e28b9f049a 0x13c417a877111e6) (w 0x12c02a87d10a76 0x10c00d87bd049e 0x7cc01c88808063 0xa4c330834d01e2)) (q (w 0x1a6438e866f083a 0x1f44489823903da 0x1d940cf847f0e4a 0x23cc33a868d0ee6) (w 0x1f3c3bc87270ee2 0x1e943a582eb01c6 0x1f1405f80e08097 0x1d2c601810b0096))) (q (q (w 0x1f24090823f1736 0x23cc33a86a10ef2 0x12e17a87cf0ee2 0x137c13e8377036d) (w 0x25342df82450eea 0x38c07a86190ab2 0x22a4392805b0e42 0x67c05e83250662)) (q (w 0x1f3c3bc87270f92 0x22943de80310096 0x1d2a02ac5ff0086 0x140a039c94d0216) (w 0x1f63de82730386 0x1fe088810d0765 0x88c0318045088d 0x1fc48183eb0b72))))) (q (q (q (q (w 0x1e9434f807300fa 0x1f2400d812100aa 0x1ef4018804b0f9e 0x1d2a02ac043114a) (w 0x1f617d842b0466 0xfc3038b810755 0x4d427282450a8a 0x19bc32086690d92)) (q (w 0x25343a5875b1806 0x253c3bc87270d42 0x67c17a86750ca2 0x10a43948a5a80ff) (w 0xa4c4378b9d0a1e 0x27e2047c227069a 0x4641cd80bb15aa 0x180c3ba40a9893a))) (q (q (w 0xd3426f8293048a 0x1de439388eb1432 0x2eca057c7d10f9e 0x140c05781490176) (w 0x2a60cf80a901c6 0x128454586bb1205 0x8cc047880d0152 0xcc4084831300fe)) (q (w 0x1f2c65e847f0242 0x1d943e8807d0faa 0x1f243e784f10096 0x1de439387730e72) (w 0x89c55c890280ff 0x1e9434f84b5158a 0x1f43ea87cb00fe 0x1f2427880550fa2)))) (q (q (q (w 0x1c9c3b987650e72 0xc402587cf0ef2 0x6c02188a50f7a 0x23645ae834c80ab) (w 0x1f041cd82930a1e 0x150c3ba85f109be 0x15642df82450a12 0x16c59d861b0c32)) (q (w 0x48419283311152 0x1c9c3b98757033e 0x1c4203fc5ff0ef2 0x240c1ab845f07d6) (w 0x133c17582650736 0x4a449684a900e6 0x67c3d28ccd165a 0x1bc433a868d0f92))) (q (q (w 0x1de439386f90ee2 0x2572039c7c505ea 0x21ba047c7d505f6 0x296c1a6850f0526) (w 0x20c02e40a9844e 0x32f418980a90ef6 0x2ffc1f5808f0f96 0x1cc03f87d115c6)) (q (w 0x1f3c02580550f8a 0x1ef400d84f10242 0x1dcc3b287390f92 0x1de439386750d1a) (w 0x12e0218031114a 0x49202ac03301c9 0x1564530872108ee 0x15401b84df048a)))))))) (q (q (q (q (q (q (q (w 0x1c9c3e487bd159e 0x197a02ac0430ef2 0x294c139818b0a1e 0x137c0c187391736) (w 0xc943bc8727048a 0x1763de87730442 0x53c15080c3050d 0x1c543358649026a)) (q (w 0x174272807d0e26 0x137c0c1808700f6 0x8844a78245013a 0xc9419880550fa2) (w 0x1f240cf84f10242 0x1dcc3b287390f7a 0x1c9c33a86510d42 0xbd401888a50ef2))) (q (q (w 0x15600d804b0086 0x1dc447980bf0ef1 0x16c1758b2c80bb 0x9142ac8b871706) (w 0x2b3c02e803709be 0x1c9c3de87c9033e 0x10c01888a50ef2 0xde02a87c50096)) (q (w 0xd6c1648afd0f21 0xfac0f983e1069a 0x62c2878371147a 0xe6c0c1808702d2) (w 0x150c17584df0f82 0x88430782450a12 0x1f1401b87d115c6 0x1bc4393804b00aa)))) (q (q (q (w 0x1dc43bc87390eca 0xc43e4819f0ee6 0xbd409083250f7a 0x6e452801b0086) (w 0x474271823f1505 0x244c272403189e2 0x22440a186e103da 0x2f2c38980310ab6)) (q (w 0x146c28e876511e6 0x110c3b987710e56 0x13c43e0876b1062 0xc63e787d10f96) (w 0xde26f8c7b09d1 0x6e192801b0f75 0x9e45a3862d0f95 0x10e00d87cf0f8e))) (q (q (w 0x54c1778c850285 0xb6416f825b02b6 0x41435481e10eb2 0x85c3d286b90396) (w 0xb5c3e288950d5e 0x8fc2b887bf0162 0xebc20b88948097 0x2a1435c80e3042e)) (q (w 0x6540258a2f0ee6 0x8b444f85510736 0x1f1c3e787bd09da 0x9e400d8b470f7e) (w 0x1ae2025c0430ae2 0x170a02ac2170ee6 0x2c6c44a831d149e 0x11437785710f7e))))) (q (q (q (q (w 0x12c3b986b9042e 0x6c3df87cf0086 0xbcc17b89f28097 0x6c3df87bd0fa2) (w 0x1efc1ce87bc80b7 0x2f94533405d8036 0x2c6c44a84070742 0x6c3df800b00ba)) (q (w 0x145c1e3873280bb 0x21bc31581c50b92 0xbcc10e84c717fe 0x14ec02e87c515c6) (w 0x1f445a387c70f9e 0x6c3e587bf0f7a 0x134c400859880bb 0x1dd421f812707d6))) (q (q (w 0x7cc6398b8d0a1e 0x8743ab86f305ea 0x1f043b9878313e6 0xbcc02d87cb00ba) (w 0x1efc5a3804b0fa2 0x9e43de87cf0f8e 0x1344317404b8036 0x12841f5890280b7)) (q (w 0x16fc28789391132 0xf9a02ec77510de 0xbcc4f94073970a 0xc040fa821c80ff) (w 0x21e21a8a788107 0x257a047c01b0f7d 0x1ef45d7809d952e 0x2c9a054c6750d42)))) (q (q (q (w 0xfac1e284f302d6 0x15b426d8b590b16 0x19243a787350ba2 0x232441c82ef0ce2) (w 0x8fc3e387cb0b26 0x2a414d82950f7a 0x17b429d8a8f0f86 0x1d24355808f0bfe)) (q (w 0x1ce4381801b14fe 0x12c3c186f30ee6 0xbac49d8a688153 0xa7410640af93e6) (w 0x23c05480af0177 0x29a2054c2c50096 0x333a057c4a105d6 0x6c05480bf952e))) (q (q (w 0x31c1be40a98096 0x30e0ab82891756 0x6c09e40dd85a2 0x2a4072c27901c3) (w 0x21dc01d85328153 0x302a074c7e910a6 0x3a411f82ef0186 0x216410282b504c6)) (q (w 0x1a343b986b903fe 0x1dc447986750d42 0xa4c53b87188187 0x12cc42c82b505d6) (w 0xa4c2e98a6881d3 0x3ae42c82b505d6 0x6fc0d3809f0d05 0xa0c143803b0022)))))) (q (q (q (q (q (w 0x55c42988770eb2 0xbb40a78c0a81eb 0x1fa411f82ef0eb2 0x3fe0ff85bd01ea) (w 0x2a5c14984710261 0x16f2080c2f514be 0x18e2085c1ff01ea 0x214c5d582890022)) (q (w 0x65c605864102ae 0xa6c14a80b505b2 0xbd40ff80ff066a 0x17e43e840ff847e) (w 0x1f42087c08f021b 0x23c088c7cb108e 0x1e8c23987c28227 0x17b442388410186))) (q (q (w 0x4e2061c7730d72 0x1fd44c9862b032a 0x1f1420c87bf15c6 0x49611f87d105ea) (w 0x2eac06380b50c71 0x66a094cb7d0512 0x9ec3e384bf0d36 0x2a640be8295034a)) (q (w 0x137c3e882f3084e 0x1dcc35c853b1486 0x1dc438d86750ca2 0x4c605487d0825f) (w 0x4bc09886a50f95 0x1ef404780a90036 0x44c3de412f858a 0x2a6054812f0227)))) (q (q (q (w 0x12c097c01b017d 0x2c243e840a98152 0x11d43c841318152 0x127c21381f31372) (w 0x12c0548131011e 0xa6c06e41318f7a 0x20e44de887704c6 0x37633a86a10d1a)) (q (w 0x4c409e80531129 0x4c605482790036 0x241c17585e104cd 0x6542d982d9042a) (w 0x4d62b8892f1482 0x194409a810d0f7d 0x8fc276853b0cea 0x2a4025801b0f7a))) (q (q (w 0x18ac26987d2821b 0x15442ab85590736 0x1b943df87f5032a 0x105c2d287830fa2) (w 0x22543e08363047e 0x43417a87c70f7a 0x4c4054804b0036 0x43c3de410d89da)) (q (w 0x13b40868a2f0a76 0x1ef2087c1310152 0x434517810f024a 0x13b409880a90036) (w 0x43e54b804a821b 0x43c3e8849f0f21 0x2a4066808f0f7a 0x37a066c10d0096))))) (q (q (q (q (w 0x1c043e2410d80c6 0x3340868b0e821f 0x3c2054c04b0152 0x2d406280c70cc6) (w 0x19d432886c51036 0x6c05f80a8819b 0x161a025c0e50096 0x5a054c01b04f2)) (q (w 0x1d6417782ed02ee 0x19d435089f3137a 0xbbc05a4017847e 0x57433d863d0cda) (w 0x31428e85c5020e 0x1dd435586a1018e 0x29fc33a86c510de 0x209a083c23f0036))) (q (q (w 0x13c408341258716 0x1f3c43380a905ea 0x1efc3de87cb04f2 0x16a098c01b0096) (w 0x68a02dc217115a 0x1f3c433805d80ba 0x4c6098801b04f2 0x77c32280391509)) (q (w 0x1d6460188ff0286 0x31c06282ef05da 0x1b1417a821d0d42 0xad40ff823f0cea) (w 0x219c3e587bd0f7e 0x4d613c801b0f9e 0x1a8432884a50d6d 0x4c209cc2f30d86)))) (q (q (q (w 0x27843e84135826a 0x1dcc35c87cf042e 0x4ee04781350f7a 0x303a05cc0c70171) (w 0x3c408486131806 0x2e431f86450cc2 0x206c16c80b5032e 0x10742df826705d6)) (q (w 0x23cc2d780370b56 0x19d43b886a10ca2 0x8fc17a84f10a76 0x1ef409881c909be) (w 0x12c00d81350276 0x19d409c87d0806f 0x23c01b8b47026b 0x1ef4098801b04f2))) (q (q (w 0x1ef201bc04b049e 0x4f404784f1002e 0x2ec13c801b0096 0x5a098c08f006e) (w 0x162a09dc0bb09e2 0x9e409e415383fe 0x4c40978036827b 0x11f403c88e0806f)) (q (w 0x1a02098c5e1152e 0x175a0adc7d115c6 0x1ef20aec7730d72 0x53465341638222) (w 0x5ae2168afe82d3 0xde0258037049d 0x1c22025c16b06b1 0x1dc447988df1276))))))) (q (q (q (q (q (q (w 0x1ef411f80370f8e 0x1b843a18bea82d7 0x1f4448b818f0b8e 0x8143e388df045e) (w 0x1ae43e587bf0bfa 0x1de439387730e72 0x6c3de816b047e 0xfac57a4177806e)) (q (w 0x80c19c80cc82f3 0x171c3df87cb05e6 0x13842d58c7b0b82 0xbd411f877111e6) (w 0x1f44019870882fb 0x42463d87c502fa 0x1ef458f84e1047e 0x5dc17a87c90f8e))) (q (q (w 0xdc3b888f30036 0x19c41208b7a82ef 0x160c122417d921e 0x1ff41188b75178a) (w 0x62e13c87fb0ffe 0x55c5e283330eb1 0x1f8a0c6c23f0e96 0x19d4346801b0316)) (q (w 0x1de439387710e36 0x201a0c5c177006e 0x116448785af04c2 0x145406380c51512) (w 0x1fb41428157123a 0x1fa45e18b6f0fd6 0x1c6c33a868d04f2 0x5dc01b877111e6)))) (q (q (q (w 0xa7c085418f8316 0x1ae4410881901fe 0x1944350868d0ee6 0xdc3b888f30cea) (w 0x63c2ff818b02ee 0x1f1a07fc16b05ea 0xbd40c780ff031a 0x19d4350868d02d6)) (q (w 0x1f9207fc18b02ee 0xf441f5805f07c6 0x233c0f3835b0736 0x1fcc0ab891d1336) (w 0x1fa45e187eb0fda 0x19d434687730e72 0x1de439387710e36 0x3fc0c58177006e))) (q (q (w 0x2084061805682d7 0x1dcc35c82790036 0x3fc0c58177006e 0x634382405782d6) (w 0xbd2061c23f033e 0x4e417981570252 0x30c412881900ae 0x62c07f816b047e)) (q (w 0x1a34350865102ee 0x2d1a02bc0370cea 0x13c400b82790036 0x15c04787bd0276) (w 0x2d1c08387ca81ff 0x13c413c801b0f9e 0x1ef417a808f00ae 0x291c51f410781fe))))) (q (q (q (q (w 0x6c58f81071522 0xdc07f805709de 0x46c03688b48253 0x4c408f814b041e) (w 0x1d1409087c50066 0x2822019cccf163e 0x1104076883306a6 0xe8c4c880c512ea)) (q (w 0xcc20c873b173e 0x41c3e081610f96 0x15c277801b0f92 0x1dcc39c82f5011e) (w 0x1ef43c186fd0dca 0xdc3b888f301fe 0x11d450940338252 0xe9a02bc791078a))) (q (q (w 0x1f443de82f3006e 0x11fc351406d8066 0x171c1018339019a 0x2c7c08482f50ede) (w 0x1f2c11f87d105e6 0x1f24047806d0bda 0x1ef401980370036 0x6c1fa403381fe)) (q (w 0x1ae44208279041a 0x1f2c04780330ee6 0x112c05b843880db 0x2de25e84250232) (w 0xbbc062814f1219 0xe40a28a8905da 0x270c0cf8b9b0e96 0x8fc05c868d0f92)))) (q (q (q (w 0xbd401b86750d42 0x23c3de87cb03fe 0x2992019c06d0066 0x9e446680e704da) (w 0x2bc2036c033006e 0x1dcc14a83010e72 0x215c0ff82b510b2 0xc140dd85788173)) (q (w 0xada073c2eb0bfe 0x14ac08040ed87f2 0xb2c5598a69148e 0x2812080c4b301ff) (w 0x41e1e28961148e 0x281208cc7750b7e 0x4643e0876b0942 0x1f3c5a387750b7e))) (q (q (w 0x10c13c8b1f112a 0x46600d80370152 0x91422085811205 0x1b243a784e50b9e) (w 0xbb417786410ce2 0x31cc2de851d0eea 0x9e43df87cf168e 0x1c9c3b987570d72)) (q (w 0xe7c25b411b8ef2 0x47e0cf894b0a86 0x1a5444080c50bbd 0x47c2ae8583092a) (w 0x21bc3ba851b0882 0x1de439386750d1a 0xf453183aa823f 0x151428d836b0aba)))))) (q (q (q (q (q (w 0x1b5c27285f7048a 0x1bcc3ab86490e2a 0x22043bc87270f06 0x2a240aa814f03fe) (w 0xbb433a868d033e 0x1ae414f85bd05de 0x47c3b541298ee6 0x1ef408d8118823f)) (q (w 0x10c278801b0bfe 0x1f2c01b87c90066 0x1ac05781168233 0x1e94091805680d7) (w 0x1dcc35c84b3020e 0x6c3df806b0422 0xdc03684eb0f7a 0x15e3e581190066))) (q (q (w 0x15c58f80ff199d 0x13ac01984b30036 0x39401b811900da 0x200c03e87d480af) (w 0x10a4463406b900a 0x2254179850d0432 0x19d432887d10d46 0x1d5c3e485f50b7e)) (q (w 0x23c3e78bdd0ee6 0x15c00d80a90086 0x1f2c01b80330f7a 0x15c3de80430062) (w 0x1ac3ff40318152 0x2d3408f812880d7 0x2f7417a87cf03fe 0x10c278806b0256)))) (q (q (q (w 0x1ce43b287790e4e 0xdc3e480310ee6 0x6c01987bd00ae 0xe14243406d8152) (w 0x2f3c519803f0c8a 0x7e42818b4f047a 0x1fd463985f503ea 0x20a45a682f3129e)) (q (w 0x67c17a806d1056 0x19443ab8ac70de6 0x10c278806b17ba 0x1ce43b287790e4e) (w 0x1ef405487c90ee6 0xdc02b86750066 0x1f42018c0310036 0x16143f7404380ae))) (q (q (w 0x1f2c21385ed0372 0xc417989f3052a 0x1ef404780430066 0x6e411a80cc8087) (w 0x134c25388430672 0xbcc095855b04ea 0x1f243e887cb05ea 0x1ef402b80310bda)) (q (w 0x10c04780370066 0xce0aa82868063 0x2f74021c07f0fa1 0xce063803280af) (w 0x1ae01884570455 0x105c2878bbd0f25 0x22540228c731832 0x16bc207806b05ea))))) (q (q (q (q (w 0x8bc3e385bf09c2 0x1d5c13c8b470f92 0xc43b888f30ee6 0x23c00d87cf006e) (w 0x141a035c7bd047e 0x1d5c2778c730a1e 0x1a84445814d0ee6 0x8fc3e780370cea)) (q (w 0x1ae3de808f00d6 0x2d1c036c0230f9d 0x1f6047801b04f2 0x15bc3e3835b0365) (w 0x1ca40f787c50eaa 0x21bc287859d07d6 0x14c58087c10296 0x2c7c44a8045082e))) (q (q (w 0x1f2417a8b470f9e 0x18c01b827900fa 0x4f403580310036 0x8cc196406b8036) (w 0xbac2ac874b048a 0x176403ec6190c2a 0x1fe6168a4706b2 0x21da054ca6b0a45)) (q (w 0x9aa057c19903ea 0x141c0f5825f030a 0xe0c4de40e58a4a 0x29407840ff8fde) (w 0x41e1e08a72814b 0xc208bc0631301 0x41a035c06b021a 0x19d432884e10dce)))) (q (q (q (w 0x8fc3bc87270e36 0x41e14d877111e6 0x37431c83330169 0x11cc3e180c71756) (w 0x634144879b16fa 0x1944350868d02ae 0x37614e823f0cea 0x36601b806b01b1)) (q (w 0x16ba083c107103d 0x237c3808629014a 0x6f40a186650f8e 0x109c3fa8861016a) (w 0xa5414d810705e6 0x15fc3df85fd0086 0x8fc2f686750ca2 0x6c3de877111e6))) (q (q (w 0x36401b806b0062 0x26f417f8c1c8087 0x1c6c3b986b9067a 0xa6c61940a58ee2) (w 0x55c05780a5052a 0x1f8c5e187e90fe6 0xc42bf801b0fd6 0x1dc438d86750d1a)) (q (w 0x4e2052c03700d6 0x30c412881901ba 0x17b402180a50f7e 0x19d434686a101b2) (w 0x10e01b806b0036 0x21845e3866501e1 0xd8c17980cd035e 0x1f043df841d012a))))))))) (q (q (q (q (q (q (q (w 0x14c37085ab0b5e 0x225427086df0212 0x6c3e887c7163e 0x10c3e482f50062) (w 0x1de4393877111e6 0x1ef411f803700d6 0x10c06187be8087 0x19d434686a10f7a)) (q (w 0xdc3e4806b0036 0xbfc0fc8a208087 0xcf44de8283050e 0x19d435087730d72) (w 0xd6c5558a02812b 0x15a052c9190dda 0x127c106405780d6 0x1ac04780570fa2))) (q (q (w 0x134c31540b58f7a 0x172410581270ac6 0x1f040bf87750b96 0x14c03d8c730d6e) (w 0x1f443e387cf168e 0x1ae42bf8279112a 0x1f2417a87730eae 0x2d401b806b0062)) (q (w 0x30e3de801b011e 0x2d2c1438011136d 0x55c2448503047a 0xbcc5a687f5129e) (w 0x9e43e887c7168e 0x67c33a86510d42 0x1ac00d87bd0186 0x30e04780370f92)))) (q (q (q (w 0x15942ed8a8d0af5 0x75c2bd40cd912a 0xfac0b9859b00be 0x3343e287550746) (w 0x1f1c02984170f82 0xbd409084eb112a 0x10c018801b0f92 0x30c05a803700d6)) (q (w 0xa1c2ef87368087 0xce411e8b4b0072 0x253c0ab84890a06 0x1ec1798b4d0fea) (w 0x1a8444a87d10f8e 0x10c0cf86750ca2 0x6c3e4808f0f7a 0xe605a803700d6))) (q (q (w 0x1ef2021c5651605 0x1db2029c08f00ae 0x17d42e5820b0376 0x4cc639850f02fe) (w 0x7cc3b987570afe 0x2d1c3e787d111a2 0x1dcc35c801b04f2 0x14c01b806b0062)) (q (w 0x5fc3a34057811e 0x2d6151814f10de 0x28cc36e83850f41 0x194a061c1f5169e) (w 0xd440d440cd940e 0x8d40fa887d0c92 0x173a06cc74b043a 0x1c8c3a9851f06a2))))) (q (q (q (q (w 0x36417782ed0c92 0x1d5c63985f5016a 0x3660cf829f0ee6 0x139401f80330719) (w 0x7e428186490e2a 0x2d34179894f03ea 0x1ef40cf813501b2 0xe4278857f053e)) (q (w 0xc433a86510d42 0x23c02b82f500d6 0x1f3c02980370f92 0x225416081d88067) (w 0xc407f808e807f 0x3152029c0330072 0x158441c878107fe 0x9ac0f984170fde))) (q (q (w 0x1fcc02982930536 0xcc018808f00d6 0x7a413540578072 0x13c402b80170526) (w 0xdc2778947011e 0x5e01980390062 0x2f413782c11129 0xdc00d84ef002e)) (q (w 0x5e01880330072 0x2fa455e85d506b1 0x1ac01b80530526 0x5c01880390066) (w 0xdc05e803e806f 0x1ac13c801b002e 0x38401980310072 0xc61ee801784f2)))) (q (q (q (w 0x1efc3de86a50fa1 0x1eea019c01b0f96 0x22c01a4037802e 0x1dcc39c86e88073) (w 0x1f1c4238859056a 0x1f2c3e787bd0f7e 0xfe29d80310036 0xfc01cc0390f9d)) (q (w 0x10f4048403f806e 0x33c47c86d10052 0x11c42f85cd0056 0x534440855d00be) (w 0x1ce434681530c92 0xbbc5cc82ad0e8e 0x19d4288856705da 0x216415a819f0ee6))) (q (q (w 0x1f243df87c703fe 0x6c3e587cf0f7a 0xe401b803f0062 0x1cc5714029806e) (w 0x1fbc26b80f907d6 0xa43c188ab0f9e 0x13b41618616807f 0x20e40e4857105d6)) (q (w 0x1ddc0fe87d10526 0x1bc00f877b1202 0x1efc3de803f003a 0xc401a87730d72) (w 0x5c3dd87cf0052 0x2ea42a1401d8036 0x1fbc1f589cb0736 0xd453f8727124e)))))) (q (q (q (q (q (w 0x5c3dd87cf0052 0xc400e87c9033e 0x34a00fc01b0f7a 0x7400f805f00de) (w 0x1f3c33a868d006a 0x6c01880170f76 0x7401c87ba803b 0xf1c31b401d802e)) (q (w 0x16ac2f7815312ae 0xb4438a873509c6 0x1a344798bd70c92 0xbbc15686b90e72) (w 0x1dcc33a877105da 0x7e0ff8859056a 0x1f4457182f30c49 0xa61278b0909ee))) (q (q (w 0x6d43d285a91271 0x106437b84cb0942 0x15c405384df010a 0xa43e183cb0392) (w 0x14ec127801f0f96 0x5c01884f10f76 0x743e787bd0f7e 0x128402440298036)) (q (w 0xbcc38086250f8a 0x1efc12780290fa2 0x6c00e87cf0f7a 0x149c0818ae28073) (w 0x1f4458b82f30c4a 0x7c3e580290072 0x13c4018853b049e 0x1efc3de87cf003a)))) (q (q (q (w 0x7e00d80170f76 0xad434682ed09fd 0xa60ff867510b2 0x1f240cf84f10f96) (w 0x9dc1cd84dc8073 0xfe0cf8375117e 0xd6c1b7813f08b5 0x13bc0c882770f8a)) (q (w 0x1e0c37984f10796 0x1de439386750d1a 0x13fc41c40478f92 0xaa42f8838710fa) (w 0x11c03e80230b7e 0x1d5c2bf819f09e2 0x1c9c33a868d0ee6 0x1f2441683eb0ef2))) (q (q (w 0xd5400080f0808f 0x28c324865d0cca 0x140c0fa81f9169e 0x1fd4453862914ba) (w 0x1f4417984270a6e 0xfac01f87c3008e 0x1ae434687270942 0x158441686f31156)) (q (w 0x1e0c3b986750ef2 0x7c01c87c9033e 0x5c01887bd0f7e 0x600d87cf003a) (w 0x146c3e2816f0d29 0x255c308843d0792 0x101443886971206 0x1bcc0ff83cb07d6))))) (q (q (q (q (w 0x7e3b987390f06 0x196c0f1819d0009 0x641f380c900be 0x1f145cf8a9d06b6) (w 0x2c54006809b024a 0x22c44a80db003e 0x1f3c2788ccf163e 0x7412782f50f7a)) (q (w 0x1e0c37987bf03fe 0x401886750d1a 0x7e00d80170f76 0x6c58f80450451) (w 0xbcc26684f48073 0xe43e88ae31226 0x101c0b285a10f8a 0x1eec6678b1f112a))) (q (q (w 0xbd43df87bd002e 0x1f2c00e824f0002 0x255a00fc01b003e 0xbc287809707d6) (w 0xfe29c8507198a 0x19544ab851b0ce5 0xe6403483eb087a 0xe6c01e83c307ca)) (q (w 0xfc26f89f9048a 0xf2c667889500f6 0x1de439381210f9e 0x4c02f814d03fe) (w 0x1efc0cf87cb1512 0x7fc4e386750d1a 0x1efc3de801d0f96 0x7c3e486750d1a)))) (q (q (q (w 0x5c3dd80010062 0xd6c13b40138036 0x293a01fc4ef153a 0x1f1401f807f1602) (w 0x1bcc17a80450196 0x1c9c33a868d0f06 0x101c58f87c90ef2 0xfc3e24047912a)) (q (w 0xbd43df87bd009a 0x19d434687830de6 0x1eec018801f0f92 0x444a8407002e) (w 0x6c3e7801d0026 0x346128086807f 0x7e4468404d8016 0x9842b18889055a))) (q (q (w 0x1f1457184c70c56 0x38c051803f009a 0xbcc3fa85030466 0x2c7c04580470fa2) (w 0x1efc3e7801d199e 0x1dcc35c87bd033e 0x4018801f0f92 0x4c00d80170f76)) (q (w 0xbbc16a842e8003 0x21644ba809b05da 0x1f1c3e2800d03fe 0x73437c839b0f96) (w 0x2a3c3e1892314fe 0x401b80270036 0x1ef401884ed04aa 0x11ac0744013811e))))))) (q (q (q (q (q (q (w 0x401880eb0b2e 0x7e2a38aca803b 0x23c009801d0f95 0x23c08880308027) (w 0x1da009c0130f7a 0x12449e8aa70bca 0x1e4200ec00b0762 0xb446058a970556)) (q (w 0xbb417787490052 0x5c00d885914fe 0x17fc278853b0bda 0x1ef43e580310002) (w 0xc40898013011e 0x12c4e2854e807f 0x13a44ea8a9113ae 0xdc0138013007e))) (q (q (w 0x2a5c00040138002 0x4e00d8013199e 0xbc42ac8c770f49 0x1c9c17587bd16b6) (w 0x4c00d8a7f10b2 0x58c04787cb0062 0x90a01fc031011e 0xbbc0a887490752)) (q (w 0x1d1c53f89f904c6 0x7fc0cf89bd1072 0x1f1c46f87c50f92 0x17fc04787bd0f96) (w 0x4c00085ed0036 0xca023c03f0062 0x3a2019c047007e 0x27a4128800d0016)))) (q (q (q (w 0x1f2c42387d1119a 0x13ac01987bd0f7e 0x401b80270036 0x2272019c0310026) (w 0x2c0068251086a 0x25b4500403f804e 0x52c52f81d50a02 0x16dc44e89db0516)) (q (w 0x11e2598b21007e 0x1f2c3e4819f0051 0xcc27887bd0f7e 0xc400980170036) (w 0x4e00d8001017e 0x43f783eb0491 0x1dc547863a8053 0x1e1a019c027080e))) (q (q (w 0xe6c427881f1202 0xce0cf84070066 0x251c282828d0119 0x12629280b109de) (w 0x64c61f8c090c3d 0x13bc4ea814b0aee 0x1244fd896b1612 0x4a024c5251546)) (q (w 0x27a41ac404b9612 0xfc4fd804b09d6 0xfe0098001006e 0x2c0a021c4eb0085) (w 0x94421a8c3b0baa 0x9c005800d0682 0x27ec22282bc804f 0x2a3c292804714be))))) (q (q (q (q (w 0x9545874047804e 0xc400984ed0392 0x12c01f80808097 0x1f44019844e8097) (w 0x1dcc35c800b1482 0x2cbc2ac802912ca 0x1efc0008013006e 0x1f240cf87c70036)) (q (w 0xa63de80310096 0xfc3e88043021d 0x4009804b0052 0xce0ae87d08053) (w 0x56a01fc7bf0092 0xfc1278027008e 0x6c3de87bf0052 0x4e00980370002))) (q (q (w 0x2013c2f3055d 0x1d1a000c013025e 0x5a41eb4013829a 0x4162402983ca) (w 0x16e45118030806f 0xfe00d80010f7e 0x1d1c08a86b508c9 0x142c282814d09be)) (q (w 0x19c044845b06b6 0xf24287802900ca 0xc40ff86c112ae 0x1ce446186e30de6) (w 0x188c3c183f31206 0x1ef429d824f0ee6 0x16e43e0801b0f7e 0xa601b82f50002)))) (q (q (q (w 0x2f5c15482ed0439 0x67c4ab855f0a3a 0x230c01881ff0d82 0xa43e486230e7e) (w 0x1ef43e780170b72 0x400d87c10f7e 0xa63e5803f09e2 0xa6014812f006d)) (q (w 0xac148807504b1 0x484004816d019e 0x25ca004c0170f76 0x109c52e82f31836) (w 0xb44248c52806f 0x293c04980990296 0xd401580cf00ea 0x5c3dd87cf0052))) (q (q (w 0x149c52a8a948057 0x286c277814b0562 0x1eec0b28001028e 0x6c0148031002e) (w 0x26d401b87d11566 0x1dcc45586b90eca 0x1ef43e78031158e 0x59400087c10f7e)) (q (w 0x5c00d87bb0056 0x9c3e8402d8052 0x6c3df87bd002e 0x26f412d84fe804f) (w 0x1fc0f98a4f1072 0x29fc31187271186 0x6c3df8029002e 0x1ef408e819f09e2)))))) (q (q (q (q (q (w 0x4744fe819f004e 0x1eec01587bd005a 0x115c4de4027802e 0x9c015cb990f9e) (w 0x9e00d87bf0052 0xa401381370055 0x1f02013c01b0f7e 0x9c000877b0312)) (q (w 0x26d42578560804f 0xaa415681f50c92 0x2b1c4f988391156 0x1ef43df82f10f9e) (w 0x1e94000801b0f82 0x2152013c031004e 0x78c0b983370082 0x196c002819d00ca))) (q (q (w 0x1a345c680a10192 0x2b1c33a88b70de6 0x3c17a80170036 0x5c3dd87cf006a) (w 0x43e087bf0f7a 0x6c3e38031004e 0x6c0138ccf01b6 0x13bc0f98388800b)) (q (w 0x21bc02e833b0a1e 0x1ae401487bf0002 0xae00d87cf0ee6 0x13bc0cf801306f5) (w 0x4e05e80010f92 0x26bc10d84df0d95 0x2b8c2b585590376 0x244c3b3834f0c16)))) (q (q (q (w 0x4c29d80390fa2 0xce415482ad0012 0x1f3c2bf802b0526 0x1dcc3b287bf0f7a) (w 0x2c7c05e86750ca2 0x6c3dd889502ca 0x141a004c029002e 0x143c277801302da)) (q (w 0xcdc19a886f00ba 0x1efc3de80290012 0x6c3e780170f76 0x7d40fc88888013) (w 0x140c0a082610146 0x5ec3a340138e96 0xbbc176833717ae 0x1a343ba886f0026))) (q (q (w 0x1912009c19f0cea 0x194033867d0146 0x220c0af874b0a06 0x4c19c8335055a) (w 0x5c004811d033e 0x13c43df87bd0f9e 0x6c3e086750d1a 0x1401880270002)) (q (w 0x1600d8027199e 0xe7c3a5825d1499 0x15045da85450dce 0x1f2446f8b5b033e) (w 0x17fc06f81c90376 0x1ef42f680290afe 0x1c9c3e387c10f7e 0x188c431801b14fe))))) (q (q (q (q (w 0x12004c4ed0002 0xa9c1064013951e 0x109c54c81f503f2 0x1efc3de80090fa2) (w 0x6c3b987030d72 0x43e080050062 0x124c49e83568013 0x14bc10f84a10812)) (q (w 0x5240ea857714de 0x14014800101be 0x2ac3e840178f7a 0x13243bd8009002e) (w 0x27443e387c10062 0x6c53f86f90f86 0x400986230dc6 0x37c53781928003))) (q (q (w 0xa401980290013 0x1efc3de80050002 0x2a5c00240018036 0x600d8001199e) (w 0x2002c2a90a69 0xc8c0004013859e 0x200dc7bf002f 0xc3400040278e2e)) (q (w 0xae18580008053 0x2016c8870001 0xb94000403181f6 0xd617480008067) (w 0x91a01bc3110001 0xca400040398026 0x1061738000807f 0x2021c2e10001)))) (q (q (q (w 0x94c000404785c6 0x12e50b80008093 0x2f32026c83b0001 0x92c00040538026) (w 0x1a6009830480af 0x2035c01301dd 0x3cc00040739172 0x1de0d8800080eb)) (q (w 0x190a03ecb730001 0x6ac000407f8026 0x21651380008103 0x2043c013057d) (w 0x4c528400184ae 0x22e00980e68113 0x29a2009c0130129 0x1eea019c0330922))) (q (q (w 0x2bdc1f3408d97ea 0x1e92047c4e11406 0x219c3df87d10606 0xcc2db40918f9e) (w 0x1f6c3ef4033919a 0x25e2f58770812b 0x6543df81ff0655 0x1eec01386231186)) (q (w 0x42a04cc7cb002e 0x1efc3e387cf10ce 0x1dc435c88c30c96 0x1eec01387730c46) (w 0x147 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,60150102410084754279964678472482504744),(2,307045703770550168085833588783),(3,8634116677870652866695),(4,139104932995303),(5,14698537099),(9,2535583470432526721493883951562784),(11,193),(13,64),(14,76473229100791863127883823),(15,71637525817834145318568143),(16,71032915266509249379713071),(17,1139477230540750880),(18,114363102060679),(19,46),(20,16980091061),(21,12685058205),(22,98415552807026),(24,14698127515),(25,9335174021863760420978),(26,103366039781530),(27,16980091037),(28,1378164161628233746),(31,183),(32,1466539),(33,1548467),(34,139104395960353),(35,1548459),(36,12013690994),(37,136904365744242),(38,120960977617053),(39,517972787999858726),(41,91284894117780385517895718),(42,76473450479681260552118304),(43,139103388999794),(44,596753294007457792766359249038),(45,5132046388158102042500213548441632),(46,1085496710933667896),(49,139104395567159),(52,4575067278447493840924),(53,126115634181390342),(54,1139547049529114656),(56,36574175471421784959795225),(57,10537361542),(58,105563519238177),(59,129207784521867),(60,139103053217825),(62,139103993348269),(63,4206091864026900660242),(64,132506923581613),(65,562985691307696173),(66,139104597278877),(67,1342132619454013450),(68,4206132396423546994706),(69,626471413208889942710598041628),(70,864791192133828640),(71,59488064575352934304170806822050816103),(72,96723363845181756509749280),(73,1712160),(74,113648177709826068980367414),(75,1035858704312188975),(76,131956831862955),(78,136895036579863),(81,74961887183172106957234282),(82,7261726632733512506316498951528486),(84,36271907132028932963270696),(87,91277847448042775972798509),(89,12766200854575686836250),(90,544965794636054569),(91,5131991912145547659635698408038515),(92,309519165960705304820040720416),(93,136893560201271),(94,1761313),(95,16711680033),(97,3813582616319374351706124824762384176768229423),(102,309518863618569940569451634728),(104,1139528917520367730),(106,109411771653782901061181479),(114,9187564043226314096687),(118,2535600816102105130680435150815272),(122,51513710409124042249651836107134205999),(123,138548934737952),(126,138553095487520),(128,5132066193685987076253955433881633),(130,3383607),(133,435612943369210359391100203294945976967215),(139,139104395132983),(142,15503081578),(150,292764765258981393),(169,13577312604388730609711),(172,846849518568709254457546358856),(179,1040430481513177223),(184,307043890308155370335036063782),(185,463918595677175822),(188,113808983597131),(190,33798608172834084827045338062267115496124772057094),(193,623997044324487282064853745711),(195,117659959230487),(209,138546586214456),(214,35737819283481),(215,517972787932479526),(231,8523413684433464639535),(248,16711868440),(258,11806425149669825126432),(260,1657386792527601681),(262,2039832),(267,792358098593123057195991621664),(270,35738154893360),(277,544971292731113504),(295,15772475506),(311,9187564043226314358990),(312,139102986346675),(314,563012083009683516),(319,2398324453952643661847),(320,106390084167907758718402566),(327,8671010166567827783815),(338,72544035498868365467181078),(339,7139717689373892605146036376436761),(341,292759817054060569),(346,508942495779250208),(348,1121523862712033394),(349,4169319980766807318560),(354,16107814944),(361,2039894),(378,704545),(385,11806479192865420607517),(400,1116998272919207993),(414,1441187618913452064),(415,1441187618913386528),(434,12619077196526933065735),(441,14361968662),(446,6125438744705404038538038238920710),(447,2535581007247903412781444795285510),(457,1121528813937164464),(471,9335137998014543954074),(475,1053962173397303378),(490,1504246261309063182),(492,9335174026812032729202),(502,1135026960650346603),(505,4464621016031213133857),(506,9150666030035836985376),(538,120410684416114),(539,128657022083227),(541,995413179554685074),(552,75264524642080826546430097),(558,188022327492630),(560,1540278906820018198),(564,9150580474289180573846),(580,463901001343385614),(581,1558296054712582170),(585,9187564045424129376432),(587,517972787932028935),(597,826971452515142071626267508750),(601,139104933027954),(604,117657945710647),(610,7261870192064704909931283600498710),(628,129208120270962),(630,15436898419),(631,15705333875),(656,36271648864101102147436584),(662,626472924144713527747822157938),(670,32342566095827116572925966),(690,1121520566727778418),(692,8671010155020405497970),(710,1657386792527724592),(715,9335110967620418527346),(728,134705409581170),(730,124808731189362),(731,1139547610090717298),(732,16107814993),(734,11806425149670160793647),(751,1751943688910684175),(755,108208010958545957809872934),(761,1693419988130267192),(762,206716307144760),(763,206716307046456),(775,1711436585126035516),(782,96723215973969593341706272),(785,424),(793,41875732783973988881666786822137716850),(794,11806425149670160719904),(800,213308745809960),(802,222652312666118),(805,3449143),(806,127007486189734),(826,432),(828,1396214294534086694),(831,164380478373928),(834,3383599),(838,3547439),(843,13577312604387119996975),(848,3547447),(856,1058470171944542378),(865,3547457),(866,30790016974870),(870,30790016876566),(879,111829881547431942942285874),(881,3481935),(882,3514703),(888,3449175),(889,3514711),(891,284758249333407423136013074464),(892,3416411),(894,3514715),(895,544999332760715296),(899,8080583716077746520086),(909,3449191),(910,68727597850680),(911,8892384605701469159569),(915,3416427),(916,132505379938449),(917,3481963),(927,3481969),(931,26391433527334),(932,3416435),(948,563013732679901276),(952,420),(953,413),(954,8121122872),(955,292764765259038737),(959,792356585258722879859044245536),(961,428),(966,9150620967646654177296),(967,1139543212648005808),(974,8855256894083166822423),(998,292766964819165209),(1027,63779392733266),(1031,9150666050926558773392),(1052,35738154827808),(1054,3449209),(1056,96718234826095207838384153),(1065,463901001410535438),(1068,508942496047685664),(1069,4464580496828504932390),(1073,3481959),(1074,16980254908),(1075,105565331071033),(1079,8121024568),(1083,11142297321521979711530),(1085,11806425149669892284448),(1086,277330306866150151540777033775),(1093,11437526296992653131814),(1094,213311497658440),(1097,76472712533408804746010766),(1098,12886081569),(1101,968390482009923719),(1102,1139547609016713330),(1109,3514721),(1120,16643653664),(1121,3481903),(1122,1697887849535553558),(1125,3416445),(1126,1139547610090455154),(1127,111225787599529898595065903),(1135,128650578813027),(1142,284758549830683712087677796358),(1145,3449203),(1146,168776242905094),(1153,8120926288),(1158,1918659564040838266886),(1159,32340684347767820887670790),(1160,1693419988063002680),(1161,138555109056627),(1163,131957099831405),(1164,132505379938511),(1166,13208332681418425950255),(1167,129207784136843),(1170,96718529974000387191210001),(1175,1139543212648317098),(1206,1810641),(1213,1914056233065988110),(1216,139104395559032),(1217,1540294300586926102),(1223,936862535234707471),(1226,9335174018562608398450),(1229,13356005721448725102666),(1246,35737886392352),(1256,126457662332999),(1257,36574175471409690399072288),(1262,1139534964968824946),(1266,139104932995253),(1268,15168348274),(1270,1085497266461343889),(1271,76473450479738995181224081),(1273,35738154893344),(1276,58830449360938),(1282,1139544862251368668),(1283,1842040971433844776),(1285,626472924144785604036578148466),(1298,113259361722383),(1302,1139534962686836850),(1311,9335174029561348980936),(1314,9335169523759611019379),(1319,132503232192657),(1324,1116998272918454304),(1327,1139547610493157490),(1330,9335174029561348718773),(1332,1139547609687883890),(1334,121510397804696),(1336,127008761258150),(1341,9335174026812368273522),(1342,131954280636463),(1343,3408064),(1344,1116998272918356000),(1348,11142342363015744405542),(1351,2040023),(1355,2039961),(1362,1121528812326559913),(1368,129758144053347),(1373,34760565381070958293868591),(1379,3506368),(1387,13651153627726985224245),(1389,11806997106822568337440),(1392,128657693171867),(1393,16913219677),(1394,1769976781601382472),(1398,13208413748962376736809),(1409,9298280541963685626063),(1411,13873068562588793446456),(1412,16980517099),(1420,1837662170402906144),(1423,12886179873),(1431,517973337956999210),(1437,1139527816330846322),(1443,136352328237113),(1444,9298240006267967209642),(1445,1747432393037717551),(1447,1819489987075645487),(1451,119861130453138),(1462,134155586650226),(1473,1139547610761625714),(1481,1085466478122467473),(1483,1121528814205984944),(1487,63228026216470),(1488,515037464498629473723766415502),(1500,563014282167058464),(1502,1085495067438088337),(1511,37783396502000237560561704),(1512,15772377295),(1517,1040445877024596103),(1534,1612416773058781222),(1535,68727597654096),(1537,11437526291494759424041),(1541,61479310120983581885907971940762877992),(1550,487304290122605574295806762269036482232358),(1560,2877773149089082458118),(1561,7261399777570449922909246547361830),(1565,134154512908402),(1568,9187577548526832779416),(1569,1121528812259319953),(1579,55616380669045303061651592),(1590,126447528566823),(1593,1693419987324641335),(1600,124259109585010),(1604,936862535504150543),(1607,108203104088588605979025455),(1639,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbac053c2330069 0x404d837c8157 0x14e33f80528163 0x21dc10280c9837e) (w 0x14ec3e387bb02ae 0x98c31188c30d72 0x6c0ff8859056a 0x2c2065c0270ee6)) (q (w 0x214c1028195092e 0x1eec3e4815710ee 0xbac13180cb0f8e 0x6c42c82b503fe) (w 0x1dcc31186b91186 0x1f40a540b1804e 0x70433f80868197 0x2c605887ca810f))) (q (q (w 0xdf40ca809b0001 0x33e64487c08137 0x34e11b82950505 0x401780ad18ad) (w 0x65414980cb006a 0x14ec3df8a890216 0x1dcc35c87cb09da 0x1dc432586231186)) (q (w 0x2c7c01b8ccf112a 0x63dd87c702ae 0x5c41b4851511d9 0x1f240d7804f0dbe) (w 0x2dc0ab87c50002 0x2c7c66787c7006e 0xbd405e81210bfe 0x29fc3a487cb0f76)))) (q (q (q (w 0x1a5c269860e8003 0xcd414d803b010e 0x7fc0698a8903ca 0x1f443df81570216) (w 0x1f2c3dd853b0f8e 0x1ce435c8a7f1196 0x192c31188c30ee6 0x263a017c0270ee2)) (q (w 0x7941ad89d107d6 0x6bc46781ff1336 0x1f443df88df02ae 0x401787c70f92) (w 0x188c39387391186 0xbd40138a7f0ee6 0x5c05887cb0f76 0x333c01b80b68003))) (q (q (w 0xbe05e8121163e 0x7cc3bf83af13dd 0x9c3b988390d72 0x291417587bf09da) (w 0x13e00080170ae2 0xbac41c80050679 0x27e42ac83c3148a 0x1dcc35c85ff165e)) (q (w 0x21e0ca80a6800b 0x55c002828305d6 0x1f244338a5911be 0x1efc3e387bb0f9e) (w 0x5c02787710c96 0x45c3dd4005804e 0x1600080050bda 0x13e14f87570be9))))) (q (q (q (q (w 0x12245de85df0f81 0x904053c035032a 0x17cc445850f0466 0xbfc3ab864b0c82) (w 0x7cc0fa877b05d6 0x27cc0ba87730ee2 0x52c0ab808d0eee 0x1f3c3e888670f7e)) (q (w 0x1401387c71226 0x5c27680010102 0xa6414140ad8f76 0xf448640b1846e) (w 0x2cbc4fc84970ac6 0xfac460403d8912 0x5442981f30b3a 0x143c120803d121e))) (q (q (w 0x2bb448e85ab0162 0x1f4446f8157191e 0x1f1c48987cf0f92 0x23cc325862310c6) (w 0x1eec00ac0270ee2 0xf60028001015a 0xf543e086b101f9 0x124c2ab83eb0736)) (q (w 0x214c24481f3032a 0xbac04d40ad8f8e 0x34c0fe833f0e8e 0x188c46187730d72) (w 0x1dec00d87710c96 0x124a04dc1751886 0x26c5128a4f0126 0x55c040814b0022)))) (q (q (q (w 0x1f1c3c186e5015a 0x13b40008005007a 0x1843bd4011804e 0xe4a030cc430136) (w 0xa4c0308a25149e 0x192c0568011050e 0x14c43c187710dca 0x2043e3814b02ae)) (q (w 0xf400284ed004e 0x66405440118002 0x186429848902fe 0x2ee424d840f100d) (w 0x3f407b853f0976 0x23c1f483eb0736 0x188c3958863014a 0x1f1c46f87d10f92))) (q (q (w 0x2744169408f80be 0xe1456b8061011e 0x55c647891d06b6 0x1f1c3e487d111be) (w 0x188c3b8886311e6 0x142bf80270022 0x1eec000803d0bda 0x15c40238a44800b)) (q (w 0x219c0d14011925e 0x13b43e780170022 0x4400b80be8023 0x243c38e81708023) (w 0x2bb44338287018a 0x192c31188630162 0x55c0d783690ee2 0xf9c2038894807b)))))) (q (q (q (q (q (w 0xf4069806100be 0x1f041ad80170f7e 0x323c55d81af070a 0x192c00887c911be) (w 0x55c311877110c6 0x1417a87bb0f8e 0x6000857f004e 0x2a22002c1491691)) (q (w 0x216443d829b0192 0x1efc0ab801183fe 0x96c00b87c70f96 0x230c3b986b90002) (w 0x1eec29d80270c46 0xa2405085ae808f 0x214c24b890f0482 0x5c3df81ff1512))) (q (q (w 0x237c0ab8c8f0a2a 0x96c3e387cb0f92 0x192c31188631186 0x11c3dd877111e6) (w 0x1d1a023c001004e 0x25ec311409382ae 0x28605d89bc8137 0xa743e680ab012d)) (q (w 0x2960138a970f22 0x27b4203854b07c9 0x3040f887c28153 0x177c1208289018a) (w 0x122402f80a90f82 0x2d2c3bd80a5032a 0x96c05081f303fa 0x192c0ab80470002)))) (q (q (q (w 0x1efc01387c70ee2 0x143c05340a1802e 0x2d2c11982410ef6 0x249401585f303e6) (w 0x2444898a811116 0x1efc05087cf168e 0x5c023800104b6 0x1dcc3ab86b902ae)) (q (w 0x9c3e387710c96 0x6540f980928057 0xac014892f0f1e 0x427680270f8e) (w 0x2ff45de402b808e 0xae01587ba8143 0x2964de829d03e1 0x274400b87c30f7e))) (q (q (w 0x1f240d7835b011e 0x9c3e3815710a6 0x23e023802b002a 0x1efc0fc81f51865) (w 0x17b4047801711be 0x15fc000825b002a 0xac3118863008e 0x5601387c702ae)) (q (w 0x8cc14189e5168d 0x24c0ca8017006a 0xa40ab87710c96 0x90400c890e811f) (w 0x6bc445828702e2 0x7e43e48981168e 0x23c00b89e50f7e 0x1f1c0ab80150bfe))))) (q (q (q (q (w 0x11c000825b0292 0x9c01587710c96 0x3d410e40158f76 0x230c32580bf168e) (w 0x1f1c3df86230ee2 0x5c29d87bb004e 0x2fc3e7402b802a 0x1f1c3e488df007a)) (q (w 0xac013801705ea 0x1f3a015c0150f76 0xa1c0c3805d152e 0x55c19c87710c96) (w 0x9c00b87c70f7e 0xac00a87bb017a 0x2bc01e8c1c808f 0x1f2446f87bf02ae))) (q (q (w 0x230c43180170f8e 0x9c01580470c46 0x1eec17a800104b6 0x12015c57f002a) (w 0xac00084ed0132 0x1e454b80a2800b 0xac01a82710f96 0x5c00080290a76)) (q (w 0x24a002c015000a 0x9c002819514fa 0x1f1c00b802b0f76 0x233c0bc87c0800b) (w 0x1f443df8abb1336 0x1ce43e587c911be 0x5c311872b0ee6 0x214c02f82f50056)))) (q (q (q (w 0x1eec01380050f8e 0xac00b8a7d002a 0x179c0514015804e 0x1f1c53281570f96) (w 0x218c00a8029002e 0x1eec01580050c46 0x13a000c0270002 0x2b8c24540058b82)) (q (w 0x155c358839b0f8a 0x56276800101c6 0x7f402f80a90ef5 0x654049848903e6) (w 0x563e38027002a 0xc43e18a8f0121 0x155c1cd83b902e6 0x448f8489032a))) (q (q (w 0x1f043b986b909da 0x1f1c56386fd002a 0xae00b87bf004e 0xa0201ec4c508c1) (w 0x274401e8047818a 0x191201ec7c10f8e 0x2d1c5a782830482 0xf43e18a8f1502)) (q (w 0x1f04015806500ce 0x218c32580d3002a 0x1dc437986fd1156 0x1efc0ab8ac70c46) (w 0x5c01387c70fa2 0xc0402940158f76 0x34c31a81ff040a 0x1f443df87cb02ae))))))) (q (q (q (q (q (q (w 0x1ae400b853b0f8e 0x192c31188c30ee6 0x1eec01380150ee2 0x20410b8980802b) (w 0x192c06980110f96 0x188c3b886b91186 0x5c3df853b0ee6 0x13b401387c702ae)) (q (w 0x243a00ac7bb002a 0x170457685ab0482 0x23cc56b848900c2 0x55c0d783850ee2) (w 0xae3118863191e 0x10dc1de804d01ed 0xf61f5805115c2 0xac4338019050d))) (q (q (w 0x23cc56b864b00c2 0x55c0d783850ee2 0xae3118863191e 0xf61f4803d07cd) (w 0x15140ee80a51501 0x1f044e883d10f86 0x15fc015805f007a 0x188c3e888df0e56)) (q (w 0x55c3e481af06b6 0x33a015c7bf0f8e 0x214c1cd83d107d6 0x1f2c0ff899b119e) (w 0xd6c00b87bf0056 0x237c3e88157035e 0x1ce400087c70f92 0x54311872b0ee6)))) (q (q (q (w 0x5c40d7402b804e 0x26f40c0817c807b 0x23cc24b81dd0456 0x6643b8871b191e) (w 0x1a840ab80d3007a 0x64322404d8cea 0xa7c44582870482 0x7940ff8b4f00c2)) (q (w 0x1a8434680d3009a 0xe1401e81a10cea 0x6bc3b8871b191e 0x1f2446f801b02ae) (w 0x9c01585ff0f8e 0x8a00ac7bb002a 0x260427780e5168e 0x5c3df802700c6))) (q (q (w 0x21041064019802a 0x1f2c00b87bf07ea 0x9c3b986b90032 0x1544c040198f76) (w 0x6400b87bf00c6 0x4413d8c0a8057 0x1ae434688f3037e 0x1dc404d829b052a)) (q (w 0x26f43b9867510b2 0x13c401381ff0456 0x5c3df853b0bfe 0xac3e580150032) (w 0x13601582c4807b 0x2e7a00ec28f0039 0x2a3c00887c304fe 0xfd414a86b90d1a))))) (q (q (q (q (w 0x1f144de87730cea 0xf402f804d003a 0x1efc01587cb03fe 0x6400b853b004e) (w 0x16aa008c7bb002a 0x79413d81951562 0x21642ac86030136 0x1a3405c81ff056a)) (q (w 0x6c3b888f30cea 0x13c401387d10f96 0xd200cc0150022 0x8cc5cb80310a92) (w 0x1b1417581f30f4a 0xa743e689bd0606 0x5c3df86750d86 0x260c3e2401d841a))) (q (q (w 0x1f0c3c186f3003a 0x1f0c137809d003b 0x443e88019151e 0x143df4019802a) (w 0x1600b87cf0ee6 0x6600887d10032 0x1f0c13780470039 0x22ac0338065151e)) (q (w 0x1f4401387c10f06 0x6416280150022 0x6600887d1000a 0x1f2c48b80b90035) (w 0x9c00dc01509e2 0x7600887d10032 0x74002c1830009 0x6401384ef002a)))) (q (q (q (w 0x2f4400cc0110fa2 0x1f3c5a386fe803b 0x2a3c00b8ae31226 0x1bda015c01d0022) (w 0x641e584f115c6 0x1f0c29d80150022 0x6600e87c50056 0x9c00887d10036)) (q (w 0x1f4400c84ef000a 0x1eec0088015004e 0x460148a64800b 0x7e41538a070679) (w 0x1ae43818b1903ea 0x661da8076802b 0x2c7a002c03f0009 0x6e002802f0062))) (q (q (w 0x1c72003c06f000d 0x1f4454b87cf168e 0x760028ccf0036 0x12aa014c0bf0009) (w 0x2444062888d0bbe 0x2d1c1b983f31206 0x1b943ab80290f9e 0x1f1420c87830ee6)) (q (w 0xbd405e87bb003a 0x9c3e587bf000a 0x7601f85b90f82 0x71c36a8ae50b19) (w 0x6c3e2806902b2 0x147428d87d104d2 0x16f438e85f51222 0x4ac3dd8b4718e6)))))) (q (q (q (q (q (w 0x1e0c37987bf03fe 0x1d5c39c86750d86 0x1f3c1e580270ee6 0xa401f800505ea) (w 0x6e3e584f1003a 0x3c61880c51305 0xc403a803b0f8a 0x1eec00088530126)) (q (w 0x1efc0ff8133163e 0x9c3e587830de6 0x6c3e3800505ea 0x601f801d0796) (w 0x16fc00dc0450109 0x7638e85f50fa2 0x1f3c00e803f10cd 0x333c3b98757152e))) (q (q (w 0x5c0028001163e 0x2c1a002c24f0003 0x274c3e7401d8b7e 0x4a014c7cb0f8e) (w 0x55c4de802b83ea 0x31044ca402f8fa2 0x1b201ec4b30a5a 0x1e443dd829d0012)) (q (w 0x11c15d87ca808f 0xa743e08ccf004e 0x11e3c887bf0f76 0x1f443b980150359) (w 0x1e4414e86cc802b 0x25c0fa8088809b 0x30415587cd035a 0x11c3e38157009a)))) (q (q (q (w 0x333c0138001002a 0x1efc3dd829d0f82 0x4a00ac03f0f22 0xa92023c30102ae) (w 0x872026c2b50f3a 0x151c1f04051819a 0xd6430a839106da 0x1f3c2fa85bf0986)) (q (w 0x14e00080d10b2e 0x78c30d805f1125 0xd40ca85490a9a 0x165c0138053006e) (w 0x745b640558002 0x401f80270042 0x1cc44d880e803b 0x34400e805300aa))) (q (q (w 0x401f80210f96 0x9200eca8f004e 0x186423480d712da 0x12401f85b10b6a) (w 0x1e340a940258002 0xb42ac889b0412 0x944ee80190aa2 0x1a1400e80430082)) (q (w 0x8435e883d0d72 0x2a3c30e86bf0e7e 0x43e581ff007e 0x2a3c19087bf004e) (w 0x2b6a00ec015007e 0xe543618a5f0526 0x111422e847b0dea 0x61c3e18027081e))))) (q (q (q (q (w 0x7a010c001007e 0x22740218b8310ca 0xfc53d83d90042 0x743df80150002) (w 0x29c40b381ce803f 0x320403e835906de 0xfc01384e9145a 0x1343e140218002)) (q (w 0x52c1bc8568804b 0x15c00c807d005a 0x6600084e90042 0x1efc00f83210049) (w 0x5400c803f004e 0x55c0384019803a 0x1f643ff87fb1006 0x31b4143401d8f2a))) (q (q (w 0x1af4082883d012a 0x740c3887b0d72 0x763e587c30642 0x15c43dd805b0f9d) (w 0x665848018803f 0xc843df8a8f00d9 0x28fa010c03f151e 0xb340c2864d14da)) (q (w 0x4400a803f007a 0x4600c80210002 0x1efc012c2b50f95 0xfc0088321004e) (w 0x281421d87068023 0x16dc0248b570066 0x61c3e184b3119a 0xfc008801909d6)))) (q (q (q (w 0x4400e80210002 0x4601f8021004e 0x12e43e740098012 0x84004801d8f76) (w 0x24645524009807e 0x12c4f4803d059a 0x840008015007e 0x6400484eb0022)) (q (w 0x24010801c8013 0x92004cccf007e 0x1efc3c887bb053a 0x18ca008c03f004e) (w 0x4b44de877b03e6 0x1efc3c887bb053a 0xfc0138011049e 0x1f32008c0090002))) (q (q (w 0x1f1c3e8829d008e 0x1eec00080270f22 0x2401f80110f7e 0x180c5e780d48023) (w 0x7d402787270026 0x2964155877314fe 0x4743e787d11502 0x9c27887910f76)) (q (w 0xfc00883210012 0x232009c7bf0002 0x1eec00080270056 0x1f3c3e88157002b) (w 0x1efc00987bb0f8e 0xfc01380110642 0x2600b8ccf0012 0x2d1c0144011952e)))))))) (q (q (q (q (q (w 0x4400280270f7e 0x1f1c00f802e8027 0x9c00087bf168e 0x1eec00280110026) (w 0x23142fb4005807e 0x15c4022861a8027 0x21dc01d8c308033 0x3141b1868d03ca)) (q (w 0x4c42d875f018e 0x7fc0ab851118e6 0x1efc12787c7168e 0x443e780190f96) (w 0x458f8027006e 0xbd43dd889500f6 0x20c03f4005800a 0x172c4458287013e))) (q (q (w 0x21bc3ba864b0a32 0x443e78b470ee2 0x1efc12787c702ae 0x9c3dd80050fa2) (w 0x2e4a002c03f0002 0xae4319813708a2 0x4e00480010a4a 0x6601b84bd14d1)) (q (w 0x1c9c02786030005 0x53c0ab81db03ea 0x23452c8a7f0ee6 0x1efc01387d1002a) (w 0x1f243e78b470f76 0x2d1c3e78023000a 0xe01f80110f7e 0xdc59d81011415)))) (q (q (q (w 0x2c7c05e80090032 0x4600280030002 0xb42df84351875 0x2c5ed8769001a) (w 0x233c1f585b909a6 0x225458f80130f96 0x1dcc39c87bf0002 0x143e480110fa2)) (q (w 0x2e01380030f76 0xbac19a86790069 0x2a24269819504ea 0x9c3b98739119e) (w 0x17c02c8ba0801b 0x1ca452787c10a7a 0x55c00687cb1606 0x13ac3e3804b0aca))) (q (q (w 0x48400480310016 0x22543e48001163e 0x1dc432587d10f7e 0x1eec00886231186) (w 0x14013800305ea 0x53c03a800c8013 0xff41808521000e 0x9d40a982690b72)) (q (w 0x1f2c48b83ed119e 0x225458f84f10026 0x1dcc39c87bf0bda 0x1dc432587c90fa2) (w 0x1401386231186 0x1eec008800915c6 0x3c1bf40078006 0x2a2407180750342))))) (q (q (q (q (w 0x1dc432587c9001a 0xc17a86231186 0x2e0138157000a 0x106c1b2806500d5) (w 0xedc05983a30a7a 0x2c7c08487c90f82 0x1dc43788a7f0df2 0x9c17a86230dc6)) (q (w 0x2b8c00187c5000a 0x28438f400d8022 0x2c3e58a4f001a 0x13ac3e3804b02ae) (w 0x1c6c00487c5000e 0x1efc00887d10ee2 0x1401388950002 0x22a003c0030f76))) (q (q (w 0x1f2c2de851d04d2 0x1ae43df8b1f0212 0x21bc3ba85bf0ee6 0x1f3c0028027168e) (w 0x16fc00d8003000e 0x1f3c5a38b1f0eea 0x3b2004c003000e 0x245c0ff88cf0a3a)) (q (w 0x1ce443787bf0f96 0x2d2005c7c90ee6 0xe1c0668c03010e 0x87417586051206) (w 0x9c23f80310186 0x1bc4325886f0002 0x1dd42e585c90ee2 0x68406388f4801b)))) (q (q (q (w 0x2d4143809f0072 0x4013814f1806 0x142007c7710c96 0x1f145ff838710fa) (w 0x21bc3df8b1f001a 0x172c007800b0afe 0x2d1c00487d10eea 0x9c3dd80070f9e)) (q (w 0xc17a80050f92 0xa1c04f807e8017 0x2c0ab80af1116 0x192c46185cb001e) (w 0x1f443b886230eea 0x1f3c3df8b470012 0xbd400087bb000e 0x1401380030f92))) (w 0x17007e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h102 h108 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4076,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1192,(R u48 Z2031 48),Z3194⟩,⟨Z363,Z1355,Z2281,Z3521⟩,⟨(R Z665 u79 79),Z1515,Z2623,Z3756⟩,⟨(R u18 Z985 18),Z1799,Z2871,Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,(R Z2089 u33 33),(R u63 Z3235 63)⟩,⟨(R u1 Z421 1),Z1402,Z2329,Z3579⟩,⟨Z777,Z1547,(R Z2671 u50 50),Z3794⟩,⟨Z1039,Z1860,Z2912,Z3938⟩⟩,⟨⟨(R u1 Z212 1),Z1251,(R u34 Z2134 34),Z3323⟩,⟨Z515,Z1433,(R (R Z2376 u102 102) u112 112),Z3618⟩,⟨(R u18 Z891 18),(R Z1631 u31 31),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u18 Z1083 18),(R u34 Z1910 34),Z2966,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z306,(R u18 Z1297 18),(R Z2196 u59 59),Z3445⟩,⟨Z612,(R u95 Z1474 95),Z2499,Z3680⟩,⟨Z950,Z1754,Z2761,Z3866⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z3004,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2056,(R Z3198 u61 61)⟩,⟨Z392,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3539⟩,⟨Z671,Z1530,(R Z2643 u119 119),Z3761⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),(R Z2880 u55 55),Z3913⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,Z1229,Z2096,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z441 65),Z1407,(R u48 Z2333 48),Z3589⟩,⟨(R u48 Z792 48),(R u127 (R u95 Z1592 95) 127),Z2680,Z3805⟩,⟨Z1053,Z1872,(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R u98 Z2151 98),Z3328⟩,⟨(R Z533 u15 15),Z1439,(R u63 (R u48 Z2388 48) 63),Z3633⟩,⟨(R u82 Z910 82),(R u95 Z1638 95),Z2733,Z3835⟩,⟨(R u82 Z1103 82),(R u34 Z1922 34),Z2977,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3471⟩,⟨Z628,(R Z1498 u125 125),Z2525,Z3704⟩,⟨Z961,Z1766,Z2773,Z3875⟩,⟨(R u95 Z1160 95),(R (R Z2010 u111 111) u119 119),(R Z3016 u114 114),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1212,Z2065,Z3220⟩,⟨Z401,(R Z1391 u123 123),Z2309,Z3550⟩,⟨Z687,Z1536,Z2652,Z3765⟩,⟨(R u82 Z1011 82),(R u108 (R u98 Z1836 98) 108),Z2898,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,Z1233,Z2103,(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),Z1415,(R u48 Z2343 48),Z3596⟩,⟨(R u48 Z796 48),Z1606,Z2691,Z3813⟩,⟨Z1069,Z1892,Z2947,Z3956⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u108 (R u98 Z2158 98) 108),Z3339⟩,⟨Z548,Z1452,(R u63 Z2399 63),Z3641⟩,⟨Z924,(R u34 Z1720 34),(R (R Z2748 u119 119) u125 125),Z3848⟩,⟨(R u82 Z1113 82),Z1971,(R Z2991 u50 50),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z336,(R u82 Z1323 82),(R u108 Z2258 108),Z3491⟩,⟨(R Z640 u15 15),Z1503,Z2594,Z3719⟩,⟨(R Z966 u81 81),Z1779,Z2781,Z3883⟩,⟨(R Z1178 u119 119),(R u48 Z2016 48),(R (R Z3092 u44 44) u59 59),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨Z405,Z1398,(R Z2324 u111 111),Z3572⟩,⟨Z720,Z1541,Z2656,Z3786⟩,⟨Z1027,(R u98 Z1841 98),(R Z2908 u119 119),Z3934⟩⟩,⟨⟨(R u1 Z205 1),Z1242,(R Z2114 u97 97),Z3317⟩,⟨Z489,Z1428,Z2361,Z3614⟩,⟨Z815,Z1623,(R Z2699 u114 114),Z3826⟩,⟨(R Z1074 u81 81),(R (R Z1900 u97 97) u102 102),(R (R Z2960 u123 123) u125 125),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z287,(R Z1286 u81 81),Z2185,Z3424⟩,⟨(R Z564 u79 79),(R (R Z1469 u31 31) u61 61),(R u48 Z2459 48),Z3661⟩,⟨Z936,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2753,Z3859⟩,⟨Z1129,(R Z1984 u55 55),Z2997,Z4035⟩⟩,⟨⟨(R Z352 u79 79),Z1341,(R (R u108 Z2270 108) u112 112),Z3498⟩,⟨Z653,Z1508,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u18 Z972 18),Z1791,(R (R Z2802 u102 102) u114 114),Z3896⟩,⟨Z1187,(R u48 Z2025 48),(R u108 Z3111 108),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4077,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1197,Z2043,Z3195⟩,⟨Z373,(R (R Z1363 u31 31) u59 59),Z2283,Z3524⟩,⟨(R Z667 u79 79),Z1516,Z2630,Z3758⟩,⟨(R u82 Z997 82),(R u34 Z1800 34),Z2872,Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,Z2091,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z423 1),Z1403,(R u48 Z2330 48),Z3582⟩,⟨Z789,(R u127 (R u95 Z1583 95) 127),(R Z2673 u50 50),Z3800⟩,⟨Z1043,Z1866,Z2920,Z3939⟩⟩,⟨⟨(R u1 Z213 1),Z1254,(R u34 Z2135 34),Z3324⟩,⟨Z522,Z1436,(R (R Z2377 u102 102) u112 112),Z3619⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u95 Z1634 95),(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u18 Z1087 18),(R u34 Z1911 34),Z2968,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z310,(R u18 Z1299 18),(R u108 Z2198 108),Z3446⟩,⟨Z618,(R u95 Z1475 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨Z951,Z1763,Z2762,Z3868⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),Z3010,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1205,(R (R Z2059 u102 102) u112 112),(R Z3199 u61 61)⟩,⟨Z395,(R u95 Z1368 95),(R Z2300 u61 61),Z3540⟩,⟨Z674,Z1532,(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z1827 98) 108),(R Z2881 u55 55),Z3914⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,Z1230,Z2097,(R u63 Z3268 63)⟩,⟨(R u65 Z443 65),Z1411,Z2339,Z3591⟩,⟨(R u48 Z793 48),(R u127 (R u95 Z1594 95) 127),Z2681,Z3806⟩,⟨Z1058,(R Z1874 u33 33),(R (R Z2934 u59 59) u61 61),Z3946⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R u98 Z2152 98),Z3333⟩,⟨Z541,Z1440,(R u63 (R u48 Z2390 48) 63),Z3635⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u95 Z1640 95),Z2736,Z3837⟩,⟨(R u82 Z1107 82),Z1958,Z2978,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z330,(R u82 Z1316 82),(R u108 Z2252 108),Z3473⟩,⟨Z637,Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3706⟩,⟨Z962,(R Z1769 u33 33),(R Z2776 u50 50),Z3880⟩,⟨Z1161,Z2011,(R Z3017 u114 114),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1214,Z2067,Z3223⟩,⟨Z402,Z1394,Z2311,Z3553⟩,⟨Z705,Z1538,Z2653,Z3773⟩,⟨Z1021,(R u98 Z1837 98),Z2901,Z3923⟩⟩,⟨⟨Z186,Z1235,Z2106,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z452 65),Z1420,(R u48 Z2344 48),Z3601⟩,⟨(R u48 Z797 48),Z1617,Z2692,Z3816⟩,⟨(R Z1070 u81 81),Z1893,Z2948,Z3958⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u98 Z2160 98),Z3341⟩,⟨Z554,Z1453,(R u48 Z2450 48),Z3642⟩,⟨Z926,(R u34 Z1723 34),(R (R Z2750 u119 119) u125 125),Z3849⟩,⟨(R u82 Z1115 82),(R Z1979 u55 55),Z2992,Z4019⟩⟩,⟨⟨Z342,(R u82 Z1325 82),(R u108 Z2259 108),Z3493⟩,⟨Z650,Z1504,Z2597,Z3722⟩,⟨(R Z967 u81 81),Z1780,Z2783,Z3884⟩,⟨Z1182,Z2017,(R Z3093 u59 59),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,Z1399,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z721,Z1542,Z2664,Z3787⟩,⟨Z1032,Z1852,(R (R Z2909 u119 119) u128 128),Z3935⟩⟩,⟨⟨(R u1 Z206 1),Z1245,(R Z2115 u97 97),Z3318⟩,⟨Z497,Z1429,Z2362,Z3615⟩,⟨Z817,(R Z1628 u31 31),Z2700,Z3827⟩,⟨Z1076,(R (R Z1901 u97 97) u102 102),(R (R Z2961 u123 123) u125 125),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1288,(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R u48 (R Z2460 u44 44) 48),Z3665⟩,⟨Z937,Z1746,Z2755,Z3860⟩,⟨Z1130,Z1985,Z2998,Z4044⟩⟩,⟨⟨Z353,Z1343,(R (R u108 Z2271 108) u112 112),Z3500⟩,⟨Z654,Z1509,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u18 Z974 18),(R Z1794 u97 97),(R (R Z2804 u102 102) u114 114),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1189,(R u48 Z2026 48),(R u108 Z3113 108),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4078,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1200,Z2044,Z3196⟩,⟨Z387,(R (R Z1364 u31 31) u59 59),Z2285,Z3536⟩,⟨(R Z668 u79 79),Z1525,(R (R Z2641 u119 119) u123 123),Z3759⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),Z2875,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2093,(R u63 Z3265 63)⟩,⟨(R u1 Z424 1),Z1404,(R u48 Z2331 48),Z3585⟩,⟨(R u48 Z790 48),(R u127 (R u95 Z1586 95) 127),Z2678,Z3801⟩,⟨(R Z1046 u17 17),Z1867,Z2921,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1259 u17 17),(R u108 (R u98 Z2145 98) 108),Z3325⟩,⟨Z528,Z1437,(R (R Z2381 u102 102) u112 112),Z3620⟩,⟨(R u82 Z906 82),(R u95 Z1635 95),(R (R Z2726 u55 55) u61 61),Z3832⟩,⟨(R u18 Z1089 18),(R u34 Z1916 34),Z2969,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z316,(R u18 Z1303 18),(R u108 Z2200 108),Z3447⟩,⟨Z624,Z1479,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3686⟩,⟨Z952,Z1764,Z2767,Z3873⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R Z3013 u114 114),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4113,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1208,(R (R Z2063 u102 102) u112 112),(R Z3200 u61 61)⟩,⟨Z399,(R u95 Z1372 95),(R Z2302 u61 61),Z3543⟩,⟨Z675,Z1533,(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨Z175,Z4165,Z175,Z175⟩,Z1231,Z2100,(R u63 Z3269 63)⟩,⟨(R u65 Z446 65),Z1412,(R u48 Z2341 48),Z3594⟩,⟨Z794,(R u127 (R u95 Z1597 95) 127),Z2682,Z3809⟩,⟨Z1059,(R Z1875 u33 33),(R (R Z2935 u59 59) u61 61),Z3949⟩⟩,⟨⟨(R u65 Z233 65),Z1271,(R u108 (R u98 Z2154 98) 108),Z3335⟩,⟨Z542,Z1441,(R u63 Z2394 63),Z3637⟩,⟨Z917,(R Z1658 u128 128),Z2745,Z3841⟩,⟨(R u82 Z1108 82),Z1959,(R Z2989 u50 50),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z332,(R u82 Z1319 82),(R u108 Z2253 108),Z3488⟩,⟨Z638,Z1501,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3716⟩,⟨Z963,Z1777,(R Z2778 u50 50),Z3881⟩,⟨(R u95 Z1163 95),(R u48 Z2013 48),Z3071,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1215,Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨Z403,Z1395,Z2320,Z3559⟩,⟨Z718,Z1539,Z2654,Z3774⟩,⟨Z1023,(R u108 (R u98 Z1839 98) 108),(R (R Z2906 u119 119) u128 128),Z3925⟩⟩,⟨⟨(R Z191 u66 66),Z1236,Z2109,(R u63 Z3273 63)⟩,⟨Z455,Z1423,(R u48 Z2345 48),Z3602⟩,⟨(R Z798 u15 15),Z1618,Z2693,Z3817⟩,⟨(R Z1071 u81 81),Z1894,Z2958,Z3959⟩⟩,⟨⟨Z244,(R Z1282 u81 81),(R u98 Z2161 98),Z3384⟩,⟨Z558,Z1455,(R u48 (R Z2456 u44 44) 48),Z3644⟩,⟨Z934,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2751 u125 125),Z3854⟩,⟨(R u82 Z1120 82),(R Z1982 u55 55),Z2994,Z4030⟩⟩,⟨⟨Z345,(R u82 Z1329 82),(R u108 Z2265 108),Z3495⟩,⟨Z651,Z1506,Z2598,Z3724⟩,⟨Z970,Z1789,Z2788,Z3885⟩,⟨Z1184,(R u48 Z2019 48),(R (R Z3094 u44 44) u59 59),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1223,Z2080,(R Z3228 u125 125)⟩,⟨(R u1 Z417 1),Z1400,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z722,Z1545,Z2665,Z3789⟩,⟨Z1037,Z1854,(R (R Z2910 u119 119) u128 128),Z3936⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2117,Z3319⟩,⟨Z498,Z1430,Z2365,Z3616⟩,⟨Z820,(R Z1629 u31 31),Z2719,Z3828⟩,⟨(R u18 Z1077 18),(R (R Z1903 u97 97) u102 102),(R (R Z2964 u123 123) u125 125),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u18 Z1290 18),(R (R Z2193 u44 44) u59 59),Z3428⟩,⟨Z571,(R (R Z1471 u31 31) u61 61),(R u48 (R Z2461 u44 44) 48),Z3668⟩,⟨(R Z940 u17 17),Z1751,Z2756,Z3861⟩,⟨Z1132,Z1991,Z3001,Z4045⟩⟩,⟨⟨Z361,Z1344,(R (R u108 Z2275 108) u112 112),Z3505⟩,⟨Z663,Z1510,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u18 Z981 18),(R Z1795 u97 97),(R (R Z2805 u102 102) u114 114),Z3900⟩,⟨Z1190,(R u48 Z2028 48),(R (R Z3119 u123 123) u128 128),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1201,Z2047,Z3197⟩,⟨Z391,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3538⟩,⟨(R Z670 u79 79),Z1526,(R (R Z2642 u119 119) u123 123),Z3760⟩,⟨(R u82 Z999 82),(R u34 Z1811 34),Z2878,Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4162,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,Z2094,(R u63 Z3266 63)⟩,⟨(R u65 Z437 65),Z1406,(R u48 Z2332 48),Z3586⟩,⟨Z791,(R u127 (R u95 Z1588 95) 127),Z2679,Z3803⟩,⟨(R Z1048 u17 17),Z1868,Z2932,Z3944⟩⟩,⟨⟨(R u65 Z225 65),(R Z1260 u17 17),(R u98 Z2148 98),Z3327⟩,⟨Z532,Z1438,(R u63 (R u48 Z2385 48) 63),Z3632⟩,⟨(R u82 Z907 82),(R u95 Z1637 95),Z2732,Z3833⟩,⟨(R u18 Z1094 18),(R u34 Z1917 34),Z2972,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z319,(R u18 Z1305 18),(R u108 Z2205 108),Z3469⟩,⟨Z626,(R u95 Z1484 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3697⟩,⟨Z953,Z1765,Z2768,Z3874⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R Z3015 u114 114),Z4055⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1211,Z2064,(R Z3201 u61 61)⟩,⟨Z400,(R u95 Z1379 95),Z2307,Z3546⟩,⟨Z681,Z1535,Z2647,Z3764⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨Z184,Z4166,Z184,Z184⟩,Z1232,Z2102,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z449 65),Z1413,(R u48 Z2342 48),Z3595⟩,⟨(R u48 Z795 48),(R u95 (R Z1600 u79 79) 95),Z2690,Z3810⟩,⟨Z1065,(R Z1877 u33 33),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R u108 (R u98 Z2157 98) 108),Z3337⟩,⟨Z546,Z1447,(R u63 Z2396 63),Z3639⟩,⟨Z922,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3847⟩,⟨(R u82 Z1109 82),Z1962,(R Z2990 u50 50),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z333,(R u82 Z1322 82),(R u108 Z2257 108),Z3489⟩,⟨(R Z639 u15 15),Z1502,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3718⟩,⟨(R Z964 u81 81),Z1778,(R Z2779 u50 50),Z3882⟩,⟨(R u95 Z1172 95),Z2014,Z3086,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,Z2074,(R (R Z3225 u125 125) u128 128)⟩,⟨Z404,Z1397,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨Z719,Z1540,Z2655,Z3784⟩,⟨Z1025,(R u108 (R u98 Z1840 98) 108),(R (R Z2907 u119 119) u128 128),Z3930⟩⟩,⟨⟨Z194,Z1239,(R Z2112 u97 97),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z486,Z1424,Z2354,Z3613⟩,⟨Z814,Z1620,(R Z2697 u114 114),Z3823⟩,⟨(R Z1072 u81 81),Z1898,(R (R Z2959 u123 123) u125 125),Z3960⟩⟩,⟨⟨Z275,(R Z1285 u81 81),Z2170,Z3385⟩,⟨(R Z559 u79 79),Z1464,(R u48 (R Z2458 u44 44) 48),Z3651⟩,⟨Z935,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3858⟩,⟨(R u82 Z1121 82),(R Z1983 u55 55),Z2995,Z4034⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1332 82),(R u108 Z2269 108),Z3496⟩,⟨Z652,Z1507,Z2604,Z3733⟩,⟨(R u18 Z971 18),Z1790,Z2794,Z3886⟩,⟨Z1186,(R u48 Z2020 48),(R (R Z3096 u44 44) u59 59),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2083,(R Z3229 u128 128)⟩,⟨(R u1 Z420 1),Z1401,(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z723,Z1546,(R Z2670 u50 50),Z3791⟩,⟨Z1038,Z1855,(R Z2911 u128 128),Z3937⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R u34 Z2125 34),Z3321⟩,⟨Z512,Z1432,Z2374,Z3617⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1630 u31 31),(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u18 Z1081 18),(R u34 Z1906 34),Z2965,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨(R Z588 u44 44),(R (R Z1473 u31 31) u61 61),Z2488,Z3670⟩,⟨(R Z941 u17 17),Z1752,Z2757,Z3864⟩,⟨Z1141,Z1997,Z3003,Z4046⟩⟩,⟨⟨Z362,Z1349,Z2276,Z3517⟩,⟨Z664,Z1513,(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R u18 Z983 18),(R Z1796 u97 97),Z2859,Z3901⟩,⟨Z1191,(R u48 Z2029 48),Z3177,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
