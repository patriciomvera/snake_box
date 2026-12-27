import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573286 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 56630687948871) (lf 3424615) (lf 141838208024582)) (node (lf 50029859676187) (lf 133605361344659) (lf 119859250413626) (lf 50029859676187)) (node (lf 15637749897) (lf 194620672491619) (lf 15637749897) (lf 15637749897)) (node (lf 16443154611) (lf 208914994790460) (lf 16443154611) (lf 16443154611))) (node (node (lf 5033385995) (lf 15638077641) (lf 3375485) (lf 5033385995)) (node (lf 120409073868947) (lf 5973401685) (lf 120409073868947) (lf 120409073868947)) (node (lf 11879686315) (lf 1908841) (lf 11879686315) (lf 11879686315)) (node (lf 12416639145) (lf 3383707) (lf 12416639145) (lf 12416639145))) (node (node (lf 3422773267) (lf 14832738507) (lf 1687630) (lf 3422773267)) (node (lf 1318945) (lf 120960977617050) (lf 1318945) (lf 1318945)) (node (lf 97318524510351) (lf 7315742765) (lf 97318524510351) (lf 97318524510351)) (node (lf 103366643761306) (lf 3309875) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10671562887) (lf 114363102445710) (lf 117658213859356) (lf 10671562887)) (node (lf 56628540137479) (lf 778327) (lf 56628540137479) (lf 56628540137479)) (node (lf 63225610002451) (lf 134156727894194) (lf 63225610002451) (lf 63225610002451)) (node (lf 4228243487) (lf 3359063) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 2617368583) (lf 127008023060679) (lf 3457387) (lf 2617368583)) (node (lf 32437673615371) (lf 14564368595) (lf 119860592590926) (lf 32437673615371)) (node (lf 32438747488267) (lf 15705358563) (lf 32438747488267) (lf 32438747488267)) (node (lf 9002857885867424759956) (lf 25636356158) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 25840603750411) (lf 58829174317131) (lf 3383707) (lf 25840603750411)) (node (lf 6936696433977169445004) (lf 5973401625) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 15638003880) (lf 12685025453) (lf 12685025453)) (node (lf 33539064487963) (lf 3440927) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 1466515) (lf 15906611405) (lf 1917034) (lf 1466515)) (node (lf 10805829789) (lf 761947) (lf 10805829789) (lf 10805829789)) (node (lf 96768768688270) (lf 7315726417) (lf 96768768688270) (lf 96768768688270)) (node (lf 4094124077) (lf 3522875) (lf 4094124077) (lf 4094124077))) (node (node (lf 12282224787) (lf 5436465225) (lf 113260301500446) (lf 12282224787)) (node (lf 127005338443943) (lf 6376087583) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816485367955) (lf 958579) (lf 102816485367955) (lf 102816485367955)) (node (lf 1548449) (lf 3391835) (lf 1548449) (lf 1548449)))) (node (node (node (lf 11208351879) (lf 127008023044231) (lf 3391859) (lf 11208351879)) (node (lf 102815008792731) (lf 16443449557) (lf 126458467762266) (lf 102815008792731)) (node (lf 129204361732267) (lf 1612345848116297798) (lf 129204361732267) (lf 129204361732267)) (node (lf 1396149973036711974) (lf 3227907) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 43433863667727) (lf 129207314800843) (lf 3506559) (lf 43433863667727)) (node (lf 18144022454287) (lf 119311240331416) (lf 18144022454287) (lf 18144022454287)) (node (lf 26941189349415) (lf 1630362445917274154) (lf 26941189349415) (lf 26941189349415)) (node (lf 11584834534455804051482) (lf 3178789) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14161436819) (lf 44535523106831) (lf 113259898847256) (lf 14161436819)) (node (lf 1417385) (lf 6241869853) (lf 1417385) (lf 1417385)) (node (lf 3288719405) (lf 202317119488048) (lf 3288719405) (lf 3288719405)) (node (lf 12685107357) (lf 3195205) (lf 12685107357) (lf 12685107357))) (node (node (lf 14429708423) (lf 1728595) (lf 133051511095326) (lf 14429708423)) (node (lf 819750800968704134) (lf 6241787937) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 837769598330101906) (lf 7852597337) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 178126521466952) (lf 3440993) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 13356032135) (lf 14027399367) (lf 3424633) (lf 13356032135)) (node (lf 120409073885339) (lf 1540282755446358086) (lf 120409073885339) (lf 120409073885339)) (node (lf 128654538801323) (lf 127558852821158) (lf 128654538801323) (lf 128654538801323)) (node (lf 3825655861) (lf 3449251) (lf 3825655861) (lf 3825655861))) (node (node (lf 113811198697607) (lf 128657491869899) (lf 1294366) (lf 113811198697607)) (node (lf 10551960982613777399822) (lf 12765570287955624935450) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11142112670088899674150) (lf 129758144512170) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 103916399583387) (lf 3309863) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 99516339658901) (lf 12322848423588720590862) (lf 128653061865496) (lf 99516339658901)) (node (lf 1368103) (lf 121510733455517) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 1666395641519685682) (lf 1466419) (lf 1466419)) (node (lf 4228341815) (lf 3162443) (lf 4228341815) (lf 4228341815))) (node (node (lf 10330573028833030774804) (lf 133605361361107) (lf 126456051843126) (lf 10330573028833030774804)) (node (lf 12416524455) (lf 1585318752055590944) (lf 12416524455) (lf 12416524455)) (node (lf 7852204085) (lf 206715971371064) (lf 7852204085) (lf 7852204085)) (node (lf 14228750536) (lf 3162467) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 1204359) (lf 47834057990151) (lf 3457383) (lf 1204359)) (node (lf 50031738724379) (lf 981902380739747986) (lf 126456320278586) (lf 50031738724379)) (node (lf 1400875) (lf 194621209362531) (lf 1400875) (lf 1400875)) (node (lf 12685090997) (lf 208914994659388) (lf 12685090997) (lf 12685090997))) (node (node (lf 5033517067) (lf 15638143177) (lf 3391869) (lf 5033517067)) (node (lf 837756402579759250) (lf 5973401673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992683) (lf 860263) (lf 12684992683) (lf 12684992683)) (node (lf 12416639129) (lf 3244303) (lf 12416639129) (lf 12416639129))) (node (node (lf 5570256915) (lf 15906480331) (lf 1753174) (lf 5570256915)) (node (lf 2214846493) (lf 120960977551514) (lf 2214846493) (lf 2214846493)) (node (lf 97318524477583) (lf 893005) (lf 97318524477583) (lf 97318524477583)) (node (lf 102816283967642) (lf 3359031) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14429708441) (lf 113813011087502) (lf 119857237147676) (lf 14429708441)) (node (lf 10847144907794660253702) (lf 778319) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11289920815357093109778) (lf 134156727763122) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1548473) (lf 3424599) (lf 1548473) (lf 1548473)))) (node (node (node (lf 4764852231) (lf 127008023109831) (lf 3375473) (lf 4764852231)) (node (lf 50029859659787) (lf 14832804051) (lf 126457662455886) (lf 50029859659787)) (node (lf 58827831894059) (lf 16242229475) (lf 58827831894059) (lf 58827831894059)) (node (lf 1499191) (lf 3162371) (lf 1499191) (lf 1499191))) (node (node (lf 43432789794827) (lf 58829979639883) (lf 3408255) (lf 43432789794827)) (node (lf 8117414157133615939732) (lf 729173) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 1925227) (lf 15906250925) (lf 15906250925)) (node (lf 33539064422427) (lf 3473695) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 1728659) (lf 14832738445) (lf 1982578) (lf 1728659)) (node (lf 10805829785) (lf 6241869853) (lf 10805829785) (lf 10805829785)) (node (lf 96768768655502) (lf 202317388120144) (lf 96768768655502) (lf 96768768655502)) (node (lf 4094124061) (lf 3350935) (lf 4094124061) (lf 4094124061))) (node (node (lf 14429708435) (lf 663631) (lf 119857371365406) (lf 14429708435)) (node (lf 100617059360903) (lf 6376054815) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213615283) (lf 958549) (lf 133603213615283) (lf 133603213615283)) (node (lf 1515697) (lf 3490139) (lf 1515697) (lf 1515697)))) (node (node (node (lf 13355835527) (lf 963883583378350214) (lf 3424627) (lf 13355835527)) (node (lf 120407194837147) (lf 16443482325) (lf 128657491050586) (lf 120407194837147)) (node (lf 129205167038635) (lf 1612345848116297766) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107957927) (lf 3293443) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9961593105863866925062) (lf 119860593524939) (lf 3539327) (lf 9961593105863866925062)) (node (lf 10551960982613844549658) (lf 1794139) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 26941189349391) (lf 1630361895557480490) (lf 26941189349391) (lf 26941189349391)) (node (lf 11584834534455803985946) (lf 3309861) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1220629) (lf 12322848423588720623686) (lf 117657945423896) (lf 1220629)) (node (lf 1482921) (lf 761941) (lf 1482921) (lf 1482921)) (node (lf 3288719401) (lf 1990771) (lf 3288719401) (lf 3288719401)) (node (lf 12685058205) (lf 3293509) (lf 12685058205) (lf 12685058205))) (node (node (lf 14429905031) (lf 63227757764691) (lf 113261912113206) (lf 14429905031)) (node (lf 1035927981128999046) (lf 5973352481) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089971177462849682) (lf 7852597305) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1679561) (lf 3490145) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1812062219) (lf 14564270279) (lf 3449251) (lf 1812062219)) (node (lf 102815008776339) (lf 14430134471) (lf 102815008776339) (lf 102815008776339)) (node (lf 128655344107691) (lf 1044962122311188646) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655849) (lf 3482023) (lf 3825655849) (lf 3825655849))) (node (node (lf 113811198828687) (lf 6241755211) (lf 1425454) (lf 113811198828687)) (node (lf 10805829787) (lf 12765570287405265141786) (lf 10805829787) (lf 10805829787)) (node (lf 11142112670088899674126) (lf 129207784521898) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 102816351084699) (lf 3309867) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10671562899) (lf 114363102478534) (lf 86871887822876) (lf 10671562899)) (node (lf 30239724216359) (lf 121510733389981) (lf 30239724216359) (lf 30239724216359)) (node (lf 32439284441139) (lf 1666395090623021106) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341791) (lf 3359055) (lf 4228341791) (lf 4228341791))) (node (node (lf 7969822190145161560200) (lf 133605361377491) (lf 128655075131446) (lf 7969822190145161560200)) (node (lf 15637749927) (lf 1585318751787155488) (lf 15637749927) (lf 15637749927)) (node (lf 12416622771) (lf 206715166064696) (lf 12416622771) (lf 12416622771)) (node (lf 1630279) (lf 3309923) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1196166) (lf 12027664488512367419398) (lf 3506535) (lf 1196166)) (node (lf 32437673615379) (lf 1089988771796639890) (lf 128655343566906) (lf 32437673615379)) (node (lf 32438747504683) (lf 194621209395299) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443220149) (lf 208914457788476) (lf 16443220149) (lf 16443220149))) (node (node (lf 13691617421) (lf 15638012041) (lf 3416479) (lf 13691617421)) (node (lf 33537319477275) (lf 729175) (lf 33537319477275) (lf 33537319477275)) (node (lf 11611234445) (lf 860233) (lf 11611234445) (lf 11611234445)) (node (lf 12416524441) (lf 3522841) (lf 12416524441) (lf 12416524441))) (node (node (lf 12013707411) (lf 14832771277) (lf 1785946) (lf 12013707411)) (node (lf 2214846489) (lf 120410617757850) (lf 2214846489) (lf 2214846489)) (node (lf 96218744414351) (lf 892973) (lf 96218744414351) (lf 96218744414351)) (node (lf 1548349) (lf 3424567) (lf 1548349) (lf 1548349))) (node (node (lf 12282175623) (lf 1712209) (lf 100066161770526) (lf 12282175623)) (node (lf 100617059377319) (lf 778271) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816619602099) (lf 133605831098546) (lf 102816619602099) (lf 102816619602099)) (node (lf 12685025441) (lf 3490135) (lf 12685025441) (lf 12685025441)))) (node (node (node (lf 4765048839) (lf 118211393151111) (lf 3482023) (lf 4765048839)) (node (lf 50031738740763) (lf 16443416787) (lf 128656685744206) (lf 50031738740763)) (node (lf 10994520702001000833034) (lf 16242262243) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1396149973103861810) (lf 3187075) (lf 1396149973103861810) (lf 1396149973103861810))) (node (node (lf 25840603750407) (lf 12175328519691929477130) (lf 3441023) (lf 25840603750407)) (node (lf 8117414157133615939724) (lf 729161) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 1630362445917470794) (lf 15906349229) (lf 15906349229)) (node (lf 32439015923739) (lf 3490079) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 12013756563) (lf 44535523139655) (lf 85772107743256) (lf 12013756563)) (node (lf 10805813401) (lf 6241869909) (lf 10805813401) (lf 10805813401)) (node (lf 96218677297294) (lf 202317388120112) (lf 96218677297294) (lf 96218677297294)) (node (lf 12685107381) (lf 3547567) (lf 12685107381) (lf 12685107381))) (node (node (lf 14429905043) (lf 663629) (lf 126454441230366) (lf 14429905043)) (node (lf 127005875364007) (lf 6375989279) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619585683) (lf 958517) (lf 102816619585683) (lf 102816619585683)) (node (lf 1450145) (lf 3318163) (lf 1450145) (lf 1450145)))) (node (node (node (lf 1368199) (lf 1035945575462789254) (lf 3252619) (lf 1368199)) (node (lf 102814874558611) (lf 1540282755513507922) (lf 102814874558611) (lf 102814874558611)) (node (lf 129205167055019) (lf 1612345848116068390) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135846) (lf 3326211) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 96217938911367) (lf 128656686547147) (lf 1245208) (lf 96217938911367)) (node (lf 86441664369572614550798350) (lf 12765570287955625001034) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 26941189316623) (lf 129207851638955) (lf 26941189316623) (lf 26941189316623)) (node (lf 11584834533905444192282) (lf 3326245) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 86321931657363) (lf 100948774286038799349235726) (lf 119856968712216) (lf 86321931657363)) (node (lf 1482925) (lf 761933) (lf 1482925) (lf 1482925)) (node (lf 11879702701) (lf 1666395641519816786) (lf 11879702701) (lf 11879702701)) (node (lf 12684992669) (lf 3342661) (lf 12684992669) (lf 12684992669))) (node (node (lf 819742003801768070) (lf 63228026216531) (lf 117659958689846) (lf 819742003801768070)) (node (lf 3825541159) (lf 1585318752055656528) (lf 3825541159) (lf 3825541159)) (node (lf 3825639475) (lf 206715971502168) (lf 3825639475) (lf 3825639475)) (node (lf 1745097) (lf 3514795) (lf 1745097) (lf 1745097)))) (node (node (node (lf 5033287691) (lf 15638012103) (lf 3187075) (lf 5033287691)) (node (lf 120407194820755) (lf 118761685926086) (lf 120407194820755) (lf 120407194820755)) (node (lf 7315234859) (lf 127558852591782) (lf 7315234859) (lf 7315234859)) (node (lf 3825655833) (lf 3514795) (lf 3825655833) (lf 3825655833))) (node (node (lf 113260302033030) (lf 6241787981) (lf 1490998) (lf 113260302033030)) (node (lf 88521357615247) (lf 120410684874907) (lf 88521357615247) (lf 88521357615247)) (node (lf 11142112669538808283150) (lf 893035) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366643826858) (lf 3457327) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12282175635) (lf 936862535504150670) (lf 100066027552796) (lf 12282175635)) (node (lf 30239724199943) (lf 121510666338508) (lf 30239724199943) (lf 30239724199943)) (node (lf 32439284424723) (lf 133605898215603) (lf 32439284424723) (lf 32439284424723)) (node (lf 4228309039) (lf 3457359) (lf 4228309039) (lf 4228309039))) (node (node (lf 1269787) (lf 120410953375891) (lf 113262180548666) (lf 1269787)) (node (lf 15637815465) (lf 1859683) (lf 15637815465) (lf 15637815465)) (node (lf 12685058227) (lf 7852630109) (lf 12685058227) (lf 12685058227)) (node (lf 47834058006599) (lf 3342691) (lf 47834058006599) (lf 47834058006599))))) (node (node (node (node (lf 1105927) (lf 127007486189767) (lf 3391851) (lf 1105927)) (node (lf 50029859659795) (lf 6241820755) (lf 133053390143546) (lf 50029859659795)) (node (lf 58827831877675) (lf 133606435250403) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443154581) (lf 778303) (lf 16443154581) (lf 16443154581))) (node (node (lf 1171471) (lf 1663051) (lf 3359103) (lf 1171471)) (node (lf 51129505521691) (lf 5973401625) (lf 51129505521691) (lf 51129505521691)) (node (lf 15906218155) (lf 860201) (lf 15906218155) (lf 15906218155)) (node (lf 1531963) (lf 3359007) (lf 1531963) (lf 1531963))) (node (node (lf 1269907) (lf 15906513101) (lf 1884262) (lf 1269907)) (node (lf 2214830105) (lf 1810525) (lf 2214830105) (lf 2214830105)) (node (lf 96768768688294) (lf 15906472108) (lf 96768768688294) (lf 96768768688294)) (node (lf 4094124085) (lf 3522871) (lf 4094124085) (lf 4094124085))) (node (node (lf 14429659271) (lf 5436465229) (lf 102265185058846) (lf 14429659271)) (node (lf 96218610196615) (lf 6376087639) (lf 96218610196615) (lf 96218610196615)) (node (lf 133602945179827) (lf 2007157) (lf 133602945179827) (lf 133602945179827)) (node (lf 1548465) (lf 3359067) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1171591) (lf 127007486173319) (lf 3359091) (lf 1171591)) (node (lf 87421711769747) (lf 14832836821) (lf 133054732320846) (lf 87421711769747)) (node (lf 102816082665643) (lf 1892455) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396149973103861798) (lf 3195139) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 43432789794823) (lf 129207314784459) (lf 3473791) (lf 43432789794823)) (node (lf 1302559) (lf 729113) (lf 1302559) (lf 1302559)) (node (lf 1433647) (lf 1630362445917470762) (lf 1433647) (lf 1433647)) (node (lf 11584834534455804051498) (lf 3522847) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 14161240211) (lf 44535523139599) (lf 102264782405656) (lf 14161240211)) (node (lf 160532187676712) (lf 6241869901) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 202317387923504) (lf 1450033) (lf 1450033)) (node (lf 12685107373) (lf 3178821) (lf 12685107373) (lf 12685107373))) (node (node (lf 12282224775) (lf 663625) (lf 128653464518686) (lf 12282224775)) (node (lf 127005338427527) (lf 6241853473) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213598867) (lf 16443408564) (lf 133603213598867) (lf 133603213598867)) (node (lf 103366442483872) (lf 3375457) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 1630343) (lf 5436416071) (lf 3375481) (lf 1630343)) (node (lf 120407060603027) (lf 1540282755513507910) (lf 120407060603027) (lf 120407060603027)) (node (lf 102266259734699) (lf 127558852821190) (lf 102266259734699) (lf 102266259734699)) (node (lf 1515577) (lf 3350935) (lf 1515577) (lf 1515577))) (node (node (lf 113810124955783) (lf 128657491853515) (lf 1277980) (lf 113810124955783)) (node (lf 10551960982613844549646) (lf 12765570287955625000986) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 25841409253391) (lf 129758144512202) (lf 25841409253391) (lf 25841409253391)) (node (lf 103916399648939) (lf 3211559) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 99516339626131) (lf 12322848423588720623630) (lf 126454038577176) (lf 99516339626131)) (node (lf 12081004712) (lf 761885) (lf 12081004712) (lf 12081004712)) (node (lf 11879702697) (lf 1666395641519816754) (lf 11879702697) (lf 11879702697)) (node (lf 851282596235411612) (lf 3211591) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 963870386017157254) (lf 63227757748243) (lf 119858981978166) (lf 963870386017157254)) (node (lf 11879653543) (lf 1585318752055656480) (lf 11879653543) (lf 11879653543)) (node (lf 4094107701) (lf 206715971502136) (lf 4094107701) (lf 4094107701)) (node (lf 1745101) (lf 3539297) (lf 1745101) (lf 1745101)))) (node (node (node (lf 2885902347) (lf 14564335817) (lf 3219847) (lf 2885902347)) (node (lf 120409073901723) (lf 1777753) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094042157) (lf 127008761233574) (lf 4094042157) (lf 4094042157)) (node (lf 12416639157) (lf 3547567) (lf 12416639157) (lf 12416639157))) (node (node (lf 113261375774854) (lf 14027432139) (lf 1523770) (lf 113261375774854)) (node (lf 87971601793166) (lf 120960977617098) (lf 87971601793166) (lf 87971601793166)) (node (lf 97318524510375) (lf 7315742765) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366643826842) (lf 3522863) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14429659283) (lf 114363102478478) (lf 113260167282716) (lf 14429659283)) (node (lf 56628540203047) (lf 778331) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225878470707) (lf 134156727894226) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228309023) (lf 3490127) (lf 4228309023) (lf 4228309023))) (node (node (lf 32437673631771) (lf 133605092909203) (lf 117660227125306) (lf 32437673631771)) (node (lf 15637881001) (lf 63229100089443) (lf 15637881001) (lf 15637881001)) (node (lf 12148170901) (lf 208914994790492) (lf 12148170901) (lf 12148170901)) (node (lf 43435608825863) (lf 3359079) (lf 43435608825863) (lf 43435608825863))))))
set_option maxRecDepth 65536 in
private def p2573286 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125613582e304a5 0x97a24bc21f03f1 0xffa24cc2630432 0x10a41d343ff8852) (w 0x126e1578456874f 0x106224ec2af0869 0xc1c18b449f8836 0x106420d83f08943)) (q (w 0x128e19183748833 0x1296248808d0905 0x124253c00f0009 0x12ae21883888953) (w 0x12b605b83ad073a 0xe861d084270711 0x10a420b44af882e 0x12ce21483ee8963))) (q (q (w 0xe241f78429084d 0x100a25bc2fb096b 0x12c41e144038736 0x12c611882be8787) (w 0xca225cc2210651 0x8fc24b44bb81f6 0x10a4205449784c2 0x126410a44bd884e)) (q (w 0xe7c1d744bf84c6 0x130608a814c875f 0xde209cc0df0271 0x10341d544af895e) (w 0x7ec13043ab877a 0x131604e82c08987 0x4ea24bc49704c5 0x3bc18e44c78216)))) (q (q (q (w 0x132e0b780048993 0x13361b681c70701 0x133e0a983270699 0xfca268c03b017d) (w 0x10341ee44d387ea 0xfd41ef43dd885e 0xe661cc83c487bf 0x1204bc0970009)) (q (w 0x10a41f343c5812a 0xf5226ac3ef07cf 0x135e1da81f1072e 0xa72216c42d0711) (w 0xe6c1de44d984f6 0xf8e20d83e28737 0x10ba1f0c42907c1 0xef61c483bd081a))) (q (q (w 0x11d21dfc39f077d 0xf841f74475854a 0x1376212842289b7 0xbe21d6c39d0759) (w 0x35a1cec39d07e6 0xec0a443f382aa 0x13861e781f089bf 0xe5e06783970769)) (q (w 0x121dac15707e5 0x10a41ed43f38136 0x10941f443db87de 0x138e183836487d3) (w 0xc52272c0ed0639 0xbfc23744e78646 0x10c61fa843089d3 0x184275c05b0009))))) (q (q (q (q (w 0x13be107826089db 0x6f40e0804d02e5 0x104e20d841289e3 0x98c11fc23f046d) (w 0x10a420744f384c2 0xb141208234881f 0xb8422144298582 0x11dc06f849085c3)) (q (w 0xb96172843889eb 0xdea207c40f0815 0x1ac00244f7882e 0x98227dc07109f3) (w 0x1c400244fd84ca 0x70c091811889ff 0x10741c54501837e 0x33c00083b10a07))) (q (q (w 0x141e15783788a0b 0x4f2208c4250821 0xe400245098216 0xe341c580008a17) (w 0x1bc03480048717 0x143600b8260871b 0x46a287c36906b1 0x46e0a6814b0242)) (q (w 0x12288c17d02e5 0xe7c1e44513808e 0xf261b48382873f 0xdfa283c19d0a0d) (w 0x8c4131451585ae 0xdee191837a8a2f 0x146606c81030299 0xb1228dc0350009)))) (q (q (q (w 0xb0228ec0a104fa 0x1034204451f8142 0x48c09481488813 0x4a607b81488247) (w 0x6ba203c425080d 0xec21d440d873e 0xf6620e83d88a43 0xd82291c33d0709)) (q (w 0x12c262452586de 0x14a613d82c48a4f 0x1002295c33d069d 0xec12f44018836) (w 0x14b602382c08837 0x98a297c2a906f1 0x140c1e745318076 0x14121e7c1f10002))) (q (q (w 0xdba281c15b02ba 0x135c0674185830a 0xb04149835e89af 0x44002429384f2) (w 0x14d6118825a8a67 0x1b429bc0730009 0xb1412082c08a73 0x12be1b484ae8483)) (q (w 0x10aa29dc4b505ed 0xf6c17a43e987d2 0xcb229ec26b04ae 0x76c059453f867a) (w 0xb2415c4541811a 0x4a6094814c8a87 0xbea049c093017d 0x10c41f2454584d2)))))) (q (q (q (q (q (w 0xe22218c2970712 0x49c08b45478856 0x152616b853a822f 0x10aa2a5c2c90a75) (w 0x108e1c48423084a 0xf540f8442586fe 0x10ae210838087ab 0x15361a381270675)) (q (w 0x109e21384b305e9 0x10c21f2c3f507c9 0xe7c219443183be 0x6d61c481b50967) (w 0x10cc1e3c3cd078d 0xa722a7c389031a 0x4c12d4551802e 0x3c131425b84be))) (q (q (w 0x72c0d8420d841a 0x15561e381908aa7 0xc7a25ec4bd0711 0x12ec18f4557841e) (w 0x7411644bb862e 0xf4e1e981f0803b 0xd7c1b2818106dd 0x156620c837486df)) (q (w 0xfaa213c4270711 0x12cc1c443eb87ea 0xfa415b43f58362 0x7440df43e98712) (w 0x12522adc0910967 0x12400244958402 0x157e105829c8abb 0xe222b0c0d90625)))) (q (q (q (w 0xba42a043dd87ba 0x150e16f85428a83 0x152a2b1c1df0165 0xe4c00042df85be) (w 0xe561ca80008727 0x21c7c38f0001 0xec406740018722 0x33e1d980ce8723)) (q (w 0xe220f8c3d103e1 0x10bc1c443b18866 0xe961e683a48713 0xe3a1d9c41d07f1) (w 0x107c0f8438f883e 0x620a800083e3 0xf4a1c9c3ed0725 0xf2c1ca43cd87da))) (q (q (w 0xf2e1758562872b 0x10c21e8c2e30a79 0x20c2a943d385d6 0xfe6027850087db) (w 0xf0220ac4bd069d 0xa341b243c18726 0x7f41e7428d86c2 0xbf429f441d8406)) (q (w 0x10be1ca83fc883f 0xc72218c27106c5 0xcf420a443381b2 0x1f413882c0882b) (w 0xeb4059453d852a 0x49c1a3453f8956 0x152e2a68336824f 0x130e14b80270985))))) (q (q (q (q (w 0x135a2a6c1d301ad 0xd2a1a2c3450686 0x1f416144d7897a 0x152e118854a8aa7) (w 0x158e04082d1056d 0x159603e8159037d 0xdfa213c26b084d 0xc041ab4567867a)) (q (w 0x15ae0b380d68ad3 0xc022b6c04b0009 0x74129456f87f6 0xda42b3401d84b2) (w 0xee61dc80e284a7 0x87618f821d0631 0x7021dcc3930771 0x12288c1c30a22))) (q (q (w 0xa1202fc06700be 0xfe22b3c2c3009e 0xd0c1a543f980a2 0x8d611a82c28ae3) (w 0x7e22b9c00f0ad9 0x49a16dc2db05b2 0x49e19b833b0492 0x7600e83d909c1)) (q (w 0xbd2124c39d0955 0xafa1cec2d30542 0x28400245678ace 0x10b420983548aeb) (w 0x15de190831686ab 0x15320b2c16501ad 0x9140fc41d583aa 0x49c0fb8566848b)))) (q (q (q (w 0x82c18b454d8a96 0x15ee14484b08af3 0xa522a6c2310a99 0xa3c2bd457d84ea) (w 0x106620c82f6851f 0x7c400683d70409 0x89c12f400d8626 0x8160b781c283e3)) (q (w 0x88e18b82230975 0xd421ebc55905f5 0x73406b43518646 0xdb41b583448ab3) (w 0x12ee18384ba86db 0x70a2bdc0150ad9 0x72c1c2457f822a 0xc9419383448b03))) (q (q (w 0x2140448394864f 0x21c04583928b07 0x7040be81c2810f 0x5f604c81c08117) (w 0xa26148828906bd 0xa46161804f057d 0x8ca15fc16b0379 0x8ce19d83390486)) (q (w 0xdfa2c2c16f037d 0x3a40a3437f86e2 0x15660e785588b0f 0x16260e0804d0379) (w 0xa722c5c0d9063d 0xa2c122429d8af6 0x5c2122c2c50586 0x16361b2835f0302))))))) (q (q (q (q (q (q (w 0x8fe298823f04c1 0xd921c0c3410701 0x6041b2453184f6 0xd920c0c27b06be) (w 0x5c613d818102e2 0x3c20c0c2190489 0x86618b831f01f6 0xcda122c42f0609)) (q (w 0xc7a08bc33b022e 0x60412f435f8416 0x8240fc418184c6 0x97e10582188413) (w 0xb8617284fb05c1 0xd1a172c41106b1 0x4c18f4359825a 0x5c18f40138022))) (q (q (w 0x41408485048823 0x654037855c8213 0x163e1458284885f 0x6ba2c8c0610009) (w 0x164e0ec815b038e 0xcea2cac03709dd 0x10e2121c3390486 0x4f219dc4410062)) (q (w 0xc425643bd877a 0x16660ee843c8b2f 0x117a2cdc1dd0875 0x1fe23e846900fe) (w 0x95a2cec2d705ed 0xd640e0459f84d6 0xec21acc2430672 0xe4c1dd440d881a)))) (q (q (q (w 0x14cc0a3410d821a 0x77c21e43bb8292 0x166421d45338872 0x168608780d68b33) (w 0x43c2d1c5890775 0xde22d3c0d70b4b 0x14416243798832 0x84e10e821280a3)) (q (w 0x7020c1c1830379 0x60a091c10f0246 0x43c21d417b82f6 0x1066157844c8307) (w 0xc0a0ecc1d90879 0x118a1cbc39707fa 0x123a2d4c2c905ae 0xda4225448f86d2))) (q (q (w 0xde61c383788b57 0x6fa2d6c28906dd 0x10d2254c0bf0952 0x77c21c45af80c2) (w 0x16be2d785328b63 0x16622d9c3f3017d 0x13ac21a45b58a36 0x6fa2d7c5af0a66)) (q (w 0x92c01245b78092 0x2fa125c0a90156 0x16e62cc80910a36 0x2fa119c1150465) (w 0x5426045b58b6a 0x16f601a814c8b77 0x622218c3670861 0xe941b3807900a6))))) (q (q (q (q (w 0xbdc0ce83f706f2 0xe1c15380c70596 0x6ec2228443086e 0x7ac03880150b7a) (w 0x27c2dc85af087a 0x16641da81cd0b6a 0x1c600a814a80a7 0x142cc803500a6)) (q (w 0x14c04d80be80a7 0x626025842880f3 0xf42165c09b0b6d 0x1124221822b054e) (w 0x11142d480270882 0xb2c0e8806b0b5e 0x1e401d81150312 0x1ae029809b0b32))) (q (q (w 0x26c03580490385 0x52a029c53300a6 0x3c038406b81de 0x4b409585a480e3) (w 0x4b613582f880f3 0x135a165c3230699 0x42c1974379867a 0xa941578452870f)) (q (w 0xf460368004874b 0xfde07e80fb0295 0x8de0f982370931 0x16a2229c55d037d) (w 0x4ea26bc2c70582 0xe24116839b0046 0xbd427082c907b2 0xd3c1a184b5073a)))) (q (q (q (w 0x95c12c81fd097a 0x8e13582e307ba 0x15f2116c2eb0529 0xba42b142e785ce) (w 0xbae17580b685d3 0xbaa04ec09d0311 0xb8c2cf418983be 0x4b6171812c85d7)) (q (w 0x8fa1a7c2e3084d 0xa34292423f8076 0x28e00180a2873b 0x74c02b808f0495) (w 0x23e16382c080af 0x6020e9c2ff0625 0xcf4197424b8462 0x85611b821487b3))) (q (q (w 0xca211bc1490875 0x7621eec319043a 0x3ac00241d9871a 0x76421c4427885e) (w 0x90c1a341d983b6 0x84c18f41db8672 0x90e11583328427 0x6fa1a3c1d9087d)) (q (w 0x78421c442f808e 0xd5c207834c896b 0x6fa207c2ff0646 0x1542028c0a100a2) (w 0x26416144bd84f6 0x158e03880048a4b 0x4ae0ed812b0671 0xf22047c271011d)))))) (q (q (q (q (q (w 0x10c41c144238846 0xe841f58421056e 0x55c2c344318956 0xeee05083ba8afb) (w 0x15f22c3c20108d1 0x57c0c64599822a 0x122c06f84728b3f 0x10f406f84468b4b)) (q (w 0x16d606384348b5f 0x16ea1fac1d907e9 0x5740c845b7801e 0x3d40bc80ce8b73) (w 0xe1e19e83868b77 0x109a2dec0e70295 0xb4c1e6442780d2 0x9b613685708b7f))) (q (q (w 0xb4e16a82d307a9 0x16fa2a2c2ad0a89 0xfec181457185aa 0x155e07785568b7f) (w 0x17062b180490329 0x170e18c83f707b9 0x6fa1bfc37f05e9 0x147a2e2c4cb078a)) (q (w 0x9c0f8451f8502 0x171e0e281ee83e3 0x52a2e4c409065d 0x96a2e5c00f01d6) (w 0x2241c545cd8462 0xd9414682828b9f 0x17460ec83a08507 0x764042815d0369)))) (q (q (q (w 0x37406d85048ba7 0x6bc04481c90322 0xf1c2c985d3036a 0x14160ec83b1073e) (w 0x15a22c9c0850b9d 0x15a61c983fd0b76 0x10322e7c2c90705 0xe4a206c1d90216)) (q (w 0x160a2e9c02d0052 0xc1c10945d5805e 0x176608581ae8baf 0x122e0c0ed0b81) (w 0x89c12e405d80ba 0x151c20383328bb7 0x7c419845dd85fe 0x177e13a850e83e3))) (q (q (w 0x4f20b1c3c102c5 0x52a1d5c0b70756 0x45421d43c18072 0x178e0a5843a8bc3) (w 0x53c01380d9026a 0x1060208162826b 0x1112035c03900d5 0x51c21d41638592)) (q (w 0x48e091843a8bcb 0x6222f3c0390299 0xa9417b45e9804e 0x17b616b84368bd7) (w 0x9ac22045eb8bd6 0x17c61da843a8bdf 0x112a043c02d010d 0xa9c21a45f382d6))))) (q (q (q (q (w 0x17de16f84448beb 0xfd22fcc16305ed 0x23421f45fb82b2 0xfd60af83f48bfb) (w 0x6fa2ffc06500b9 0xcf4246460182d6 0x6f40ac81908c07 0x9ce13983ce8c0b)) (q (w 0x10da303c1890871 0x152421b46098186 0x183630484388c17 0x183e23e803108cd) (w 0xbda308c0c50869 0x16d421b449d893a 0x184e16b845e8b6b 0x115a30ac6110871))) (q (q (w 0x31c22f4617854e 0x14f2063c34f08a2 0x117e216853f07c6 0x10b425683e30985) (w 0x14f625b82650987 0x31429d82c708bd 0x165c244445f854e 0x117e25a845e8c33)) (q (w 0xa9c06282df0c31 0x31425a845f0a7a 0xd7409342df854e 0x12da1aec2c3058a) (w 0x1504222445f84d6 0x17e615785f88a83 0xac230cc08d0889 0xcec25642b183ee)))) (q (q (q (w 0x98230dc0c5096a 0x15ec2af461d8972 0x88e1ee820b0446 0x98414d82c10bf1) (w 0x2dc059802700fa 0x134c16380c5096a 0x12ac29d8265075a 0x12d4221861b096e)) (q (w 0xb7e15782df018a 0x125a25ac3a109ed 0xb7c21c44978416 0x110a16fc5ff086a) (w 0x13de1d083ef0bd6 0x17ae224833d0595 0x159a2fcc33d0849 0x159e0fb822f024e))) (q (q (w 0x186e0e880cd03dd 0x17ba20cc2d70831 0x118230fc26504c2 0xb7a153c44d054e) (w 0x31c29d42df871a 0x6c60ec81b0818f 0x6ba0d9c1d90365 0x7641f641af83b2)) (q (w 0x11360ec84c687db 0x15a217c049085d 0xb8c2a2405781aa 0x6d60ec81b485c7) (w 0x24a176c2ed0b2d 0x32402b44618192 0x131e0ef818e80af 0x6322a2c1d90b3d)))))))) (q (q (q (q (q (q (q (w 0x7642ec418d83be 0xbb60f082ec83bf 0xa1414581f70469 0x48408c41f78852) (w 0x8d62c3846c8243 0x5f2142c2d1086d 0x804248428b83a2 0xe5a2c3c29705ce)) (q (w 0xcf41c384cf099a 0x13360ab843a872f 0xe92267c2a508fd 0x17bc27b84b7019a) (w 0x153423e44f78182 0xb9c14b84810402 0xda4251841707c2 0x11fc24384830552))) (q (q (w 0x111a1f0c30b089e 0x11fe1d0840b0bd6 0x5641ff85610329 0x5400243ff8816) (w 0x103c1ff82ca8947 0xda417f8323067a 0x76424384850906 0xd7c07d82228597)) (q (w 0x40c0d740fb8af2 0x130c21c4223838a 0x12dc13285ef0886 0xb7e16f843a87ff) (w 0x12207c513037d 0x12160f684838b96 0x6840f5819f0b4d 0x4fc0de419f83c6)))) (q (q (q (w 0x5540ab8165032a 0x12140b6840e82cb 0x5960b281ef0b96 0x3940b6c55d0329) (w 0x5940f385590b96 0x11fa072c2df033e 0x3940a781658596 0x76430884b6833f)) (q (w 0x5c1f083a50c3e 0xe34002843900ca 0x1240cf812b0282 0x50618580e505be) (w 0x65409f81db02c9 0x5540a78141027f 0x50618580e505be 0x50409f80730ab9))) (q (q (w 0x5540a780e50616 0x5542b5413f85be 0x144c055414182ae 0xbd4163838d0c1a) (w 0xd8c30f8187096e 0xa5414b827103f6 0xd1c25583e509a6 0x35c0a180eb03da)) (q (w 0x39409f8141032a 0xa9416f815702aa 0x10e2075c5390886 0x13dc305853d0192) (w 0x3941a382a50182 0xf4422180eb03de 0x3ae07582df0b96 0xa941a3842707fd))))) (q (q (q (q (w 0x4fe16f80e50886 0x109c09f805d0c29 0xb7c07581e70b96 0x174036848280bb) (w 0x17616f80eb03ce 0x17416f80ed02d9 0xc842d583d680db 0x18541d284e50c3e)) (q (w 0x1940078073002e 0xed40b3806d00de 0xb7c07681950b82 0x18541ff405d80ba) (w 0x1740d183a500d2 0xf4400280e5068e 0xb7c0f5807080cb 0xd1202ec05d00ca))) (q (q (w 0x49c148406582ee 0x30c21c40698462 0x1be04884a880db 0xd92039c231022d) (w 0x9ca026c04d009e 0x53421d404f84ee 0x3ae293800481cb 0x1512076c5130581)) (q (w 0xaa4228413f8786 0x5362ca80048283 0x13620b2c2810989 0x91c19b41678412) (w 0x5de17083a082db 0xb840ec85fb0861 0x7cc0fa82dc830f 0xb8406f83bc832b)))) (q (q (q (w 0x72c0418186833f 0x17e41b883788107 0x61e170826b069e 0x12220d0c2e10ba1) (w 0xb8429f41a384d6 0x6fc0b585a083b3 0x132c280416b8382 0x744064806e83c7)) (q (w 0x1234301832e80df 0x844077831e83cf 0x6960d2861a83d7 0xfa20fac2e10859) (w 0xb84059420985c2 0x2de17080b68167 0xbda108c2e105f5 0xb8405a427385c2))) (q (q (w 0x2e617080b8816b 0xada154c2e10571 0xb8415a42b785c2 0xae617082f8856b) (w 0xa5a165c2e105e9 0xb8414c429785c2 0xa5617082948533 0x95a15dc2e10575)) (q (w 0xb8412c425785c2 0x956170825484b3 0x14ea16ec2e10959 0xb8425742df85c2) (w 0xbde170854e85eb 0x151a17cc2e10761 0xb8425542fb85c2 0xd8e1708388868b)))))) (q (q (q (q (q (w 0x720dac2e10369 0xb8425b401d85c2 0xde6170837886e3 0x9221aac2e106a9) (w 0xb84212424985c2 0xe8617084228713 0x10521d8c2e10819 0xb8428243bd85c2)) (q (w 0xdfe170837e8787 0x12721e8c2e10bb9 0xb841fa43d785c2 0xfa617085f887c3) (w 0x161a1d5c2e10755 0xb842ce43f585c2 0x103617084b487ff 0x31a207c2e10a91))) (q (q (w 0xb8402e40c785c2 0xb86170845e80bb 0x3ca20ac3e5052d 0x10c1e740f38022) (w 0xf6c15c4043850e 0xd1426982ca850f 0xebc17c43cf854a 0x137417d44238172)) (q (w 0x109e08581b4884b 0x9ac10883db04b1 0x87c10d853484b3 0x87e2f380048437) (w 0x8221edc3690a5d 0x5ec278420984ea 0x10b6226844882f7 0x20a15bc275056d)))) (q (q (q (w 0xf9414c408385a2 0xb4617282fa8533 0x10da018c0310171 0x8c416242e585d2) (w 0x10c6164827285d3 0x70222fc5bd0875 0x5542d1447f83a2 0xd8a087c10f039e)) (q (w 0x5dc21541cf8812 0x3cc0a3442b867a 0x9ac10840f38292 0x121607785e68907) (w 0x11c413a822b0575 0x8ae234846b08de 0xaee15082a307a9 0x13042bf80150ab9))) (q (q (w 0x11c616b824888d7 0xe2220ac4150689 0x73c199448786d2 0x12362aa82f8839f) (w 0x6d224ec36906ad 0x67421a41b582be 0x2841fc84288953 0x126611884988143)) (q (w 0x4407c819301e1 0x3c613583bc8023 0x31623680c508ad 0xf8c16f808f0529) (w 0xfd4244408f83ea 0x64e164848881f3 0x108a19cc1150671 0x1c21dec0af0b62))))) (q (q (q (q (w 0x79405d845303da 0x7a421740bb8ac6 0x62c02980bb03cb 0x2ee02384d080a7) (w 0x166c21c8053068d 0x14e21c838d087a 0x14c057805d0a65 0x62e152827280a7)) (q (w 0x4e20f4c2a50421 0x1e419c413983ba 0x7860f083aa80f3 0x67a19cc1150291) (w 0xe42de419f83ba 0xe361528294868f 0x18721d5c4df0875 0x132403580fd0072))) (q (q (w 0x125c14e406b841e 0x97c1af80130416 0xa760e4838084bf 0xa9a172c27505c9) (w 0xb7a153c37108e2 0x4ac0a443818bda 0x1224046847c87eb 0x444079442388d2)) (q (w 0x9fc0b7836481e7 0x1060ba80408223 0x5d6161858f0589 0xaac15680650b9d) (w 0x9ec2a880ec80cb 0x7611d801c81db 0x9cc108826905a5 0x10be02e843c84ff)))) (q (q (q (w 0xb421fbc3f70875 0xb4613a82090aca 0x132006c00d0621 0xa941b84311860e) (w 0x6600c84f288a7 0x86e147821b03f1 0x15fa01cc0390875 0x734300428f8996)) (q (w 0xafe0e682be88af 0x24a24bc2c9079d 0xb6c25844ab801e 0x12be02981d8895b) (w 0x177c22244b180fa 0x12de007850c896b 0x11e025804705d1 0x16a2038c0710875))) (q (q (w 0xdba260c2c70586 0xdbe02682810526 0x1042261c5ad0aa1 0x3bc2e14015802a) (w 0x3fc1ee44118026 0x40419444c58632 0xa442d44101844a 0xd242434225858e)) (q (w 0xa460bb83ef0596 0x16fa03cc07903b5 0x42c22681390ba6 0x174c0cf830283b7) (w 0x54c1c880cf0766 0x42c1c381db02a2 0xad626a82b483b7 0xc7c00b84f90425))))))) (q (q (q (q (q (q (w 0xe1e27d84428693 0xed41fa82bf0615 0xa9a19cc1150672 0x9bc16942a780a6) (w 0x1e21d9c2df06e2 0xa941ff4079822a 0xfd604c84b2876b 0xd8c16e840903e1)) (q (w 0xffe00b851683e3 0x80414bc2a5052d 0xb1c14382568993 0x95e16282c1044e) (w 0xc72143c26b08e1 0xf2207bc0fd01ee 0x10aa052c0a7014a 0x42c1e140a786d2))) (q (q (w 0x56c0ae81da8857 0x10ac1df840902be 0x112a0adc2f906c6 0xc9c1bf415d8a62) (w 0xddc17982ef0556 0x105c1f7836905ea 0x18120edc1770842 0x7841d481030732)) (q (w 0x112a0f0c0df016e 0x54428142f386ca 0x816102844a82a3 0xd8414681850b09) (w 0x1ea026c16f009a 0x1ee080832901fe 0xd5207fc57f0875 0xe22080c27506d2)))) (q (q (q (w 0x12320b7c2cf0686 0x7740da815f026e 0x77613d844a830b 0x112a13dc3610895) (w 0x132c225428d860e 0xc1e1a9830c859f 0x112a0b9c35302e5 0xa04225427984f2)) (q (w 0xc36294844a8503 0x112a185c3530615 0x128422542938526 0xd0e25d844a864f) (w 0x112a144c2890895 0x1614225417182e2 0xd861a985aa86ab 0x112a1b2c39d0895))) (q (q (w 0x16342254377897a 0xa0e141844a86ff 0x112a1c4c51f0895 0xd4c2b3435d86ba) (w 0xea62e2844a873b 0x112a0b5c16b0895 0x20c225416782ce 0x78e0f1844a8107)) (q (w 0x112a215c353091d 0xd4c0fb416582ca 0x5ee1a9817a83ef 0x112a246c35309e1) (w 0xd4c115448f89c6 0x12861a985108457 0x112a0bac35302e9 0x44422540ed81da))))) (q (q (q (q (w 0xd4e22b844a8223 0x112a15fc2bf0895 0xa3c22543118622 0x115e261844a851f) (w 0x112a1b7c36f0895 0x13422544bb8bae 0x112e1cc81f4809b 0x35c2cc830b051d)) (q (w 0x4541f9808b021e 0xd561aa8004897b 0x1722261c1dd0851 0x74a265c36305fe) (w 0x9c27e41d38646 0x109e0af842689ab 0x10ea0f9c1f30561 0xf8c0fa42b1806a))) (q (q (w 0xa441ba44d985ce 0x137e14680788523 0x118a0c2c1850779 0x1240ae44638186) (w 0x1140b9417182e2 0x1160df80ab02fe 0xc1a055c19d05e9 0xec1094115822a)) (q (w 0xa641a2417f8b86 0x121408a85568533 0x140f280ba822b 0x3bc1a44115822a) (w 0x79605f830707e6 0x2fc0f285b707e5 0xa9a0f2c11503da 0x26c05f80c10192)))) (q (q (q (w 0x52c07780770bde 0x32c2d9407780ba 0x4540a580ef00ee 0xc1c0bf407783ca) (w 0x35c01a859901d2 0xc1a0bfc077039a 0x5ec0f741e5897a 0x2f40e0417b80ba)) (q (w 0x84c0a2814302f6 0x1dc0bf803503ca 0x10942914035822a 0x2f615a82b880ef) (w 0xa5208ac04b0a6d 0x110c0fa83e3074a 0x4540a1c27100a6 0x154c0ec41158bfe))) (q (q (w 0x14c14c414580a6 0xd141f2838c82f7 0x5fe13880530886 0x98c13282270179) (w 0x2f60078017096e 0x7060bf80670ad9 0x2f20f2c0670009 0x9c430a84450592)) (q (w 0x4540e0807580ea 0x45403a40bd8096 0x145a03ac1e50096 0xa6c02580bd094e) (w 0xb1c12440bd82fe 0x185421c8053028a 0x974132800500ce 0x5fc14d804b0ae6)))))) (q (q (q (q (q (w 0x10040e98448828b 0x111c21e80df03ea 0x47408641c18876 0x11240978333065a) (w 0x104c1ad816102be 0x43617d840703ea 0x126a08ec2af08b1 0x434108811d05fe)) (q (w 0x185416e81d90036 0x5dc1f7800700ce 0x14029830706be 0x7041308265087a) (w 0x12c13880530ae6 0x15ec1af82270536 0x45405e8307028a 0x119a003c17f03ba))) (q (q (w 0xccc0af81030942 0x13a4209840706b6 0x11bc23681f505f6 0x15ec1af800708ca) (w 0xc1c0a28227057a 0x12c138805303ba 0x1e05e817f022a 0x2f621f815b0891)) (q (w 0x12c0bf800700e9 0x1c02584fe800f 0x1e00384ed0286 0x157a02cc0590151) (w 0xa340394075800e 0x1d4144825e8153 0x137c0b8410d851a 0x5b42e64115851a)))) (q (q (q (w 0xc3208ec54b0462 0xabc05541438462 0x19414840ab885e 0x71c21e81db0336) (w 0xda41d0848700ba 0x1084055844f08aa 0x3ca032c177082e 0x10c14a40ab81a2)) (q (w 0x82c1e9844281e7 0xa341b2414583f6 0x2dc04380b282db 0xaa413285da810f) (w 0x70626d829482ff 0xe020e3c0530895 0xd120ecc0530bea 0x14c17c41db80a6))) (q (q (w 0x976029837083db 0x14c20a825106e1 0x16ec070839284a3 0x97e029818d0322) (w 0x7ba131c1c5035d 0x4ea0a3c1470446 0x14c09e413b80a6 0x2ce02980b2827b)) (q (w 0x2d205bc053016d 0x14c05c40b580a6 0x63e029818e8173 0xb720c8c0530321) (w 0x14c16f422380a6 0xa4602982f48513 0x5da14ac05305ed 0x14c1a7417780a6))))) (q (q (q (q (w 0x7d602981f48533 0xd8a14dc05305f5 0x14c1bc42a980a6 0x9260298248856b) (w 0xe82011c0530045 0x14c1e842bd80a6 0xb7e02983e885bb 0x103a17ac0530819)) (q (w 0x14c06342f780a6 0xb8602982e0818f 0x8220c3c053030d 0x14c1e7420980a6) (w 0xbee029848685f3 0x11c20e7c053039d 0x14c047430d80a6 0xcb60298414811f))) (q (q (w 0x16e21a2c0530701 0x14c168434980a6 0xd3e029849685a3 0x7c21afc0530765) (w 0x14c14341f180a6 0x56e029815a850f 0x5ba078c05301e1 0x14c0f0416f80a6)) (q (w 0x406029810083c3 0x29a1b1c05308a5 0x14c26c40a780a6 0xc6029803086e3) (w 0x132a03bc05300ed 0x14c284437980a6 0x2f602980bc8703 0x17da032c05300c9)))) (q (q (q (w 0x14c04343a180a6 0xd627d803480a7 0x4ea011c0f10045 0x2f421c40878356) (w 0x3c61f281da817b 0x5c20d5c1dd0581 0x7c0d843b38222 0x674228401f835e)) (q (w 0x118402b851a8363 0x55430a85b501ae 0x9c425643cf82ae 0xfa6146837e87a3) (w 0x2c417382ef0411 0x1d40f9821a85cf 0x86e16482fa83e7 0xabe25482af05e9))) (q (q (w 0x1852206c4ab0009 0x61421e440f89f6 0x1ac21d441580ba 0xa1614282bc884b) (w 0xf0c2c981050721 0x17421e815f082a 0x61430783bc8723 0x105616b82fa8787)) (q (w 0x1832207c05f081d 0x58c1654097812e 0x113e28d843a8897 0xe12228c07d0369) (w 0xd3406782f1023e 0x9b41b683cd0696 0xdf41a540cf86d6 0xdd4067826f05f2))))))))) (q (q (q (q (q (q (q (q (w 0x102c20b819b0332 0xa6c0bb82f509ba 0x57c0c840cf854a 0x43e087843a823f) (w 0x88a0ccc1590969 0x104421d425184a2 0xbc6235843a84df 0x2c00d823d01e5)) (q (w 0x88c14483e5042e 0x9740ed832d095e 0xf8c1b880f881e7 0x55405540f983ea) (w 0x2241de40ab80ba 0x38c1db838f0056 0x57c2a281910336 0x72015c1ed078e))) (q (q (w 0x4b413582a10546 0x33a00ec4950402 0x17bc1b141558646 0x8f615280f2842f) (w 0x12ba135c33b0779 0x10ea17ac4450bfa 0x93c1a7434b85da 0x1d4267424f8a86)) (q (w 0xb5415c436b853e 0x7fc12a426784ce 0xe4c2b8802f04d2 0x89c1ad830107f6) (w 0xb1c16082c304e2 0xc441f441ff8656 0x956146829304f2 0x9a613882a50459)))) (q (q (q (w 0xb8c1ea82ab04fd 0x1f40d5426784ce 0x9e614484af058e 0xd9c19782fd04f5) (w 0x9ee083829d0682 0xa94257807d011d 0x12ba149c44304ff 0x64214ec2230baa)) (q (w 0x4740024311835a 0xb1c076411d80d2 0x3b6241812d053e 0xba412582810a15) (w 0x5fe0bf82f8865f 0xee2093c1270585 0xcec07140f581ea 0x68a071c38f076e))) (q (q (w 0x99a0d1c2110862 0x8460bb83ef053a 0xbb401780850055 0x10fc1878223095e) (w 0x66c00480e28057 0xa540c8801b010a 0x7d41cc8223095e 0x2bc015847d02be)) (q (w 0x184c144402b861e 0x77408a8428805f 0xa9412840e380ba 0x12bc03e80e30886) (w 0x38e015834b05ea 0x90414f82d902cd 0x110c0ee82790356 0x12bc03e807f04fe))))) (q (q (q (q (w 0xbd401580e3015e 0x21407a81908057 0x10ba03fc15f0a8a 0x99412e402b8056) (w 0x1d4105829f04c2 0x38c11e844281c7 0xae0158223004e 0x51411184d504b9)) (q (w 0x89c20f844881c7 0x67409f850681eb 0x1ea08ac45506d2 0xa7c1d281d700aa) (w 0x83c0a281ef000a 0xc7c06980d101fa 0x30410e831907ba 0x174015843d081e))) (q (q (w 0x151406c819700ab 0x7d41cc8307023e 0x33a03dc05d087a 0x1ec1b581450aee) (w 0xac21e840f0886 0x51203dc30700ba 0x162c08f40d3854a 0x12041b5837081fb)) (q (w 0xba40848450827f 0x36c138827702f2 0x47c1ad835701ba 0x7d414a83990826) (w 0x103c221843f02be 0x17403982fd087a 0x1ee03d843b0056 0x10f40fa839901f9)))) (q (q (q (w 0x5e41c840fd80ba 0x36c07e82fd06ae 0x57c08f854501ba 0x10f40fa84130732) (w 0x10f4069813f00ba 0xac207844300ba 0xba203dc43b00f6 0xc1c1ad8271012e)) (q (w 0x364035805505fa 0xe642098197023e 0x2bc0af81f5052a 0x1ec015805d087a) (w 0xbf424e4055887e 0x4fc0af80fd00f7 0x10f40fa80d30826 0xac207844300ba))) (q (q (w 0x42409d405580aa 0x7ba069c1ed077e 0x3f60a7813104c6 0x34c180817906ad) (w 0x160c1fe80fd089a 0x65c08f80dd01b6 0xe6420983bf073e 0x7b414a80b1010a)) (q (w 0x2bc0af83c303ea 0x17421e80c1061e 0x10a069c0550056 0x7f4101822d0476) (w 0x76c1f283d30532 0xbac26780218042 0x183c1e181db07be 0x10f405780d308fa)))))) (q (q (q (q (q (w 0xac207844300ba 0x1ec1ee404380aa 0x47c06c814702ae 0xe64209839f032e) (w 0x57c0fa81ed052a 0x10fc02e843d0182 0x10e021843b0056 0x2142c181050ad1)) (q (w 0xf840ef801f035e 0xe7c0fa841302be 0x21a00fc0dd03da 0x3f400f81850162) (w 0x7b41cf83bf0182 0x47c0af8295032e 0x17421e81f50732 0x10ec05480bc803f))) (q (q (w 0x3d41624055815e 0x14140836f008e 0x101c02a806b012e 0xac21e80af0536) (w 0x187a02ac04300ba 0xd3c1528027028a 0x10f430c8445077a 0xac207844300ba)) (q (w 0x56c224405580aa 0x1ae02e843d0876 0x3640c881ad0279 0x49c11781f9043a) (w 0x7d41cc807d0162 0x2bc13581ed077e 0x95421e828d0876 0x10c03580550056)))) (q (q (q (w 0x89c08b407b80ba 0x2bc058842305d6 0x2bc0ed83df04d6 0x154015805d087a) (w 0x10c035828d0876 0xbbc03b407b80f6 0x9c40c8822d0352 0xdbc109837f01b2)) (q (w 0x103c221843d0822 0x65c06c814680ef 0x7d41cc82950322 0x1072043c1ed073e) (w 0x9c40bd822d0542 0xccc1138229058a 0x101c0ed83e5035a 0x214044807d0536))) (q (q (w 0x53c2f7852a812f 0xbf404b81e68153 0xf942248077035a 0x101c0fa839903b6) (w 0x1de20784430536 0x63c0d981970b8d 0x52c0a480d90206 0xe6406083bd004e)) (q (w 0x10f40f6839f03ea 0x1dc043409780ba 0x102c05480970182 0x10c02e843d02ee) (w 0xac03d844900aa 0xbac152802080ef 0x2c403b84230043 0x102c1ef80a9012e))))) (q (q (q (q (w 0x2bc224817703b6 0x103c221805d087a 0x1de03d80550056 0x6440ac804b091d) (w 0x1406c81f50732 0x1dc14684110976 0x103c02e843d00f6 0x10fc02a80430056)) (q (w 0x7c06f811e8057 0x54200fc05d087a 0x41c1bc404382a6 0xbfc1ab85bb067e) (w 0x644004839300fe 0xe6409782230a8a 0x21404481f50826 0x5c4149405582be))) (q (q (w 0x1124184805d00aa 0x1504015842f00d6 0xca02ac1db075a 0xe541d182d3025a) (w 0x15425740018002 0x15601584468067 0xb14083822705b9 0xd6c1ab827104be)) (q (w 0x17421e815f05fe 0x1de042808900fa 0x110c1b7826906fd 0x76c1f2805d081e) (w 0x7d41cc841300ee 0xac01984490612 0x156046844500aa 0xe640da8519023d)))) (q (q (q (w 0x1de1de802703ea 0x25c03dc14f0bd5 0x15422381770816 0xce015806b0066) (w 0x8c424581ff0259 0x1f4185815f024e 0x5dc1f780850112 0x7d420981db07be)) (q (w 0x50c076848a80ab 0xac0bb83ef0526 0x17423c807d00aa 0x156019802b094a) (w 0x64409a85ef06a1 0xe640d0840b0446 0x2035c15f03ea 0x152000c0090546))) (q (q (w 0x1f4093823100d6 0x26019802b0616 0x234004805f0229 0x624000811e8013) (w 0x4bc004844301e6 0x6841f780850112 0x7d41cc81db075a 0x32000c05d087a)) (q (w 0xd7c18282ad0556 0x1004108858307fa 0x102c191826d03ea 0x2c273400982ee) (w 0x7d420080e10446 0x2415d835e8017 0xc8c136800b0b06 0x5dc20580550656))))))) (q (q (q (q (q (q (w 0x17421e80330002 0x16940c84001895e 0x10c09c400985da 0x24245800b835a) (w 0xbb4013802d0496 0xe6403e80890446 0x12bc0f683bf03ea 0x644016800a8013)) (q (w 0x22425284f50446 0x7d41cc805d011a 0x12bc01581ed077e 0x10ec019805d0012) (w 0x6217802b0002 0x75406b802500b1 0x3040ab83cf0c1a 0x17421e80c1010e))) (q (q (w 0x1f403b40098156 0x103c057839d0012 0x17421e815f0616 0x10ec0e3801e8013) (w 0x8424540098012 0x103c0aa84428017 0x2c02e843d001b 0x76c1ef843d0886)) (q (w 0xcbc058805d081e 0x1324220400b80fa 0x110c0ed83e5088e 0xf440bd401f881e) (w 0x145c25f81fb0146 0x86118824b0932 0x2c1de8027003e 0x10f42078443015e)))) (q (q (q (w 0xac000800900ba 0xc440cf400b8066 0x10f4058844701be 0x2c0fa83990876) (w 0x96015805d0002 0xd2412283230625 0xe6402e848b0b4a 0xeb401881f50802)) (q (w 0xef4014802d03b6 0x941de80270042 0x2bc004800b0876 0x110c01580330656) (w 0x174000843d081e 0x5fa005c6190013 0xa941e982c903f6 0x9c0ed83eb0922))) (q (q (w 0x10f42078443077a 0x10f400f800d00ba 0x24015800b00ba 0x63a000c43f0002) (w 0x37c01681910082 0xf1c05980b70036 0x5041bd4009875e 0x3f2005c48b0362)) (q (w 0x7b41cf8295032e 0x7e00084388037 0xec05d84a30235 0x67c27586168043) (w 0x2fc0138037011e 0x110c15283a0804b 0x1401b83fe8057 0x941c34033808e))))) (q (q (q (q (w 0x10fc213810b00fa 0x1c1bf40258892 0x174184802506de 0x10e401980210876) (w 0x6c22640078002 0x1f405f80270322 0xefc21f815f084e 0x8421d81ed078e)) (q (w 0xde27683a4804b 0x99416381650299 0x13ec01b825d0512 0xcc2248007004a) (w 0x642003c0010872 0x13ec01540258b5e 0x10bc00380010872 0xee2f78248800f))) (q (q (w 0xde2f7803704b9 0x68a020c4eb0749 0x13ec01b4043854a 0xb82003c01f000e) (w 0xc0c0e7401d803a 0x15c4126820107f6 0xd8c152818b065a 0xde0ed84d305c6)) (q (w 0x106a02ac3a505ed 0x1cc19b854b048e 0x15421b40598462 0x32c02c830b03e6) (w 0x166003801f0192 0x10fc0af83ed0889 0x1ae0f6839f086e 0x1ce14f80750935)))) (q (q (q (w 0x7c064805900d5 0xb5c2c04059800e 0x10fc035c437067a 0x112403bc1770842) (w 0x1c00f80c900b2 0x184c143843680b3 0x7c2f780c90492 0xaba02cc059000e)) (q (w 0x32c22384350646 0x17ba03fc007003e 0x10dc02a830d01f6 0x10e414680cb0192) (w 0x402c800700fe 0x7c06480768003 0x60008449000e 0x1e1a2841907ad))) (q (q (w 0x10ea02ac0730749 0x39c21d405981de 0xfe097803e80e7 0x10ea03bc12f0231) (w 0x4a421d407f81d2 0x21e09783f8810b 0x862044c23f0875 0x8cc21d408d825e)) (q (w 0x28e285843a812f 0x10ea054c3bb0875 0x4bc28040ab82d6 0x2c609781e2815f) (w 0x10ea059c1eb0875 0x4bc05040b789a2 0x2ee09781208143 0x10ea008c12f0021)))))) (q (q (q (q (q (w 0x87c21d40bd868e 0x34e147843a8193 0x10ea03cc0790875 0xf0421d40db8672) (w 0x3862e1843a81bb 0x43201ac0350875 0x15f421d40e7825e 0x86010843a81d3)) (q (w 0x2076c40f0885 0x16d2077c447001a 0x5641d840f38b22 0x148a07ac1c904f6) (w 0x112a07ec3970392 0x12ac0754105874a 0x3ae16382d7086e 0x6c163815f01f9))) (q (q (w 0x1421683810a4e 0xc3c04984ab004e 0x102c0108449087e 0x7b41df81770842) (w 0x3bc019829b080e 0x1ac00080c1003e 0xcc22481770842 0xa4200dc43f003e)) (q (w 0x12c14c848f0362 0x14020855d00b6 0x103c06080eb0956 0x1061d280c68067) (w 0x10dc16b85ef05f1 0x422480ed0066 0xce00d801f01de 0x304195809d0819)))) (q (q (q (w 0x400f801b0066 0x5dc210843f00d6 0x54002401b8066 0xa3416481148067) (w 0x1413280150596 0x1940b64015829a 0xc0b180570aba 0x103c27683a5002a)) (q (w 0xfbc21f801f01de 0x56000801b02ee 0xe0c22283610105 0x5421b85a90396) (w 0x6c21f81770842 0x3d41cb40158892 0x13b4010816300ca 0x7c077830f0182))) (q (q (w 0x102c00a832b087e 0xa6c20381770842 0x41200ac0010036 0x7c2f784ed081e) (w 0x6c00a817707de 0x602e843d0002 0x64200ac18d0871 0x8c40ba401b81be)) (q (w 0x8614f8288803f 0x13ca025c28105e5 0x16a41244057842a 0x1ae0d3800080cb) (w 0x20e000830b00f1 0x1794054807301a5 0x43c15f80d7099a 0x1ce04180010bc2))))) (q (q (q (q (w 0xcc416382270a49 0xaa4204833d05f6 0xcf420a40838002 0x40c2248083086e) (w 0x36403d85e48127 0x5f421b407b83a6 0xda40538515038a 0x5dc2108001067a)) (q (w 0x31e14580008153 0x1cc04980a90891 0x2a62f882368127 0x2075c1690001) (w 0x73400040ef8be6 0x3f6089800081eb 0x2082c5e10001 0x2640004107859e))) (q (q (w 0x27e04f80008133 0x2084c1bb0001 0x26c00040918122 0x42e0e880008137) (w 0x204ac0950001 0x6fc000410d837a 0x4560e180008227 0x208bc1830001)) (q (w 0x6e40004119836e 0x47e1f980008237 0x2090c55b0001 0x8140004087810e) (w 0x4a62c48000824f 0x2097c3590001 0x48c0004097812e 0x14602880008247)))) (q (q (q (w 0x2098c3890001 0xf1400041358aea 0x4ee30d80008273 0x209fc3a90001) (w 0x69400040ab8156 0x1be03780008283 0x2057c0af0001 0x149400040b18162)) (q (w 0x51e24680008287 0x207fc0ff0001 0x12cc000414988fe 0x28605080008297) (w 0x2087c10f0001 0x444000414d8942 0x54616880008223 0x20a9c3530001))) (q (q (w 0x34c0004155857e 0x1e603c800081a7 0x206dc0db0001 0x134000415787ea) (w 0x22e0458000809b 0x20adc1e10001 0xd540004045808a 0xd601a800082bf)) (q (w 0x20b2c51d0001 0x1ac004400185e2 0x89c16381428013 0x21604280d680d7) (w 0x212024c0490299 0x17c405e41238246 0x42c09f81530156 0x41c02540ab8132)))))))) (q (q (q (q (q (q (q (w 0x35c26680bd000a 0x1172025c11702a6 0xed422d40bd876a 0x57422180bd0796) (w 0x2ac025807d0212 0x5dc0f683ef075e 0x12e04980730612 0x130a0a1c4b10871)) (q (w 0x7020b3c15d0212 0x5a62f781e9054a 0x9fc234803708dd 0xc240b384430206) (w 0xde03980930096 0x7741d984570009 0x28c0aa80a88097 0x110c0c582c70262))) (q (q (w 0xc240bb83ef0096 0xde01b809300e6 0xddc14f82e1005d 0x5742618099020e) (w 0xdc04980730612 0x110c11e8438805f 0x2ac306402f805e 0xe3201bc02f0126)) (q (w 0x1832049c42904e2 0x3b404980a38132 0xbc01b807301e2 0x9c05a8438805f) (w 0xbe02e802e806f 0x1ce01c801901b9 0x71408585a90791 0x94a049c1770842)))) (q (q (q (w 0x5dc210844902c6 0x2ae18580790153 0x2d6248833d0435 0x2d2055c02f0155) (w 0xc2c03c844900f6 0x5dc20582a90806 0x15c2f480bc80f3 0x42c21c81110886)) (q (w 0x1334039815f000a 0x45c017815301ae 0xebc05581050612 0x1ee0bb83ef03da) (w 0x57c05ac10b0c19 0x54c06b84cd00e6 0xbc03d8117020a 0xe409140738156))) (q (q (w 0x1cc093808b000a 0x17c403840738156 0x110c088800502a6 0xfbc18480ab0086) (w 0x1cc017810502ee 0x13340a0843680e3 0x314264800a80f7 0x35a005c43d01da)) (q (w 0x1ee08b815300f6 0xf94038806d0016 0x2ac0bb81db082e 0x16a401d400b80e6) (w 0x1cc01781490077 0x52430640718016 0x50c005c00b00e2 0x7ec01384f280e3))))) (q (q (q (q (w 0x1ce08283d30172 0x1cc055c00d08d9 0x3b40f683af054a 0xbc038843d00fa) (w 0xbc03c80738016 0x43c01b80848173 0xe400c403782aa 0x43409481070192)) (q (w 0x7b41d780368033 0x1cc005807d0172 0x21609c860c806f 0x6205cc0db0072) (w 0x1e405c802f016a 0x2c0178073006e 0x1244127848a8033 0x76c1f583bd001a))) (q (q (w 0x10f403e80ab01da 0x2c017801900e2 0x6618580968017 0x3fa005c05d0015) (w 0xbe04f81050092 0x27c04780cb0749 0x13ec04f8443016e 0xf8c1c640378016)) (q (w 0xdc21481f504e2 0x13ec017809f0886 0x2740fb40378016 0xbc01b80c1016e) (w 0xbe00584fb013e 0x41400c812b0755 0x82422240198616 0x15c00b8088806f)))) (q (q (q (w 0x10c22140178a42 0x10e27d817707de 0x110a00bc4fb002d 0x13ec00c801701f2) (w 0xbc27d8443054a 0xac400040198016 0xa94047400181a6 0x2c04f84fb0886)) (q (w 0x2fc04e844e805f 0x401780c1016e 0xbe00c800b013e 0x26c00282b101b5) (w 0x5c00c800b0002 0xbc021800b005e 0x13ac2da40018016 0x2fc15881070242))) (q (q (w 0x2c00080c10032 0x24404d80f2802f 0x1740058001002e 0x2e13280648003) (w 0x414002827d0851 0x35c2f8845e802f 0x29c23d401982a6 0x10e1118438805f)) (q (w 0x110a024c0270bc5 0x13340244057896a 0xbc06b818900fe 0x71408b80f50872) (w 0x1260ab860c805f 0x110c1d6802f0225 0x76c07f830701f6 0xf9414b844280cb)))))) (q (q (q (q (q (w 0x52c21b407183b6 0x4032807380da 0x8841fb832880cb 0x83c01c82610636) (w 0xf64224403980b2 0x13417e82a90812 0x40328425000a 0x12032c10301fe)) (q (w 0x3fc183800104de 0x110c00b809280f3 0xeb40898001005e 0xc07f806503b6) (w 0x4b200bc07300f2 0x102411381e70982 0x76c15481cf09a6 0x10dc22482fd00da))) (q (q (w 0x3fc0a9814b06ca 0x1ce1408428805f 0x40c0328017005d 0x9c3034017822a) (w 0x3ac06b807f01c2 0x45c00b826f000a 0xc1c00080fb0886 0xbe08281db075a)) (q (w 0x9c413a82c108ed 0x11ec129850f058e 0x7d401784210826 0x110c00b815902ee) (w 0x414183800101f6 0x2cc0fb8056805f 0x400b8159000a 0xbc0fa8413060e)))) (q (q (q (w 0xf42f14065820a 0x3ac06b807f099a 0x45c01780650006 0x62017c001002e) (w 0x45c0178107001e 0x13140f74019802e 0x3ac06b807f099a 0x45c000826f000a)) (q (w 0x1ec30a402f8232 0x304036802f060e 0x5e00b81050032 0x3a4045810f01ad) (w 0x62017c0010033 0x50c00bc001002e 0x401c80848033 0x12201cc105060e))) (q (q (w 0xb9c222403d8212 0xf411583bd01da 0xe40ed83e507d6 0x1f400c80ed087a) (w 0x183201cc105002e 0x1260008425027e 0x79c22482430889 0x40c04a828305fa)) (q (w 0x4241548409081e 0xf408d8049020a 0xe400c860d002e 0xf607b83288073) (w 0x4e402c800f01c9 0x400b80190c1a 0x12ba00bc05d0072 0x1bc00b40198102))))) (q (q (q (q (w 0x8e411282f88073 0x14842f7800500e6 0x1fc26685e30562 0x41408b803501ae) (w 0x5c27d84430002 0x54a017c02f0072 0x401780d5006a 0x184020402f802e)) (q (w 0x1421284fb0b52 0xbc04f80910136 0x4f2000c0170002 0xaa41cd833b0b5e) (w 0x11140408542802f 0x924132825b044e 0x10dc21c85a90186 0x52c00281db07d6))) (q (q (w 0x2bc0b9830b023a 0x10f2017c00102e6 0x5640fa8399004a 0xc2c03480930226) (w 0x20c26b8252804b 0x21c22481770842 0x401780250152 0x408180170206)) (q (w 0x94185812e804b 0x29c1428492805f 0xaf4163852c806b 0x5340e28087006a) (w 0xbc0128149028e 0x4dc0c840258002 0x7d41cc801a805f 0x3d40898159088e)))) (q (q (q (w 0x6e21e8001004a 0x72012c4390962 0x10a00ec3df09a6 0x38a01ac0010676) (w 0x15ba01cc075053e 0x110c222810100a6 0xeb403e824b0072 0x9c18781db095e)) (q (w 0xcac00080350446 0x4cc0f84039804a 0xcf415a834d04ca 0xcc2020c1770816) (w 0x2bc1138159005e 0xf1c01380010302 0xbe14d840703da 0x5bc1c582cd09c1))) (q (q (w 0x11140b08253064a 0xcf4017805706c2 0x108401680290082 0x1f40fa841302ee) (w 0xc1c07d84af0892 0x9401a82230072 0x17421e84390002 0xcd40288174804b)) (q (w 0x64416d80d9043a 0x31c0858159008a 0x103c060809902ae 0x7b41e38609087a) (w 0x294135402f804a 0xb942314039886e 0x6640a5404181da 0x76c1d6803100fa))))))) (q (q (q (q (q (q (w 0xc607681f50826 0x10ac244819302a1 0x10408580ed0062 0xbc018c1db07d6) (w 0x7da017c001004a 0x103c01c80a10132 0xbc0bb8421087a 0x940188001004a)) (q (w 0x9ac21e402f8002 0xbc00d807d0002 0x1824012402f80ba 0x103c023801e8063) (w 0x13ba01cc099004a 0x3440f780110972 0x2ec10e808d062e 0x81c01c830700ee))) (q (q (w 0x31c085804505b6 0x4018809902ae 0xbc02e80250182 0x44051801a8023) (w 0x822008c02500ba 0x118c2d484370102 0xf418e403181da 0x6440cb80d903de)) (q (w 0x1140ac8195052a 0x17421e80c10296 0xe60f683c70216 0xb2c19282d5009d) (w 0x99415280cf045a 0x9c014802d09de 0x1f404a83bd000a 0xf9426980010072)))) (q (q (q (w 0x3b402e843d03b6 0xc4017807103f6 0x9e0128011081e 0xb9c014c00d0921) (w 0x10f41de81db07ca 0x6c03e80ed00ba 0x94008802700ba 0x3c01f40118872)) (q (w 0x35403b401b817e 0x96057814d02e6 0x9e000855d015d 0x1a012c0030049) (w 0x18c03781db09a6 0x17bc15340078022 0x6c065800700de 0xea00dc0110002))) (q (q (w 0x4400d809f0122 0xb611881648037 0x110c2fa85a90511 0x1c002804700b6) (w 0xbe008806f0036 0xc00f800b096d 0x6c008806f005e 0x940138003800e)) (q (w 0xe02e80010006 0xf6a005c011023e 0xadc23b8455033a 0xfbc1f883e7093e) (w 0x17422183a504e6 0x24400580610b52 0x1c001807d013e 0x16c2da40038022))))) (q (q (q (q (w 0x2fc007800500de 0x1e00880030182 0x16a403e803701d9 0xc003809f0122) (w 0x240f640038022 0x26146811c800f 0x8c4016820d0009 0xd0c1108260800b)) (q (w 0x41c1078013064e 0xa34004804d0506 0xc02e800101ce 0xc3c02a80e28013) (w 0x17421e8439006a 0xc00380008017 0x10e40058007888e 0x13ec005c05d087a))) (q (q (w 0x110c03781d8801f 0x1854005c00f0016 0x3c03785b4801f 0x3e02f800b8016) (w 0xb7a008c01d0809 0x4e07680cf06e6 0x10da00dc4ed0015 0x6621c84450032)) (q (w 0xc146836f0065 0x2840f2800a803b 0x110a00ec001003a 0x1ac175401f842e) (w 0x76c1ef844105f2 0x74221801f0c1a 0x76000833b0bde 0x37c19180110629)))) (q (q (q (w 0x1194234846d046a 0x17400e80010566 0x10dc16b82b88023 0xcec30383a707de) (w 0x56c12b848a804b 0x5a4085809904e2 0x42f7833b004a 0x80412c4025803a)) (q (w 0x94239847908ea 0x110c195833b0022 0x7402e8001001e 0x35c0a781408023) (w 0x31c01180ef01fa 0x183422082a502ae 0xc00784430022 0x3e000833b0016))) (q (q (w 0x74184804b003d 0x3e02e800f0006 0x18340638103002d 0x174000801d001e) (w 0xa340268032801f 0xd3c01440118006 0x4401a80ed087a 0x46007805d0bde)) (q (w 0x111422082c9030d 0x6c00780110892 0x360068446801f 0x4622182a50511) (w 0xc00081350161 0x16005800500ce 0x1421b82d70021 0x62a008c019001e)))))) (q (q (q (w 0x49426980ad058e 0x42c000807703b6 0x110c04c80c7019a 0x44005800f000a) (w 0x5e118835c800b 0xc0ab8099000a 0x1d2002c011001e 0xac0b1800f0042)) (q (w 0x1c21e4005800a 0x16002805d0872 0x7b40cb83c70029 0x2c00080bb0276) (w 0x564063805d087a 0x5c002860d02ae 0x3c00181570132 0x10ca000c0050c1a))) (q (w 0x4c21c84c7028a 0xa94067832102c6 0x7b41e3843d01da 0x17400780090892) (w 0x10f40068001000a 0xd805d000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573286 : (runProg 5 (evenMask 217) (s2573286,get4 s2573286 0) p2573286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  intro h8 h32 h55 h59 h61 h69 h72 h75 h95 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u96 := (R (R (R Z3903 u8 8) u32 32) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u56 := (R (R (R Z3914 u8 8) u72 72) u120 120)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have good : Claims4 f s2573286 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1763,Z3787,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z622,Z2109,Z4055,Z622⟩,⟨(R u82 Z1012 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1837 98),Z3873,(R u1 Z212 1)⟩,⟨Z663,(R u48 Z2224 48),Z663,Z663⟩,⟨(R u82 Z1103 82),Z2647,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1425 96),Z3341,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1936 98),(R (R Z3906 u8 8) u72 72),(R u1 Z423 1)⟩,⟨Z777,(R (R Z2325 u111 111) u125 125),Z777,Z777⟩,⟨Z1158,(R u62 Z2762 62),Z1158,Z1158⟩,⟨(R (R Z1497 u95 95) u125 125),Z3560,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u75 Z543 75),(R (R Z2009 u111 111) u119 119),Z3950,(R u75 Z543 75)⟩,⟨Z937,(R u63 (R u48 Z2388 48) 63),Z937,Z937⟩,⟨Z1251,(R (R Z2960 u123 123) u125 125),Z1251,Z1251⟩,⟨(R u63 Z1573 63),Z3716,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1780,Z3806,(R u1 Z100 1)⟩,⟨Z632,(R u98 Z2145 98),Z4104,Z632⟩,⟨Z1037,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1037,Z1037⟩,⟨Z1337,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1337,Z1337⟩⟩,⟨⟨Z314,Z1855,Z3881,Z314⟩,⟨Z718,(R u60 Z2233 60),Z718,Z718⟩,⟨(R u82 Z1113 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1453,Z3463,Z1453,Z1453⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u98 Z1948 98),(R (R Z3913 u8 8) u72 72),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z806 96),(R u62 (R u48 Z2332 48) 62),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u56 Z2871 56),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u62 Z1509 62),Z3596,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R u75 Z550 75),(R u48 Z2016 48),Z3969,(R u75 Z550 75)⟩,⟨Z950,(R u63 Z2398 63),Z950,Z950⟩,⟨Z1267,(R u62 (R u60 Z2966 60) 62),Z1267,Z1267⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3735,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1792,Z3835,(R u65 Z126 65)⟩,⟨Z647,(R u98 Z2157 98),Z4127,Z647⟩,⟨Z1053,(R (R Z2615 u55 55) u59 59),Z1053,Z1053⟩,⟨(R (R Z1367 u11 11) u59 59),Z3321,(R (R Z1367 u11 11) u59 59),(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨Z320,Z1892,Z3885,Z320⟩,⟨Z726,(R (R Z2275 u112 112) u124 124),Z726,Z726⟩,⟨Z1130,(R (R Z2724 u55 55) u61 61),Z1130,Z1130⟩,⟨(R Z1470 u61 61),Z3488,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z1965,Z3928,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),(R u62 Z2339 62),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u56 Z1186 56),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u96 Z1529 96),Z3633,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u75 Z556 75),Z2064,Z3978,(R u75 Z556 75)⟩,⟨(R Z964 u81 81),(R u48 Z2450 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1282 u81 81),(R u60 Z3085 60),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3760,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1826 98),Z3860,(R u65 Z130 65)⟩,⟨Z654,(R (R Z2196 u11 11) u59 59),Z654,Z654⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2642 u119 119) u123 123),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u60 Z1398 60),Z3333,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨Z345,(R (R Z1904 u69 69) u97 97),(R (R Z3897 u8 8) u72 72),Z345⟩,⟨(R Z750 u11 11),(R Z2300 u61 61),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R Z1151 u55 55),(R (R Z2748 u119 119) u125 125),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1481,Z3505,Z1481,Z1481⟩⟩,⟨⟨Z497,(R Z1983 u55 55),Z3935,Z497⟩,⟨Z917,Z2362,Z917,Z917⟩,⟨Z1235,(R (R Z2935 u59 59) u61 61),Z1235,Z1235⟩,⟨(R u63 Z1566 63),Z3661,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R Z588 u11 11),Z2096,Z4044,(R Z588 u11 11)⟩,⟨(R u82 Z998 82),(R (R u48 Z2459 48) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3765,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1764,Z3789,(R u65 Z25 65)⟩,⟨Z628,(R Z2112 u97 97),Z4059,Z628⟩,⟨Z1023,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1023,Z1023⟩,⟨(R u82 Z1325 82),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1839 98),Z3874,(R u1 Z213 1)⟩,⟨(R Z665 u69 69),(R u48 Z2228 48),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u82 Z1107 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1426 96),Z3385,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1937 98),(R (R Z3907 u8 8) u72 72),(R u1 Z424 1)⟩,⟨(R u48 Z781 48),(R (R Z2326 u111 111) u125 125),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1161,(R u62 (R u56 Z2767 56) 62),Z1161,Z1161⟩,⟨(R (R Z1499 u95 95) u125 125),Z3572,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u75 Z545 75),(R (R Z2010 u111 111) u119 119),Z3951,(R u75 Z545 75)⟩,⟨(R Z940 u17 17),(R u63 (R u48 Z2390 48) 63),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1260 u17 17),(R (R Z2961 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3719,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1789,Z3826,(R u1 Z101 1)⟩,⟨Z633,(R u98 Z2148 98),Z4108,Z633⟩,⟨Z1038,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1038,Z1038⟩,⟨Z1341,Z3317,Z1341,Z1341⟩⟩,⟨⟨Z315,Z1866,Z3882,Z315⟩,⟨Z720,(R u60 (R u48 Z2235 48) 60),Z720,Z720⟩,⟨(R u82 Z1115 82),Z2700,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1455,Z3464,Z1455,Z1455⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u98 Z1949 98),(R (R Z3915 u8 8) u72 72),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z809 96),(R u48 Z2333 48),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u62 Z1510 62),Z3613,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R u75 Z551 75),(R u56 (R u48 Z2019 48) 56),Z3971,(R u75 Z551 75)⟩,⟨Z960,(R u63 Z2401 63),Z960,Z960⟩,⟨Z1268,(R u62 (R u60 Z2977 60) 62),Z1268,Z1268⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3739,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1794 u97 97),Z3837,(R u65 Z127 65)⟩,⟨Z648,(R u98 Z2160 98),Z4128,Z648⟩,⟨Z1058,(R (R Z2616 u55 55) u59 59),Z1058,Z1058⟩,⟨Z1369,Z3325,Z1369,Z1369⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z1900 u69 69) u97 97),Z3886,(R Z323 u8 8)⟩,⟨(R Z747 u11 11),Z2276,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1132,(R (R Z2726 u55 55) u61 61),Z1132,Z1132⟩,⟨(R Z1471 u61 61),Z3495,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z459,(R Z1979 u55 55),Z3929,Z459⟩,⟨(R u82 Z907 82),(R u62 (R u48 Z2341 48) 62),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u56 Z1189 56),Z2912,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u96 Z1538 96),Z3639,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u75 Z558 75),Z2067,Z4038,(R u75 Z558 75)⟩,⟨(R Z967 u81 81),(R u48 Z2453 48),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1285 u81 81),(R u60 Z3086 60),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1735 98),Z3762,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1827 98),Z3861,(R u1 Z205 1)⟩,⟨Z656,(R u75 Z2211 75),Z656,Z656⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2643 u119 119),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u60 Z1403 60),Z3335,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z346,(R u34 Z1910 34),(R (R Z3900 u8 8) u72 72),Z346⟩,⟨(R u75 Z751 75),(R Z2302 u61 61),(R u75 Z751 75),(R u75 Z751 75)⟩,⟨(R Z1153 u55 55),(R (R Z2752 u119 119) u125 125),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1490,Z3524,Z1490,Z1490⟩⟩,⟨⟨(R u75 Z539 75),(R (R Z2005 u111 111) u119 119),Z3940,(R u75 Z539 75)⟩,⟨Z922,Z2364,Z922,Z922⟩,⟨Z1236,(R (R Z2938 u59 59) u61 61),Z1236,Z1236⟩,⟨(R u63 Z1569 63),Z3680,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z617,Z2102,Z4045,Z617⟩,⟨(R u82 Z1000 82),(R (R u48 Z2460 48) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1746,Z3773,Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z1768 u33 33),Z3791,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z630,(R Z2114 u97 97),Z4060,Z630⟩,⟨Z1025,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1025,Z1025⟩,⟨(R u82 Z1332 82),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u98 Z1841 98),Z3875,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z674,(R u60 (R u48 Z2229 48) 60),Z674,Z674⟩,⟨(R u82 Z1108 82),(R u60 (R u56 Z2664 56) 60),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u96 Z1437 96),Z3439,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1942 98),(R (R Z3908 u8 8) u72 72),(R u65 Z440 65)⟩,⟨(R u48 Z784 48),(R (R Z2328 u111 111) u125 125),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1167,(R u62 (R u56 Z2768 56) 62),Z1167,Z1167⟩,⟨Z1500,Z3575,Z1500,Z1500⟩⟩,⟨⟨(R u75 Z546 75),Z2011,Z3964,(R u75 Z546 75)⟩,⟨Z948,(R u63 (R u48 Z2392 48) 63),Z948,Z948⟩,⟨Z1262,(R (R Z2964 u123 123) u125 125),Z1262,Z1262⟩,⟨(R u96 Z1646 96),Z3722,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1790,Z3830,(R u1 Z104 1)⟩,⟨Z634,(R u98 Z2151 98),Z4109,Z634⟩,⟨(R Z1044 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R Z1364 u11 11) u59 59),Z3318,(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨Z317,(R Z1877 u33 33),Z3883,Z317⟩,⟨Z721,(R u60 (R u48 Z2240 48) 60),Z721,Z721⟩,⟨(R u82 Z1120 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1464,Z3465,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z449 65),Z1959,Z3918,(R u65 Z449 65)⟩,⟨(R u96 Z815 96),(R u62 Z2335 62),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1527 96),Z3620,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u75 Z554 75),(R u56 (R u48 Z2025 48) 56),Z3975,(R u75 Z554 75)⟩,⟨Z961,(R u63 Z2402 63),Z961,Z961⟩,⟨Z1273,(R u62 (R u60 Z2978 60) 62),Z1273,Z1273⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3756,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1796 u97 97),Z3854,(R u75 (R u65 Z128 65) 75)⟩,⟨Z650,(R (R Z2193 u11 11) u59 59),Z650,Z650⟩,⟨Z1064,(R (R Z2619 u55 55) u59 59),Z1064,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z3327,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z343,(R (R Z1901 u69 69) u97 97),(R (R Z3895 u8 8) u72 72),Z343⟩,⟨Z748,(R Z2297 u61 61),Z748,Z748⟩,⟨Z1135,Z2745,Z1135,Z1135⟩,⟨(R Z1473 u61 61),Z3496,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z486,Z1980,Z3930,Z486⟩,⟨(R u82 Z910 82),(R u62 (R u48 Z2343 48) 62),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1210 96),(R (R Z2933 u59 59) u61 61),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 Z1540 96),Z3641,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u75 Z559 75),Z2076,Z4039,(R u75 Z559 75)⟩,⟨(R u18 Z972 18),(R (R u48 Z2456 48) u64 64),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1736 98),Z3763,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u98 Z1828 98),Z3866,(R u1 Z207 1)⟩,⟨Z657,(R (R Z2217 u111 111) u123 123),Z657,Z657⟩,⟨(R u18 Z1083 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u60 Z1404 60),Z3337,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R u34 Z1916 34),(R (R Z3901 u8 8) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z752,Z2320,Z752,Z752⟩,⟨(R Z1155 u55 55),(R u62 (R u56 Z2755 56) 62),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3540,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u75 Z541 75),(R Z2006 u111 111),Z3944,(R u75 Z541 75)⟩,⟨Z934,(R (R Z2376 u112 112) u126 126),Z934,Z934⟩,⟨Z1247,Z2958,Z1247,Z1247⟩,⟨(R u63 Z1571 63),Z3684,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z618,Z2103,Z4053,Z618⟩,⟨(R u82 Z1009 82),Z2488,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R u62 Z3194 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1751,Z3774,Z1751,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1778,Z3803,Z88⟩,⟨Z631,(R u34 Z2122 34),Z4062,Z631⟩,⟨Z1032,Z2525,Z1032,Z1032⟩,⟨(R u82 Z1334 82),(R u63 Z3246 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z300,Z1852,Z3880,Z300⟩,⟨Z675,(R u48 Z2230 48),Z675,Z675⟩,⟨(R u82 Z1109 82),(R u60 (R u56 Z2665 56) 60),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1447,Z3460,Z1447,Z1447⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u98 Z1943 98),(R (R Z3912 u8 8) u72 72),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u48 Z790 48),Z2329,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u62 Z1507 62),Z3579,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u75 Z547 75),(R u48 Z2013 48),Z3965,(R u75 Z547 75)⟩,⟨Z949,(R u63 Z2394 63),Z949,Z949⟩,⟨Z1265,Z2965,Z1265,Z1265⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3733,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1791,Z3833,(R u75 (R u65 Z125 65) 75)⟩,⟨Z645,(R u98 Z2154 98),Z4111,Z645⟩,⟨Z1051,Z2594,Z1051,Z1051⟩,⟨(R (R Z1366 u11 11) u59 59),Z3319,(R (R Z1366 u11 11) u59 59),(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨Z318,Z1886,Z3884,Z318⟩,⟨Z724,(R u60 (R u48 Z2242 48) 60),Z724,Z724⟩,⟨Z1129,(R (R Z2722 u55 55) u61 61),Z1129,Z1129⟩,⟨(R Z1469 u61 61),Z3467,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z450 65),Z1962,Z3924,(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 Z2337 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1182,Z1182⟩,⟨(R u96 Z1528 96),Z3632,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u75 Z555 75),(R u56 (R u48 Z2028 48) 56),Z3976,(R u75 Z555 75)⟩,⟨Z962,(R u48 Z2448 48),Z962,Z962⟩,⟨Z1280,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1280,Z1280⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3758,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u34 Z1800 34),Z3858,(R u75 (R u65 Z129 65) 75)⟩,⟨Z651,(R (R Z2195 u11 11) u59 59),Z651,Z651⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2641 u119 119) u123 123),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1394,Z3328,Z1394,Z1394⟩⟩,⟨⟨Z344,(R (R Z1903 u69 69) u97 97),(R (R Z3896 u8 8) u72 72),Z344⟩,⟨(R Z749 u11 11),(R Z2299 u61 61),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1141,(R (R Z2747 u119 119) u125 125),Z1141,Z1141⟩,⟨Z1478,Z3500,Z1478,Z1478⟩⟩,⟨⟨Z491,(R Z1982 u55 55),Z3934,Z491⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u62 (R u48 Z2345 48) 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1213 96),(R (R Z2934 u59 59) u61 61),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z1551 u126 126),Z3644,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨(R u75 Z562 75),Z2080,Z4040,(R u75 Z562 75)⟩,⟨(R u82 Z997 82),(R (R u48 Z2458 48) u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1739 98),Z3764,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z1836 98),Z3868,(R u1 Z211 1)⟩,⟨Z660,Z2223,Z660,Z660⟩,⟨(R u18 Z1087 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1421 96),Z3339,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R u98 Z1932 98),(R (R Z3902 u8 8) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1156,(R u56 Z2757 56),Z1156,Z1156⟩,⟨(R (R Z1496 u95 95) u125 125),Z3543,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u75 Z542 75),(R (R Z2008 u111 111) u119 119),Z3949,(R u75 Z542 75)⟩,⟨Z935,(R u63 (R u48 Z2385 48) 63),Z935,Z935⟩,⟨Z1248,(R (R Z2959 u123 123) u125 125),Z1248,Z1248⟩,⟨(R u63 Z1572 63),Z3686,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z621,Z2106,Z4054,Z621⟩,⟨(R u82 Z1011 82),Z2499,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1753,Z3784,Z1753,Z1753⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573286 ok2573286)
